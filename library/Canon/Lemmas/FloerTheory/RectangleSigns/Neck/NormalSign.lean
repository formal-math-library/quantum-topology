/-
The sign of gluing two normal forms on triangles to one on a rectangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.GlueSign
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.TriangleSign
import Canon.Lemmas.FloerTheory.RectangleSigns.Model.Sign
import Canon.Lemmas.FloerTheory.RectangleSigns.Neck.Near
import Canon.Lemmas.FloerTheory.RectangleSigns.Neck.PathLaw
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegular

/-!
# The sign of gluing normal forms at a long neck

Normal forms on two triangles with the ends `a, b, m` and `m, c, e` and normal forms on the
rectangles of height `2 T` with the ends `a, b, c, e` that are patched from them up to every error
have a value: the orientation of the pushed borders times those of the pieces and the sign of
reordering.  The potentials with given ends are convex and patching is kept by convex
combinations, so for long necks the value depends on the height alone.

## Main definitions

* `FloerTheory.RectangleSigns.NeckLength`: the lengths of necks between two triangles.
* `FloerTheory.RectangleSigns.trianglePatching`: the patching of two triangles to a rectangle.
* `FloerTheory.RectangleSigns.IsGluedPotential`: potentials patched from those of two triangles.
* `FloerTheory.RectangleSigns.IsNeckSign`: the sign of gluing.

## Main results

* `FloerTheory.RectangleSigns.eventually_neckValue_eq_of_glued`: the value depends on `T` alone.
* `FloerTheory.RectangleSigns.exists_isNeckSign`: the sign of gluing.
-/

open MeasureTheory Set Filter Topology SingularInstanton FloerAnalysis FloerAnalysis.Punctured
open FloerAnalysis.Orientation
open FarFloer.Signs (Patching TriangleW TriangleE IsTrianglePotential IsTriangleModelSign
  IsTriangleFraming SignFunction triangleModelMap triangleModelOperator triangleSpaces
  triangleSectionSubmodule triangleTargetSubmodule)
open FarFloer.ContactIndependence (triangleForms)
open HeegaardFloer (StripBorder)
open ContinuousLinearMap (IsFredholm)
open scoped Real ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

/-- The lengths of the necks between two triangles: over four, so that the neck is long. -/
abbrev NeckLength : Type :=
  Ioi (4 : ℝ)

/-- The lengths go to infinity. -/
theorem tendsto_neckLength : Tendsto ((↑) : NeckLength → ℝ) atTop atTop :=
  (map_val_Ioi_atTop (4 : ℝ)).le

/-- The rectangle of a neck is high enough. -/
theorem neckHeight_le (T : NeckLength) : 1 / 5 ≤ 2 * (T : ℝ) := by
  linarith [show (4 : ℝ) < T from T.2]

/-- The neck between two triangles is long. -/
theorem isLongNeck_neckLength (T : NeckLength) :
    IsLongNeck (fun _ => ({0} : Finset ℝ)) (T : ℝ) :=
  ⟨(show (4 : ℝ) < T from T.2).le, fun _ c hc => by
    simpa [Finset.mem_singleton.1 hc] using (show (4 : ℝ) < T from T.2)⟩

/-- Two triangles are glued to the rectangle of height `2 T`. -/
theorem gluePunctures_triangles (T : ℝ) :
    gluePunctures (fun _ => ({0} : Finset ℝ)) T = {0, 2 * T} := by
  ext c
  simp [gluePunctures]

/-- The patching of two triangles to the rectangle of height `2 T`. -/
abbrev trianglePatching (d : ℕ) (T : NeckLength) :
    Patching (TriangleW d) (TriangleW d) (RectangleW d (neckHeight_le T)) (TriangleE d)
      (TriangleE d) (RectangleE d (2 * (T : ℝ))) :=
  neckPatching d 4 (fun _ => isSpaced_zero) (isSpaced_pair (neckHeight_le T))
    (isLongNeck_neckLength T) (gluePunctures_triangles T)

variable {d : ℕ}

/-- Each evaluation form of the triangle is bounded and sees a window. -/
theorem hasWindows_triangleSpaces : HasWindows (triangleSpaces d) := by
  rintro _ ⟨x, ℓ, hx, rfl⟩
  refine ⟨|x.2|, ℓ.comp (FarFloer.Signs.triangleEval two_lt_four four_ne_top x),
    isSeenWithin_of_eq (by rw [puncturedStrip_zero]; exact hx) le_rfl ℓ fun _ => rfl, fun u => ?_⟩
  simp [triangleSpaces, FarFloer.Signs.triangleRealisation,
    FarFloer.Signs.rep_triangleSectionEmb]

/-- The zero form is an evaluation form of the triangle. -/
theorem zero_mem_triangleForms : (fun _ => (0 : ℝ)) ∈ triangleForms d :=
  ⟨(1, 1), 0, ⟨⟨⟨zero_le_one, le_rfl⟩, trivial⟩, fun h => by simp at h⟩, rfl⟩

variable {a b m c e : Fin d → ℝ}

/-- Potentials on the rectangles of height `2 T` that are eventually patched from two potentials on
triangles up to every error, with one bound. -/
def IsGluedPotential (a b c e : Fin d → ℝ) (S₁ S₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (B : NeckLength → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop :=
  (∀ᶠ T : NeckLength in atTop, IsRectanglePotential (2 * (T : ℝ)) ![a, b, c, e] (B T)) ∧
    ∃ C : ℝ, ∀ ε > 0, ∀ᶠ T : NeckLength in atTop, (trianglePatching d T).IsPatched
      (rectangleModelMap (neckHeight_le T) (B T)) (triangleModelMap d S₁) (triangleModelMap d S₂)
      C ε

/-- The sign functions on the rectangles of the necks. -/
abbrev NeckSignFunction (d : ℕ) : Type :=
  ∀ T : NeckLength, (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) →
    RectangleBorder d (neckHeight_le T) → ℤ

/-- `κ` is the sign by which gluing at long necks multiplies `s₁` and `s₂` into `sgn`, next to the
sign of reordering, for framings whose forms see windows. -/
def IsNeckSign (a b m c e : Fin d → ℝ) (s₁ s₂ : SignFunction d) (sgn : NeckSignFunction d)
    (κ : NeckLength → ℤ) : Prop :=
  ∀ S₁ S₂ B, IsTrianglePotential a b m S₁ → IsTrianglePotential m c e S₂ →
    IsGluedPotential a b c e S₁ S₂ B →
    ∀ (f f' : StripBorder d) (hf : IsTriangleFraming f S₁) (hf' : IsTriangleFraming f' S₂)
      (ℓ : Fin f.n → TriangleW d →L[ℝ] ℝ) (ℓ' : Fin f'.n → TriangleW d →L[ℝ] ℝ) (w : ℝ),
      (∀ i, ∀ u : triangleSectionSubmodule d, f.Q u i = ℓ i ((triangleSpaces d).emb u)) →
      (∀ i, ∀ u : triangleSectionSubmodule d, f'.Q u i = ℓ' i ((triangleSpaces d).emb u)) →
      (∀ i, IsSeenWithin w (ℓ i)) → (∀ i, IsSeenWithin w (ℓ' i)) →
      ∀ᶠ T in atTop, neckValue (trianglePatching d T) (sgn T (B T)) (s₁ S₁) (s₂ S₂) f
        (fun j => (triangleSpaces d).tgt ⟨f.ψ j, hf.1 j⟩) ℓ f'
        (fun j => (triangleSpaces d).tgt ⟨f'.ψ j, hf'.1 j⟩) ℓ' = κ T

/-- A segment starts at its first end. -/
theorem segment_zero (U V : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    (1 - (0 : ℝ)) • U + (0 : ℝ) • V = U := by
  funext x; ext v : 1; simp

/-- A segment stops at its second end. -/
theorem segment_one (U V : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    (1 - (1 : ℝ)) • U + (1 : ℝ) • V = V := by
  funext x; ext v : 1; simp

/-- The point of a segment. -/
theorem segment_mem {τ : ℝ} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hτ : τ ∈ Icc (0 : ℝ) 1) : s + τ * (t - s) ∈ Icc (0 : ℝ) 1 :=
  ⟨by nlinarith [mul_nonneg (sub_nonneg.2 hτ.2) hs.1, mul_nonneg hτ.1 ht.1],
    by nlinarith [mul_nonneg (sub_nonneg.2 hτ.2) (sub_nonneg.2 hs.2),
      mul_nonneg hτ.1 (sub_nonneg.2 ht.2)]⟩

variable {s₁ s₂ : SignFunction d} {sgn : NeckSignFunction d}
  {S S' S₁ S₂ S₁' S₂' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- An orientation of the normal forms on the triangle orients the segment of two potentials. -/
theorem isPathSign_triangleSegment (hs : IsTriangleModelSign a b c s₁)
    (hS : IsTrianglePotential a b c S) (hS' : IsTrianglePotential a b c S') :
    IsPathSign (triangleSectionSubmodule d) (triangleTargetSubmodule d) (triangleForms d)
      (fun τ => triangleModelOperator ((1 - τ) • S + τ • S'))
      (fun τ => s₁ ((1 - τ) • S + τ • S')) := by
  have hI : ∀ τ ∈ Icc (0 : ℝ) 1, IsTrianglePotential a b c ((1 - τ) • S + τ • S') := fun τ hτ =>
    FarFloer.Signs.convex_isTrianglePotential a b c hS hS' (sub_nonneg.2 hτ.2) hτ.1
      (sub_add_cancel _ _)
  refine ⟨fun τ hτ f hf => hs.eq_one_or _ f (hI τ hτ) hf,
    fun τ hτ f g hf hg => hs.mul_relSign _ f g (hI τ hτ) hf hg,
    fun s hs' t ht f g σ hf hg hσ => ?_⟩
  have key := hs.transport (fun τ => (1 - (s + τ * (t - s))) • S + (s + τ * (t - s)) • S') f g σ
    (fun τ hτ => hI _ (segment_mem hs' ht hτ))
    (FarFloer.Signs.isTriangleSupContinuous_segment (u := fun τ : ℝ => s + τ * (t - s))
      (by fun_prop) hS hS') (by simp only [zero_mul, add_zero]; exact hf)
    (by simp only [one_mul, add_sub_cancel]; exact hg) hσ
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at key
  exact key

/-- An orientation of the rectangle potentials orients the segment of two potentials. -/
theorem isPathSign_rectangleSegment {h : ℝ} {hh : 1 / 5 ≤ h} {φ : Fin 4 → Fin d → ℝ}
    {o : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hh → ℤ}
    (ho : IsRectangleModelSign hh φ o) (hS : IsRectanglePotential h φ S)
    (hS' : IsRectanglePotential h φ S') :
    ContinuousOn (fun τ => rectangleModelMap hh ((1 - τ) • S + τ • S')) (Icc (0 : ℝ) 1) ∧
    IsPathSign (⊤ : Submodule ℝ (RectangleW d hh)) ⊤ (boundedForms (RectangleW d hh))
      (fun τ => ⇑(rectangleModelMap hh ((1 - τ) • S + τ • S')))
      (fun τ => o ((1 - τ) • S + τ • S')) := by
  have hI : ∀ τ ∈ Icc (0 : ℝ) 1, IsRectanglePotential h φ ((1 - τ) • S + τ • S') := fun τ hτ =>
    convex_isRectanglePotential h φ hS hS' (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel _ _)
  have hc : ContinuousOn (fun τ => rectangleModelMap hh ((1 - τ) • S + τ • S')) (Icc (0 : ℝ) 1) :=
    ((((continuous_const (y := (1 : ℝ))).sub continuous_id).smul
      (continuous_const (y := rectangleModelMap hh S))).add
      (continuous_id.smul (continuous_const (y := rectangleModelMap hh S')))).continuousOn.congr
      fun τ hτ => rectangleModelMap_combination hS hS' hh (sub_add_cancel _ _)
        (sub_nonneg.2 hτ.2) hτ.1
  refine ⟨hc, fun τ hτ f hf => ho.eq_one_or _ f (hI τ hτ) hf,
    fun τ hτ f g hf hg => ho.mul_relSign _ f g (hI τ hτ) hf hg,
    fun s hs' t ht f g σ hf hg hσ => ?_⟩
  have key := ho.transport (fun τ => (1 - (s + τ * (t - s))) • S + (s + τ * (t - s)) • S') f g σ
    (fun τ hτ => hI _ (segment_mem hs' ht hτ))
    (hc.comp (f := fun τ : ℝ => s + τ * (t - s)) (by fun_prop)
      fun τ hτ => segment_mem hs' ht hτ) (by simp only [zero_mul, add_zero]; exact hf)
    (by simp only [one_mul, add_sub_cancel]; exact hg) hσ
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at key
  exact key

variable {B B' : NeckLength → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {C C' : ℝ}

/-- The bound of a patching can be enlarged. -/
theorem isPatched_of_le {X X' W Y Y' E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Patching X X' W Y Y' E} {L : W →L[ℝ] E}
    {L₁ : X →L[ℝ] Y} {L₂ : X' →L[ℝ] Y'} {η : ℝ} (h : P.IsPatched L L₁ L₂ C η) (hC : C ≤ C') :
    P.IsPatched L L₁ L₂ C' η :=
  ⟨h.one_le.trans hC, ⟨h.cutW_le.1.trans hC, h.cutW_le.2.trans hC⟩,
    ⟨h.resW_le.1.trans hC, h.resW_le.2.trans hC⟩, ⟨h.resE_le.1.trans hC, h.resE_le.2.trans hC⟩,
    h.ins, h.ins', h.res, h.res'⟩

/-- Four generic ends of a rectangle. -/
theorem isGenericEnds_vec (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
    (he : IsGeneric e) : IsGenericEnds ![a, b, c, e] := fun k => by
  fin_cases k <;> assumption

/-- **The value depends on the height alone.** -/
theorem eventually_neckValue_eq_of_glued (ha : IsGeneric a) (hb : IsGeneric b) (hm : IsGeneric m)
    (hc : IsGeneric c) (he : IsGeneric e) (h₁ : IsTriangleModelSign a b m s₁)
    (h₂ : IsTriangleModelSign m c e s₂)
    (hs : ∀ T : NeckLength, IsRectangleModelSign (neckHeight_le T) ![a, b, c, e] (sgn T))
    (hS₁ : IsTrianglePotential a b m S₁) (hS₂ : IsTrianglePotential m c e S₂)
    (hB : IsGluedPotential a b c e S₁ S₂ B)
    (hS₁' : IsTrianglePotential a b m S₁') (hS₂' : IsTrianglePotential m c e S₂')
    (hB' : IsGluedPotential a b c e S₁' S₂' B') {f f' g g' : StripBorder d}
    (hf : IsTriangleFraming f S₁) (hf' : IsTriangleFraming f' S₂) (hg : IsTriangleFraming g S₁')
    (hg' : IsTriangleFraming g' S₂') {ℓf : Fin f.n → TriangleW d →L[ℝ] ℝ}
    {ℓf' : Fin f'.n → TriangleW d →L[ℝ] ℝ} {ℓg : Fin g.n → TriangleW d →L[ℝ] ℝ}
    {ℓg' : Fin g'.n → TriangleW d →L[ℝ] ℝ} {w : ℝ}
    (hℓf : ∀ i, ∀ u : triangleSectionSubmodule d, f.Q u i = ℓf i ((triangleSpaces d).emb u))
    (hℓf' : ∀ i, ∀ u : triangleSectionSubmodule d, f'.Q u i = ℓf' i ((triangleSpaces d).emb u))
    (hℓg : ∀ i, ∀ u : triangleSectionSubmodule d, g.Q u i = ℓg i ((triangleSpaces d).emb u))
    (hℓg' : ∀ i, ∀ u : triangleSectionSubmodule d, g'.Q u i = ℓg' i ((triangleSpaces d).emb u))
    (hwf : ∀ i, IsSeenWithin w (ℓf i)) (hwf' : ∀ i, IsSeenWithin w (ℓf' i))
    (hwg : ∀ i, IsSeenWithin w (ℓg i)) (hwg' : ∀ i, IsSeenWithin w (ℓg' i)) :
    ∀ᶠ T in atTop,
      neckValue (trianglePatching d T) (sgn T (B T)) (s₁ S₁) (s₂ S₂) f
        (fun j => (triangleSpaces d).tgt ⟨f.ψ j, hf.1 j⟩) ℓf f'
        (fun j => (triangleSpaces d).tgt ⟨f'.ψ j, hf'.1 j⟩) ℓf' =
      neckValue (trianglePatching d T) (sgn T (B' T)) (s₁ S₁') (s₂ S₂') g
        (fun j => (triangleSpaces d).tgt ⟨g.ψ j, hg.1 j⟩) ℓg g'
        (fun j => (triangleSpaces d).tgt ⟨g'.ψ j, hg'.1 j⟩) ℓg' := by
  obtain ⟨hP, C, hC⟩ := hB
  obtain ⟨hP', C', hC'⟩ := hB'
  let R : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) →
      ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun U V τ => (1 - τ) • U + τ • V
  have hI : ∀ {x y z : Fin d → ℝ} {U V}, IsTrianglePotential x y z U →
      IsTrianglePotential x y z V → ∀ τ ∈ Icc (0 : ℝ) 1, IsTrianglePotential x y z (R U V τ) :=
    fun hU hV τ hτ => FarFloer.Signs.convex_isTrianglePotential _ _ _ hU hV
      (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel _ _)
  have hmap : ∀ {x y z : Fin d → ℝ} {U V}, IsTrianglePotential x y z U →
      IsTrianglePotential x y z V → IsGeneric x → IsGeneric y → IsGeneric z →
      (∀ τ ∈ Icc (0 : ℝ) 1, (triangleSpaces d).Realises (triangleModelOperator (R U V τ))
          (triangleModelMap d (R U V τ)) ∧ IsFredholm (triangleModelMap d (R U V τ))) ∧
        ContinuousOn (fun τ => triangleModelMap d (R U V τ)) (Icc 0 1) := fun hU hV hx hy hz =>
    ⟨fun τ hτ => ⟨FarFloer.Signs.realises_triangleModelMap hx hy hz (hI hU hV τ hτ),
        FarFloer.Signs.isFredholm_triangleModelMap (hI hU hV τ hτ) hx hy hz⟩,
      FarFloer.Signs.continuousOn_triangleModelMap (hI hU hV)
        (FarFloer.Signs.isTriangleSupContinuous_segment (u := fun τ : ℝ => τ) continuousOn_id
          hU hV)⟩
  have key := eventually_neckValue_eq (C := fun _ => ({0} : Finset ℝ))
    (hC := fun _ => isSpaced_zero) (p := 4) (T := ((↑) : NeckLength → ℝ))
    (C' := fun T : NeckLength => {0, 2 * (T : ℝ)})
    (hC' := fun T => isSpaced_pair (neckHeight_le T)) (hN := isLongNeck_neckLength)
    (hG := fun T => gluePunctures_triangles (T : ℝ)) (c := max C C')
    (L := fun T τ => rectangleModelMap (neckHeight_le T) (R (B T) (B' T) τ))
    (o := fun T τ => sgn T (R (B T) (B' T) τ))
    two_lt_four four_ne_top tendsto_neckLength hasWindows_triangleSpaces hasWindows_triangleSpaces
    zero_mem_triangleForms zero_mem_triangleForms
    (hmap hS₁ hS₁' ha hb hm).1 (hmap hS₁ hS₁' ha hb hm).2
    (hmap hS₂ hS₂' hm hc he).1 (hmap hS₂ hS₂' hm hc he).2
    (by
      filter_upwards [hP, hP'] with T h h'
      have hseg := isPathSign_rectangleSegment (hs T) h h'
      exact ⟨fun τ hτ => ((convex_isRectanglePotential _ _ h h' (sub_nonneg.2 hτ.2) hτ.1
        (sub_add_cancel _ _)).isFredholm_index (isGenericEnds_vec ha hb hc he)
          (neckHeight_le T)).1, hseg.1, hseg.2⟩)
    (fun ε hε => by
      filter_upwards [hP, hP', hC ε hε, hC' ε hε] with T h h' p p' τ hτ
      simp only [R]
      rw [rectangleModelMap_combination h h' (neckHeight_le T) (sub_add_cancel _ _)
          (sub_nonneg.2 hτ.2) hτ.1,
        FarFloer.Signs.triangleModelMap_combination hS₁ hS₁' (sub_nonneg.2 hτ.2) hτ.1
          (sub_add_cancel _ _),
        FarFloer.Signs.triangleModelMap_combination hS₂ hS₂' (sub_nonneg.2 hτ.2) hτ.1
          (sub_add_cancel _ _)]
      exact isPatched_combination (isPatched_of_le p (le_max_left _ _))
        (isPatched_of_le p' (le_max_right _ _)) (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel _ _))
    (isPathSign_triangleSegment h₁ hS₁ hS₁') (isPathSign_triangleSegment h₂ hS₂ hS₂')
    (f := f) (b := g) (f' := f') (b' := g') (by simp only [R, segment_zero]; exact hf)
    (by simp only [R, segment_one]; exact hg) (by simp only [R, segment_zero]; exact hf')
    (by simp only [R, segment_one]; exact hg') hℓf hℓg hℓf' hℓg' hwf hwg hwf' hwg'
  simpa only [R, segment_zero, segment_one] using key

/-- **Borders pushed to a long neck frame the patched operators.** -/
theorem eventually_isRectangleFraming_neck (ha : IsGeneric a) (hb : IsGeneric b) (hm : IsGeneric m)
    (hc : IsGeneric c) (he : IsGeneric e) (hS₁ : IsTrianglePotential a b m S₁)
    (hS₂ : IsTrianglePotential m c e S₂) (hB : IsGluedPotential a b c e S₁ S₂ B)
    {f f' : StripBorder d} (hf : IsTriangleFraming f S₁) (hf' : IsTriangleFraming f' S₂)
    {ℓ : Fin f.n → TriangleW d →L[ℝ] ℝ} {ℓ' : Fin f'.n → TriangleW d →L[ℝ] ℝ} {w : ℝ}
    (hℓ : ∀ i, ∀ u : triangleSectionSubmodule d, f.Q u i = ℓ i ((triangleSpaces d).emb u))
    (hℓ' : ∀ i, ∀ u : triangleSectionSubmodule d, f'.Q u i = ℓ' i ((triangleSpaces d).emb u))
    (hw : ∀ i, IsSeenWithin w (ℓ i)) (hw' : ∀ i, IsSeenWithin w (ℓ' i)) :
    ∀ᶠ T : NeckLength in atTop, IsRectanglePotential (2 * (T : ℝ)) ![a, b, c, e] (B T) ∧
      IsRectangleFraming
        ((pushBorder (trianglePatching d T).cutE (trianglePatching d T).resW
            (fun j => (triangleSpaces d).tgt ⟨f.ψ j, hf.1 j⟩) ℓ f.M).append
          (pushBorder (trianglePatching d T).cutE' (trianglePatching d T).resW'
            (fun j => (triangleSpaces d).tgt ⟨f'.ψ j, hf'.1 j⟩) ℓ' f'.M))
        (rectangleModelMap (neckHeight_le T) (B T)) := by
  obtain ⟨hP, C, hC⟩ := hB
  choose o ho using fun T : NeckLength =>
    exists_rectangleModelSign (neckHeight_le T) (isGenericEnds_vec ha hb hc he)
  have hφ := isGenericEnds_vec ha hb hc he
  have hR₁ : ∀ τ ∈ Icc (0 : ℝ) 1, (triangleSpaces d).Realises (triangleModelOperator S₁)
      (triangleModelMap d S₁) ∧ IsFredholm (triangleModelMap d S₁) := fun _ _ =>
    ⟨FarFloer.Signs.realises_triangleModelMap ha hb hm hS₁,
      FarFloer.Signs.isFredholm_triangleModelMap hS₁ ha hb hm⟩
  have hR₂ : ∀ τ ∈ Icc (0 : ℝ) 1, (triangleSpaces d).Realises (triangleModelOperator S₂)
      (triangleModelMap d S₂) ∧ IsFredholm (triangleModelMap d S₂) := fun _ _ =>
    ⟨FarFloer.Signs.realises_triangleModelMap hm hc he hS₂,
      FarFloer.Signs.isFredholm_triangleModelMap hS₂ hm hc he⟩
  have hW : ∀ T : NeckLength, CompleteSpace (RectangleW d (neckHeight_le T)) := fun _ =>
    inferInstance
  obtain ⟨η, hη, hF⟩ := exists_append_isFraming (R₁ := triangleSpaces d) (R₂ := triangleSpaces d)
    (Rv := fun T : NeckLength => banachRealisation (RectangleW d (neckHeight_le T))
      (RectangleE d (2 * (T : ℝ))))
    (P := fun T (_ : ℝ) => trianglePatching d T) (l := atTop)
    (L := fun T (_ : ℝ) => rectangleModelMap (neckHeight_le T) (B T))
    (D := fun T (_ : ℝ) => ⇑(rectangleModelMap (neckHeight_le T) (B T)))
    (o := fun T (_ : ℝ) => o T (B T))
    hR₁ continuousOn_const hR₂ continuousOn_const
    (by
      filter_upwards [hP] with T h
      refine ⟨fun τ _ => ⟨banachRealisation_realises _,
        (h.isFredholm_index hφ (neckHeight_le T)).1⟩, continuousOn_const,
        fun τ _ f hf => (ho T).eq_one_or _ f h hf,
        fun τ _ f g hf hg => (ho T).mul_relSign _ f g h hf hg,
        fun s _ t _ f g σ hf hg hσ => ?_⟩
      exact (ho T).transport (fun _ => B T) f g σ (fun _ _ => h) continuousOn_const hf hg hσ)
    (fun ε hε => (hC ε hε).mono fun T h τ _ => h)
    (isCompact_singleton (x := (0 : ℝ))) (singleton_subset_iff.2 (left_mem_Icc.2 zero_le_one))
    (fun _ _ => hf) (fun _ _ => hf') hℓ hℓ'
  obtain ⟨N, hN⟩ := exists_isBlock_neckPatching (C := fun _ => ({0} : Finset ℝ))
    (fun _ => isSpaced_zero) four_ne_top
    (fun j => (triangleSpaces d).tgt ⟨f.ψ j, hf.1 j⟩)
    (fun j => (triangleSpaces d).tgt ⟨f'.ψ j, hf'.1 j⟩) hw hw' hη
  filter_upwards [hF, hP, tendsto_neckLength.eventually_ge_atTop N] with T hT h hTN
  have hblk := hN _ hTN (isLongNeck_neckLength T) (isSpaced_pair (neckHeight_le T))
    (gluePunctures_triangles T)
  have hfr := hT 0 rfl _ _ _ _ _ _ (isBorderBlock_pushBorder hf.1 hblk.1)
    (isBorderBlock_pushBorder hf'.1 hblk.2)
  exact ⟨h, hfr⟩

/-- The value is `1` or `-1`. -/
theorem eventually_neckValue_eq_one_or (ha : IsGeneric a) (hb : IsGeneric b) (hm : IsGeneric m)
    (hc : IsGeneric c) (he : IsGeneric e) (h₁ : IsTriangleModelSign a b m s₁)
    (h₂ : IsTriangleModelSign m c e s₂)
    (hs : ∀ T : NeckLength, IsRectangleModelSign (neckHeight_le T) ![a, b, c, e] (sgn T))
    (hS₁ : IsTrianglePotential a b m S₁) (hS₂ : IsTrianglePotential m c e S₂)
    (hB : IsGluedPotential a b c e S₁ S₂ B) {f f' : StripBorder d}
    (hf : IsTriangleFraming f S₁) (hf' : IsTriangleFraming f' S₂)
    {ℓ : Fin f.n → TriangleW d →L[ℝ] ℝ} {ℓ' : Fin f'.n → TriangleW d →L[ℝ] ℝ} {w : ℝ}
    (hℓ : ∀ i, ∀ u : triangleSectionSubmodule d, f.Q u i = ℓ i ((triangleSpaces d).emb u))
    (hℓ' : ∀ i, ∀ u : triangleSectionSubmodule d, f'.Q u i = ℓ' i ((triangleSpaces d).emb u))
    (hw : ∀ i, IsSeenWithin w (ℓ i)) (hw' : ∀ i, IsSeenWithin w (ℓ' i)) :
    ∀ᶠ T in atTop,
      neckValue (trianglePatching d T) (sgn T (B T)) (s₁ S₁) (s₂ S₂) f
        (fun j => (triangleSpaces d).tgt ⟨f.ψ j, hf.1 j⟩) ℓ f'
        (fun j => (triangleSpaces d).tgt ⟨f'.ψ j, hf'.1 j⟩) ℓ' = 1 ∨
      neckValue (trianglePatching d T) (sgn T (B T)) (s₁ S₁) (s₂ S₂) f
        (fun j => (triangleSpaces d).tgt ⟨f.ψ j, hf.1 j⟩) ℓ f'
        (fun j => (triangleSpaces d).tgt ⟨f'.ψ j, hf'.1 j⟩) ℓ' = -1 := by
  filter_upwards [eventually_isRectangleFraming_neck ha hb hm hc he hS₁ hS₂ hB hf hf' hℓ hℓ' hw hw']
    with T hT
  obtain ⟨h, hfr⟩ := hT
  exact Int.isUnit_iff.1 ((Int.isUnit_iff.2 ((hs T).eq_one_or _ _ h hfr)).mul
    ((isUnit_one.neg.pow _).mul ((Int.isUnit_iff.2 (h₁.eq_one_or _ _ hS₁ hf)).mul
      (Int.isUnit_iff.2 (h₂.eq_one_or _ _ hS₂ hf')))))

/-- **The sign of gluing**, from one glued family. -/
theorem exists_isNeckSign (ha : IsGeneric a) (hb : IsGeneric b) (hm : IsGeneric m)
    (hc : IsGeneric c) (he : IsGeneric e) (h₁ : IsTriangleModelSign a b m s₁)
    (h₂ : IsTriangleModelSign m c e s₂)
    (hs : ∀ T : NeckLength, IsRectangleModelSign (neckHeight_le T) ![a, b, c, e] (sgn T))
    (hS₁ : IsTrianglePotential a b m S₁) (hS₂ : IsTrianglePotential m c e S₂)
    (hB : IsGluedPotential a b c e S₁ S₂ B) :
    ∃ κ : NeckLength → ℤ, (∀ T, κ T = 1 ∨ κ T = -1) ∧ IsNeckSign a b m c e s₁ s₂ sgn κ := by
  obtain ⟨f, hf⟩ := FarFloer.Signs.exists_isTriangleFraming ha hb hm hS₁
  obtain ⟨f', hf'⟩ := FarFloer.Signs.exists_isTriangleFraming hm hc he hS₂
  obtain ⟨w, ℓ, hw, hℓ⟩ := hasWindows_triangleSpaces.exists_isSeenWithin hf.2.1
  obtain ⟨w', ℓ', hw', hℓ'⟩ := hasWindows_triangleSpaces.exists_isSeenWithin hf'.2.1
  let v : NeckLength → ℤ := fun T =>
    neckValue (trianglePatching d T) (sgn T (B T)) (s₁ S₁) (s₂ S₂) f
      (fun j => (triangleSpaces d).tgt ⟨f.ψ j, hf.1 j⟩) ℓ f'
      (fun j => (triangleSpaces d).tgt ⟨f'.ψ j, hf'.1 j⟩) ℓ'
  refine ⟨fun T => if v T = -1 then -1 else 1, fun T => by dsimp only; split_ifs <;> simp, ?_⟩
  intro S₁' S₂' B' hS₁' hS₂' hB' g g' hg hg' ℓg ℓg' u hℓg hℓg' hu hu'
  set W := max u (max w w')
  filter_upwards [eventually_neckValue_eq_of_glued ha hb hm hc he h₁ h₂ hs hS₁' hS₂' hB' hS₁ hS₂
      hB hg hg' hf hf' hℓg hℓg' hℓ hℓ' (w := W) (fun i => (hu i).mono (le_max_left _ _))
      (fun i => (hu' i).mono (le_max_left _ _))
      (fun i => (hw i).mono ((le_max_left _ _).trans (le_max_right _ _)))
      (fun i => (hw' i).mono ((le_max_right _ _).trans (le_max_right _ _))),
    eventually_neckValue_eq_one_or ha hb hm hc he h₁ h₂ hs hS₁ hS₂ hB hf hf' hℓ hℓ'
      (w := max w w') (fun i => (hw i).mono (le_max_left _ _))
      (fun i => (hw' i).mono (le_max_right _ _))] with T e h
  rw [e]
  rcases h with h | h <;> simp only [v, h] <;> norm_num

omit s₁ s₂ sgn in
/-- An orientation times a sign is one. -/
theorem IsRectangleModelSign.const_mul {h : ℝ} {hh : 1 / 5 ≤ h} {φ : Fin 4 → Fin d → ℝ}
    {o : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hh → ℤ}
    (ho : IsRectangleModelSign hh φ o) {μ : ℤ} (hμ : μ = 1 ∨ μ = -1) :
    IsRectangleModelSign hh φ fun B f => μ * o B f where
  eq_one_or B f hB hf := by
    rcases ho.eq_one_or B f hB hf with e | e <;> rcases hμ with rfl | rfl <;> simp [e]
  mul_relSign B f g hB hf hg := by rw [ho.mul_relSign B f g hB hf hg, mul_assoc]
  transport B f g σ hB hc hf hg hσ := by rw [ho.transport B f g σ hB hc hf hg hσ]; ring

end FloerTheory.RectangleSigns

end
