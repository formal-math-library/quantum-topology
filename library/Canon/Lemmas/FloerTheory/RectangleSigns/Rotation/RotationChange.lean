/-
The change of sections by the rotation for a field of structures.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.TriangleField
import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.ScaledRep
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.Change

/-!
# The rotation of operators with a field of structures

The automorphism of the triangle pulls `∂/∂s + A ∂/∂t + B` back to the operator of the structure
`A` at the image, once values are multiplied by its factor taken in that structure.  The change of
sections so defined needs of `A` limits with all derivatives at the three ends.

## Main definitions

* `FloerTheory.RectangleSigns.HasStructureEnds`: structures with limits at the ends.
* `FloerTheory.RectangleSigns.structureTarget`: a right-hand side pulled back in a structure.
* `FloerTheory.RectangleSigns.structureChange`: the change of sections.

## Main results

* `FloerTheory.RectangleSigns.structureChange_intertwines`: the operators correspond.
-/

open Set Filter Complex SingularInstanton FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis (cornerCoord cornerDeriv planeMul planeMul_apply)
open FarFloer.Signs
open FarFloer.ContactIndependence (triangleStrip triangleWeight cornerPoint scaleBy
  triangleTargets triangleSections triangleForms)
open scoped ContDiff Real Topology ComplexConjugate

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- A smooth field of square roots of minus one with limits at the three ends. -/
structure HasStructureEnds (A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ A triangleStrip
  sq : ∀ p ∈ triangleStrip, A p * A p = -1
  endLimit : ∀ σ : ℤˣ, ∃ a, EndLimit A a σ
  corner : ∃ a, EndLimit (A ∘ cornerPoint) a (-1)

/-- The ends of a function with values in any space, read through the automorphism. -/
theorem exists_endLimit_comp_cornerCoord {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} (hf : ∀ σ : ℤˣ, ∃ l, EndLimit f l σ)
    (hc : ∃ l, EndLimit (f ∘ cornerPoint) l (-1)) :
    (∀ σ : ℤˣ, ∃ l, EndLimit (fun p => f (cornerCoord p)) l σ) ∧
      ∃ l, EndLimit ((fun p => f (cornerCoord p)) ∘ cornerPoint) l (-1) := by
  refine ⟨fun σ => ?_, ?_⟩
  · rcases Int.units_eq_one_or σ with rfl | rfl
    · obtain ⟨l, hl⟩ := hc
      obtain ⟨e, T, he, hΦ⟩ := exists_cornerCoord_right
      refine ⟨_, (hl.comp_near (η := -1) (σ := 1) he (v := (1, -(Real.log 2 / π)))
        (fun s hs => by constructor <;> simp <;> linarith [hs.1, hs.2]) (T₀ := T)
        (Φ := fun p => -p + ((1 : ℝ), -(Real.log 2 / π)) + e p) fun p hp ht => by
          obtain ⟨-, hs, -, -⟩ := hΦ p hp (by simpa using ht)
          exact ⟨by simp, hs⟩).congr (T₀ := T) fun p hp ht => ?_⟩
      simp only [Function.comp_apply]
      rw [(hΦ p hp (by simpa using ht)).2.2.2]
    · obtain ⟨l, hl⟩ := hf 1
      obtain ⟨e, T, he, hΦ⟩ := exists_cornerCoord_left
      exact ⟨_, hl.comp_near (η := -1) (σ := -1) he (v := (1, 0))
        (fun s hs => by constructor <;> simp <;> linarith [hs.1, hs.2]) (T₀ := T)
        (Φ := cornerCoord) fun p hp ht => by
          obtain ⟨hpt, e⟩ := hΦ p hp (by simpa using ht)
          exact ⟨by simpa using e, (mapsTo_cornerCoord hpt).1⟩⟩
  · obtain ⟨l, hl⟩ := hf (-1)
    obtain ⟨e, T, he, hΦ⟩ := exists_cornerCoord_corner
    exact ⟨_, hl.comp_near (η := 1) (σ := -1) he (v := (0, Real.log 2 / π))
      (fun s hs => by simpa using hs) (T₀ := T) (Φ := cornerCoord ∘ cornerPoint) fun q hq ht => by
        obtain ⟨hpt, e⟩ := hΦ q hq (by simpa using ht)
        exact ⟨by simpa using e, (mapsTo_cornerCoord hpt).1⟩⟩

/-- The structures at the rotated points have limits as well. -/
theorem HasStructureEnds.comp_cornerCoord (h : HasStructureEnds A) :
    HasStructureEnds fun p => A (cornerCoord p) :=
  ⟨h.contDiffOn.comp FloerAnalysis.contDiffOn_cornerCoord mapsTo_cornerCoord,
    fun _ hp => h.sq _ (mapsTo_cornerCoord hp),
    (exists_endLimit_comp_cornerCoord h.endLimit h.corner).1,
    (exists_endLimit_comp_cornerCoord h.endLimit h.corner).2⟩

/-- A right-hand side pulled back with the factor taken in the structure at the image. -/
def structureTarget (A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    (ℝ × ℝ → Fin d → ℂ) →ₗ[ℝ] (ℝ × ℝ → Fin d → ℂ) where
  toFun f := triangleStrip.indicator fun p =>
    scaleBy (rotationFactor p) (A (cornerCoord p)) (f (cornerCoord p))
  map_add' f g := funext fun p => by by_cases hp : p ∈ triangleStrip <;> simp [hp]
  map_smul' c f := funext fun p => by by_cases hp : p ∈ triangleStrip <;> simp [hp]

/-- The pulled back right-hand side on the triangle. -/
theorem structureTarget_apply (f : ℝ × ℝ → Fin d → ℂ) {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    structureTarget A f p = scaleBy (rotationFactor p) (A (cornerCoord p)) (f (cornerCoord p)) := by
  show (triangleStrip.indicator fun p =>
    scaleBy (rotationFactor p) (A (cornerCoord p)) (f (cornerCoord p))) p = _
  exact indicator_of_mem hp _

/-- Off the triangle it vanishes. -/
theorem structureTarget_of_notMem (f : ℝ × ℝ → Fin d → ℂ) {p : ℝ × ℝ} (hp : p ∉ triangleStrip) :
    structureTarget A f p = 0 := by
  show (triangleStrip.indicator fun p =>
    scaleBy (rotationFactor p) (A (cornerCoord p)) (f (cornerCoord p))) p = 0
  exact indicator_of_notMem hp _

/-- **Three pull-backs in the structures along an orbit** are the identity. -/
theorem structureTarget_three {A₁ A₂ A₃ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h₂ : ∀ p ∈ triangleStrip, A₂ (cornerCoord (cornerCoord p)) = A₁ (cornerCoord p))
    (h₃ : ∀ p ∈ triangleStrip, A₃ p = A₁ (cornerCoord p))
    (hsq : ∀ p ∈ triangleStrip, A₁ p * A₁ p = -1) {f : ℝ × ℝ → Fin d → ℂ}
    (hf : ∀ p ∉ triangleStrip, f p = 0) :
    structureTarget A₁ (structureTarget A₂ (structureTarget A₃ f)) = f := by
  funext p
  by_cases hp : p ∈ triangleStrip
  · have h₁ := mapsTo_cornerCoord hp
    rw [structureTarget_apply _ hp, structureTarget_apply _ h₁,
      structureTarget_apply _ (mapsTo_cornerCoord h₁), cornerCoord_iterate_three hp, h₂ p hp,
      h₃ p hp, ← mul_apply_eq_comp, ← mul_apply_eq_comp, scaleBy_mul_scaleBy (hsq _ h₁),
      scaleBy_mul_scaleBy (hsq _ h₁), rotationFactor_mul_three hp, scaleBy_one]
    rfl
  · rw [hf p hp]
    exact structureTarget_of_notMem _ hp

/-- **Pulled back good right-hand sides are good.** -/
theorem structureTarget_mem (h : HasStructureEnds A) {f : ℝ × ℝ → Fin d → ℂ}
    (hf : f ∈ triangleTargets d) : structureTarget A f ∈ triangleTargets d := by
  obtain ⟨-, hs, he, hc⟩ := mem_triangleTargets_iff.1 hf
  obtain ⟨hk, l, hkc⟩ := exists_endLimit_rotationFactor
  obtain ⟨hfe, hfc⟩ := endLimit_comp_cornerCoord he hc
  have hA := h.comp_cornerCoord
  have key : ∀ {σ : ℤˣ} {g : ℝ × ℝ → ℂ} {H : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
      {u : ℝ × ℝ → Fin d → ℂ} {lg : ℝ → ℂ} {lH : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
      EndLimit g lg σ → EndLimit H lH σ → EndLimit u (fun _ => 0) σ →
        EndLimit (fun p => scaleBy (g p) (H p) (u p)) (fun _ => 0) σ := fun hg hH hu =>
    (((hg.prodMk (hH.prodMk hu)).comp_contDiff
      (Φ := fun a : ℂ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) × (Fin d → ℂ) =>
        a.1.re • a.2.2 + a.1.im • a.2.1 a.2.2) (((reCLM.contDiff.comp contDiff_fst).smul
        (contDiff_snd.comp contDiff_snd)).add ((imCLM.contDiff.comp contDiff_fst).smul
          ((contDiff_fst.comp contDiff_snd).clm_apply
            (contDiff_snd.comp contDiff_snd))))).congr_limit
        fun s _ => by simp).congr
      (T₀ := 0) fun p _ _ => by simp [scaleBy]
  refine mem_triangleTargets_iff.2 ⟨fun p hp => structureTarget_of_notMem f hp, ?_, fun σ => ?_, ?_⟩
  · have hc₁ : ContDiffOn ℝ ∞ (fun p => f (cornerCoord p)) triangleStrip :=
      hs.comp FloerAnalysis.contDiffOn_cornerCoord mapsTo_cornerCoord
    refine (((reCLM.contDiff.comp_contDiffOn contDiffOn_rotationFactor).smul hc₁).add
      ((imCLM.contDiff.comp_contDiffOn contDiffOn_rotationFactor).smul
        (hA.contDiffOn.clm_apply hc₁))).congr fun p hp => ?_
    rw [structureTarget_apply f hp]
    simp [scaleBy]
  · obtain ⟨l, hl⟩ := hk σ
    obtain ⟨a, ha⟩ := hA.endLimit σ
    refine (key hl ha (hfe σ)).congr (T₀ := 1) fun p hp ht => structureTarget_apply f ?_
    exact ⟨hp, fun h => by rw [mem_singleton_iff.1 h] at ht; norm_num at ht⟩
  · obtain ⟨a, ha⟩ := hA.corner
    refine (key hkc ha hfc).congr (T₀ := 1) fun q hq ht => structureTarget_apply f ?_
    exact (cornerPoint_mem hq (by simp at ht; linarith)).1

/-- The change of sections by the automorphism in the structures `A`. -/
def structureChange (A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (h : HasStructureEnds A) :
    SectionChange (triangleSectionSubmodule d) (triangleTargetSubmodule d) (triangleForms d)
      (triangleSectionSubmodule d) (triangleTargetSubmodule d) (triangleForms d) where
  out := structureTarget A
  back := rotateSection d ∘ₗ rotateSection d
  bijOn_out := by
    have h' := h.comp_cornerCoord
    have h'' := h'.comp_cornerCoord
    refine ⟨fun f hf => structureTarget_mem h hf, fun f hf g hg e => ?_, fun f hf =>
      ⟨structureTarget (fun p => A (cornerCoord (cornerCoord p)))
          (structureTarget (fun p => A (cornerCoord p)) f),
        structureTarget_mem h'' (structureTarget_mem h' hf), structureTarget_three
          (fun p hp => by rw [cornerCoord_iterate_three (mapsTo_cornerCoord hp)])
          (fun p _ => rfl) h.sq hf.1⟩⟩
    have key := fun u (hu : u ∈ triangleTargetSubmodule d) =>
      structureTarget_three (A₁ := fun p => A (cornerCoord (cornerCoord p)))
        (A₂ := fun p => A (cornerCoord p)) (A₃ := A)
        (fun p hp => rfl) (fun p hp => by rw [cornerCoord_iterate_three hp]) h''.sq
        (f := u) hu.1
    rw [← key f hf, ← key g hg, e]
  bijOn_back := (rotateChange d).bijOn_back
  form_mem := (rotateChange d).form_mem
  exists_form := (rotateChange d).exists_form

/-- The pulled back operator has the structure at the image and as term of order zero the conjugate
of the derivative in it times the term at the image. -/
theorem triangleFieldOperator_rotate {A' B' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : ∀ p ∈ triangleStrip, A' p = A (cornerCoord p))
    (hB : ∀ p ∈ triangleStrip, B' p = (scaleBy (conj (cornerDeriv 0 (equivRealProdCLM.symm p)))
      (A (cornerCoord p))).comp (B (cornerCoord p)))
    (hsq : ∀ p ∈ triangleStrip, A p * A p = -1)
    {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ξ ∈ triangleSections d) :
    triangleFieldOperator A' B' (rotateSection d ξ) =
      structureTarget A (triangleFieldOperator A B ξ) := by
  funext p
  by_cases hp : p ∈ triangleStrip
  · have hR := mapsTo_cornerCoord hp
    have hev : rotateSection d ξ =ᶠ[𝓝[strip] p] fun x => ξ (cornerCoord x) := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hp.2)] with x hx hx0
      exact rotateSection_apply ξ ⟨hx, hx0⟩
    have hd : HasFDerivWithinAt (fun x => ξ (cornerCoord x))
        ((fderivWithin ℝ ξ strip (cornerCoord p)).comp
          (planeMul (cornerDeriv 0 (equivRealProdCLM.symm p)))) strip p := by
      have hin : ({0}ᶜ : Set (ℝ × ℝ)) ∈ 𝓝[strip] p :=
        nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hp.2)
      exact (hasFDerivWithinAt_inter' hin).1
        (((differentiableWithinAt_strip hξ.1.2.1 hR).hasFDerivWithinAt).comp p
          ((hasFDerivWithinAt_cornerCoord hp).mono inter_subset_left)
          fun x hx => (mapsTo_cornerCoord ⟨hx.1, hx.2⟩).1)
    rw [triangleFieldOperator, if_pos hp, structureTarget_apply _ hp, triangleFieldOperator,
      if_pos hR, hev.fderivWithin_eq (rotateSection_apply ξ hp),
      hd.fderivWithin (FloerAnalysis.TR.uniqueDiffOn_strip p hp.1), rotateSection_apply ξ hp,
      hA p hp, hB p hp]
    have hr : rotationFactor p =
        ((triangleWeight p / triangleWeight (cornerCoord p) : ℝ) : ℂ) *
          conj (cornerDeriv 0 (equivRealProdCLM.symm p)) := rfl
    have hw : (triangleWeight (cornerCoord p) : ℝ) ≠ 0 := (triangleWeight_pos hR.2).ne'
    have hAA : ∀ w, A (cornerCoord p) (A (cornerCoord p) w) = -w := fun w => by
      rw [← mul_apply_eq_comp, hsq _ hR]
      simp
    rw [hr]
    set k := cornerDeriv 0 (equivRealProdCLM.symm p)
    set D := fderivWithin ℝ ξ strip (cornerCoord p)
    set J := A (cornerCoord p)
    set w := triangleWeight (cornerCoord p)
    have e : ∀ x y : ℝ, D (x, y) = x • D (1, 0) + y • D (0, 1) := fun x y => by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      simp
    simp only [ContinuousLinearMap.comp_apply, planeMul_apply, one_mul, zero_mul, sub_zero,
      zero_sub, zero_add, add_zero, scaleBy, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      e (-k.im) k.re, e k.re k.im, map_add, map_smul, hAA, mul_re, mul_im, ofReal_re, ofReal_im,
      conj_re, conj_im, zero_add, sub_zero, smul_add, smul_neg, smul_smul]
    match_scalars <;> field_simp
  · rw [triangleFieldOperator, if_neg hp, structureTarget_of_notMem _ hp]

/-- **The change intertwines the operators.** -/
theorem structureChange_intertwines (h : HasStructureEnds A)
    (hlin : IsLinearMap ℝ fun u : triangleSectionSubmodule d => triangleFieldOperator A B u)
    (hmaps : ∀ u ∈ triangleSections d, triangleFieldOperator A B u ∈ triangleTargets d)
    {A' B' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : ∀ p ∈ triangleStrip, A' p = A (cornerCoord p))
    (hB : ∀ p ∈ triangleStrip, B' p = (scaleBy (conj (cornerDeriv 0 (equivRealProdCLM.symm p)))
      (A (cornerCoord p))).comp (B (cornerCoord p))) :
    (structureChange A h).Intertwines (triangleFieldOperator A B)
      (triangleFieldOperator A' B') := by
  refine ⟨hlin, hmaps, fun u hu => ?_⟩
  refine Eq.trans (congrArg _ ?_)
    (triangleFieldOperator_rotate hA hB h.sq (rotateSection_mem (rotateSection_mem hu)))
  exact (rotateSection_three hu.1.1).symm

end FloerTheory.RectangleSigns

end
