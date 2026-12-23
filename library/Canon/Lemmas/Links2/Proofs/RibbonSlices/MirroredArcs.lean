import Canon.Lemmas.Links2.Proofs.RibbonSlices.ArcPictures

/-!
# Crossings of mirrored arcs

A plane arc that rises and passes from the left to the right of a vertical line crosses its mirror
image in that line.  At different depths the two arcs form the picture of a crossing.  Its planes
are transverse where the arc is not horizontal, and the crossing is transverse unless the arc is
vertical there.

## Main definitions

* `Published2.Links.RibbonLayers.IsRise`: rising arcs that pass through a vertical line.
* `Published2.Links.RibbonLayers.mirrorPicture`: the picture of such an arc and its mirror image.

## Main statements

* `Published2.Links.RibbonLayers.IsRise.isElementary`: the picture is a crossing for the proofs.
* `Published2.Links.RibbonLayers.IsRise.isTransverseLevel_iff`,
  `Published2.Links.RibbonLayers.IsRise.isTransverse_iff`: the official conditions on crossings.
-/

noncomputable section

open CategoryTheory Set
open Canon (TangleEnd)
open Canon.Skein (SpacePicture)
open Published2.Links.RibbonLevel (Coupon)
open Published2.RibbonSlices (IsTransverseLevel IsTransverse)
open RibbonSkein.OtherBridge (IsArcFamily arcPicture)
open scoped ContDiff

universe v u

namespace Published2.Links.RibbonLayers

/-- The plane arc `(x t, y t)` over the parameters between `p` and `q` **rises** from the height `a`
to the height `b`, where `τ` gives the parameter of each height, and passes at the height `m`
through the line `x = 0` from the left to the right. -/
structure IsRise (x y τ : ℝ → ℝ) (p q a m b : ℝ) : Prop where
  lt : p < q
  contDiff_fst : ContDiff ℝ ∞ x
  contDiff_snd : ContDiff ℝ ∞ y
  regular : ∀ t ∈ Icc p q, deriv x t ≠ 0 ∨ deriv y t ≠ 0
  continuousOn : ContinuousOn τ (Icc a b)
  mem : ∀ h ∈ Icc a b, τ h ∈ Icc p q ∧ y (τ h) = h
  mem_of_mem : ∀ t ∈ Icc p q, y t ∈ Icc a b ∧ τ (y t) = t
  pos : ∀ h ∈ Ioo a b, 0 < deriv y (τ h)
  mem_Ioo : m ∈ Ioo a b
  left : ∀ h ∈ Ico a m, x (τ h) < 0
  eq : x (τ m) = 0
  right : ∀ h ∈ Ioc m b, 0 < x (τ h)

/-- An arc, at `0`, and its mirror image, at `1`, the arc being nearer to the viewer when `o` is
true. -/
def mirrorArcs (x y : ℝ → ℝ) (o : Bool) (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[![1, -1] i * x t, y t, ![1, -1] i * bif o then 1 else -1]

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The picture of an arc and its mirror image with the colours and directions `e`. -/
def mirrorPicture (e : Fin 2 → TangleEnd V) (o : Bool) (x y : ℝ → ℝ) (p q : ℝ) :
    SpacePicture V (Coupon V) :=
  arcPicture (mirrorArcs x y o) (fun _ => Icc p q) (fun i => RibbonGraphB.outward (e i).2)
    (fun i => (e i).1) ∅

namespace IsRise

variable {x y τ : ℝ → ℝ} {p q a m b : ℝ} (h : IsRise x y τ p q a m b)
include h

/-- Mirrored arcs are smooth. -/
theorem contDiff (o : Bool) (i : Fin 2) : ContDiff ℝ ∞ (mirrorArcs x y o i) := by
  have h1 := h.contDiff_fst
  have h2 := h.contDiff_snd
  rw [contDiff_piLp]
  intro j
  fin_cases j <;> simp [mirrorArcs] <;> fun_prop

/-- The velocity of mirrored arcs from left to right. -/
theorem deriv_zero (o : Bool) (i : Fin 2) (t : ℝ) :
    deriv (mirrorArcs x y o i) t 0 = ![1, -1] i * deriv x t := by
  rw [deriv_apply (h.contDiff o i)]
  exact deriv_const_mul _ (h.contDiff_fst.differentiable (by simp) t)

/-- The velocity of mirrored arcs upwards. -/
theorem deriv_one (o : Bool) (i : Fin 2) (t : ℝ) : deriv (mirrorArcs x y o i) t 1 = deriv y t := by
  rw [deriv_apply (h.contDiff o i)]
  rfl

/-- Mirrored arcs are disjoint. -/
theorem isArcFamily (o : Bool) (ε : Fin 2 → Bool) : IsArcFamily (mirrorArcs x y o)
    (fun _ => Icc p q) fun i => RibbonGraphB.outward (ε i) where
  contDiff := h.contDiff o
  interval _ := ⟨p, q, h.lt, rfl⟩
  sign_ne_zero i := left_ne_zero_of_mul_eq_one (outward_mul_self _)
  regular i t ht := by
    rw [h.deriv_zero, h.deriv_one]
    refine (h.regular t ht).imp_left fun h0 => mul_ne_zero ?_ h0
    fin_cases i <;> simp
  injective i j s hs t ht he := by
    have h1 : y s = y t := congrArg (fun z => z 1) he
    have h2 := congrArg (fun z => z 2) he
    refine ⟨?_, by rw [← (h.mem_of_mem s hs).2, h1, (h.mem_of_mem t ht).2]⟩
    fin_cases i <;> fin_cases j <;> cases o <;> simp [mirrorArcs] at h2 ⊢ <;> norm_num at h2

variable (e : Fin 2 → TangleEnd V) (o : Bool)

/-- The picture of mirrored arcs is flat. -/
theorem isFlatPicture : IsFlatPicture (mirrorPicture e o x y p q) a b :=
  isFlatPicture_arcPicture (h.isArcFamily o fun i => (e i).2) fun _ t ht => (h.mem_of_mem t ht).1

/-- Mirrored arcs are strands. -/
theorem isStrands : Canon.Skein.IsStrands (mirrorPicture e o x y p q) e (fun _ => a) (fun _ => b)
    fun i h => mirrorArcs x y o i (τ h) :=
  isStrands_arcPicture (h.isArcFamily o fun i => (e i).2) (p := id) (fun _ => h.continuousOn)
    (fun _ => h.mem) (fun j t ht => ⟨j, y t, (h.mem_of_mem t ht).1, rfl, (h.mem_of_mem t ht).2⟩)
    (fun _ => rfl) fun i t ht => by
      rw [← mul_assoc]
      simpa only [id, outward_mul_self, one_mul, h.deriv_one] using h.pos t ht

/-- **Mirrored arcs form a crossing**. -/
theorem isElementary {e₀ e₁ : TangleEnd V} :
    Canon.Skein.IsElementary (mirrorPicture ![e₀, e₁] o x y p q) a b (.crossing e₀ e₁ o) := by
  refine ⟨rfl, _, m, h.mem_Ioo, h.isStrands _ o, fun t ht => ?_, fun t ht => ?_, ?_, ?_⟩
  · have := h.left t ht
    simp [mirrorArcs]
    linarith
  · have := h.right t ht
    simp [mirrorArcs]
    linarith
  · simp [mirrorArcs, h.eq]
  · cases o <;> simp [mirrorArcs]

/-- A plane is transverse unless the arc is horizontal at its height. -/
theorem isTransverseLevel_iff {t : ℝ} (ht : t ∈ Icc a b) :
    IsTransverseLevel (pictureFigure (mirrorPicture e o x y p q)) t ↔ deriv y (τ t) ≠ 0 := by
  rw [mirrorPicture, isTransverseLevel_arcPicture_iff (h.isArcFamily o fun i => (e i).2),
    and_iff_left fun _ hκ => hκ.elim]
  simp only [h.deriv_one]
  refine ⟨fun H => H 0 _ (h.mem t ht).1 (h.mem t ht).2, fun H i s hs hst => ?_⟩
  have hst : y s = t := hst
  rwa [← hst, (h.mem_of_mem s hs).2] at H

/-- The crossing is transverse unless the arc is vertical or horizontal there. -/
theorem isTransverse_iff : IsTransverse (pictureFigure (mirrorPicture e o x y p q)) ↔
    deriv x (τ m) * deriv y (τ m) ≠ 0 := by
  have hm := h.mem m (Ioo_subset_Icc_self h.mem_Ioo)
  rw [mirrorPicture, isTransverse_arcPicture_iff (h.isArcFamily o fun i => (e i).2)]
  simp only [h.deriv_zero, h.deriv_one, mul_assoc]
  constructor
  · intro H h0
    refine H 0 _ hm.1 1 _ hm.1 (by simp [mirrorArcs, h.eq]) rfl (fun he => ?_) (by rw [h0]; simp)
    have := congrArg (fun z => z 2) he
    cases o <;> simp [mirrorArcs] at this <;> norm_num at this
  · intro H i s hs j t ht h0 h1 hne h2
    have hst : s = t := by
      rw [← (h.mem_of_mem s hs).2, show y s = y t from h1, (h.mem_of_mem t ht).2]
    subst hst
    have hij : i ≠ j := fun h => hne (h ▸ rfl)
    have key : ∀ r : ℝ, ![(1 : ℝ), -1] i * r = ![1, -1] j * r → r = 0 := by
      intro r hr
      fin_cases i <;> fin_cases j <;> simp at hij hr ⊢ <;> linarith
    have hs' := h.mem_of_mem s hs
    have hx : x s = 0 := key _ h0
    have hsm : s = τ m := by
      rcases lt_trichotomy (y s) m with hl | hl | hl
      · exact absurd (by rwa [hs'.2]) (h.left _ ⟨hs'.1.1, hl⟩).ne
      · rw [← hl, hs'.2]
      · exact absurd (by rwa [hs'.2]) (h.right _ ⟨hl, hs'.1.2⟩).ne'
    exact H (hsm ▸ key _ h2)

end IsRise

/-- A straight line rises. -/
theorem isRise_line {a m b : ℝ} (hm : m ∈ Ioo a b) : IsRise (fun t => t - m) id id a b a m b where
  lt := hm.1.trans hm.2
  contDiff_fst := by fun_prop
  contDiff_snd := contDiff_id
  regular _ _ := by simp
  continuousOn := continuousOn_id
  mem _ h := ⟨h, rfl⟩
  mem_of_mem _ h := ⟨h, rfl⟩
  pos _ _ := by simp
  mem_Ioo := hm
  left _ h := sub_neg.2 h.2
  eq := sub_self m
  right _ h := sub_pos.2 h.1

/-- A cubical parabola rises and is vertical in the middle. -/
theorem isRise_cube : IsRise (fun t => t ^ 3) id id (-1) 1 (-1) 0 1 where
  lt := by norm_num
  contDiff_fst := by fun_prop
  contDiff_snd := contDiff_id
  regular _ _ := by simp
  continuousOn := continuousOn_id
  mem _ h := ⟨h, rfl⟩
  mem_of_mem _ h := ⟨h, rfl⟩
  pos _ _ := by simp
  mem_Ioo := by norm_num
  left _ h := Odd.pow_neg (by decide) h.2
  eq := by simp
  right _ h := pow_pos h.1 3

/-- A part of a sine wave rises, and is horizontal where it ends in a crest or a trough. -/
theorem isRise_wave {p q : ℝ} (hp : -(Real.pi / 2) ≤ p) (hp' : p < 0) (hq : 0 < q)
    (hq' : q ≤ Real.pi / 2) : IsRise id Real.sin Real.arcsin p q (Real.sin p) 0 (Real.sin q) := by
  have hm : StrictMonoOn Real.sin (Icc p q) := Real.strictMonoOn_sin.mono (Icc_subset_Icc hp hq')
  have hpq : p < q := hp'.trans hq
  have hinv : ∀ t ∈ Icc p q, Real.arcsin (Real.sin t) = t := fun t ht =>
    Real.arcsin_sin (hp.trans ht.1) (ht.2.trans hq')
  have hmem : ∀ h ∈ Icc (Real.sin p) (Real.sin q), Real.arcsin h ∈ Icc p q := fun h hh => by
    rw [← hinv p ⟨le_rfl, hpq.le⟩, ← hinv q ⟨hpq.le, le_rfl⟩]
    exact ⟨Real.monotone_arcsin hh.1, Real.monotone_arcsin hh.2⟩
  refine ⟨hpq, contDiff_id, Real.contDiff_sin, fun _ _ => by simp,
    Real.continuous_arcsin.continuousOn, fun h hh => ⟨hmem h hh, Real.sin_arcsin
      ((Real.neg_one_le_sin p).trans hh.1) (hh.2.trans (Real.sin_le_one q))⟩, fun t ht =>
    ⟨⟨hm.monotoneOn ⟨le_rfl, hpq.le⟩ ht ht.1, hm.monotoneOn ht ⟨hpq.le, le_rfl⟩ ht.2⟩, hinv t ht⟩,
    fun h hh => ?_, ?_, fun h hh => Real.arcsin_lt_zero.2 hh.2, Real.arcsin_zero,
    fun h hh => Real.arcsin_pos.2 hh.1⟩
  · have h1 := (Real.neg_one_le_sin p).trans_lt hh.1
    have h2 := hh.2.trans_le (Real.sin_le_one q)
    rw [Real.deriv_sin, Real.cos_arcsin]
    exact Real.sqrt_pos.2 (by nlinarith)
  · exact ⟨Real.sin_neg_of_neg_of_neg_pi_lt hp' (by linarith [Real.pi_pos]),
      Real.sin_pos_of_pos_of_lt_pi hq (by linarith [Real.pi_pos])⟩

end Published2.Links.RibbonLayers
