/-
The linearised equation of a disc on sections that move all ends, infinity included.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.HalfPlaneMap
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Images

/-!
# Free sections

The linearised equation of a disc has added unknowns that move the finite punctures, while infinity
does not move.  Here sections may move every end: near each of them they are velocities of
automorphisms of the domain, up to exponentially small terms.  This condition does not depend on the
coordinate of the half plane.

## Main definitions

* `KnotContact.FramedTarget.boundarySections`: sections without conditions at the ends.
* `KnotContact.FramedTarget.freeSections`: the sections that move all ends.
* `KnotContact.FramedTarget.IsFreelyRegular`: the equation on them is onto.

## Main results

* `KnotContact.IsDisc.isExpDecaying_sub_comp`: velocities at an end in another coordinate.
* `KnotContact.FramedTarget.IsFreelyRegular.of_isHalfPlaneMap`: holomorphic changes of the domain.
-/

open Set
open scoped ContDiff
open Complex (I)

noncomputable section

namespace KnotContact

variable {k l : ℕ} {x : Fin k → ℝ} {y : Fin l → ℝ} {T : FramedTarget} {u v : ℂ → Phase}

/-- The vector fields of the half plane that generate its automorphisms. -/
def automorphismField (a b c : ℝ) (z : ℂ) : ℂ :=
  a + b * z + c * z ^ 2

theorem contDiff_automorphismField (a b c : ℝ) : ContDiff ℝ ∞ (automorphismField a b c) :=
  (contDiff_const.add (contDiff_const.mul contDiff_id)).add
    (contDiff_const.mul (contDiff_id.pow 2))

namespace FramedTarget

variable (T x u) in
/-- Smooth sections with the boundary condition of the linearised equation, without conditions at
the ends. -/
def boundarySections : Submodule ℝ (ℂ → Vec) where
  carrier := {ξ | (∀ z ∉ puncturedHalf x, ξ z = 0) ∧ ContDiffOn ℝ ∞ ξ (puncturedHalf x) ∧
    ∀ s : ℝ, (∀ i, s ≠ x i) → ξ s ∈ range (T.boundaryFrame u s)}
  zero_mem' := ⟨fun _ _ => rfl, contDiffOn_const, fun s _ => (T.boundaryFrame u s).range.zero_mem⟩
  add_mem' := fun ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩ =>
    ⟨fun z hz => by rw [Pi.add_apply, h1 z hz, h1' z hz, add_zero], h2.add h2',
      fun s hs => (T.boundaryFrame u s).range.add_mem (h3 s hs) (h3' s hs)⟩
  smul_mem' := fun c _ ⟨h1, h2, h3⟩ =>
    ⟨fun z hz => by rw [Pi.smul_apply, h1 z hz, smul_zero], h2.const_smul c,
      fun s hs => (T.boundaryFrame u s).range.smul_mem c (h3 s hs)⟩

variable (T x u) in
/-- Sections that at every end are velocities of automorphisms of the domain, up to exponentially
small terms. -/
def freeSections : Set (ℂ → Vec) :=
  {ξ | ξ ∈ T.boundarySections x u ∧ ∀ e, ∃ a b c : ℝ, IsExpDecaying (endSign e) fun w =>
    ξ (endPoint x e w) -
      automorphismField a b c (endPoint x e w) • T.translationField x u (endPoint x e w)}

variable (T x u) in
/-- The linearised equation is onto on the sections that move all ends. -/
def IsFreelyRegular : Prop :=
  ∀ f ∈ discTargets x, ∃ ξ ∈ T.freeSections x u, dbarOperator x (T.potential u) ξ = f

/-- The term of order zero in another coordinate of the domain, at a holomorphic map. -/
theorem IsComplex.conj_smul_zeroTerm (hT : T.IsComplex) {y : Phase} (hy : y.2 ≠ 0)
    {A : ℂ →L[ℝ] Phase} (hA : A 1 + T.acs y (A I) = 0) (a : ℂ) :
    (starRingEnd ℂ) a • T.zeroTerm y A (A I) =
      T.zeroTerm y (A.comp (ContinuousLinearMap.mul ℝ ℂ a)) (A (a * I)) := by
  have hJ := hT.apply_apply y hy
  have h0 : ∀ c : ℂ, A c = c.re • A 1 + c.im • A I := fun c => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    exact Complex.ext (by simp) (by simp)
  have h1 : A (a * 1) = a.re • A 1 + a.im • A I := by rw [mul_one, h0]
  have h2 : A (a * I) = -a.im • A 1 + a.re • A I := by
    rw [h0]
    simp
  have h3 : A (a * I) = a.re • A I + a.im • T.acs y (A I) := by
    rw [h2, eq_neg_of_add_eq_zero_left hA]
    module
  have h4 : ∀ v, (starRingEnd ℂ) a • (T.frame y).inverse v =
      (T.frame y).inverse (a.re • v - a.im • T.acs y v) := fun v => by
    have h5 : (starRingEnd ℂ) a = a.re - a.im * I := Complex.ext (by simp) (by simp)
    rw [map_sub, map_smul, map_smul, hT.inverse_acs hy, h5, sub_smul, mul_smul]
    simp
  refine ContinuousLinearMap.ext fun ζ => (h4 _).trans (congrArg (T.frame y).inverse ?_)
  change a.re • (fderiv ℝ T.frame y (A 1) ζ + T.acs y (fderiv ℝ T.frame y (A I) ζ) +
      fderiv ℝ T.acs y (T.frame y ζ) (A I)) -
    a.im • T.acs y (fderiv ℝ T.frame y (A 1) ζ + T.acs y (fderiv ℝ T.frame y (A I) ζ) +
      fderiv ℝ T.acs y (T.frame y ζ) (A I)) =
    fderiv ℝ T.frame y (A (a * 1)) ζ + T.acs y (fderiv ℝ T.frame y (A (a * I)) ζ) +
      fderiv ℝ T.acs y (T.frame y ζ) (A (a * I))
  rw [h1]
  nth_rw 2 [h3]
  rw [h2]
  simp only [map_add, map_smul, add_apply, smul_apply, hJ, hT.acs_fderiv_acs hy]
  module

/-- The vectors of a holomorphic map in the complex frame. -/
theorem IsComplex.inverse_frame_mul (hT : T.IsComplex) {y : Phase} (hy : y.2 ≠ 0)
    {A : ℂ →L[ℝ] Phase} (hA : A 1 + T.acs y (A I) = 0) (a : ℂ) :
    (T.frame y).inverse (A a) = a • (T.frame y).inverse (A 1) := by
  have h0 : A a = a.re • A 1 + a.im • A I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    exact Complex.ext (by simp) (by simp)
  have h1 : A I = T.acs y (A 1) := by
    rw [eq_neg_of_add_eq_zero_left hA, map_neg, hT.apply_apply y hy, neg_neg]
  rw [h0, h1, map_add, map_smul, map_smul, hT.inverse_acs hy]
  nth_rw 3 [← Complex.re_add_im a]
  rw [add_smul, mul_smul]
  simp

end FramedTarget

/-- A real linear map of complex numbers after a multiplication. -/
theorem apply_add_I_smul {E : Type*} [AddCommGroup E] [Module ℝ E] [Module ℂ E]
    [IsScalarTower ℝ ℂ E] (A : ℂ →ₗ[ℝ] E) (a : ℂ) :
    A (a * 1) + I • A (a * I) = (starRingEnd ℂ) a • (A 1 + I • A I) := by
  have h1 (c : ℂ) : A c = (c.re : ℂ) • A 1 + (c.im : ℂ) • A I := by
    rw [← Complex.coe_algebraMap, algebraMap_smul, algebraMap_smul, ← map_smul, ← map_smul,
      ← map_add]
    congr 1
    exact Complex.ext (by simp) (by simp)
  have h2 : (starRingEnd ℂ) a = a.re - a.im * I := Complex.ext (by simp) (by simp)
  rw [h1 (a * 1), h1 (a * I), h2]
  simp only [Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.I_re,
    Complex.I_im]
  match_scalars
  · ring
  · linear_combination (a.im : ℂ) * Complex.I_sq

section Change

variable {L : Set Phase} {top : ℂ → Phase} {ends : Fin l → ℂ → Phase} {h : ℂ → ℂ}
  (hT : T.IsComplex) (hv : IsDisc L T.acs y v top ends) (H : IsHalfPlaneMap x y h)
  (huv : ∀ z ∈ puncturedHalf x, u z = v (h z))

include H

/-- The chain rule off the punctures. -/
theorem IsHalfPlaneMap.fderivWithin_of_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ξ η : ℂ → F} (hξ : ContDiffOn ℝ ∞ ξ (puncturedHalf y))
    (hη : ∀ z ∈ puncturedHalf x, η z = ξ (h z)) {z : ℂ} (hz : z ∈ puncturedHalf x) :
    fderivWithin ℝ η upperHalf z =
      (fderivWithin ℝ ξ upperHalf (h z)).comp (ContinuousLinearMap.mul ℝ ℂ (deriv h z)) := by
  rw [← H.fderivWithin_comp hξ hz]
  exact Filter.EventuallyEq.fderivWithin_eq (Filter.mem_of_superset
    (puncturedHalf_mem_nhdsWithin hz) hη) (hη z hz)

include hT hv huv

/-- The term of order zero in another coordinate. -/
theorem IsDisc.potential_comp {z : ℂ} (hz : z ∈ puncturedHalf x) :
    T.potential u z = (starRingEnd ℂ) (deriv h z) • T.potential v (h z) := by
  have hz' := H.mapsTo hz
  have h0 := hv.fibre_ne_zero _ hz'
  have hd : ∀ {m : ℕ} {x : Fin m → ℝ} {u : ℂ → Phase} {z : ℂ}, ContDiffOn ℝ ∞ u (puncturedHalf x) →
      z ∈ puncturedHalf x → DifferentiableWithinAt ℝ u upperHalf z := fun hu hz =>
    ((hu _ hz).mono_of_mem_nhdsWithin (puncturedHalf_mem_nhdsWithin hz)).differentiableWithinAt
      (by simp)
  have hu : ContDiffOn ℝ ∞ u (puncturedHalf x) := (H.contDiffOn_comp hv.contDiffOn).congr huv
  rw [FramedTarget.potential_eq, FramedTarget.potential_eq,
    hT.termOn_eq (uniqueDiffOn_upperHalf z hz.1) (hd hu hz) (by rwa [huv z hz]),
    hT.termOn_eq (uniqueDiffOn_upperHalf _ hz'.1) (hd hv.contDiffOn hz') h0,
    hT.conj_smul_zeroTerm h0 (hv.holomorphic _ hz'), H.fderivWithin_of_eq hv.contDiffOn huv hz,
    huv z hz]
  rfl

/-- **The linearised equation in another coordinate** of the domain. -/
theorem IsDisc.dbarOperator_comp {ξ η : ℂ → Vec} (hξ : ContDiffOn ℝ ∞ ξ (puncturedHalf y))
    (hη : ∀ z ∈ puncturedHalf x, η z = ξ (h z)) {z : ℂ} (hz : z ∈ puncturedHalf x) :
    dbarOperator x (T.potential u) η z =
      (starRingEnd ℂ) (deriv h z) • dbarOperator y (T.potential v) ξ (h z) := by
  rw [dbarOperator, dbarOperator, if_pos hz, if_pos (H.mapsTo hz),
    H.fderivWithin_of_eq hξ hη hz, hη z hz, hv.potential_comp hT H huv hz, smul_add]
  exact congrArg (· + _) (apply_add_I_smul (fderivWithin ℝ ξ upperHalf (h z)).toLinearMap _)

/-- The velocity of translation in another coordinate. -/
theorem IsDisc.translationField_comp {z : ℂ} (hz : z ∈ puncturedHalf x) :
    T.translationField x u z = deriv h z • T.translationField y v (h z) := by
  have hz' := H.mapsTo hz
  rw [FramedTarget.translationField, FramedTarget.field, if_pos hz,
    FramedTarget.translationField, FramedTarget.field, if_pos hz',
    H.fderivWithin_of_eq hv.contDiffOn huv hz, huv z hz,
    ← hT.inverse_frame_mul (hv.fibre_ne_zero _ hz') (hv.holomorphic _ hz')]
  simp

/-- **Velocities at an end** in another coordinate of the domain. -/
theorem IsDisc.isExpDecaying_sub_comp {e : Option (Fin k)} {b : Bool} {e' : Option (Fin l)}
    (he : IsEndMap x y h e b e') {ξ η : ℂ → Vec} (hξ : ContDiffOn ℝ ∞ ξ (puncturedHalf y))
    (hη : ∀ z ∈ puncturedHalf x, η z = ξ (h z)) {q q' : ℂ → ℂ} (hq : ContDiff ℝ ∞ q)
    (hqq' : ∀ z ∈ puncturedHalf x, q (h z) = deriv h z * q' z)
    (hd : IsExpDecaying (endSign e') fun w => ξ (endPoint y e' w) -
      q (endPoint y e' w) • T.translationField y v (endPoint y e' w)) :
    IsExpDecaying (endSign e) fun w => η (endPoint x e w) -
      q' (endPoint x e w) • T.translationField x u (endPoint x e w) := by
  obtain ⟨hs, φ, hφ, R₁, hR₁⟩ := he
  obtain ⟨R₂, hR₂⟩ := exists_mapsTo_endPoint x e
  obtain ⟨R₃, hR₃⟩ := exists_mapsTo_endPoint y e'
  have hF : ContDiffOn ℝ ∞ (fun w => ξ (endPoint y e' w) - q (endPoint y e' w) •
      T.translationField y v (endPoint y e' w)) (stripTail (endSign e') R₃) :=
    ContDiffOn.comp (g := fun z => ξ z - q z • T.translationField y v z)
      (hξ.sub (hq.contDiffOn.smul (hv.contDiffOn_translationField hT)))
        (contDiff_const.add Complex.contDiff_exp).contDiffOn hR₃
  rw [← hs] at hd hF
  refine (hφ.isExpDecaying_comp (endSign_eq e) hd hF).congr (R := max R₁ R₂) fun w hw hwR => ?_
  have hz := hR₂ (stripTail_subset (le_max_right R₁ R₂) ⟨hw, hwR⟩)
  rw [hη _ hz, ← hR₁ w (stripTail_subset (le_max_left R₁ R₂) ⟨hw, hwR⟩), hqq' _ hz,
    hv.translationField_comp hT H huv hz, smul_smul, mul_comm]

end Change

/-- Admitted right-hand sides in the coordinates of the ends. -/
theorem mem_discTargets_iff {f : ℂ → Vec} : f ∈ discTargets x ↔
    (∀ z ∉ puncturedHalf x, f z = 0) ∧ ContDiffOn ℝ ∞ f (puncturedHalf x) ∧
      ∀ e, IsExpDecaying (endSign e) fun w =>
        (starRingEnd ℂ) (Complex.exp w) • f (endPoint x e w) := by
  rw [Option.forall, endPoint_none]
  exact and_congr_right fun _ => and_congr_right fun _ => and_comm

/-- The derivative of a holomorphic map in the coordinates of the ends. -/
theorem IsHalfPlaneMap.exists_deriv_mul_exp {g φ : ℂ → ℂ} (G : IsHalfPlaneMap y x g)
    {e : Option (Fin l)} {e' : Option (Fin k)} {R₁ R₂ : ℝ}
    (hφ : ContDiffOn ℝ ∞ φ (stripTail (endSign e) R₁))
    (h : ∀ w ∈ stripTail (endSign e) R₂, g (endPoint y e w) = endPoint x e' (φ w)) :
    ∃ R, ∀ w ∈ stripTail (endSign e) R, deriv g (endPoint y e w) * Complex.exp w =
      Complex.exp (φ w) * fderivWithin ℝ φ endStrip w 1 := by
  obtain ⟨R₃, hR₃⟩ := exists_mapsTo_endPoint y e
  refine ⟨max R₁ (max R₂ R₃), fun w hw => ?_⟩
  have hw₁ := stripTail_subset (le_max_left _ _) hw
  have hw₂ := stripTail_subset ((le_max_left _ _).trans (le_max_right _ _)) hw
  have hz := hR₃ (stripTail_subset ((le_max_right _ _).trans (le_max_right _ _)) hw)
  have hn (R : ℝ) (hw : w ∈ stripTail (endSign e) R) :
      stripTail (endSign e) R ∈ nhdsWithin w endStrip :=
    Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      ((isOpen_endSide _ _).mem_nhds hw.2))
  have hexp : ∀ (c : ℝ) (w : ℂ), HasFDerivAt (fun w => (c : ℂ) + Complex.exp w)
      (ContinuousLinearMap.mul ℝ ℂ (Complex.exp w)) w := fun c w =>
    (((Complex.hasDerivAt_exp w).const_add (c : ℂ)).hasFDerivAt.restrictScalars ℝ).congr_fderiv
      (by ext; simp [mul_comm])
  have h1 : HasFDerivAt g (ContinuousLinearMap.mul ℝ ℂ (deriv g (endPoint y e w)))
      (endPoint y e w) := ((G.analyticAt _ hz).differentiableAt.hasDerivAt.hasFDerivAt
    |>.restrictScalars ℝ).congr_fderiv (by ext; simp [mul_comm])
  have h2 := (hexp (e'.elim 0 x) (φ w)).comp_hasFDerivWithinAt w
    (((hφ w hw₁).mono_of_mem_nhdsWithin (hn _ hw₁)).differentiableWithinAt
      (by simp)).hasFDerivWithinAt
  have h3 := (uniqueDiffOn_endStrip w hw.1).eq (h1.comp w (hexp (e.elim 0 y) w)).hasFDerivWithinAt
    (h2.congr_of_eventuallyEq (Filter.mem_of_superset (hn _ hw₂) h) (h w hw₂))
  simpa using DFunLike.congr_fun h3 1

open Classical in
/-- Admitted right-hand sides in another coordinate of the domain. -/
theorem IsHalfPlaneMap.mem_discTargets {g : ℂ → ℂ} (G : IsHalfPlaneMap y x g)
    (Ge : ∀ e, ∃ b e', IsEndMap y x g e b e') {f : ℂ → Vec} (hf : f ∈ discTargets x) :
    (fun z => if z ∈ puncturedHalf y then (starRingEnd ℂ) (deriv g z) • f (g z) else 0) ∈
      discTargets y := by
  obtain ⟨-, hfs, hfe⟩ := mem_discTargets_iff.1 hf
  refine mem_discTargets_iff.2 ⟨fun z hz => if_neg hz, ?_, fun e => ?_⟩
  · have h1 : ContDiffOn ℝ ∞ (fun z => (starRingEnd ℂ) (deriv g z)) (puncturedHalf y) :=
      fun z hz => (Complex.conjCLE.contDiff.contDiffAt.comp z
        ((G.analyticAt z hz).deriv.contDiffAt.restrict_scalars ℝ)).contDiffWithinAt
    exact (h1.smul (G.contDiffOn_comp hfs)).congr fun z hz => if_pos hz
  · obtain ⟨b, e', hs, φ, hφ, R₁, hR₁⟩ := Ge e
    have hσ := endSign_eq e
    obtain ⟨R₂, hφs, hφ'⟩ := hφ.hasUniformDerivBounds_fderivWithin hσ
    obtain ⟨R₃, hR₃⟩ := exists_mapsTo_endPoint y e
    obtain ⟨R₄, hR₄⟩ := exists_mapsTo_endPoint x e'
    have hF : ContDiffOn ℝ ∞ (fun w => (starRingEnd ℂ) (Complex.exp w) • f (endPoint x e' w))
        (stripTail (endSign e') R₄) := contDiff_conj_exp.contDiffOn.smul
      (hfs.comp (contDiff_const.add Complex.contDiff_exp).contDiffOn hR₄)
    have hd := hfe e'
    rw [← hs] at hF hd
    obtain ⟨R₅, hR₅⟩ := hφ.isEndBounded_comp hσ (hd.isEndBounded (flipSign_eq b hσ) hF)
    let A : (ℂ →L[ℝ] ℂ) →L[ℝ] Vec →L[ℝ] Vec := (ContinuousLinearMap.lsmul ℝ ℂ).comp
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.apply ℝ ℂ 1))
    have hA : IsEndBounded (endSign e) fun w => A (fderivWithin ℝ φ (stripTail (endSign e) R₂) w) :=
      ⟨R₂, hφ'.clm_comp A (uniqueDiffOn_stripTail _ _)⟩
    obtain ⟨R₆, hR₆⟩ := G.exists_deriv_mul_exp hφs hR₁
    refine (hA.clm_apply hσ (hφ.isExpDecaying_comp hσ hd hF) (hR₅.1 ())).congr
      (R := max (max R₁ R₂) (max R₃ R₆)) fun w hw hwR => ?_
    have hz := hR₃ ⟨hw, ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hwR⟩
    have hw₂ : R₂ < endSign e * w.re := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hwR
    have h1 := hR₆ w ⟨hw, ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hwR⟩
    rw [← fderivWithin_inter ((isOpen_endSide _ _).mem_nhds hw₂)] at h1
    rw [if_pos hz, hR₁ w ⟨hw, ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hwR⟩, smul_smul,
      ← map_mul, mul_comm, h1]
    simp [A, stripTail, smul_smul, mul_comm]

open Classical in
/-- **Holomorphic changes of the domain** keep free regularity. -/
theorem FramedTarget.IsFreelyRegular.of_isHalfPlaneMap {L : Set Phase} {top : ℂ → Phase}
    {ends : Fin l → ℂ → Phase} {g h : ℂ → ℂ} (hreg : T.IsFreelyRegular y v) (hT : T.IsComplex)
    (hv : IsDisc L T.acs y v top ends) (H : IsHalfPlaneMap x y h) (G : IsHalfPlaneMap y x g)
    (huv : ∀ z ∈ puncturedHalf x, u z = v (h z)) (hgh : ∀ z ∈ puncturedHalf x, g (h z) = z)
    (hd : ∀ z ∈ puncturedHalf x, deriv g (h z) * deriv h z = 1)
    (He : ∀ e, ∃ b e', IsEndMap x y h e b e') (Ge : ∀ e, ∃ b e', IsEndMap y x g e b e')
    (Hq : ∀ a b c : ℝ, ∃ a' b' c' : ℝ, ∀ z ∈ puncturedHalf x,
      automorphismField a b c (h z) = deriv h z * automorphismField a' b' c' z) :
    T.IsFreelyRegular x u := by
  intro f hf
  obtain ⟨ξ, ⟨⟨-, hξ, hξb⟩, hξe⟩, hξf⟩ := hreg _ (G.mem_discTargets Ge hf)
  let η : ℂ → Vec := fun z => if z ∈ puncturedHalf x then ξ (h z) else 0
  have hη : ∀ z ∈ puncturedHalf x, η z = ξ (h z) := fun z hz => if_pos hz
  refine ⟨η, ⟨⟨fun z hz => if_neg hz, (H.contDiffOn_comp hξ).congr hη, fun s hs => ?_⟩,
    fun e => ?_⟩, ?_⟩
  · have hs' : (s : ℂ) ∈ puncturedHalf x := ⟨by simp, fun i h => hs i (Complex.ofReal_injective h)⟩
    have h1 := H.ofReal_re s
    have h2 : ∀ i, (h s).re ≠ y i := fun i hi => H.ne _ hs' i (by rw [← h1, hi])
    have h3 := hξb _ h2
    rw [FramedTarget.boundaryFrame, h1, ← huv _ hs', ← hη _ hs'] at h3
    exact h3
  · obtain ⟨b, e', he⟩ := He e
    obtain ⟨a₀, a₁, a₂, ha⟩ := hξe e'
    obtain ⟨c₀, c₁, c₂, hc⟩ := Hq a₀ a₁ a₂
    exact ⟨c₀, c₁, c₂, hv.isExpDecaying_sub_comp hT H huv he hξ hη
      (contDiff_automorphismField a₀ a₁ a₂) hc ha⟩
  · ext1 z
    by_cases hz : z ∈ puncturedHalf x
    · rw [hv.dbarOperator_comp hT H huv hξ hη hz, hξf]
      refine (congrArg _ (if_pos (H.mapsTo hz))).trans ?_
      rw [hgh z hz, smul_smul, ← map_mul, mul_comm, hd z hz, map_one, one_smul]
    · rw [dbarOperator, if_neg hz, hf.1 z hz]

end KnotContact

end
