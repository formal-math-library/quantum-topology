/-
The perturbation of the neck of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.Bianchi
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.SliceTermSum
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Classes
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Layer

/-!
# The perturbation of the neck of genus two

The two layers of loops of the upper sheet, with the weights of a profile, give a term of the
equation of critical points.

## Main definitions

* `FurtherProofs.PropertyP.IsFramedNeck.term`: the perturbation.

## Main results

* `FurtherProofs.PropertyP.IsFramedNeck.isNeckCritical`: its critical points in coordinates.
* `FurtherProofs.PropertyP.IsFramedNeck.exists_sign`: there are at most eight classes of them.
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Manifold FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherProofs.PropertyP

/-- A connection is flat on the slices if its curvature vanishes on the basis. -/
theorem formCurvature_slice_eq_zero {α : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℍ[ℝ]} {x : ℝ × ℂ}
    (h : formCurvature α x (slice 1) (slice Complex.I) = 0) (s s' : ℂ) :
    formCurvature α x (slice s) (slice s') = 0 := by
  have key : ∀ (s : ℂ) (w : ℝ × ℂ), formCurvature α x (slice s) w =
      s.re • formCurvature α x (slice 1) w + s.im • formCurvature α x (slice Complex.I) w :=
    fun s w => by
      rw [← formCurvature_smul_left, ← formCurvature_smul_left, ← formCurvature_add_left,
        ← map_smul, ← map_smul, ← map_add]
      congr 2
      simp
  have h1 : ∀ v, formCurvature α x v v = 0 := fun v => by
    simpa using formCurvature_smul_smul α x v 1 1
  rw [key, formCurvature_swap α x (slice s'), formCurvature_swap α x (slice s'), key s', key s',
    h1, h1, formCurvature_swap α x (slice 1), h]
  simp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] {G : Type*} [Group G] [MulAction G N] {d d' : Fin 3 → G} {up low : ℝ × ℂ → N}
  {e : Fin 3 → (x : N) → TangentSpace I x} {q : G → ℍ[ℝ]} {κ : Fin 2 → ℝ → ℝ → ℝ}
  {he : IsLocalFrameOn I E ∞ e univ} {A : Fin 3 → N → ℍ[ℝ]}

/-- An antisymmetric function of two of three indices vanishes if three of its values do. -/
theorem eq_zero_of_cyclic {F : Fin 3 → Fin 3 → ℍ[ℝ]} (hF : ∀ i j, F j i = -F i j)
    (h : ∀ i, F (i + 1) (i + 2) = 0) (i j : Fin 3) : F i j = 0 := by
  have h2 : ∀ i, F (i + 2) (i + 1) = 0 := fun i => by rw [hF, h, neg_zero]
  have : IsAddTorsionFree ℍ[ℝ] := .of_isTorsionFree ℝ _
  have h3 : ∀ i, F i i = 0 := fun i => self_eq_neg.1 (hF i i)
  fin_cases i <;> fin_cases j
  exacts [h3 0, h 2, h2 1, h2 2, h3 1, h 0, h 1, h2 0, h3 2]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N]
  [BorelSpace N] in
/-- A connection on a three-manifold is flat at a point if three components of the curvature vanish
there. -/
theorem curvature_eq_zero_of_cyclic {x : N} (h : ∀ i, curvature he A (i + 1) (i + 2) x = 0)
    (i j : Fin 3) : curvature he A i j x = 0 :=
  eq_zero_of_cyclic (F := fun i j => curvature he A i j x) (fun i j => curvature_neg he A i j x) h
    i j

/-- A critical point is flat where the perturbation vanishes. -/
theorem SliceTerm.IsCritical.curvature_eq_zero {P : SliceTerm he q} (hA : P.IsCritical A) {x : N}
    (h : ∀ i, P.toFun A i x = 0) (i j : Fin 3) : curvature he A i j x = 0 :=
  curvature_eq_zero_of_cyclic (fun i => by
    have := hA.2 i x
    rwa [h, add_zero] at this) i j

variable [CompactSpace N] [T2Space N] [BoundarylessManifold I N] [Finite G]
  (hN : IsFramedNeck I e q d d' up low) {hκ : IsLoopProfile κ} {x : ℝ × ℂ}

namespace IsFramedNeck

variable (he hκ) in
/-- **The perturbation** of the neck. -/
def term : SliceTerm he q :=
  (hN.layer he hκ 0).sliceTerm hN.isTwist + (hN.layer he hκ 1).sliceTerm hN.isTwist

/-- The curvature of a critical point in the directions of the upper sheet. -/
theorem formCurvature_up (hA : (hN.term he hκ).IsCritical A) (hx : x ∈ sheet) (i : Fin 3) :
    formCurvature (formPullback he up A) x (sheetBasis (i + 1)) (sheetBasis (i + 2)) =
      -(hN.term he hκ).toFun A i (up x) := by
  have hA' := fun i => (hA.1 i).1
  by_cases hx' : x.2 ∈ widePlane
  · rw [formCurvature_eq_curvature isOpen_sheet hN.isSheet_up.contMDiffOn hA' hx
      (hN.mfderiv_eq _ x hx') (hN.mfderiv_eq _ x hx'), eq_neg_iff_add_eq_zero, hA.2]
  · have h1 : ∀ k, profileWeight κ k x = 0 := fun k =>
      profileWeight_eq_zero hκ fun h => hx' (loopPart_subset h)
    have h2 : ∀ i, (hN.term he hκ).toFun A i (up x) = 0 := fun i => by
      refine (congrArg₂ (· + ·) (hN.layer_term_up hx i) (hN.layer_term_up hx i)).trans ?_
      simp [h1]
    rw [curvature_formPullback isOpen_sheet hN.isSheet_up.contMDiffOn hA' hx, h2]
    simp [hA.curvature_eq_zero h2]

/-- **Critical points** in coordinates. -/
theorem isNeckCritical (hA : (hN.term he hκ).IsCritical A) :
    IsNeckCritical he q (fun k t r => ![(q (d 2)).re, -(q (d 1)).re] k * κ k t r) d up low A where
  isConnection := hA.1
  up := by
    have h0 : ∀ i, ∀ x ∈ sheet, formCurvature (formPullback he up A) x (sheetBasis (i + 1))
        (sheetBasis (i + 2)) = -((hN.layer he hκ 0).term A i (up x) +
          (hN.layer he hκ 1).term A i (up x)) := fun i x hx => hN.formCurvature_up hA hx i
    have hsq : ∀ {p X : ℍ[ℝ]} (r : ℝ), p = 1 ∨ p = -1 → (p.re * r) • (p⁻¹ * X).im = r • X.im :=
      fun {p X} r hp => by rcases hp with rfl | rfl <;> simp
    refine ⟨fun x s s' hx => formCurvature_slice_eq_zero ?_ s s', fun x hx => ?_, fun x hx => ?_⟩
    · refine (h0 0 x hx).trans ?_
      simp [hN.layer_term_up hx, loopDirection]
    · rw [formCurvature_swap]
      refine (congrArg Neg.neg (h0 2 x hx)).trans ?_
      rw [hN.layer_term_up hx, hN.layer_term_up hx, neg_neg]
      refine Eq.trans ?_ (hsq _ hN.up_I).symm
      simp [loopDirection]
      rfl
    · refine (h0 1 x hx).trans ?_
      rw [hN.layer_term_up hx, hN.layer_term_up hx]
      refine Eq.trans ?_ ((congrArg Neg.neg (hsq (κ 1 x.1 x.2.im) hN.up_one)).symm.trans
        ((neg_smul _ _).symm.trans (congrArg (· • _) (neg_mul _ _).symm)))
      simp [loopDirection]
      rfl
  low x v w hx := by
    have h1 : ∀ i, (hN.term he hκ).toFun A i (low x) = 0 := fun i =>
      (congrArg₂ (· + ·) (hN.layer_term_low hx i) (hN.layer_term_low hx i)).trans (add_zero 0)
    rw [curvature_formPullback isOpen_sheet hN.isSheet_low.contMDiffOn (fun i => (hA.1 i).1) hx.1]
    simp [hA.curvature_eq_zero h1]

variable (hκ' : IsSmallProfile κ)
include hκ'

/-- **Critical points are flat.** -/
theorem curvature_eq_zero (hA : (hN.term he hκ).IsCritical A) (i j : Fin 3) (p : N) :
    curvature he A i j p = 0 :=
  (hN.isNeckCritical hA).curvature_eq_zero hN.toIsGenusTwoNeck hN.isTwist hN.toIsNeckTwist
    (hκ.const_mul _) (hκ'.const_mul hN.abs_sign) i j p

/-- The frames of a critical point. -/
theorem exists_isNeckFrame (hA : (hN.term he hκ).IsCritical A) :
    ∃ s g g', IsNeckFrame he q d d' up low A s g g' :=
  (hN.isNeckCritical hA).exists_isNeckFrame hN.toIsGenusTwoNeck hN.isTwist hN.toIsNeckTwist
    (hκ.const_mul _) (hκ'.const_mul hN.abs_sign)

/-- **There are at most eight classes of critical points.** -/
theorem exists_sign : ∃ s : (Fin 3 → N → ℍ[ℝ]) → Fin 3 → ℤˣ, ∀ A B,
    (hN.term he hκ).IsCritical A → (hN.term he hκ).IsCritical B → s A = s B →
      IsGaugeEquivalent e q A B := by
  choose! s g g' h using fun A => hN.exists_isNeckFrame (A := A) (he := he) (hκ := hκ) hκ'
  exact ⟨s, fun A B hA hB hs => (h A hA).isGaugeEquivalent hN.toIsGenusTwoNeck hN.isTwist hA.1 hB.1
    (hs ▸ h B hB)⟩

end IsFramedNeck

end FurtherProofs.PropertyP
