/-
Bounds for the first and the second derivative of the gradient of the Chern-Simons-Dirac functional.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Expansion
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.NearPair
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Kernel

/-!
# Bounds for the derivatives of the gradient

The gradient of the perturbed Chern-Simons-Dirac functional is a differential operator of first
order up to terms of order zero.  So near a smooth pair it is Lipschitz from `L²_(k + 1)` to `L²_k`,
for `k ≥ 2`, and its second derivative is of order zero.

## Main results

* `FurtherProofs.MonopoleKnot.fieldDerivative_gradient_zero_two`: the second derivative.
* `FurtherProofs.MonopoleKnot.exists_fieldNorm_fieldDerivative_gradient_le`: the first derivative.
* `FurtherProofs.MonopoleKnot.exists_fieldNorm_gradient_near`: the gradient near a pair.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer
open FarTopology.InstantonClosed
open SeibergWitten (direction contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {x : MonopoleFloer.Field Y}

/-- The second derivative of the gradient without a perturbation. -/
theorem fieldDerivative_gradient_zero_two {h : MonopoleFloer.Field Y} (hx : IsSmoothField x)
    (hh : IsSmoothField h) : fieldDerivative (gradient he u fun _ => 0) ![h, h] x =
      (2 : ℝ) • quadraticPart he u h := by
  have h1 : ∀ s : ℝ, fieldDerivative (gradient he u fun _ => 0) ![h] (x + s • h) =
      fieldDerivative (gradient he u fun _ => 0) ![h] x + s • (2 : ℝ) • quadraticPart he u h :=
    fun s => by
      have h2 := fieldDerivative_gradient_eq_sub (he := he) (u := u)
        (isSmoothField_add_smul hx hh s) hh
      have h3 := fieldDerivative_gradient_eq_sub (he := he) (u := u) hx hh
      rw [show x + s • h + h = x + (s + 1) • h by module, gradient_add_smul he u hx hh,
        gradient_add_smul he u hx hh s, ← h3] at h2
      rw [h2]
      module
  have h2 : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (a b : V),
      deriv (fun s : ℝ => a + s • b) 0 = b := fun {V} _ _ a b => by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a).deriv
  refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
  · show deriv (fun s : ℝ => (fieldDerivative (gradient he u fun _ => 0) ![h] (x + s • h)).1 y) 0 =
      ((2 : ℝ) • quadraticPart he u h).1 y
    simp only [h1]
    exact h2 _ _
  · show deriv (fun s : ℝ => (fieldDerivative (gradient he u fun _ => 0) ![h] (x + s • h)).2 y) 0 =
      ((2 : ℝ) • quadraticPart he u h).2 y
    simp only [h1]
    exact h2 _ _

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- The derivative of the perturbed gradient is bounded from `L²_(k + 1)` to `L²_k`. -/
theorem exists_fieldNorm_fieldDerivative_gradient_le (hq : IsTame he u q) (hx : IsSmoothField x)
    (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ h, IsSmoothField h →
      fieldNorm e k (fieldDerivative (gradient he u q) ![h] x) ≤ C * fieldNorm e (k + 1) h := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨A, h1⟩ := exists_fieldNorm_symm_le he k
  obtain ⟨B, hB, h2⟩ := exists_jetNorm_firstOrder_le he k (Z := fun i _ => sliceSymbol i)
    (fun _ => contMDiff_const) (contMDiff_sliceTerm (he := he) hu hu0 hx)
  obtain ⟨C, h3⟩ := exists_jetNorm_extendedSection_le he (k + 1)
  obtain ⟨D, h4⟩ := exists_fieldNorm_fieldDerivative_le hq hx k
  refine ⟨|A| * (B * |C|) + |D|, by positivity, fun h hh => ?_⟩
  have h0 : 0 ≤ fieldNorm e (k + 1) h := Real.sqrt_nonneg _
  have hs := contMDiff_extendedSection (w := (0, h)) ⟨contMDiff_const, hh⟩
  have h5 : (extendedSection.symm (systemApply sliceSymbol (sliceTerm u x he) e
      (extendedSection (0, h)))).2 = fieldDerivative (gradient he u fun _ => 0) ![h] x := by
    rw [← FrameFields.coe_mk (he := he) (extendedSection (0, h)) hs, ← coe_sliceOperator_zero hn hx,
      coe_sliceOperator, LinearEquiv.symm_apply_apply, FrameFields.coe_mk,
      LinearEquiv.symm_apply_apply]
    show fieldDerivative (gradient he u fun _ => 0) ![h] x + orbitDirection he u x 0 = _
    rw [orbitDirection_zero, add_zero]
  have h6 : fieldNorm e k (fieldDerivative (gradient he u fun _ => 0) ![h] x) ≤
      |A| * (B * |C|) * fieldNorm e (k + 1) h := by
    rw [← h5, mul_assoc, mul_assoc]
    refine (h1 _ (contMDiff_systemApply he (contMDiff_sliceTerm hu hu0 hx) hs)).trans
      ((mul_le_mul_of_nonneg_right (le_abs_self A) (jetNorm_nonneg _ _)).trans
        (mul_le_mul_of_nonneg_left ((h2 _ hs).trans (mul_le_mul_of_nonneg_left
          ((h3 h hh).trans (mul_le_mul_of_nonneg_right (le_abs_self C) h0)) hB)) (abs_nonneg A)))
  have h7 : fieldNorm e k (fieldDerivative q ![h] x) ≤ |D| * fieldNorm e (k + 1) h :=
    (h4 h hh).trans (mul_le_mul (le_abs_self D) (fieldNorm_mono k.le_succ h) (Real.sqrt_nonneg _)
      (abs_nonneg D))
  rw [fieldDerivative_gradient_eq_add hn hq.smooth hx hh, add_mul]
  exact (fieldNorm_add_le he k (isSmoothField_fieldDerivative
    (isSmoothMap_gradient hn isSmoothMap_zero) hx hh) (isSmoothField_fieldDerivative hq.smooth hx
      hh)).trans (add_le_add h6 h7)

/-- **The perturbed gradient is Lipschitz near a pair**, from `L²_(k + 1)` to `L²_k`. -/
theorem exists_fieldNorm_gradient_near [ConnectedSpace Y] (hq : IsTame he u q) {k : ℕ}
    (hk : 2 ≤ k) (hx : IsSmoothField x) : ∃ ε > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ y, IsSmoothField y →
      fieldNorm e k (y - x) ≤ ε → fieldNorm e k (gradient he u q y - gradient he u q x) ≤
        C * fieldNorm e (k + 1) (y - x) := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨ε, hε, h1⟩ := exists_fieldNorm_gradient_sub_le hn hq hx hk one_pos
  obtain ⟨B, hB, h2⟩ := exists_fieldNorm_fieldDerivative_gradient_le hu hu0 hq hx k
  refine ⟨ε, hε, 1 + B, by positivity, fun y hy hyε => ?_⟩
  have hh : IsSmoothField (y - x) := ⟨hy.1.sub hx.1, hy.2.sub hx.2⟩
  have h3 := h1 _ hh hyε
  rw [add_sub_cancel, one_mul] at h3
  have hD := isSmoothField_fieldDerivative (isSmoothMap_gradient hn hq.smooth) hx hh
  have hg := isSmoothField_apply (isSmoothMap_gradient hn hq.smooth) hy
  have hg' := isSmoothField_apply (isSmoothMap_gradient hn hq.smooth) hx
  have h4 := fieldNorm_add_le he k (x := gradient he u q y - gradient he u q x -
    fieldDerivative (gradient he u q) ![y - x] x) ⟨(hg.1.sub hg'.1).sub hD.1,
      (hg.2.sub hg'.2).sub hD.2⟩ hD
  rw [sub_add_cancel] at h4
  have h5 := fieldNorm_mono (e := e) k.le_succ (y - x)
  linarith [h2 _ hh]

end FurtherProofs.MonopoleKnot
