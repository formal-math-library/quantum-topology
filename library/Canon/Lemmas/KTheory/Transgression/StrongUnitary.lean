/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Transgression.ShiftIsometry
import Canon.Lemmas.KTheory.Transgression.StrongUnitaryGroup
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Topology.Homotopy.Contractible

/-!
# The unitary group with the strong topology is contractible

The group of the unitary operators of a Hilbert space with the strong topology is path connected,
and contractible when the space is infinite-dimensional: for isometries `V s` whose adjoints tend to
zero, the unitary operator that is `V s u (V s)⁻¹` on the range of `V s` and the identity on the
complement tends to the identity.

## Main results

* `Supplements.StrongUnitary.contractibleSpace`
* `Supplements.StrongUnitary.pathConnectedSpace`
-/

noncomputable section

open Filter KTheory
open scoped Topology

namespace Supplements.StrongUnitary

open ShiftIsometry

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### The contraction -/

/-- An isometry `v` turns a unitary element `u` into the one that is `u` on the range of `v` and the
identity on the complement. -/
theorem mem_unitary_of_isometry {A : Type*} [Ring A] [StarRing A] {v u : A} (hv : star v * v = 1)
    (hu : u ∈ unitary A) : v * u * star v + (1 - v * star v) ∈ unitary A := by
  have h₁ : star v * (1 - v * star v) = 0 := by
    rw [mul_sub, mul_one, ← mul_assoc, hv, one_mul, sub_self]
  have h₂ : (1 - v * star v) * v = 0 := by rw [sub_mul, one_mul, mul_assoc, hv, mul_one, sub_self]
  have key {a c : A} (h : a * c = 1) :
      (v * a * star v + (1 - v * star v)) * (v * c * star v + (1 - v * star v)) = 1 := by
    have e₁ : v * a * star v * (v * c * star v) = v * star v := by
      rw [mul_assoc v c, mul_assoc (v * a), ← mul_assoc (star v) v, hv, one_mul, mul_assoc v a,
        ← mul_assoc a, h, one_mul]
    have e₂ : v * a * star v * (1 - v * star v) = 0 := by rw [mul_assoc, h₁, mul_zero]
    have e₃ : (1 - v * star v) * (v * c * star v) = 0 := by
      rw [mul_assoc v, ← mul_assoc, h₂, zero_mul]
    have e₄ : (1 - v * star v) * (1 - v * star v) = 1 - v * star v := by
      rw [mul_sub, mul_one, ← mul_assoc, h₂, zero_mul, sub_zero]
    rw [add_mul, mul_add, mul_add, e₁, e₂, e₃, e₄, add_zero, zero_add, add_sub_cancel]
  have hs : star (v * u * star v + (1 - v * star v)) = v * star u * star v + (1 - v * star v) := by
    simp [mul_assoc]
  exact ⟨hs ▸ key hu.1, hs ▸ key hu.2⟩

variable {J : Type*} [DecidableEq J] (b : HilbertBasis (J × ℕ) ℂ H)

/-- The unitary operator `u` on the range of the isometry at the time `s`. -/
def slide (s : ℝ) (u : StrongUnitary H) : StrongUnitary H :=
  mk ⟨_, mem_unitary_of_isometry (v := (push b s).toContinuousLinearMap)
    ((ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).1 (push b s).norm_map) u.out.2⟩

/-- The operator at a vector. -/
theorem slide_apply (s : ℝ) (u : StrongUnitary H) (x : H) : (slide b s u).out.1 x =
    push b s (u.out.1 (pull b s x)) + (x - push b s (pull b s x)) :=
  rfl

/-- The operator at the time zero. -/
theorem slide_zero (u : StrongUnitary H) : slide b 0 u = u := by
  refine Subtype.ext ?_
  change _ * _ * _ + _ = u.out.1
  rw [push_zero]
  simp

/-- The operator differs from the identity by as much as the adjoint of the isometry from zero. -/
theorem norm_slide_sub_le (s : ℝ) (u : StrongUnitary H) (x : H) :
    ‖(slide b s u).out.1 x - x‖ ≤ 2 * ‖pull b s x‖ := by
  rw [slide_apply, add_sub_assoc, sub_sub_cancel_left, ← sub_eq_add_neg, two_mul]
  exact (norm_sub_le _ _).trans_eq (by
    rw [(push b s).norm_map, (push b s).norm_map, Unitary.norm_map u.out])

/-- The operator is continuous in the time and the unitary operator. -/
theorem continuousAt_slide {T : Type*} [TopologicalSpace T] {f : T → ℝ} {t : T}
    (hf : ContinuousAt f t) (u : StrongUnitary H) (x : H) :
    ContinuousAt (fun p : T × StrongUnitary H => (slide b (f p.1) p.2).out.1 x) (t, u) := by
  have hf' : Tendsto (fun p : T × StrongUnitary H => f p.1) (𝓝 (t, u)) (𝓝 (f t)) :=
    hf.tendsto.comp continuous_fst.continuousAt
  have h₁ := (tendsto_pull b (f t) x).comp hf'
  have h₂ {g : T × StrongUnitary H → H} {y : H} (hg : Tendsto g (𝓝 (t, u)) (𝓝 y)) :
      Tendsto (fun p => push b (f p.1) (g p)) (𝓝 (t, u)) (𝓝 (push b (f t) y)) :=
    tendsto_apply (F := fun p : T × StrongUnitary H => (push b (f p.1)).toContinuousLinearMap)
      (fun p z => ((push b _).norm_map z).le) ((tendsto_push b (f t) y).comp hf') hg
  exact (h₂ (tendsto_apply (F := fun p : T × StrongUnitary H => p.2.out.1)
    (fun p z => (Unitary.norm_map p.2.out z).le)
    (((continuous_iff.1 continuous_id _).comp continuous_snd).tendsto (t, u)) h₁)).add
      (tendsto_const_nhds.sub (h₂ h₁))

/-- **The unitary group of an infinite-dimensional Hilbert space is contractible** in the strong
topology. -/
theorem contractibleSpace (h : ¬ FiniteDimensional ℂ H) : ContractibleSpace (StrongUnitary H) := by
  classical
  obtain ⟨J, ⟨b⟩⟩ := exists_basis h
  let F (p : unitInterval × StrongUnitary H) : StrongUnitary H :=
    if (p.1 : ℝ) = 0 then 1 else slide b ((p.1 : ℝ)⁻¹ - 1) p.2
  have hF : Continuous F := by
    refine continuous_iff.2 fun x => continuous_iff_continuousAt.2 fun ⟨t, u⟩ => ?_
    have hc : Tendsto (fun p : unitInterval × StrongUnitary H => (p.1 : ℝ)) (𝓝 (t, u)) (𝓝 t) :=
      (continuous_subtype_val.comp continuous_fst).tendsto (t, u)
    by_cases ht : (t : ℝ) = 0
    · have h₀ := ((tendsto_pull_atTop b x).comp (tendsto_atTop_add_const_right _ (-1)
        (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)))).norm.const_mul 2
      rw [norm_zero, mul_zero] at h₀
      rw [ht] at hc
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [hc.eventually (eventually_nhdsWithin_iff.1 (h₀.eventually_lt_const hε))]
        with p hp
      rw [dist_eq_norm, show F (t, u) = 1 from if_pos ht]
      by_cases h : (p.1 : ℝ) = 0
      · rw [show F p = 1 from if_pos h, sub_self, norm_zero]
        exact hε
      · rw [show F p = _ from if_neg h]
        exact (norm_slide_sub_le b _ _ x).trans_lt (hp (p.1.2.1.lt_of_ne' h))
    · refine (continuousAt_slide b (f := fun t : unitInterval => (t : ℝ)⁻¹ - 1)
        ((continuous_subtype_val.continuousAt.inv₀ ht).sub continuousAt_const) u x).congr ?_
      filter_upwards [hc.eventually_ne ht] with p hp
      exact congrArg (fun v : StrongUnitary H => v.out.1 x) (if_neg hp).symm
  exact (contractible_iff_id_nullhomotopic _).2 ⟨1, .symm ⟨⟨⟨F, hF⟩, fun u => by simp [F],
    fun u => by simp [F, slide_zero]⟩⟩⟩

/-! ### Paths -/

/-- **The unitary group is path connected** in the strong topology. -/
theorem pathConnectedSpace : PathConnectedSpace (StrongUnitary H) := by
  by_cases h : FiniteDimensional ℂ H
  · refine pathConnectedSpace_iff_eq.2 ⟨mk 1, Set.eq_univ_of_forall fun u => ?_⟩
    have hu : (spectrum ℂ u.out.1).Finite :=
      AlgEquiv.spectrum_eq (Module.End.toContinuousLinearMap (𝕜 := ℂ) H).symm u.out.1 ▸
        Module.End.finite_spectrum _
    -- a multiple of the operator does not have the eigenvalue `-1`
    obtain ⟨θ, hθ⟩ : ∃ θ : UnitAddCircle, -1 ∉ spectrum ℂ (phase θ * u.out).1 := by
      have : Infinite UnitAddCircle := (AddCircle.equivIco (1 : ℝ) 0).infinite_iff.2
        (Set.Ico_infinite (by simp)).to_subtype
      obtain ⟨θ, hθ⟩ := (hu.preimage (f := fun θ : UnitAddCircle => -(θ.toCircle : ℂ))
        (neg_injective.comp (Subtype.val_injective.comp
          (AddCircle.injective_toCircle one_ne_zero))).injOn).exists_notMem
      refine ⟨-θ, fun h => hθ ?_⟩
      rw [coe_phase_mul] at h
      have h' : -1 ∈ spectrum ℂ ((AddCircle.toCircle (-θ)).toUnits • u.out.1) := h
      rw [spectrum.unit_smul_eq_smul, Set.mem_smul_set_iff_inv_smul_mem] at h'
      simpa [Units.smul_def, AddCircle.toCircle_neg] using h'
    have h₁ := (Unitary.joined 1 (phase θ * u.out)
      ((Unitary.norm_sub_one_lt_two_iff (phase θ * u.out).2).2 hθ)).map
      (f := mk) (continuous_iff.2 fun x => by
        change Continuous fun u : unitary (H →L[ℂ] H) => (u : H →L[ℂ] H) x
        fun_prop)
    have h₂ := (PathConnectedSpace.joined θ 0).map (f := fun θ => mk (phase θ * u.out))
      (continuous_iff.2 fun x => continuousOn_univ.1
        ((isStrongOn_const u.out Set.univ).phase_mul continuousOn_id x))
    exact h₁.trans (by simpa using! h₂)
  · have := contractibleSpace h
    infer_instance

end Supplements.StrongUnitary
