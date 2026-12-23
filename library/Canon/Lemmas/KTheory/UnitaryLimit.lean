/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Limits of unitary operators up to scalars

If the conjugations by unitary operators converge in norm at each compact operator to that by a
unitary operator `u₀`, then along an ultrafilter the unitary operators converge strongly to a
scalar multiple of `u₀`.  So the projective unitary group with this topology lifts to the unitary
group with the strong topology with compact fibres.

## Main results

* `KTheory.tendsto_star_apply`: strong limits of unitary operators pass to the inverses.
* `KTheory.exists_tendsto_apply`: the strong limit along an ultrafilter.
-/

open Filter InnerProductSpace
open scoped Topology ComplexConjugate

noncomputable section

namespace KTheory

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]

/-- An operator of rank one is compact. -/
theorem isCompactOperator_rankOne_apply (x y : 𝓗) :
    IsCompactOperator (rankOne ℂ x y : 𝓗 →L[ℂ] 𝓗) :=
  (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ y)).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℂ x)

variable [CompleteSpace 𝓗]

/-- A unitary operator undoes its adjoint. -/
theorem apply_star_apply (u : unitary (𝓗 →L[ℂ] 𝓗)) (x : 𝓗) :
    (u : 𝓗 →L[ℂ] 𝓗) (star (u : 𝓗 →L[ℂ] 𝓗) x) = x := by
  rw [← mul_apply_eq_comp, Unitary.mul_star_self_of_mem u.2]
  rfl

/-- The adjoint of a unitary operator undoes it. -/
theorem star_apply_apply (u : unitary (𝓗 →L[ℂ] 𝓗)) (x : 𝓗) :
    star (u : 𝓗 →L[ℂ] 𝓗) ((u : 𝓗 →L[ℂ] 𝓗) x) = x := by
  rw [← mul_apply_eq_comp, Unitary.star_mul_self_of_mem u.2]
  rfl

/-- When unitary operators converge strongly to a unitary operator, so do their adjoints. -/
theorem tendsto_star_apply {ι : Type*} {l : Filter ι} {u : ι → unitary (𝓗 →L[ℂ] 𝓗)}
    {v : unitary (𝓗 →L[ℂ] 𝓗)}
    (h : ∀ x, Tendsto (fun e => (u e : 𝓗 →L[ℂ] 𝓗) x) l (𝓝 ((v : 𝓗 →L[ℂ] 𝓗) x))) (x : 𝓗) :
    Tendsto (fun e => star (u e : 𝓗 →L[ℂ] 𝓗) x) l (𝓝 (star (v : 𝓗 →L[ℂ] 𝓗) x)) := by
  have h' := h (star (v : 𝓗 →L[ℂ] 𝓗) x)
  rw [apply_star_apply] at h'
  refine tendsto_iff_norm_sub_tendsto_zero.2
    ((tendsto_iff_norm_sub_tendsto_zero.1 h').congr fun e => ?_)
  rw [← Unitary.norm_map (u e) (star (u e : 𝓗 →L[ℂ] 𝓗) x - _), map_sub, apply_star_apply,
    norm_sub_rev]

/-- When the adjoints of unitary operators converge strongly to the adjoint of a unitary operator,
the operators converge strongly. -/
theorem tendsto_apply_of_star {ι : Type*} {l : Filter ι} {u : ι → unitary (𝓗 →L[ℂ] 𝓗)}
    {v : unitary (𝓗 →L[ℂ] 𝓗)}
    (h : ∀ x, Tendsto (fun e => star (u e : 𝓗 →L[ℂ] 𝓗) x) l (𝓝 (star (v : 𝓗 →L[ℂ] 𝓗) x)))
    (x : 𝓗) : Tendsto (fun e => (u e : 𝓗 →L[ℂ] 𝓗) x) l (𝓝 ((v : 𝓗 →L[ℂ] 𝓗) x)) := by
  simpa using tendsto_star_apply (u := fun e => star (u e)) (v := star v) h x

/-- The conjugate of an operator of rank one. -/
theorem star_mul_rankOne_mul_apply (u : unitary (𝓗 →L[ℂ] 𝓗)) (x f y : 𝓗) :
    (star (u : 𝓗 →L[ℂ] 𝓗) * rankOne ℂ x f * (u : 𝓗 →L[ℂ] 𝓗)) y =
      inner ℂ f ((u : 𝓗 →L[ℂ] 𝓗) y) • star (u : 𝓗 →L[ℂ] 𝓗) x := by
  rw [mul_apply_eq_comp, mul_apply_eq_comp, rankOne_apply, map_smul]

/-- The conjugates of operators of rank one converge at converging vectors. -/
theorem tendsto_inner_smul_star_apply {ι : Type*} {l : Filter ι}
    {u : ι → unitary (𝓗 →L[ℂ] 𝓗)} {u₀ : unitary (𝓗 →L[ℂ] 𝓗)}
    (h : ∀ T : 𝓗 →L[ℂ] 𝓗, IsCompactOperator T →
      Tendsto (fun e => star (u e : 𝓗 →L[ℂ] 𝓗) * T * (u e : 𝓗 →L[ℂ] 𝓗)) l
        (𝓝 (star (u₀ : 𝓗 →L[ℂ] 𝓗) * T * (u₀ : 𝓗 →L[ℂ] 𝓗))))
    (x f : 𝓗) {v : ι → 𝓗} {v₀ : 𝓗} (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun e => inner ℂ f ((u e : 𝓗 →L[ℂ] 𝓗) (v e)) • star (u e : 𝓗 →L[ℂ] 𝓗) x) l
      (𝓝 (inner ℂ f ((u₀ : 𝓗 →L[ℂ] 𝓗) v₀) • star (u₀ : 𝓗 →L[ℂ] 𝓗) x)) := by
  have ha := (((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := 𝓗) (F := 𝓗)).continuous).tendsto
    (_, _)).comp ((h _ (isCompactOperator_rankOne_apply x f)).prodMk_nhds hv)
  simp only [Function.comp_def, star_mul_rankOne_mul_apply] at ha
  exact ha

/-- Along an ultrafilter the adjoints converge strongly up to a scalar of absolute value one. -/
theorem exists_tendsto_star_apply [Nontrivial 𝓗] {ι : Type*} (l : Ultrafilter ι)
    {u : ι → unitary (𝓗 →L[ℂ] 𝓗)} {u₀ : unitary (𝓗 →L[ℂ] 𝓗)}
    (h : ∀ T : 𝓗 →L[ℂ] 𝓗, IsCompactOperator T →
      Tendsto (fun e => star (u e : 𝓗 →L[ℂ] 𝓗) * T * (u e : 𝓗 →L[ℂ] 𝓗)) l
        (𝓝 (star (u₀ : 𝓗 →L[ℂ] 𝓗) * T * (u₀ : 𝓗 →L[ℂ] 𝓗)))) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ x, Tendsto (fun e => star (u e : 𝓗 →L[ℂ] 𝓗) x) l
      (𝓝 (a • star (u₀ : 𝓗 →L[ℂ] 𝓗) x)) := by
  obtain ⟨f, hf⟩ := exists_norm_eq 𝓗 zero_le_one
  have hff : inner ℂ f f = (1 : ℂ) := inner_self_eq_one_of_norm_eq_one hf
  set w : 𝓗 := star (u₀ : 𝓗 →L[ℂ] 𝓗) f with hw
  have hnz : ∀ e, ‖star (u e : 𝓗 →L[ℂ] 𝓗) f‖ = 1 := fun e => by
    rw [← Unitary.norm_map (u e), apply_star_apply, hf]
  have hnw : ‖w‖ = 1 := by rw [← Unitary.norm_map u₀, hw, apply_star_apply, hf]
  -- the scalar products with the limit have a limit of absolute value one
  let g : ι → ℂ := fun e => inner ℂ f ((u e : 𝓗 →L[ℂ] 𝓗) w)
  obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds (l.map g) (by
    simp only [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
    exact Filter.univ_mem' fun e => mem_closedBall_zero_iff.2
      ((norm_inner_le_norm _ _).trans_eq (by rw [hf, Unitary.norm_map, hnw, one_mul])))
  have hP : Tendsto (fun e => g e • star (u e : 𝓗 →L[ℂ] 𝓗) f) l (𝓝 w) := by
    have := tendsto_inner_smul_star_apply h f f (tendsto_const_nhds (x := w))
    rwa [hw, apply_star_apply, hff, one_smul] at this
  have hc' : Tendsto g l (𝓝 c) := hc
  have hcnorm : ‖c‖ = 1 := by
    refine tendsto_nhds_unique ((hc'.norm).congr fun e => ?_) (hnw ▸ hP.norm)
    rw [norm_smul, hnz e, mul_one]
  have hc0 : c ≠ 0 := fun h0 => by simp [h0] at hcnorm
  refine ⟨c⁻¹, by rw [norm_inv, hcnorm, inv_one], fun x => ?_⟩
  have hzlim : Tendsto (fun e => star (u e : 𝓗 →L[ℂ] 𝓗) f) l (𝓝 (c⁻¹ • w)) := by
    refine ((hc'.inv₀ hc0).smul hP).congr' ?_
    filter_upwards [hc'.eventually_ne hc0] with e he
    rw [smul_smul, inv_mul_cancel₀ he, one_smul]
  have hx := tendsto_inner_smul_star_apply h x f hzlim
  simp only [apply_star_apply, hw, map_smul, inner_smul_right, hff, one_smul, mul_one] at hx
  exact hx

/-- **Conjugations that converge at each compact operator lift to a strong limit along an
ultrafilter.** -/
theorem exists_tendsto_apply [Nontrivial 𝓗] {ι : Type*} (l : Ultrafilter ι)
    {u : ι → unitary (𝓗 →L[ℂ] 𝓗)} {u₀ : unitary (𝓗 →L[ℂ] 𝓗)}
    (h : ∀ T : 𝓗 →L[ℂ] 𝓗, IsCompactOperator T →
      Tendsto (fun e => star (u e : 𝓗 →L[ℂ] 𝓗) * T * (u e : 𝓗 →L[ℂ] 𝓗)) l
        (𝓝 (star (u₀ : 𝓗 →L[ℂ] 𝓗) * T * (u₀ : 𝓗 →L[ℂ] 𝓗)))) :
    ∃ v : unitary (𝓗 →L[ℂ] 𝓗), (∃ a : ℂ, (v : 𝓗 →L[ℂ] 𝓗) = a • (u₀ : 𝓗 →L[ℂ] 𝓗)) ∧
      ∀ x, Tendsto (fun e => (u e : 𝓗 →L[ℂ] 𝓗) x) l (𝓝 ((v : 𝓗 →L[ℂ] 𝓗) x)) := by
  obtain ⟨a, ha, hlim⟩ := exists_tendsto_star_apply l h
  have hcc : conj a * a = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, ha]
    simp
  have hmem : conj a • (u₀ : 𝓗 →L[ℂ] 𝓗) ∈ unitary (𝓗 →L[ℂ] 𝓗) := Unitary.mem_iff.2
    ⟨by rw [star_smul, smul_mul_smul_comm, Unitary.star_mul_self_of_mem u₀.2, Complex.star_def,
        Complex.conj_conj, mul_comm, hcc, one_smul],
      by rw [star_smul, smul_mul_smul_comm, Unitary.mul_star_self_of_mem u₀.2, Complex.star_def,
        Complex.conj_conj, hcc, one_smul]⟩
  refine ⟨⟨_, hmem⟩, ⟨_, rfl⟩, tendsto_apply_of_star fun x => ?_⟩
  simpa [star_smul] using hlim x

end KTheory
