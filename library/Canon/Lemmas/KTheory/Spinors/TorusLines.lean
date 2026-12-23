/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ThomClass
import Canon.Lemmas.KTheory.Banach.LinearSymbol
import Canon.Lemmas.KTheory.Spinors.RotationPlanes
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Representations with spinors of a connected commutative group

The square of Clifford multiplication makes a representation with spinors on a topological vector
space Euclidean, and conjugation by the spinor representation shows that the group acts by linear
isometries.  For a connected commutative group such a representation is a sum of lines of
characters, with the sum of the squares as its form.

## Main results

* `KTheory.SpinorModule.injective_clifford`: Clifford multiplication is injective.
* `KTheory.SpinorModule.exists_lines`: the coordinates on a sum of lines.
-/

noncomputable section

open Filter Matrix Module Topology

namespace KTheory.SpinorModule

section Euclidean

variable {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [MulAction G V] {q : V → ℝ} (S : SpinorModule G V q)

/-- The first row of Clifford multiplication in real coordinates. -/
def rowCoord : V →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 ^ S.m) × Bool) where
  toFun v := WithLp.toLp 2 fun p =>
    bif p.2 then (S.clifford v ⟨0, Nat.two_pow_pos _⟩ p.1).re
      else (S.clifford v ⟨0, Nat.two_pow_pos _⟩ p.1).im
  map_add' v w := by
    ext ⟨j, b⟩
    cases b <;> simp [map_add]
  map_smul' r v := by
    ext ⟨j, b⟩
    cases b <;> simp [map_smul]

/-- The length of the first row is the form. -/
theorem norm_rowCoord_sq (v : V) : ‖S.rowCoord v‖ ^ 2 = q v := by
  have h := congrFun (congrFun (S.clifford_mul_self v) ⟨0, Nat.two_pow_pos _⟩)
    ⟨0, Nat.two_pow_pos _⟩
  simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, mul_apply] at h
  refine Complex.ofReal_injective ?_
  rw [← h, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => enter [2]; rw [← congrFun (congrFun (S.clifford_conjTranspose v) j) ⟨0, _⟩]
  rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_apply]
  simp [rowCoord, sq]

variable [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]

include S in
/-- The form vanishes at zero alone. -/
theorem eq_zero_of_form_eq_zero {v : V} (hv : q v = 0) : v = 0 := by
  by_contra hne
  have hline : ∀ t : ℝ, q (t • v) = 0 := fun t => by
    rw [← S.norm_rowCoord_sq, map_smul, norm_smul, mul_pow, S.norm_rowCoord_sq, hv, mul_zero]
  obtain ⟨K, hK, hKout⟩ := mem_cocompact.1 (S.tendsto_form (eventually_gt_atTop 0))
  have hall : (fun t : ℝ => t • v) ⁻¹' K = Set.univ := Set.eq_univ_of_forall fun t => by
    by_contra ht
    exact lt_irrefl (0 : ℝ) (lt_of_lt_of_eq (hKout ht) (hline t))
  have hcl : IsClosedEmbedding fun t : ℝ => t • v := isClosedEmbedding_smul_left hne
  exact noncompact_univ ℝ (hall ▸ hcl.isCompact_preimage hK)

/-- The first row of Clifford multiplication is injective. -/
theorem injective_rowCoord : Function.Injective S.rowCoord :=
  (injective_iff_map_eq_zero _).2 fun v hv => S.eq_zero_of_form_eq_zero <| by
    rw [← S.norm_rowCoord_sq, hv, norm_zero]
    norm_num

/-- Clifford multiplication is injective. -/
theorem injective_clifford : Function.Injective S.clifford := fun v w h =>
  S.injective_rowCoord <| by
    ext ⟨j, b⟩
    simp [rowCoord, h]

include S in
/-- The group acts additively and commutes with real scalars. -/
theorem exists_linearMap_smul (g : G) : ∃ f : V →ₗ[ℝ] V, ∀ v, f v = g • v := by
  have hc : ∀ v, S.clifford (g • v) = S.rep g * S.clifford v * star (S.rep g) := fun v => by
    rw [S.rep_clifford, mul_assoc, Matrix.mem_unitaryGroup_iff.1 (S.rep_mem_unitary g), mul_one]
  refine ⟨{ toFun := fun v => g • v
            map_add' := fun v w => S.injective_clifford ?_
            map_smul' := fun r v => S.injective_clifford ?_ }, fun v => rfl⟩
  · simp only [map_add, hc, mul_add, add_mul]
  · simp only [RingHom.id_apply, map_smul, hc, mul_smul_comm, smul_mul_assoc]

end Euclidean

section Commutative

variable {T V : Type*} [CommGroup T] [TopologicalSpace T] [PreconnectedSpace T] [AddCommGroup V]
  [Module ℝ V] [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
  [MulAction T V] [ContinuousSMul T V] {q : V → ℝ} (S : SpinorModule T V q)

include S in
/-- **A representation with spinors of a connected commutative group is a sum of lines.** -/
theorem exists_lines :
    ∃ (n : ℕ) (χ : Fin n → (T →ₜ* Circle)) (e : V ≃L[ℝ] (Fin n → ℂ)),
      (∀ (g : T) v i, e (g • v) i = (χ i g : ℂ) * e v i) ∧ ∀ v, q v = linesNorm (e v) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_injective _ S.injective_rowCoord
  let R := LinearEquiv.ofInjective S.rowCoord S.injective_rowCoord
  have hnorm : ∀ v, ‖R v‖ ^ 2 = q v := S.norm_rowCoord_sq
  choose act hact using S.exists_linearMap_smul
  let ρ : T →* Module.End ℝ (LinearMap.range S.rowCoord) :=
    { toFun := fun g => R.toLinearMap ∘ₗ act g ∘ₗ R.symm.toLinearMap
      map_one' := LinearMap.ext fun x => by simp [hact]
      map_mul' := fun g h => LinearMap.ext fun x => by simp [hact, mul_smul] }
  have hρapp : ∀ g v, ρ g (R v) = R (g • v) := fun g v => by simp [ρ, hact]
  obtain ⟨k, n, χ, L, hL, hn⟩ := Spinors.exists_turn_coordinates (ρ := ρ)
    (fun g x => by
      obtain ⟨v, rfl⟩ := R.surjective x
      rw [hρapp, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hnorm, hnorm, S.form_smul])
    (fun x => by
      obtain ⟨v, rfl⟩ := R.surjective x
      simp only [hρapp]
      exact R.toLinearMap.continuous_of_finiteDimensional.comp
        (continuous_id.smul continuous_const))
  have hdim : 2 * S.m = k + n * 2 := by
    rw [← S.finrank_eq, (R.trans L).finrank_eq, Module.finrank_prod, Module.finrank_pi,
      Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex]
  obtain ⟨l, rfl⟩ : ∃ l, k = l * 2 := ⟨S.m - n, by omega⟩
  let pair : (Fin (l * 2) → ℝ) × (Fin n → ℂ) →ₗ[ℝ] (Fin (l + n) → ℂ) :=
    { toFun := fun p => Fin.append
        (fun i => ⟨p.1 (finProdFinEquiv (i, 0)), p.1 (finProdFinEquiv (i, 1))⟩) p.2
      map_add' := fun p p' => funext fun i => by
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Complex.ext_iff]
      map_smul' := fun r p => funext fun i => by
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Complex.ext_iff] }
  have hpair : Function.Bijective pair := by
    refine ⟨fun p p' h => Prod.ext (funext fun i => ?_) (funext fun i => ?_), fun z =>
      ⟨(fun i => if (finProdFinEquiv.symm i).2 = 0 then (z (Fin.castAdd n (finProdFinEquiv.symm i).1)).re
        else (z (Fin.castAdd n (finProdFinEquiv.symm i).1)).im, fun i => z (Fin.natAdd l i)),
        funext fun i => ?_⟩⟩
    · obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective i
      have hj := congrFun h (Fin.castAdd n j)
      simp only [pair, LinearMap.coe_mk, AddHom.coe_mk, Fin.append_left] at hj
      fin_cases b
      · exact congrArg Complex.re hj
      · exact congrArg Complex.im hj
    · simpa [pair] using congrFun h (Fin.natAdd l i)
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp [pair, -finProdFinEquiv_symm_apply]
      · simp [pair]
  let e := ((R.trans L).trans (LinearEquiv.ofBijective pair hpair)).toContinuousLinearEquiv
  have he : ∀ v, e v = pair (L (R v)) := fun v => rfl
  refine ⟨l + n, Fin.append (fun _ => 1) χ, e, fun g v i => ?_, fun v => ?_⟩
  · rw [he, he, ← hρapp, hL]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [pair]
    · simp [pair]
  · rw [he, ← hnorm, linesNorm, Fin.sum_univ_add]
    refine (hn (R v)).trans ?_
    congr 1
    · rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [pair, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply, ← sq]
    · exact Finset.sum_congr rfl fun j _ => by simp [pair]

end Commutative

end KTheory.SpinorModule

end
