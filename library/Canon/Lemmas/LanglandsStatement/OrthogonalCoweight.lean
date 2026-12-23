import Canon.Lemmas.LanglandsStatement.WeightParity
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate

/-!
# Coweights orthogonal to all simple roots but one

For each simple root `α_i` there is a coweight `y`, a combination of the simple coroots, with
`⟨α_i, y⟩ > 0` and `⟨α_j, y⟩ = 0` for the other simple roots `α_j`. A set of coweights above such a
`y`, stable under the simple reflections, contains no `y + α_j^∨` with `j ≠ i`: applied to the
weights of the irreducible object of lowest weight `y`, the only weights two degrees above the
lowest are those of the coroot of `α_i`, so each component of the derivation of degree two is
seen by one object.

* `RootPairing.Base.exists_coweight_pairing_pos_and_eq_zero`: the coweight.
* `RootPairing.Base.add_coroot_notMem`: the absence of the other weights.
-/

namespace RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N} [Fintype ι]
  [P.IsReduced] (b : P.Base)

omit [P.IsReduced] in
/-- A combination of coroots orthogonal to all simple roots is zero. -/
theorem eq_zero_of_forall_mem_support_pairing_eq_zero {x : N} (hx : x ∈ P.corootSpan ℤ)
    (h : ∀ j ∈ b.support, P.toLinearMap (P.root j) x = 0) : x = 0 := by
  have hall : ∀ l, P.root' l x = 0 := fun l => by
    obtain ⟨f, -, -, hf⟩ := b.exists_root_eq_sum_int l
    show P.toLinearMap (P.root l) x = 0
    rw [hf, map_sum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun j hj => by rw [map_zsmul, LinearMap.smul_apply, h j hj, smul_zero]
  have hker : x ∈ LinearMap.ker P.CorootForm := LinearMap.mem_ker.2 <| LinearMap.ext fun y => by
    simp [corootForm_apply_apply, hall]
  exact (Submodule.mem_bot ℤ).1 (P.disjoint_corootSpan_ker_corootForm.le_bot ⟨hx, hker⟩)

omit [P.IsReduced] in
/-- For every simple root some coweight is orthogonal to the other simple roots and not to it. -/
theorem exists_coweight_pairing_pos_and_eq_zero {i : ι} (hi : i ∈ b.support) :
    ∃ y : N, y ∈ P.corootSpan ℤ ∧ 0 < P.toLinearMap (P.root i) y ∧
      ∀ j ∈ b.support, j ≠ i → P.toLinearMap (P.root j) y = 0 := by
  classical
  let A : Matrix b.support b.support ℤ :=
    Matrix.of fun j l => P.toLinearMap (P.root (j : ι)) (P.coroot (l : ι))
  let comb : (b.support → ℤ) → N := fun c => ∑ l, c l • P.coroot (l : ι)
  have hmem : ∀ c, comb c ∈ P.corootSpan ℤ := fun c =>
    Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  have hA : ∀ c (j : b.support), P.toLinearMap (P.root (j : ι)) (comb c) = (A.mulVec c) j := fun c j => by
    simp only [comb, A, map_sum, map_zsmul, Matrix.mulVec, dotProduct, Matrix.of_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hdet : A.det ≠ 0 := by
    intro h0
    obtain ⟨c, hc, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    refine hc (funext fun l => ?_)
    have hy : comb c = 0 := b.eq_zero_of_forall_mem_support_pairing_eq_zero (hmem c)
      fun j hj => (hA c ⟨j, hj⟩).trans (by rw [hc0]; rfl)
    exact Fintype.linearIndependent_iff.1 b.linearIndepOn_coroot c hy l
  let c : b.support → ℤ := fun l => A.det * A.adjugate l ⟨i, hi⟩
  refine ⟨comb c, hmem c, ?_, fun j hj hji => ?_⟩
  all_goals
    have hmul : ∀ j : b.support, (A.mulVec c) j = A.det * (A * A.adjugate) j ⟨i, hi⟩ := fun j => by
      simp only [c, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
  · rw [show P.root i = P.root ((⟨i, hi⟩ : b.support) : ι) from rfl, hA, hmul, Matrix.mul_adjugate,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    exact mul_self_pos.2 hdet
  · rw [show P.root j = P.root ((⟨j, hj⟩ : b.support) : ι) from rfl, hA, hmul, Matrix.mul_adjugate,
      Matrix.smul_apply, Matrix.one_apply_ne (fun h => hji (congrArg Subtype.val h)), smul_zero,
      mul_zero]

/-- In a reflection-stable set of coweights above `y`, there is no `y + α^∨` for a simple root
`α` orthogonal to `y`. -/
theorem add_coroot_notMem {j : ι} (hj : j ∈ b.support) {y : N}
    (hy : P.toLinearMap (P.root j) y = 0) {Ω : Set N}
    (hΩ : ∀ x ∈ Ω, P.coreflection j x ∈ Ω)
    (habove : ∀ x ∈ Ω, x - y ∈ AddSubmonoid.closure (P.coroot '' {i | b.IsPos i})) :
    y + P.coroot j ∉ Ω := by
  classical
  intro hmem
  have h := habove _ (hΩ _ hmem)
  have hpair : P.root' j (y + P.coroot j) = 2 := by
    show P.toLinearMap (P.root j) (y + P.coroot j) = 2
    rw [map_add, hy, zero_add]
    exact P.root_coroot_two j
  rw [P.coreflection_apply, hpair, show y + P.coroot j - (2 : ℤ) • P.coroot j - y = -P.coroot j by
    module] at h
  obtain ⟨n, -, hn⟩ := b.exists_sum_pairing_eq_two_mul_of_mem_closure h
  obtain ⟨m, hm, hm'⟩ := b.exists_sum_toLinearMap_coroot_eq_two_mul (isPos_of_mem_support hj)
  rw [map_neg, hm'] at hn
  omega

end RootPairing.Base
