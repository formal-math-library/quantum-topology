/-
Homogeneous endomorphisms of the model with all variables equal, from bit-mask tables.
-/
import Canon.Lemmas.Grid.MaskCertificate
import Canon.Lemmas.Grid.Torsion.Gauge
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Monic

/-!
# Homogeneous maps from tables

Give every grid state `x` the degree `μ x` and the variable `v` the degree `-2`.  A homogeneous map
of the model over `F₂[v]` is determined by its value at `v = 1`, so by a table of bit masks.  The
maps composed are those of the composed tables.  A homotopy from multiplication by `v` to a map
into the free module that kills boundaries shows that `v` kills every class that a power of `v`
kills.

## Main results

* `Grid.gradedLift`, `Grid.gradedTableOp`: the homogeneous chains and maps.
* `Grid.gradedTableOp_gradedLift`: composition at `v = 1`.
* `Grid.Diagram.totalOp_eq_gradedTableOp`: the differential from its table.
* `Grid.Diagram.collapsedVar_eq_zero_of_homotopy`: the bound from a homotopy.

This file contains lemmas and auxiliary definitions for them only.
-/

open MonomialGenerators

namespace Grid

variable {n : ℕ} (μ : List ℤ)

/-- The degree of a state, read from a list along the ranks of the states. -/
def stateDegree (x : Equiv.Perm (Fin n)) : ℤ := μ.getD (permRank x) 0

/-- The homogeneous chain of degree `d` whose value at `v = 1` is the given combination. -/
noncomputable def gradedLift (d : ℤ) : (Equiv.Perm (Fin n) →₀ ZMod 2) →ₗ[ZMod 2] States n :=
  Finsupp.linearCombination (ZMod 2) fun y =>
    Finsupp.single y (Polynomial.X ^ ((stateDegree μ y - d) / 2).toNat)

/-- A table may be used with the shift `s`: no entry needs a negative or half power of `v`. -/
def IsGradedTable (N : ℕ) (s : ℤ) (T : List ℕ) : Prop :=
  ∀ r < N, ∀ t < N, (T.getD r 0).testBit t = true →
    0 ≤ μ.getD t 0 - μ.getD r 0 + s ∧ (μ.getD t 0 - μ.getD r 0 + s) % 2 = 0

instance (N : ℕ) (s : ℤ) (T : List ℕ) : Decidable (IsGradedTable μ N s T) := by
  unfold IsGradedTable
  infer_instance

/-- The map of degree `-s` whose value at `v = 1` has the table `T`. -/
noncomputable def gradedTableOp (s : ℤ) (T : List ℕ) :
    States n →ₗ[Polynomial (ZMod 2)] States n :=
  Finsupp.linearCombination (Polynomial (ZMod 2)) fun x =>
    gradedLift μ (stateDegree μ x - s) (maskVec permRank (T.getD (permRank x) 0))

theorem gradedTableOp_single (s : ℤ) (T : List ℕ) (x : Equiv.Perm (Fin n))
    (p : Polynomial (ZMod 2)) :
    gradedTableOp μ s T (Finsupp.single x p) =
      p • gradedLift μ (stateDegree μ x - s) (maskVec permRank (T.getD (permRank x) 0)) :=
  Finsupp.linearCombination_single _ _ _

theorem gradedLift_single (d : ℤ) (y : Equiv.Perm (Fin n)) :
    gradedLift μ d (Finsupp.single y (1 : ZMod 2)) =
      Finsupp.single y (Polynomial.X ^ ((stateDegree μ y - d) / 2).toNat) := by
  rw [gradedLift, Finsupp.linearCombination_single, one_smul]

/-- Multiplication by `v` raises the exponents by one. -/
theorem gradedLift_two (x : Equiv.Perm (Fin n)) :
    gradedLift μ (stateDegree μ x - 2) (Finsupp.single x (1 : ZMod 2)) =
      (Polynomial.X : Polynomial (ZMod 2)) • Finsupp.single x (1 : Polynomial (ZMod 2)) := by
  rw [gradedLift_single, sub_sub_cancel, Finsupp.smul_single, smul_eq_mul, mul_one]
  norm_num

/-- **Composition at `v = 1`.** -/
theorem gradedTableOp_gradedLift {N : ℕ}
    (hinj : Function.Injective (permRank : Equiv.Perm (Fin n) → ℕ))
    (hN : ∀ x : Equiv.Perm (Fin n), permRank x < N)
    (hcard : Fintype.card (Equiv.Perm (Fin n)) = N) {t : ℤ} {U : List ℕ}
    (hU : IsGradedTable μ N t U) (d : ℤ) (m : ℕ)
    (hm : ∀ y : Equiv.Perm (Fin n), m.testBit (permRank y) = true →
      0 ≤ stateDegree μ y - d ∧ (stateDegree μ y - d) % 2 = 0) :
    gradedTableOp μ t U (gradedLift μ d (maskVec (S := Equiv.Perm (Fin n)) permRank m)) =
      gradedLift μ (d - t) (maskVec permRank (applyTable N U m)) := by
  classical
  rw [← tableOp_maskVec permRank hinj hN hcard, ← Finsupp.univ_sum_single (maskVec permRank m)]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (maskVec permRank m y) with h | h <;> rw [h]
  · simp
  have hy : m.testBit (permRank y) = true := by
    rw [maskVec_apply] at h
    split_ifs at h with hb
    · exact hb
    · exact absurd h zero_ne_one
  rw [gradedLift_single, gradedTableOp_single, tableOp_single,
    ← Finsupp.univ_sum_single (maskVec permRank (U.getD (permRank y) 0))]
  simp only [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1)
    (maskVec permRank (U.getD (permRank y) 0) z) with h' | h' <;> rw [h']
  · simp
  have hz : (U.getD (permRank y) 0).testBit (permRank z) = true := by
    rw [maskVec_apply] at h'
    split_ifs at h' with hb
    · exact hb
    · exact absurd h' zero_ne_one
  obtain ⟨hy0, hy2⟩ := hm y hy
  obtain ⟨hz0, hz2⟩ := hU _ (hN y) _ (hN z) hz
  rw [gradedLift_single, gradedLift_single, Finsupp.smul_single, smul_eq_mul, ← pow_add]
  congr 2
  simp only [stateDegree] at hy0 hy2 ⊢
  omega

/-- The composite of two maps from tables, on a state. -/
theorem gradedTableOp_comp_single {N : ℕ}
    (hinj : Function.Injective (permRank : Equiv.Perm (Fin n) → ℕ))
    (hN : ∀ x : Equiv.Perm (Fin n), permRank x < N)
    (hcard : Fintype.card (Equiv.Perm (Fin n)) = N) {s t : ℤ} {T U : List ℕ}
    (hT : IsGradedTable μ N s T) (hU : IsGradedTable μ N t U) (x : Equiv.Perm (Fin n)) :
    gradedTableOp μ t U (gradedTableOp μ s T (Finsupp.single x 1)) =
      gradedLift μ (stateDegree μ x - (s + t))
        (maskVec permRank (applyTable N U (T.getD (permRank x) 0))) := by
  rw [gradedTableOp_single, one_smul,
      gradedTableOp_gradedLift μ hinj hN hcard hU _ _ fun y hy => ?_,
    sub_sub]
  have h := hT _ (hN x) _ (hN y) hy
  simp only [stateDegree]
  omega

namespace Diagram

/-- The mask of the ends of the empty rectangles without `X` from a state. -/
def totalMask (G : Diagram n) (x : Equiv.Perm (Fin n)) : ℕ :=
  xorSum (List.finRange n) fun a => xorSum (List.finRange n) fun b =>
    if a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (x a) (x b) (x i)) ∧
        (∀ i, ¬(InArc a b i ∧ InArc (x a) (x b) (G.X i))) then
      2 ^ permRank (x * Equiv.swap a b) else 0

/-- **The differential from its table**, the degrees being the Maslov grading. -/
theorem totalOp_eq_gradedTableOp (G : Diagram n)
    (hinj : Function.Injective (permRank : Equiv.Perm (Fin n) → ℕ))
    (hμ : ∀ x, G.maslov x = stateDegree μ x) {TD : List ℕ}
    (hD : ∀ x, G.totalMask x = TD.getD (permRank x) 0) :
    G.totalOp 0 = gradedTableOp μ 1 TD := by
  refine Finsupp.lhom_ext fun x p => ?_
  rw [totalOp_single, gradedTableOp_single, ← hD, totalMask, maskVec_xorSum, map_list_sum,
    List.map_map, ← Fin.sum_univ_def]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Function.comp_apply]
  rw [maskVec_xorSum, map_list_sum, List.map_map, ← Fin.sum_univ_def]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Function.comp_apply]
  rw [maskVec_ite, maskVec_two_pow _ hinj]
  have hiff : rectVec G.X x a b = 0 ↔ ∀ i, ¬(InArc a b i ∧ InArc (x a) (x b) (G.X i)) := by
    simp only [funext_iff, rectVec, Pi.zero_apply]
    exact forall_congr' fun i => by split_ifs with h <;> simp [h]
  simp only [hiff]
  split_ifs with h
  · rw [gradedLift_single]
    congr 2
    have hm := G.maslov_eq_of_emptyAt h.1 h.2.1
    rw [hμ, hμ] at hm
    omega
  · rw [map_zero]

/-- A homotopy from `v` to a map killing boundaries, checked at `v = 1`, bounds the torsion. -/
theorem mem_range_of_tables (G : Diagram n) (N : ℕ) (TD Th TP : List ℕ)
    (hinj : Function.Injective (permRank : Equiv.Perm (Fin n) → ℕ))
    (hN : ∀ x : Equiv.Perm (Fin n), permRank x < N)
    (hcard : Fintype.card (Equiv.Perm (Fin n)) = N)
    (hμ : ∀ x, G.maslov x = stateDegree μ x)
    (hD : ∀ x, G.totalMask x = TD.getD (permRank x) 0)
    (gD : IsGradedTable μ N 1 TD) (gh : IsGradedTable μ N 1 Th) (gP : IsGradedTable μ N 2 TP)
    (H1 : ∀ r < N, 2 ^ r =
      applyTable N TD (Th.getD r 0) ^^^ applyTable N Th (TD.getD r 0) ^^^ TP.getD r 0)
    (H2 : ∀ r < N, applyTable N TP (TD.getD r 0) = 0)
    {z : States n} (hz : G.totalOp 0 z = 0) {T : ℕ}
    (hT : (Polynomial.X : Polynomial (ZMod 2)) ^ T • z ∈ LinearMap.range (G.totalOp 0)) :
    (Polynomial.X : Polynomial (ZMod 2)) • z ∈ LinearMap.range (G.totalOp 0) := by
  have hDop := totalOp_eq_gradedTableOp μ G hinj hμ hD
  have e1 : ∀ w, (Polynomial.X : Polynomial (ZMod 2)) • w =
      G.totalOp 0 (gradedTableOp μ 1 Th w) + gradedTableOp μ 1 Th (G.totalOp 0 w) +
        gradedTableOp μ 2 TP w := by
    intro w
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [smul_add, ha, hb, map_add]; abel
    | single x p =>
      rw [show (Finsupp.single x p : States n) = p • Finsupp.single x 1 by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one], smul_comm]
      simp only [map_smul, ← smul_add]
      congr 1
      rw [hDop, gradedTableOp_comp_single μ hinj hN hcard gh gD,
        gradedTableOp_comp_single μ hinj hN hcard gD gh, gradedTableOp_single, one_smul,
        one_add_one_eq_two, ← map_add, ← maskVec_xor, ← map_add, ← maskVec_xor,
        ← H1 _ (hN x), maskVec_two_pow _ hinj, gradedLift_two]
  have e2 : ∀ w, gradedTableOp μ 2 TP (G.totalOp 0 w) = 0 := by
    intro w
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, add_zero]
    | single x p =>
      rw [show (Finsupp.single x p : States n) = p • Finsupp.single x 1 by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]]
      simp only [map_smul]
      rw [hDop, gradedTableOp_comp_single μ hinj hN hcard gD gP, H2 _ (hN x), maskVec_zero,
        map_zero, smul_zero]
  obtain ⟨w, hw⟩ := hT
  have hPz : gradedTableOp μ 2 TP z = 0 := by
    have h := e2 w
    rw [hw, map_smul] at h
    exact (smul_eq_zero.1 h).resolve_left (pow_ne_zero _ Polynomial.X_ne_zero)
  refine ⟨gradedTableOp μ 1 Th z, ?_⟩
  rw [e1 z, hz, map_zero, hPz, add_zero, add_zero]

/-- **The bound from a homotopy.**  If `v` carries to boundaries every cycle of the model that a
power of `v` carries to one, it kills every class of collapsed homology killed by a power. -/
theorem collapsedVar_eq_zero_of_homotopy {l : ℕ} (G : Diagram (l + 1))
    (h : ∀ (z : States (l + 1)) (T : ℕ), G.totalOp 0 z = 0 →
      (Polynomial.X : Polynomial (ZMod 2)) ^ T • z ∈ LinearMap.range (G.totalOp 0) →
      (Polynomial.X : Polynomial (ZMod 2)) • z ∈ LinearMap.range (G.totalOp 0))
    (ξ : G.collapsedHomology id) (T : ℕ) (hT : (G.collapsedVar id ^ T) ξ = 0) :
    G.collapsedVar id ξ = 0 := by
  have hrel : ∀ {z w : Gens (l + 1)}, z - w ∈ collapseRel id ↔
      statesMap (l + 1) z = statesMap (l + 1) w := fun {z w} => by
    rw [← ker_statesMap, LinearMap.mem_ker, map_sub, sub_eq_zero]
  have hind : ∀ N : ℕ, IsInduced G id G id
      ((mulVar (ZMod 2) (Equiv.Perm (Fin (l + 1))) 0) ^ N) (G.collapsedVar id ^ N) := fun N => by
    induction N with
    | zero => exact isInduced_id
    | succ N ih =>
      rw [pow_succ', pow_succ']
      exact (G.isInduced_collapsedVar id).comp ih
  have hmap : ∀ (N : ℕ) z,
      statesMap (l + 1) (((mulVar (ZMod 2) (Equiv.Perm (Fin (l + 1))) 0) ^ N) z) =
        (Polynomial.X : Polynomial (ZMod 2)) ^ N • statesMap (l + 1) z := fun N => by
    induction N with
    | zero => simp
    | succ N ih =>
      intro z
      rw [pow_succ', Module.End.mul_apply, statesMap_mulVar, ih, smul_smul, ← pow_succ']
  obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hcyc : G.totalOp 0 (statesMap (l + 1) z) = 0 := by
    have h := (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.mem_ker.1 hy)
    rw [← ker_statesMap, LinearMap.mem_ker, G.statesMap_countOp] at h
    exact h
  obtain ⟨hzT, heT⟩ := hind T z hy
  rw [heT, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hT
  obtain ⟨u, hu⟩ := hT
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  have hu' := hrel.1 ((Submodule.Quotient.eq _).1 hu)
  rw [G.statesMap_countOp, hmap] at hu'
  obtain ⟨a, ha⟩ := h _ T hcyc ⟨_, hu'⟩
  obtain ⟨a, rfl⟩ := statesMap_surjective a
  obtain ⟨hz1, he1⟩ := G.isInduced_collapsedVar id z hy
  rw [he1, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  exact ⟨Submodule.Quotient.mk a, (Submodule.Quotient.eq _).2 (hrel.2 (by
    rw [G.statesMap_countOp, ha, statesMap_mulVar]))⟩

end Diagram

end Grid
