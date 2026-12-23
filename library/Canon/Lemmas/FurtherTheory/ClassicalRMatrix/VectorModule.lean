/-
The vector representation as a module with weight vectors.
-/
import Canon.Lemmas.FurtherTheory.ClassicalRMatrix.VectorEntries
import Canon.Lemmas.QuantumGroup.HighestWeight.RootLattice
import Canon.Lemmas.QuantumGroup.WeightModule
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# A module that is the vector representation in a basis

For a module `V` with a basis `b` on which the quantum group acts by the matrices of the vector
representation, every `b a` is a weight vector, `E i` and `F i` send basis vectors to multiples of
basis vectors, the last one is the only highest weight vector up to scalars and generates `V`.

* `FurtherTheory.ClassicalRMatrix.eq_smul_of_mem_weightSpace`: a weight vector is a multiple of a
  basis vector.
* `FurtherTheory.ClassicalRMatrix.span_eq_top`: the last vector generates.
-/

open QuantumGroup Matrix

universe u v

namespace FurtherTheory.ClassicalRMatrix

variable {k : Type u} [Field k] {S : ClassicalSeries} {n : ℕ} {t : kˣ}
  {π : Uq k t (RootDatum.rootLattice (S.cartanDatum n)) →ₐ[k]
    Matrix (Fin (S.dim n)) (Fin (S.dim n)) k}
  {V : Type v} [AddCommGroup V] [Module k V]
  [Module (Uq k t (RootDatum.rootLattice (S.cartanDatum n))) V]
  [IsScalarTower k (Uq k t (RootDatum.rootLattice (S.cartanDatum n))) V]
  {b : Module.Basis (Fin (S.dim n)) k V}
  (hb : ∀ x a, x • b a = ∑ r, π x r a • b r)
  (hπ : S.IsVectorRepresentation n t π) (hn : S.minParam ≤ n)
include hb

omit [IsScalarTower k (Uq k t (RootDatum.rootLattice (S.cartanDatum n))) V] in
/-- The matrix of the action of an element. -/
theorem toMatrix_eq (x : Uq k t (RootDatum.rootLattice (S.cartanDatum n))) (f : V →ₗ[k] V)
    (hf : ∀ v, f v = x • v) : LinearMap.toMatrix b b f = π x := by
  ext r a
  rw [LinearMap.toMatrix_apply, hf, hb, b.repr_sum_self]

/-- The coefficients of a vector moved by an element. -/
theorem repr_smul (x : Uq k t (RootDatum.rootLattice (S.cartanDatum n))) (v : V)
    (r : Fin (S.dim n)) : b.repr (x • v) r = ∑ a, π x r a * b.repr v a := by
  have h := LinearMap.toMatrix_mulVec_repr b b (Algebra.lsmul k k V x) v
  rw [toMatrix_eq hb x _ fun _ => rfl] at h
  exact (congrFun h r).symm

include hπ

omit [IsScalarTower k (Uq k t (RootDatum.rootLattice (S.cartanDatum n))) V] in
/-- A basis vector is killed by `E i` when its column is zero. -/
theorem E_smul_basis_eq_zero {i : Fin (S.rank n)} {a : Fin (S.dim n)}
    (h : ∀ r, S.vectorE n t i r a = 0) :
    Uq.E k t (RootDatum.rootLattice (S.cartanDatum n)) i • b a = 0 := by
  rw [hb, (hπ i).2.1]
  simp [h]

include hn

/-- The basis vectors are weight vectors. -/
theorem basis_mem_weightSpace (a : Fin (S.dim n)) :
    b a ∈ weightSpace t (RootDatum.rootLattice (S.cartanDatum n)) V
      ((S.cartanDatum n).weight (coordinate S n a)) := by
  refine mem_weightSpace_rootLattice_iff.2 fun i => ?_
  rw [← LatticeDatum.rootLattice_root, hb, (hπ i).1, Finset.sum_eq_single a
    (fun r _ hr => by rw [Matrix.diagonal_apply_ne _ hr, zero_smul]) (by simp),
    Matrix.diagonal_apply_eq, LatticeDatum.weight_rootLattice_root, d_mul_coordinate hn]

omit [IsScalarTower k (Uq k t (RootDatum.rootLattice (S.cartanDatum n))) V] in
/-- `E i` sends a basis vector to the one basis vector at a nonzero entry. -/
theorem E_smul_basis {i : Fin (S.rank n)} {r a : Fin (S.dim n)}
    (h : S.vectorE n t i r a ≠ 0) :
    Uq.E k t (RootDatum.rootLattice (S.cartanDatum n)) i • b a = S.vectorE n t i r a • b r := by
  rw [hb, (hπ i).2.1]
  refine Finset.sum_eq_single r (fun r' _ hne => ?_) (by simp)
  by_contra h'
  refine hne (vectorWeight_injective hn fun l => ?_)
  have h'' : S.vectorE n t i r' a ≠ 0 := fun e => h' (by rw [e, zero_smul])
  rw [(vectorE_shift hn h'').2, (vectorE_shift hn h).2]

omit [IsScalarTower k (Uq k t (RootDatum.rootLattice (S.cartanDatum n))) V] in
/-- `F i` sends a basis vector back. -/
theorem F_smul_basis (ht : t ^ 4 ≠ 1) {i : Fin (S.rank n)} {r a : Fin (S.dim n)}
    (h : S.vectorE n t i r a ≠ 0) :
    Uq.F k t (RootDatum.rootLattice (S.cartanDatum n)) i • b r = S.vectorF n t i a r • b a := by
  rw [hb, (hπ i).2.2]
  refine Finset.sum_eq_single a (fun a' _ hne => ?_) (by simp)
  by_contra h'
  refine hne (vectorWeight_injective hn fun l => ?_)
  have h'' : S.vectorE n t i r a' ≠ 0 :=
    (vectorF_ne_zero_iff ht i a' r).1 fun e => h' (by rw [e, zero_smul])
  have := (vectorE_shift hn h'').2 l
  have := (vectorE_shift hn h).2 l
  omega

omit [IsScalarTower k (Uq k t (RootDatum.rootLattice (S.cartanDatum n))) V] in
/-- The last basis vector is killed by every `E i`. -/
theorem E_smul_last {top : Fin (S.dim n)} (htop : (top : ℕ) + 1 = S.dim n) (i : Fin (S.rank n)) :
    Uq.E k t (RootDatum.rootLattice (S.cartanDatum n)) i • b top = 0 := by
  refine E_smul_basis_eq_zero hb hπ fun r => ?_
  by_contra h
  have := Fin.lt_def.1 (vectorE_shift hn h).1
  have := r.isLt
  omega

/-- A weight vector that is not zero is a multiple of a basis vector of its weight. -/
theorem eq_smul_of_mem_weightSpace (ht : ∀ m : ℕ, m ≠ 0 → t ^ m ≠ 1) {x : Fin (S.rank n) → ℤ}
    {v : V} (hv : v ∈ weightSpace t (RootDatum.rootLattice (S.cartanDatum n)) V
      ((S.cartanDatum n).weight x)) (h0 : v ≠ 0) :
    ∃ (a : Fin (S.dim n)) (c : k), c ≠ 0 ∧ v = c • b a ∧ x = coordinate S n a := by
  have hcoord : ∀ a, b.repr v a ≠ 0 → coordinate S n a = x := fun a ha => by
    funext i
    have h := congrArg (fun w => b.repr w a) (hv (Finsupp.single i 1))
    simp only [repr_smul hb, map_smul, Finsupp.smul_apply, smul_eq_mul,
      CartanDatum.weight_single, one_mul] at h
    rw [← LatticeDatum.rootLattice_root, (hπ i).1, Finset.sum_eq_single a
      (fun r _ hr => by rw [Matrix.diagonal_apply_ne _ (Ne.symm hr), zero_mul]) (by simp),
      Matrix.diagonal_apply_eq, ← d_mul_coordinate hn] at h
    have e := mul_right_cancel₀ ha h
    rw [Units.val_inj] at e
    by_contra hne
    set z := ((S.cartanDatum n).d i : ℤ) * coordinate S n a i -
      ((S.cartanDatum n).d i : ℤ) * x i with hz
    have hz0 : z ≠ 0 := by
      rw [hz, ← mul_sub]
      exact mul_ne_zero (by exact_mod_cast ((S.cartanDatum n).d_pos i).ne') (sub_ne_zero.2 hne)
    have h1 : t ^ z = 1 := by rw [hz, zpow_sub, e, mul_inv_cancel]
    refine ht _ (Int.natAbs_ne_zero.2 hz0) ?_
    rcases Int.natAbs_eq z with e' | e'
    · rw [← zpow_natCast, ← e', h1]
    · rw [e', zpow_neg, inv_eq_one, zpow_natCast] at h1
      exact h1
  obtain ⟨a, ha⟩ : ∃ a, b.repr v a ≠ 0 := by
    by_contra! h
    exact h0 (b.repr.map_eq_zero_iff.1 (Finsupp.ext h))
  refine ⟨a, b.repr v a, ha, ?_, (hcoord a ha).symm⟩
  conv_lhs => rw [← b.sum_repr v]
  refine Finset.sum_eq_single a (fun r _ hr => ?_) (by simp)
  by_contra h
  exact hr (coordinate_injective hn ((hcoord r fun e => h (by rw [e, zero_smul])).trans
    (hcoord a ha).symm))

omit [IsScalarTower k (Uq k t (RootDatum.rootLattice (S.cartanDatum n))) V] in
/-- The highest weight vectors are the multiples of the last basis vector. -/
theorem index_eq_of_killed {a : Fin (S.dim n)}
    (h : ∀ i, Uq.E k t (RootDatum.rootLattice (S.cartanDatum n)) i • b a = 0) :
    (a : ℕ) + 1 = S.dim n := by
  have := a.isLt
  by_contra hne
  obtain ⟨i, r, hr⟩ := exists_vectorE_ne_zero hn t (a := a) (by omega)
  have e := h i
  rw [E_smul_basis hb hπ hn hr, smul_eq_zero, or_iff_right hr] at e
  exact b.ne_zero r e

/-- The last basis vector generates. -/
theorem span_eq_top (ht : t ^ 4 ≠ 1) {top : Fin (S.dim n)} (htop : (top : ℕ) + 1 = S.dim n) :
    Submodule.span (Uq k t (RootDatum.rootLattice (S.cartanDatum n))) {b top} = ⊤ := by
  set M := Submodule.span (Uq k t (RootDatum.rootLattice (S.cartanDatum n))) {b top} with hM
  have key : ∀ (m : ℕ) (a : Fin (S.dim n)), (a : ℕ) + m + 1 = S.dim n → b a ∈ M := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro a ha
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · obtain rfl : a = top := Fin.ext (by omega)
        exact Submodule.mem_span_singleton_self _
      obtain ⟨i, r, hr⟩ := exists_vectorE_ne_zero hn t (a := a) (by omega)
      have hlt := Fin.lt_def.1 (vectorE_shift hn hr).1
      have hrt := r.isLt
      have hmem := ih (m + a - r) (by omega) r (by omega)
      have e := M.smul_mem (Uq.F k t (RootDatum.rootLattice (S.cartanDatum n)) i) hmem
      rw [F_smul_basis hb hπ hn ht hr] at e
      have e' := M.smul_of_tower_mem (S.vectorF n t i a r)⁻¹ e
      rwa [inv_smul_smul₀ ((vectorF_ne_zero_iff ht i a r).2 hr)] at e'
  rw [eq_top_iff]
  intro v _
  rw [← b.sum_repr v]
  exact sum_mem fun a _ => M.smul_of_tower_mem _ (key (S.dim n - 1 - a) a (by omega))

/-- The weight spaces span. -/
theorem iSup_weightSpace_eq_top :
    (⨆ y : Fin (S.rank n) → ℤ, weightSpace t (RootDatum.rootLattice (S.cartanDatum n)) V
      ((S.cartanDatum n).weight y)) = ⊤ := by
  rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  exact Submodule.mem_iSup_of_mem (coordinate S n a) (basis_mem_weightSpace hb hπ hn a)

end FurtherTheory.ClassicalRMatrix
