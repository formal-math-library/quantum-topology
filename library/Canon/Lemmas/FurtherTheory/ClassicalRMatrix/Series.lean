/-
The values of an intertwiner below a highest weight vector are the series along a simple root.
-/
import Canon.Lemmas.QuantumGroup.HighestWeight.RootLattice
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.RMatrixSeries
import Canon.Lemmas.QuantumGroup.TensorAction
import Canon.Lemmas.QuantumGroup.WeightModule
import Canon.Lemmas.QuantumInvariant.WeightForm
import Canon.Lemmas.QuantumInvariant.WeightFormRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# An intertwiner one and two steps below a highest weight vector

A map `c : V ⊗ W → W ⊗ V` that commutes with the lowering operators and sends `u ⊗ w` to
`q ^ (z, y) w ⊗ u`, for a fixed vector `u` of weight `z` killed by every `E` and every `w` of
weight `y`, is the series of the universal R-matrix along `α i` at `F i u` and at `F i ^ 2 u`.

* `FurtherTheory.ClassicalRMatrix.apply_F_tmul`: one step.
* `FurtherTheory.ClassicalRMatrix.apply_F_sq_tmul`: two steps.
-/

open QuantumGroup

open scoped TensorProduct

namespace FurtherTheory.ClassicalRMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : CartanDatum ι}
variable {k : Type*} [Field k] {s : kˣ}
variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
  [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]

omit [Fintype ι] [DecidableEq ι] in
/-- The weight of a vector moved down by `F i`. -/
theorem F_smul_mem {Λ : CartanDatum ι} {q : kˣ} {M : Type*} [AddCommGroup M] [Module k M]
    [Module (Uq k q (RootDatum.rootLattice Λ)) M]
    [IsScalarTower k (Uq k q (RootDatum.rootLattice Λ)) M] {x : ι → ℤ} {v : M}
    (hv : v ∈ weightSpace q (RootDatum.rootLattice Λ) M (Λ.weight x)) (i : ι) :
    Uq.F k q (RootDatum.rootLattice Λ) i • v ∈
      weightSpace q (RootDatum.rootLattice Λ) M (Λ.weight (x - Λ.simpleRoot i)) := by
  rw [CartanDatum.weight_sub, ← LatticeDatum.rootLattice_pairing]
  exact F_smul_mem_weightSpace hv i

/-- The action of `K i` and of its inverse on a vector of weight `x`. -/
theorem K_single_smul {M : Type*} [AddCommGroup M] [Module k M]
    [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) M]
    [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) M] {x : ι → ℤ} {v : M}
    (hv : v ∈ weightSpace (s ^ C.index) (RootDatum.rootLattice C) M (C.weight x)) (i : ι) :
    Uq.K k (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1) • v =
        (((s ^ C.index) ^ C.d i : kˣ) : k) ^ x i • v ∧
      Uq.K k (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1) • v =
          (((s ^ C.index) ^ C.d i : kˣ) : k) ^ (-x i) • v := by
  refine ⟨?_, ?_⟩ <;>
  · rw [hv _]
    simp only [map_neg, CartanDatum.weight_single, one_mul, ← mul_neg, zpow_mul, zpow_natCast,
      Units.val_zpow_eq_zpow_val]

/-- `s ^ (D (d i m)) = q i ^ m`. -/
theorem val_zpow_index_mul (i : ι) (m : ℤ) :
    ((s ^ (C.index * ((C.d i : ℤ) * m)) : kˣ) : k) = (((s ^ C.index) ^ C.d i : kˣ) : k) ^ m := by
  simp only [zpow_mul, zpow_natCast, Units.val_zpow_eq_zpow_val]

/-- `E i` after `F i`. -/
theorem E_smul_F_smul {M : Type*} [AddCommGroup M] [Module k M]
    [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) M]
    [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) M] {x : ι → ℤ} {v : M}
    (hv : v ∈ weightSpace (s ^ C.index) (RootDatum.rootLattice C) M (C.weight x)) (i : ι) :
    Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i •
        Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i • v =
      Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i •
          Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i • v +
        (((((s ^ C.index) ^ C.d i : kˣ) : k) - (((s ^ C.index) ^ C.d i : kˣ) : k)⁻¹)⁻¹ *
          ((((s ^ C.index) ^ C.d i : kˣ) : k) ^ x i -
            (((s ^ C.index) ^ C.d i : kˣ) : k) ^ (-x i))) • v := by
  have h := congrArg (· • v) (Uq.E_mul_F_sub (k := k) (q := s ^ C.index)
    (R := RootDatum.rootLattice C) i)
  simp only [sub_smul, mul_smul, smul_assoc, LatticeDatum.rootLattice_root,
    (K_single_smul hv i).1, (K_single_smul hv i).2, Units.val_inv_eq_inv_val] at h
  rw [← sub_smul, smul_smul (((((s ^ C.index) ^ C.d i : kˣ) : k) -
      (((s ^ C.index) ^ C.d i : kˣ) : k)⁻¹)⁻¹)] at h
  exact (eq_add_of_sub_eq h).trans (add_comm _ _)

section Denominators

variable (hs : ∀ m : ℕ, m ≠ 0 → s ^ m ≠ 1) (hD : C.index ≠ 0)
include hs hD

/-- No positive power of `q i` is `1`. -/
theorem qi_pow_ne_one (i : ι) {m : ℕ} (hm : m ≠ 0) :
    (((s ^ C.index) ^ C.d i : kˣ) : k) ^ m ≠ 1 := by
  intro h
  have h1 : s ^ (C.index * ((C.d i : ℤ) * m)) = 1 :=
    Units.ext (by rw [val_zpow_index_mul, zpow_natCast, h, Units.val_one])
  have hne : C.index * ((C.d i : ℤ) * m) ≠ 0 :=
    mul_ne_zero hD (mul_ne_zero (by exact_mod_cast (C.d_pos i).ne') (by exact_mod_cast hm))
  refine hs _ (Int.natAbs_ne_zero.2 hne) ?_
  rcases Int.natAbs_eq (C.index * ((C.d i : ℤ) * m)) with e | e
  · rw [← zpow_natCast, ← e, h1]
  · rw [e, zpow_neg, inv_eq_one, zpow_natCast] at h1
    exact h1

/-- The denominators of the first two terms of the series are not zero. -/
theorem qi_denom_ne_zero (i : ι) :
    (((s ^ C.index) ^ C.d i : kˣ) : k) - (((s ^ C.index) ^ C.d i : kˣ) : k)⁻¹ ≠ 0 ∧
        (((s ^ C.index) ^ C.d i : kˣ) : k) + (((s ^ C.index) ^ C.d i : kˣ) : k)⁻¹ ≠ 0 ∧
            (((s ^ C.index) ^ C.d i : kˣ) : k) ^ 2 - 1 ≠ 0 := by
  have hp : (((s ^ C.index) ^ C.d i : kˣ) : k) ≠ 0 := Units.ne_zero _
  have h2 := qi_pow_ne_one hs hD i two_ne_zero
  have h4 := qi_pow_ne_one hs hD i four_ne_zero
  refine ⟨fun h => h2 ?_, fun h => h4 ?_, sub_ne_zero.2 h2⟩
  · field_simp at h
    linear_combination h
  · field_simp at h
    linear_combination ((((s ^ C.index) ^ C.d i : kˣ) : k) ^ 2 - 1) * h

end Denominators

variable {c : V ⊗[k] W →ₗ[k] W ⊗[k] V}
  (hF : ∀ i, c ∘ₗ tensorActF C s V W i = tensorActF C s W V i ∘ₗ c)
  {u : V} {z : ι → ℤ}
  (hu : u ∈ weightSpace (s ^ C.index) (RootDatum.rootLattice C) V (C.weight z))
  (hval : ∀ (y : ι → ℤ) (w : W),
    w ∈ weightSpace (s ^ C.index) (RootDatum.rootLattice C) W (C.weight y) →
    c (u ⊗ₜ[k] w) = ((s ^ C.scaledWeightForm z y : kˣ) : k) • w ⊗ₜ[k] u)
  (i : ι) {y : ι → ℤ} {w : W}
  (hw : w ∈ weightSpace (s ^ C.index) (RootDatum.rootLattice C) W (C.weight y))
include hF hu hval hw

/-- The image of `F i u ⊗ w`. -/
theorem apply_F_tmul_eq :
    c ((Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i • u) ⊗ₜ[k] w) =
      (((s ^ C.scaledWeightForm z y : kˣ) : k) * (((s ^ C.index) ^ C.d i : kˣ) : k) ^ (-y i)) • w
          ⊗ₜ[k] (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i • u) +
        (((s ^ C.scaledWeightForm z y : kˣ) : k) *
            (1 - (((s ^ C.index) ^ C.d i : kˣ) : k) ^ (-(2 * z i)))) •
          (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i • w) ⊗ₜ[k] u := by
  have hp : (((s ^ C.index) ^ C.d i : kˣ) : k) ≠ 0 := Units.ne_zero _
  have h := LinearMap.congr_fun (hF i) (u ⊗ₜ[k] w)
  simp only [LinearMap.comp_apply, tensorActF_tmul, map_add, hval y w hw, map_smul,
    (K_single_smul hu i).2, (K_single_smul hw i).2, ← TensorProduct.smul_tmul' (R' := k),
    hval _ _ (F_smul_mem hw i)] at h
  rw [eq_sub_of_add_eq h, sub_eq_add_neg y, CartanDatum.scaledWeightForm_add_right,
    CartanDatum.scaledWeightForm_neg_right, CartanDatum.scaledWeightForm_simpleRoot_right,
    ← mul_neg, ← mul_neg, zpow_add, Units.val_mul, val_zpow_index_mul]
  generalize ((s ^ C.scaledWeightForm z y : kˣ) : k) = Q
  generalize (((s ^ C.index) ^ C.d i : kˣ) : k) = p at hp ⊢
  rw [two_mul, neg_add, zpow_add₀ hp]
  module

variable (hs : ∀ m : ℕ, m ≠ 0 → s ^ m ≠ 1) (hD : C.index ≠ 0)
  (hE : ∀ i, Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i • u = 0)
include hs hD hE

/-- One step below `u` the image is the series. -/
theorem apply_F_tmul :
    c ((Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i • u) ⊗ₜ[k] w) = ∑ m ∈ Finset.range 2,
      rMatrixTerm C s i (z - C.simpleRoot i) y
          (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i • u) w m := by
  have hp : (((s ^ C.index) ^ C.d i : kˣ) : k) ≠ 0 := Units.ne_zero _
  obtain ⟨h1, -, h3⟩ := qi_denom_ne_zero hs hD i
  rw [apply_F_tmul_eq hF hu hval i hw, Finset.sum_range_succ, Finset.sum_range_one,
    rMatrixTerm_zero, rMatrixTerm]
  simp only [Nat.cast_one, one_smul, pow_one, qFactorial_one, E_smul_F_smul hu, hE, smul_zero,
    zero_add, TensorProduct.tmul_smul (R' := k), smul_smul, Units.val_inv_eq_inv_val,
    show (fun j => C.cartan j i) = C.simpleRoot i from rfl, neg_add_cancel_right, sub_eq_add_neg z,
    sub_eq_add_neg y, CartanDatum.scaledWeightForm_add_left,
    CartanDatum.scaledWeightForm_neg_left, CartanDatum.scaledWeightForm_simpleRoot_left,
    CartanDatum.scaledWeightForm_add_right, CartanDatum.scaledWeightForm_neg_right,
    CartanDatum.scaledWeightForm_simpleRoot_right, ← mul_neg, zpow_add, Units.val_mul,
    val_zpow_index_mul, Nat.sub_self, mul_zero, Nat.zero_div, pow_zero, one_mul, div_one]
  generalize ((s ^ C.scaledWeightForm z y : kˣ) : k) = Q
  generalize (((s ^ C.index) ^ C.d i : kˣ) : k) = p at hp h1 h3 ⊢
  simp only [two_mul, zpow_add₀ hp, zpow_neg]
  congr 2
  have ha : p ^ z i ≠ 0 := zpow_ne_zero _ hp
  have hb : p ^ y i ≠ 0 := zpow_ne_zero _ hp
  generalize p ^ z i = a, p ^ y i = b at ha hb ⊢
  field_simp

/-- Two steps below `u` the image is the series. -/
theorem apply_F_sq_tmul :
    c ((Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i •
          Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i • u) ⊗ₜ[k] w) =
      ∑ m ∈ Finset.range 3, rMatrixTerm C s i (z - C.simpleRoot i - C.simpleRoot i) y
        (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i •
          Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i • u) w m := by
  have hp : (((s ^ C.index) ^ C.d i : kˣ) : k) ≠ 0 := Units.ne_zero _
  obtain ⟨h1, h2, h3⟩ := qi_denom_ne_zero hs hD i
  have hdiag : C.simpleRoot i i = 2 := C.cartan_diag i
  have hu' := F_smul_mem hu i
  have h := LinearMap.congr_fun (hF i)
      ((Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i • u) ⊗ₜ[k] w)
  simp only [LinearMap.comp_apply, tensorActF_tmul, map_add, map_smul,
    (K_single_smul hu' i).2, (K_single_smul hw i).2, (K_single_smul (F_smul_mem hw i) i).2,
    ← TensorProduct.smul_tmul' (R' := k), apply_F_tmul_eq hF hu hval i hw,
    apply_F_tmul_eq hF hu hval i (F_smul_mem hw i)] at h
  rw [eq_sub_of_add_eq h]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, rMatrixTerm_zero,
    rMatrixTerm, rMatrixTerm]
  simp only [Nat.cast_one, Nat.cast_ofNat, one_smul, two_smul, pow_one,
    pow_two (Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i),
    pow_two (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i),
    mul_smul (Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i),
    mul_smul (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i),
    E_smul_F_smul hu', E_smul_F_smul hu,
    smul_comm (Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i) (_ : k),
    smul_comm (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i) (_ : k),
    hE, smul_zero, zero_add, ← add_smul, smul_smul (_ : k),
    TensorProduct.tmul_smul (R' := k), qFactorial_one, qFactorial_two, Units.val_inv_eq_inv_val,
    show (fun j => C.cartan j i) = C.simpleRoot i from rfl, sub_eq_add_neg z, sub_eq_add_neg y,
    sub_eq_add_neg (_ + _ : ι → ℤ), neg_add, Pi.add_apply, Pi.neg_apply, hdiag,
    CartanDatum.scaledWeightForm_add_left,
    CartanDatum.scaledWeightForm_neg_left, CartanDatum.scaledWeightForm_simpleRoot_left,
    CartanDatum.scaledWeightForm_add_right, CartanDatum.scaledWeightForm_neg_right,
    CartanDatum.scaledWeightForm_simpleRoot_right, ← mul_neg, zpow_add, Units.val_mul,
    val_zpow_index_mul]
  generalize ((s ^ C.scaledWeightForm z y : kˣ) : k) = Q
  generalize (((s ^ C.index) ^ C.d i : kˣ) : k) = p at hp h1 h2 h3 ⊢
  simp only [two_mul, zpow_add₀ hp, zpow_neg, inv_inv, Nat.sub_self, mul_zero, Nat.zero_div,
    pow_zero, pow_one, show (2 - 1 + (2 - 1)) / 2 = 1 from rfl]
  have ha : p ^ z i ≠ 0 := zpow_ne_zero _ hp
  have hb : p ^ y i ≠ 0 := zpow_ne_zero _ hp
  have h5 : p ^ 2 + 1 ≠ 0 := fun e => h2 (by field_simp; linear_combination e)
  generalize p ^ z i = a, p ^ y i = b at ha hb ⊢
  match_scalars <;> field_simp <;> ring

end FurtherTheory.ClassicalRMatrix
