/-
The universal R-matrix of quantum `sl₂` on all of `O_int`, and its inverse.
-/
import Canon.Lemmas.QuantumGroup.KMatrix.SourceExists
import Canon.Lemmas.QuantumGroup.KMatrix.SourceValues
import Canon.Lemmas.QuantumGroup.KMatrix.NaturalModule
import Canon.Lemmas.QuantumGroup.QuasiRFamily.RankOne
import Canon.Lemmas.QuantumGroup.KBinomial
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.LinearAlgebra.Vandermonde

/-!
# The R-matrix of quantum `sl₂` in every pair of objects

For `sl₂`, `q = s ^ 2`, an element `Θ κ⁻¹` sends `v ⊗ w`, of weights `x` and `y`, to
`s ^ (-x y) ∑ c_n(q) F ^ n v ⊗ E ^ n w`, and its inverse sends it to
`∑ c_n(q⁻¹) s ^ ((x - 2 n) (y + 2 n)) F ^ n v ⊗ E ^ n w`.

## Main results

* `FurtherTheory.OIntRankOne.hasStandardForm_apply`: the values of `Θ κ⁻¹`.
* `FurtherTheory.OIntRankOne.hasStandardForm_apply_bar`: the values of the inverse.
* `FurtherTheory.OIntRankOne.hasStandardForm_doublet_left`: the `L`-operator of a doublet.
* `FurtherTheory.OIntRankOne.ne_sum_map`: an operator with the values `t ^ (m l)` on the tensors
  of highest vectors, `t` not a root of unity, is no finite sum of tensors of elements of `𝒰`.
-/

universe u

open scoped TensorProduct

open Finset QuantumGroup QuantumGroup.OIntRep

namespace FurtherTheory.OIntRankOne

section Scalars

variable {k : Type*} [Field k] {v : kˣ}

/-- The coefficient `c_n(v)` of `F ^ n ⊗ E ^ n` in the quasi-R-matrix of quantum `sl₂`. -/
noncomputable abbrev coeff (v : kˣ) (n : ℕ) : k :=
  quasiRTermCoeff v n * ((qFactorial v n)⁻¹) ^ 2

/-- The coefficient in degree zero is `1`. -/
theorem coeff_zero : coeff v 0 = 1 := by simp [coeff]

/-- The coefficient in degree one is `-(v - v⁻¹)`. -/
theorem coeff_one : coeff v 1 = -((v : k) - ((v⁻¹ : kˣ) : k)) := by
  simp [coeff, quasiRTermCoeff_one]

/-- The recursion `c (n + 1) [n + 1] = -v ^ (-n) (v - v⁻¹) c n`. -/
theorem coeff_succ (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (n : ℕ) :
    coeff v (n + 1) * qInt v ((n : ℤ) + 1) =
      -(((v⁻¹ : kˣ) : k) ^ n * ((v : k) - ((v⁻¹ : kˣ) : k)) * coeff v n) := by
  have hd : (v : k) - ((v⁻¹ : kˣ) : k) ≠ 0 := fun h0 => hv 2 two_ne_zero (by
    have h := Units.ext (sub_eq_zero.1 h0)
    rw [pow_two]
    nth_rewrite 2 [h]
    exact mul_inv_cancel v)
  have hmul : ((v : k) - ((v⁻¹ : kˣ) : k)) * qInt v ((n : ℤ) + 1) =
      (v : k) ^ (n + 1) - ((v⁻¹ : kˣ) : k) ^ (n + 1) := by
    rw [sub_inv_mul_qInt, zpow_neg, ← inv_zpow, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by simp,
      zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  have hf := KBinomial.qFactorial_ne_zero hv n
  have hn : qInt v ((n : ℤ) + 1) ≠ 0 := KBinomial.qInt_ne_zero hv (by omega)
  simp only [coeff, quasiRTermCoeff_succ, qFactorial_succ, ← hmul]
  field_simp

/-- `∑_(a + b = n) c_a(v) c_b(v⁻¹) = 0` for `n ≠ 0`: the quasi-R-matrix times its conjugate. -/
theorem sum_coeff_mul_coeff_inv (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (n : ℕ) :
    ∑ p ∈ antidiagonal n, coeff v p.1 * coeff v⁻¹ p.2 = if n = 0 then 1 else 0 := by
  have hv' : ∀ n : ℕ, n ≠ 0 → v⁻¹ ^ n ≠ 1 := fun n hn h => hv n hn (by
    rwa [inv_pow, inv_eq_one] at h)
  induction n with
  | zero => simp [coeff_zero]
  | succ n ih =>
    rw [if_neg (Nat.succ_ne_zero n)]
    refine (mul_eq_zero.1 ?_).resolve_left
      (KBinomial.qInt_ne_zero hv (n := ((n + 1 : ℕ) : ℤ)) (by omega))
    rw [mul_sum, sum_congr rfl (g := fun p =>
      ((v⁻¹ : kˣ) : k) ^ p.2 * qInt v (p.1 : ℤ) * (coeff v p.1 * coeff v⁻¹ p.2) +
        (v : k) ^ p.1 * qInt v (p.2 : ℤ) * (coeff v p.1 * coeff v⁻¹ p.2)) fun p hp => ?_]
    · rw [sum_add_distrib, Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ']
      simp only [Nat.cast_zero, qInt_zero, mul_zero, zero_mul, zero_add, Nat.cast_add,
        Nat.cast_one]
      rw [← sum_add_distrib, sum_congr rfl (g := fun p => ((v : k) ^ n - ((v⁻¹ : kˣ) : k) ^ n) *
          ((v : k) - ((v⁻¹ : kˣ) : k)) * (coeff v p.1 * coeff v⁻¹ p.2)) fun p hp => ?_,
        ← mul_sum, ih]
      · rcases eq_or_ne n 0 with rfl | hn
        · simp
        · simp [hn]
      · rw [← HasAntidiagonal.mem_antidiagonal.1 hp, pow_add, pow_add]
        have h := coeff_succ hv' p.2
        rw [qInt_inv, inv_inv] at h
        linear_combination (((v⁻¹ : kˣ) : k) ^ p.2 * coeff v⁻¹ p.2) * coeff_succ hv p.1 +
          ((v : k) ^ p.1 * coeff v p.1) * h
    · rw [show ((n + 1 : ℕ) : ℤ) = (p.1 : ℤ) + p.2 by
        exact_mod_cast (HasAntidiagonal.mem_antidiagonal.1 hp).symm, qInt_add', zpow_neg,
        ← inv_zpow, zpow_natCast,
        zpow_natCast, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
      ring

end Scalars

variable {k : Type u} [Field k] [CharZero k] {s : kˣ}
  [hfin : Fact Sl2Braiding.datum.IsFiniteType]
  [hq : Fact (∀ n : ℕ, n ≠ 0 → (s ^ Sl2Braiding.datum.index) ^ n ≠ 1)]


variable {M N : OIntRep Sl2Braiding.datum (s ^ Sl2Braiding.datum.index)}

omit [CharZero k] in
/-- `E` raises the weight by `2`. -/
theorem E_pow_mem {y : Unit → ℤ} {w : N.V} (hw : w ∈ N.weightPiece y) (n : ℕ) :
    (N.ρ (Uq.E k _ (RootDatum.rootLattice Sl2Braiding.datum) ()) ^ n) w ∈
        N.weightPiece fun _ => y () + 2 * n := by
  induction n with
  | zero => simpa using hw
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    convert rho_mem_weightPiece N (Uq.E_mem_gradedPart k _ _ ()) ih using 2
    funext i
    rw [Pi.add_apply, toWeight_root]
    simp [CartanDatum.simpleRoot, CartanDatum.rankOne]
    ring

omit [CharZero k] in
/-- `F` lowers the weight by `2`. -/
theorem F_pow_mem {x : Unit → ℤ} {v : M.V} (hv : v ∈ M.weightPiece x) (n : ℕ) :
    (M.ρ (Uq.F k _ (RootDatum.rootLattice Sl2Braiding.datum) ()) ^ n) v ∈
        M.weightPiece fun _ => x () - 2 * n := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    convert rho_mem_weightPiece M (Uq.F_mem_gradedPart k _ _ ()) ih using 2
    funext i
    simp [CartanDatum.toWeight, CartanDatum.simpleRoot, CartanDatum.rankOne]
    ring

omit [CharZero k] in
/-- The values of `Θ κ⁻¹` on a pair of weight vectors, `B` any bound with `E ^ B w = 0`. -/
theorem hasStandardForm_apply {R : completionTwo Sl2Braiding.datum (s ^
    Sl2Braiding.datum.index)}
    (hR : HasStandardForm R) {x y : Unit → ℤ} {v : M.V} {w : N.V} (hv : v ∈ M.weightPiece x)
    (hw : w ∈ N.weightPiece y) (B : ℕ) (hB : (N.ρ (Uq.E k _ (RootDatum.rootLattice
        Sl2Braiding.datum) ()) ^ B) w = 0) :
    R.1 M N (v ⊗ₜ[k] w) = ((s ^ (-(x () * y ())) : kˣ) : k) •
      ∑ n ∈ range B, coeff (s ^ Sl2Braiding.datum.index) n •
        ((M.ρ (Uq.F k _ (RootDatum.rootLattice Sl2Braiding.datum) ()) ^ n) v
            ⊗ₜ[k] (N.ρ (Uq.E k _ (RootDatum.rootLattice Sl2Braiding.datum) ()) ^
                n) w) := by
  have hd : Sl2Braiding.datum.d default = 1 := rfl
  obtain ⟨θ, hθ, hval⟩ := hR
  have hne : (((s ^ Sl2Braiding.datum.index) : kˣ) : k) - (((s ^
      Sl2Braiding.datum.index)⁻¹ : kˣ) : k) ≠ 0 := fun h0 => hq.out 2
          two_ne_zero (by
    have h := Units.ext (sub_eq_zero.1 h0)
    rw [pow_two]
    nth_rewrite 2 [h]
    exact mul_inv_cancel _)
  have hfam := Uq.isQuasiRMatrix_rankOneFamily_quasiRTermCoeff (k := k) (q := (s ^
      Sl2Braiding.datum.index))
    (C := Sl2Braiding.datum) (by rw [hd, pow_one]; exact hne)
    (fun n => by rw [hd, pow_one]; exact KBinomial.qFactorial_ne_zero hq.out n)
  rw [(hval M N x y v hv w hw).2, Sl2Braiding.scaledWeightForm_datum,
    Uq.IsQuasiRMatrix.eq hfin.out hq.out hθ hfam, hd, pow_one]
  congr 1
  rw [finsum_eq_sum_of_support_subset _ (s := (range B).map
    ⟨fun n : ℕ => (Finsupp.single () (n : ℤ) : Unit →₀ ℤ),
      fun a b h => by simpa using DFunLike.congr_fun h ()⟩) ?_, sum_map]
  · refine sum_congr rfl fun n _ => ?_
    change tensorAct M N (Uq.rankOneFamily _ _ _ (Finsupp.single () (n : ℤ))) _ = _
    rw [Uq.rankOneFamily_of_eq _ (n := n) (by simp [show (default : Unit) = () from rfl]),
      map_smul, LinearMap.smul_apply, tensorAct_tmul, map_pow, map_pow]
  · intro ν hν
    rcases lt_or_ge (ν default) 0 with h0 | h0
    · refine absurd ?_ hν
      change tensorAct M N (Uq.rankOneFamily _ _ _ ν) _ = 0
      rw [Uq.rankOneFamily_of_neg _ h0, map_zero, LinearMap.zero_apply]
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
    simp only [coe_map, Set.mem_image, mem_coe, mem_range]
    refine ⟨n, ?_, by rw [Uq.eq_single_default ν, hn]; rfl⟩
    by_contra hle
    apply hν
    change tensorAct M N (Uq.rankOneFamily _ _ _ ν) _ = 0
    rw [Uq.rankOneFamily_of_eq _ hn, map_smul, LinearMap.smul_apply, tensorAct_tmul, map_pow,
      map_pow, show n = (n - B) + B by omega, pow_add (N.ρ _), Module.End.mul_apply, hB,
      map_zero, TensorProduct.tmul_zero, smul_zero]

omit [CharZero k] in
/-- `Θ κ⁻¹` carries `∑ c_n(q⁻¹) s ^ ((x - 2 n) (y + 2 n)) F ^ n v ⊗ E ^ n w` to `v ⊗ w`: the
inverse is `κ Θ̄`. -/
theorem hasStandardForm_apply_bar {R : completionTwo Sl2Braiding.datum (s ^
    Sl2Braiding.datum.index)}
    (hR : HasStandardForm R) {x y : Unit → ℤ} {v : M.V} {w : N.V} (hv : v ∈ M.weightPiece x)
    (hw : w ∈ N.weightPiece y) (B : ℕ) (hB : (N.ρ (Uq.E k _ (RootDatum.rootLattice
        Sl2Braiding.datum) ()) ^ B) w = 0) :
    R.1 M N (∑ n ∈ range B, (coeff (s ^ Sl2Braiding.datum.index)⁻¹ n * ((s ^ ((x
        () - 2 * n) * (y () + 2 * n)) : kˣ) : k)) •
        ((M.ρ (Uq.F k _ (RootDatum.rootLattice Sl2Braiding.datum) ()) ^ n) v
            ⊗ₜ[k] (N.ρ (Uq.E k _ (RootDatum.rootLattice Sl2Braiding.datum) ()) ^
                n) w)) = v ⊗ₜ[k] w := by
  set f := M.ρ (Uq.F k _ (RootDatum.rootLattice Sl2Braiding.datum) ()) with hf
  set e := N.ρ (Uq.E k _ (RootDatum.rootLattice Sl2Braiding.datum) ()) with he
  let T : ℕ → M.V ⊗[k] N.V := fun n => (f ^ n) v ⊗ₜ[k] (e ^ n) w
  have hT : ∀ n, B ≤ n → T n = 0 := fun n hn => by
    change (f ^ n) v ⊗ₜ[k] (e ^ n) w = 0
    rw [show n = (n - B) + B by omega, pow_add e, Module.End.mul_apply, hB, map_zero,
      TensorProduct.tmul_zero]
  have happ : ∀ n, R.1 M N (T n) = ((s ^ (-((x () - 2 * n) * (y () + 2 * n))) : kˣ) : k) •
      ∑ i ∈ range B, coeff (s ^ Sl2Braiding.datum.index) i • T (i + n) := fun n
          => by
    have hB' : (e ^ B) ((e ^ n) w) = 0 := by
      rw [← Module.End.mul_apply, ← pow_add, add_comm, pow_add, Module.End.mul_apply, hB, map_zero]
    refine (hasStandardForm_apply hR (F_pow_mem hv n) (E_pow_mem hw n) B hB').trans ?_
    simp only [T, hf, he, pow_add, Module.End.mul_apply]
  rw [map_sum, sum_congr rfl (g := fun n => ∑ i ∈ range B,
      (coeff (s ^ Sl2Braiding.datum.index) i * coeff (s ^ Sl2Braiding.datum.index)⁻¹ n) •
        T (i + n)) fun n _ => ?_]
  · rw [sum_comm, ← sum_product' (f := fun i n => (coeff (s ^ Sl2Braiding.datum.index) i *
          coeff (s ^ Sl2Braiding.datum.index)⁻¹ n) • T (i + n)),
      ← sum_filter_of_ne (p := fun p : ℕ × ℕ => p.1 + p.2 < B) fun p _ hp => ?_,
      ← sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2) (t := range B)
        fun p hp => mem_range.2 (mem_filter.1 hp).2]
    · rw [sum_congr rfl (g := fun m => (∑ p ∈ antidiagonal m,
          coeff (s ^ Sl2Braiding.datum.index) p.1 * coeff (s ^
              Sl2Braiding.datum.index)⁻¹ p.2) • T m) fun m hm => ?_]
      · simp only [sum_coeff_mul_coeff_inv hq.out, ite_smul, one_smul, zero_smul]
        rcases B.eq_zero_or_pos with rfl | hB0
        · rw [pow_zero, Module.End.one_apply] at hB
          simp [hB]
        · rw [sum_ite_eq' (range B) 0 T, if_pos (mem_range.2 hB0)]
          simp [T]
      · rw [sum_smul]
        refine sum_congr ?_ fun p hp => by rw [HasAntidiagonal.mem_antidiagonal.1 hp]
        ext p
        have := mem_range.1 hm
        simp only [mem_filter, mem_product, mem_range, HasAntidiagonal.mem_antidiagonal]
        omega
    · by_contra hle
      exact hp (by rw [hT _ (not_lt.1 hle), smul_zero])
  · rw [map_smul, happ, smul_smul, mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel,
      zpow_zero, Units.val_one, mul_one, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [smul_smul, mul_comm]

omit [CharZero k] in
/-- On a doublet `v`, `w = F v` times any `u`, `Θ κ⁻¹` is `s ^ (-y) (v ⊗ u + (q⁻¹ - q) w ⊗ E u)`,
`y` the weight of `u`. -/
theorem hasStandardForm_doublet_left
    {R : completionTwo Sl2Braiding.datum (s ^ Sl2Braiding.datum.index)} (hR : HasStandardForm R)
    {v w : M.V} (hv : v ∈ M.weightPiece fun _ => 1)
    (hFv : M.ρ (Uq.F k _ (RootDatum.rootLattice Sl2Braiding.datum) ()) v = w)
    (hFw : M.ρ (Uq.F k _ (RootDatum.rootLattice Sl2Braiding.datum) ()) w = 0)
    {y : ℤ} {u : N.V} (hu : u ∈ N.weightPiece fun _ => y) :
    R.1 M N (v ⊗ₜ[k] u) = ((s ^ (-y) : kˣ) : k) • (v ⊗ₜ[k] u +
      (((s ^ (-2 : ℤ) : kˣ) : k) - ((s ^ (2 : ℤ) : kˣ) : k)) • (w ⊗ₜ[k]
        N.ρ (Uq.E k _ (RootDatum.rootLattice Sl2Braiding.datum) ()) u)) := by
  obtain ⟨B, hB⟩ := N.nilpotent_E () u
  rw [hasStandardForm_apply hR
    hv hu (B + 2) (by rw [add_comm, pow_add, Module.End.mul_apply, hB, map_zero]), one_mul]
  congr 1
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero fun n _ => ?_]
  · simp only [zero_add, pow_one, pow_zero, Module.End.one_apply, hFv,
      coeff_zero, coeff_one, one_smul,
      Sl2Braiding.index_datum]
    rw [add_comm, neg_sub, zpow_neg]
  · rw [pow_succ (M.ρ _), pow_succ (M.ρ _), Module.End.mul_apply, Module.End.mul_apply, hFv, hFw,
      map_zero, TensorProduct.zero_tmul, smul_zero]

omit [CharZero k] in
/-- Tensor powers of a doublet give, for every `m`, a highest vector of weight `m` with a
functional that is `1` on it. -/
theorem exists_highest (hs : ∀ m : ℕ, m ≠ 0 → s ^ m ≠ 1) (m : ℕ) :
    ∃ (P : OIntRep Sl2Braiding.datum (s ^ Sl2Braiding.datum.index)) (p : P.V) (φ : P.V →ₗ[k] k),
      φ p = 1 ∧ (p ∈ P.weightPiece fun _ => (m : ℤ)) ∧ P.ρ (Uq.E k _ (RootDatum.rootLattice
          Sl2Braiding.datum) ()) p = 0 := by
  induction m with
  | zero =>
    refine ⟨unit, (1 : k), LinearMap.id, rfl, mem_weightPiece.2 fun μ => ?_, ?_⟩
    · change Uq.counit k _ (RootDatum.rootLattice Sl2Braiding.datum) (Uq.K k _ _
        μ) • (1 : k) = _
      rw [Uq.counit_K]
      rw [Sl2Braiding.weight_datum]
      simp
      exact (one_smul k (1 : k)).symm
    · change Uq.counit k _ (RootDatum.rootLattice Sl2Braiding.datum) (Uq.E k _ _
        ()) • (1 : k) = 0
      rw [Uq.counit_E, zero_smul]
  | succ m ih =>
    obtain ⟨P, p, φ, hφ, hp, hE⟩ := ih
    obtain ⟨D, v, w, -, hvv, -, hv, -, -, -, hEv, -⟩ := exists_naturalModule hs
    obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_ne_zero k
      (show v ≠ 0 from fun h => hvv (by rw [h, TensorProduct.zero_tmul]))
    refine ⟨D.tensor P, v ⊗ₜ[k] p,
      (TensorProduct.lid k k).toLinearMap ∘ₗ TensorProduct.map ((ψ v)⁻¹ • ψ) φ, ?_, ?_, ?_⟩
    · change TensorProduct.lid k k (((ψ v)⁻¹ • ψ) v ⊗ₜ[k] φ p) = 1
      simp [hφ, hψ]
    · have hw : (fun _ : Unit => ((m + 1 : ℕ) : ℤ)) = (fun _ => 1) + fun _ => (m : ℤ) := by
        funext i
        simp [add_comm]
      rw [hw]
      exact tmul_mem_weightSpace hv hp
    · change tensorRho D.ρ P.ρ _ (v ⊗ₜ[k] p) = 0
      rw [tensorRho_apply, Uq.comulOp_E, map_add, map_add, LinearMap.add_apply]
      simp [Module.endTensorEndAlgHom_apply, hEv, hE]

omit [CharZero k] in
/-- An operator that is `t ^ (m l)` on the tensors of highest vectors of weights `m` and `l`, `t`
not a root of unity, is no finite sum of tensors of elements of `𝒰`: as `m`, `l` vary, these
scalars form Vandermonde matrices of every rank. -/
theorem ne_sum_map (hs : ∀ m : ℕ, m ≠ 0 → s ^ m ≠ 1) {t : kˣ}
    (ht : ∀ m : ℕ, m ≠ 0 → t ^ m ≠ 1)
    (R : completionTwo Sl2Braiding.datum (s ^ Sl2Braiding.datum.index))
    (hR : ∀ (M N : OIntRep Sl2Braiding.datum (s ^ Sl2Braiding.datum.index)) (m l : ℕ) (v : M.V)
      (w : N.V),
      v ∈ M.weightPiece (fun _ => (m : ℤ)) → w ∈ N.weightPiece (fun _ => (l : ℤ)) →
        N.ρ (Uq.E k _ (RootDatum.rootLattice Sl2Braiding.datum) ()) w = 0 → R.1
            M N (v ⊗ₜ[k] w) = ((t : k) ^ (m * l)) • (v ⊗ₜ[k] w))
    (n : ℕ) (f g : Fin n → completion Sl2Braiding.datum (s ^
        Sl2Braiding.datum.index)) :
    ¬ ∀ M N, R.1 M N = ∑ i, TensorProduct.map ((f i).1 M) ((g i).1 N) := by
  intro h
  choose P p φ hφ hp hE using fun j : Fin (n + 1) => exists_highest hs (j : ℕ)
  let A : Matrix (Fin (n + 1)) (Fin n) k := fun a i => φ a ((f i).1 (P a) (p a))
  obtain ⟨c, hc, a, ha⟩ : ∃ c : Fin (n + 1) → k,
      (∀ i, ∑ a, c a * A a i = 0) ∧ ∃ a, c a ≠ 0 := by
    have hdep : ¬ LinearIndependent k A := fun hli => by
      have := hli.fintype_card_le_finrank
      simp at this
    obtain ⟨c, hc, hne⟩ := Fintype.not_linearIndependent_iff.1 hdep
    exact ⟨c, fun i => by simpa using congrFun hc i, hne⟩
  refine ha (congrFun (Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero
    (f := fun a : Fin (n + 1) => (t : k) ^ (a : ℕ)) ?_ fun b => ?_) a)
  · intro a b hab
    have hu : t ^ (a : ℕ) = t ^ (b : ℕ) := Units.ext (by simpa using hab)
    refine Fin.ext ?_
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · refine ht ((b : ℕ) - a) (by omega) (mul_left_cancel (a := t ^ (a : ℕ)) ?_)
      rw [← pow_add, mul_one, show (a : ℕ) + ((b : ℕ) - a) = b by omega, hu]
    · refine ht ((a : ℕ) - b) (by omega) (mul_left_cancel (a := t ^ (b : ℕ)) ?_)
      rw [← pow_add, mul_one, show (b : ℕ) + ((a : ℕ) - b) = a by omega, hu]
  · have key : ∀ a : Fin (n + 1), ((t : k) ^ (a : ℕ)) ^ (b : ℕ) =
        ∑ i, A a i * φ b ((g i).1 (P b) (p b)) := fun a => by
      have h1 := congrArg (TensorProduct.lid k k ∘ TensorProduct.map (φ a) (φ b))
        ((hR (P a) (P b) a b (p a) (p b) (hp a) (hp b) (hE b)).symm.trans
          (LinearMap.congr_fun (h (P a) (P b)) _))
      simpa [map_sum, hφ, ← pow_mul, A] using h1
    rw [sum_congr rfl fun a _ => by
      rw [← pow_mul, mul_comm (b : ℕ), pow_mul, key a, mul_sum], sum_comm]
    exact sum_eq_zero fun i _ => by
      simp only [← mul_assoc, ← sum_mul, hc i, zero_mul]

end FurtherTheory.OIntRankOne
