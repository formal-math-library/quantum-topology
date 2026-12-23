/-
The values of a universal K-matrix on a doublet of quantum `sl₂`.
-/
import Canon.Lemmas.QuantumGroup.KMatrix.DoubletRMatrix
import Canon.Lemmas.QuantumGroup.KMatrix.LegExchange
import Canon.QuantumGroup.OIntBraiding
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Universal K-matrices on doublets

An element `K` of the completion `𝒰` of `U_q(𝔤)` with the coproduct
`K_{M ⊗ N} = (K_M ⊗ 1) c_{N,M} (K_N ⊗ 1) c_{M,N}`.

* `FurtherTheory.apply_of_invariant`: if `K` is invertible, it is `1` on the trivial representation.
* `FurtherTheory.doublet_cases`: the solutions for the doublet of quantum `sl₂`, `q = s²`, are the
  scalars with square `s⁻⁶` and the matrices that exchange the two weights up to a term in the
  highest one, with the product `-s⁻²` of the two corners.
-/

universe u

open scoped TensorProduct

namespace FurtherTheory

open QuantumGroup QuantumGroup.OIntRep

/-- Let `c` be the braiding of a doublet `v`, `w` of quantum `sl₂`.  An operator `K` of the doublet
for which `(K ⊗ 1) c (K ⊗ 1) c` fixes the invariant tensor `v ⊗ w - s² w ⊗ v` is a scalar with
square `s⁻⁶`, or it carries `w` to a multiple `z v` and `v` to `x v + y w` with `y z = -s⁻²`. -/
theorem doublet_cases {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (b : Module.Basis (Fin 2) k V) {s : k} (hs : s ^ 4 ≠ 1) (hs0 : s ≠ 0)
    {c : Module.End k (V ⊗[k] V)} (hvv : c (b 0 ⊗ₜ b 0) = s⁻¹ • (b 0 ⊗ₜ b 0))
    (hvw : c (b 0 ⊗ₜ b 1) = s • (b 1 ⊗ₜ b 0))
    (hwv : c (b 1 ⊗ₜ b 0) = s • (b 0 ⊗ₜ b 1) + (s⁻¹ - s ^ 3) • (b 1 ⊗ₜ b 0))
    (hww : c (b 1 ⊗ₜ b 1) = s⁻¹ • (b 1 ⊗ₜ b 1)) {K : Module.End k V}
    (hK : K.rTensor V (c (K.rTensor V (c (b 0 ⊗ₜ b 1 - s ^ 2 • (b 1 ⊗ₜ b 0))))) =
      b 0 ⊗ₜ b 1 - s ^ 2 • (b 1 ⊗ₜ b 0)) :
    (∃ a : k, a ^ 2 * s ^ 6 = 1 ∧ K (b 0) = a • b 0 ∧ K (b 1) = a • b 1) ∨
      ∃ x y z : k, y * z * s ^ 2 = -1 ∧ K (b 0) = x • b 0 + y • b 1 ∧ K (b 1) = z • b 0 := by
  obtain ⟨x, y, hv⟩ : ∃ x y : k, K (b 0) = x • b 0 + y • b 1 :=
    ⟨_, _, by rw [← Fin.sum_univ_two (fun i => b.repr (K (b 0)) i • b i), b.sum_repr]⟩
  obtain ⟨z, t, hw⟩ : ∃ z t : k, K (b 1) = z • b 0 + t • b 1 :=
    ⟨_, _, by rw [← Fin.sum_univ_two (fun i => b.repr (K (b 1)) i • b i), b.sum_repr]⟩
  have h : ∀ i j, LinearMap.mul' k k (TensorProduct.map (b.coord i) (b.coord j)
      (K.rTensor V (c (K.rTensor V (c (b 0 ⊗ₜ b 1 - s ^ 2 • (b 1 ⊗ₜ b 0))))))) =
      LinearMap.mul' k k (TensorProduct.map (b.coord i) (b.coord j)
        (b 0 ⊗ₜ b 1 - s ^ 2 • (b 1 ⊗ₜ b 0))) := fun i j => by rw [hK]
  simp only [map_sub, map_add, map_smul, hvw, hwv, hvv, hww, LinearMap.rTensor_tmul, hv, hw,
    TensorProduct.add_tmul, ← TensorProduct.smul_tmul', TensorProduct.map_tmul,
    LinearMap.mul'_apply, Module.Basis.coord_apply, Module.Basis.repr_self, smul_eq_mul] at h
  have h00 := h 0 0
  have h01 := h 0 1
  have h10 := h 1 0
  have h11 := h 1 1
  simp at h00 h01 h10 h11
  have hs4 : (1 - s ^ 4) ≠ 0 := sub_ne_zero.2 hs.symm
  have htz : t * z = 0 := (mul_eq_zero.1 (by
    linear_combination (norm := (field_simp; ring)) h00 :
      (1 - s ^ 4) * s ^ 4 * (t * z) = 0)).resolve_left (mul_ne_zero hs4 (pow_ne_zero _ hs0))
  have hty : t * y = 0 := (mul_eq_zero.1 (by
    linear_combination (norm := (field_simp; ring)) -h11 :
      (1 - s ^ 4) * s ^ 2 * (t * y) = 0)).resolve_left (mul_ne_zero hs4 (pow_ne_zero _ hs0))
  by_cases ht : t = 0
  · subst ht
    refine Or.inr ⟨x, y, z, ?_, hv, by rw [hw, zero_smul, add_zero]⟩
    linear_combination (norm := (field_simp; ring)) -h01
  obtain rfl := (mul_eq_zero.1 htz).resolve_left ht
  obtain rfl := (mul_eq_zero.1 hty).resolve_left ht
  have h1 : s ^ 6 * (t * x) = 1 := by linear_combination (norm := (field_simp; ring)) h01
  have h2 : t ^ 2 * s ^ 6 = 1 := mul_left_cancel₀ hs4 (by
    linear_combination (norm := (field_simp; ring)) s ^ 2 * h10 + h1)
  have h3 : x = t := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 6 hs0) ht) (by
    linear_combination h1 - h2)
  exact Or.inl ⟨t, h2, by rw [hv, h3, zero_smul, add_zero], by rw [hw, zero_smul, zero_add]⟩

section Unit

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  [CharZero k] {s : kˣ} [Fact C.IsFiniteType] [Fact (∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)]

omit [CharZero k] in
/-- A natural operator is a scalar on the trivial representation, and acts by it on every invariant
vector. -/
theorem exists_apply_of_invariant (K : completion C (s ^ C.index)) : ∃ a : k,
    (∀ e : (unit : OIntRep C (s ^ C.index)).V, K.1 unit e = a • e) ∧
      ∀ (M : OIntRep C (s ^ C.index)) (m : M.V), (∀ i, M.ρ (Uq.E k _ _ i) m = 0) →
        (∀ i, M.ρ (Uq.F k _ _ i) m = 0) → m ∈ M.weightPiece 0 → K.1 M m = a • m := by
  obtain ⟨a, ha⟩ : ∃ a : k, K.1 unit (1 : k) = a := ⟨_, rfl⟩
  refine ⟨a, fun e => ?_, fun M m hE hF hm => ?_⟩
  · have h := (K.1 (unit : OIntRep C (s ^ C.index))).map_smul (show k from e) (1 : k)
    refine Eq.trans (congrArg (K.1 unit) (mul_one (show k from e)).symm) (h.trans ?_)
    refine (congrArg (fun r : k => (show k from e) * r) ha).trans ?_
    exact mul_comm _ _
  have hf : Hopf.IsRepHom (unit : OIntRep C (s ^ C.index)).ρ M.ρ
      (LinearMap.toSpanSingleton k M.V m : k →ₗ[k] M.V) := fun u => by
    refine LinearMap.ext fun r : k => ?_
    change (Uq.counit k _ (RootDatum.rootLattice C) u * r) • m = M.ρ u (r • m)
    rw [map_smul, mul_comm, mul_smul]
    congr 1
    induction u using Uq.induction_on with
    | algebraMap r => simp [Module.algebraMap_end_apply]
    | E i => simp [hE]
    | F i => simp [hF]
    | K μ => rw [mem_weightPiece.1 hm]; simp
    | add x y hx hy => rw [map_add, add_smul, hx, hy, map_add, LinearMap.add_apply]
    | mul x y hx hy =>
      rw [map_mul, map_mul, Module.End.mul_apply, ← hy, map_smul, ← hx, smul_smul, mul_comm]
  have h := LinearMap.congr_fun (K.2 unit M _ hf) (1 : k)
  exact ((congrArg (fun r : k => r • m) ha).symm.trans
    (h.trans (congrArg (K.1 M) (one_smul k m)))).symm

/-- An invertible element of `𝒰` with the coproduct law of a universal K-matrix fixes every
invariant vector. -/
theorem apply_of_invariant {K : completion C (s ^ C.index)} (hK : IsUnit K)
    (hΔ : ∀ e f : (unit : OIntRep C (s ^ C.index)).V, K.1 (unit.tensor unit) (e ⊗ₜ[k] f) =
      (K.1 unit).rTensor _ (braiding unit unit ((K.1 unit).rTensor _
        (braiding unit unit (e ⊗ₜ[k] f)))))
    {M : OIntRep C (s ^ C.index)} {m : M.V} (hE : ∀ i, M.ρ (Uq.E k _ _ i) m = 0)
    (hF : ∀ i, M.ρ (Uq.F k _ _ i) m = 0) (hm : m ∈ M.weightPiece 0) : K.1 M m = m := by
  obtain ⟨a, ha, ha'⟩ := exists_apply_of_invariant K
  suffices h : a = 1 by rw [ha' M m hE hF hm, h, one_smul]
  obtain ⟨e, he0, hEe, hFe, he⟩ : ∃ e : (unit : OIntRep C (s ^ C.index)).V, e ⊗ₜ[k] e ≠ 0 ∧
      (∀ i, unit.ρ (Uq.E k _ _ i) e = 0) ∧ (∀ i, unit.ρ (Uq.F k _ _ i) e = 0) ∧
      e ∈ unit.weightPiece 0 := by
    refine ⟨(1 : k), fun h => one_ne_zero (α := k) ?_, fun i => ?_, fun i => ?_, fun μ => ?_⟩
    · exact (mul_one (1 : k)).symm.trans ((TensorProduct.lid_tmul (1 : k) (1 : k)).symm.trans
        ((congrArg (TensorProduct.lid k k) h).trans (map_zero (TensorProduct.lid k k))))
    · change Uq.counit k _ (RootDatum.rootLattice C) (Uq.E k _ _ i) • (1 : k) = 0
      simp
    · change Uq.counit k _ (RootDatum.rootLattice C) (Uq.F k _ _ i) • (1 : k) = 0
      simp
    · change Uq.counit k _ (RootDatum.rootLattice C) (Uq.K k _ _ μ) • (1 : k) =
        (((s ^ C.index) ^ C.weight 0 μ : kˣ) : k) • (1 : k)
      simp
  have hc : braiding unit unit (e ⊗ₜ[k] e) = e ⊗ₜ[k] e := by
    have h1 : C.scaledWeightForm 0 0 = 0 := by simp [CartanDatum.scaledWeightForm]
    rw [braiding_eq_exchange, exchange, LinearMap.comp_apply,
      (isKasselRMatrix_kasselRMatrix C s).isBasicRMatrix.apply_tmul_of_highest he hEe he, h1,
      neg_zero, zpow_zero, Units.val_one, one_smul]
    exact TensorProduct.comm_tmul ..
  have hK1 : (K.1 (unit : OIntRep C (s ^ C.index))).rTensor unit.V (e ⊗ₜ[k] e) =
      a • (e ⊗ₜ[k] e) := by
    rw [LinearMap.rTensor_tmul, ha, TensorProduct.smul_tmul']
  have h := hΔ e e
  rw [hc, hK1, map_smul, map_smul, hc, hK1] at h
  have h2 := ha' (unit.tensor unit) (e ⊗ₜ[k] e)
    (fun i => (tensorRho_E_tmul unit unit i e e).trans (by
      rw [hEe, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
      rfl))
    (fun i => (tensorRho_F_tmul unit unit i e e).trans (by
      rw [hFe, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
      rfl))
    (by
      have h := tmul_mem_weightSpace he he
      rwa [add_zero] at h)
  have ha0 : a ≠ 0 := fun h0 => by
    obtain ⟨u, rfl⟩ := hK
    have h := LinearMap.congr_fun (congrFun (congrArg Subtype.val u.inv_mul) unit) e
    change (u⁻¹).1.1 unit (u.1.1 unit e) = e at h
    rw [ha, h0, zero_smul, map_zero] at h
    exact he0 (by rw [← h, TensorProduct.zero_tmul])
  have h3 : (a * a - a) • (e ⊗ₜ[k] e) = 0 := by
    rw [sub_smul, mul_smul, sub_eq_zero]
    exact h.symm.trans h2
  exact mul_left_cancel₀ ha0 ((sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right he0)).trans
    (mul_one a).symm)

end Unit

/-- The square of `q = s²` is not `1`. -/
theorem inv_sq_ne_sq {k : Type*} [Field k] {s : kˣ}
    [hs : Fact (∀ n : ℕ, n ≠ 0 → (s ^ Sl2Braiding.datum.index) ^ n ≠ 1)] :
    ((s : k) ^ 2)⁻¹ ≠ (s : k) ^ 2 := fun h => by
  refine hs.out 2 two_ne_zero (Units.ext ?_)
  rw [Sl2Braiding.index_datum, zpow_ofNat, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
    pow_two, Units.val_one]
  exact (congrArg (· * (s : k) ^ 2) h).symm.trans (inv_mul_cancel₀ (pow_ne_zero 2 s.ne_zero))

section SlTwo

variable {k : Type u} [Field k] {s : kˣ} [Fact Sl2Braiding.datum.IsFiniteType]
  [Fact (∀ n : ℕ, n ≠ 0 → (s ^ Sl2Braiding.datum.index) ^ n ≠ 1)]

/-- A basis `v`, `w` of an object of `O_int` of quantum `sl₂` that makes it a doublet: `v` and `w`
have the weights `1` and `-1`, `F v = w`, `E w = v`, `E v = 0` and `F w = 0`. -/
structure IsDoublet {M : OIntRep Sl2Braiding.datum (s ^ Sl2Braiding.datum.index)}
    (b : Module.Basis (Fin 2) k M.V) : Prop where
  /-- The weight of the highest vector. -/
  mem_one : b 0 ∈ M.weightPiece fun _ => 1
  /-- The weight of the lowest vector. -/
  mem_neg_one : b 1 ∈ M.weightPiece fun _ => -1
  /-- The first vector is highest. -/
  E_zero : M.ρ (Uq.E k _ _ ()) (b 0) = 0
  /-- `F` lowers the first vector to the second. -/
  F_zero : M.ρ (Uq.F k _ _ ()) (b 0) = b 1
  /-- `E` raises the second vector to the first. -/
  E_one : M.ρ (Uq.E k _ _ ()) (b 1) = b 0
  /-- The second vector is lowest. -/
  F_one : M.ρ (Uq.F k _ _ ()) (b 1) = 0

/-- Quantum `sl₂` has a doublet. -/
theorem exists_isDoublet (hs : ∀ m : ℕ, m ≠ 0 → s ^ m ≠ 1) :
    ∃ (M : OIntRep Sl2Braiding.datum (s ^ Sl2Braiding.datum.index))
      (b : Module.Basis (Fin 2) k M.V), IsDoublet b := by
  obtain ⟨M, v, w, -, hvv, -, hv, hw, hFv, hEw, hEv, hFw, hspan⟩ := exists_naturalModule hs
  have hv0 : v ≠ 0 := fun h0 => hvv (by rw [h0, TensorProduct.zero_tmul])
  have hli : LinearIndependent k ![v, w] := by
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have h := congrArg (M.ρ (Uq.E k _ _ ())) hab
    rw [map_add, map_smul, map_smul, hEw, hEv, smul_zero, zero_add, map_zero] at h
    have hb := (smul_eq_zero.1 h).resolve_right hv0
    rw [hb, zero_smul, add_zero] at hab
    exact ⟨(smul_eq_zero.1 hab).resolve_right hv0, hb⟩
  have hsp : ⊤ ≤ Submodule.span k (Set.range ![v, w]) := fun z _ => by
    obtain ⟨a, b, rfl⟩ := hspan z
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have h0 : Module.Basis.mk hli hsp 0 = v := Module.Basis.mk_apply hli hsp 0
  have h1 : Module.Basis.mk hli hsp 1 = w := Module.Basis.mk_apply hli hsp 1
  exact ⟨M, Module.Basis.mk hli hsp, by rwa [h0], by rwa [h1], by rwa [h0], by rwa [h0, h1],
    by rwa [h1, h0], by rwa [h1]⟩

/-- The element `K⁻¹` on vectors of weight `-1`. -/
theorem rho_K_neg {M : OIntRep Sl2Braiding.datum (s ^ Sl2Braiding.datum.index)} {x : M.V}
    (hx : x ∈ M.weightPiece fun _ => -1) :
    M.ρ (Uq.K k _ _ (Finsupp.single () (-1))) x = (s : k) ^ 2 • x := by
  rw [mem_weightPiece.1 hx, Sl2Braiding.zpow_index, Sl2Braiding.weight_datum,
    Finsupp.single_eq_same, neg_one_mul, neg_neg, mul_one, zpow_ofNat, Units.val_pow_eq_pow_val]

/-- The torus on a doublet. -/
theorem IsDoublet.rho_K {M : OIntRep Sl2Braiding.datum (s ^ Sl2Braiding.datum.index)}
    {b : Module.Basis (Fin 2) k M.V} (hb : IsDoublet b) :
    M.ρ (Uq.K k _ _ (Finsupp.single () 1)) (b 0) = (s : k) ^ 2 • b 0 ∧
      M.ρ (Uq.K k _ _ (Finsupp.single () (-1))) (b 0) = ((s : k) ^ 2)⁻¹ • b 0 ∧
        M.ρ (Uq.K k _ _ (Finsupp.single () (-1))) (b 1) = (s : k) ^ 2 • b 1 ∧
          M.ρ (Uq.K k _ _ (Finsupp.single () 1)) (b 1) = ((s : k) ^ 2)⁻¹ • b 1 := by
  refine ⟨?_, ?_, rho_K_neg hb.mem_neg_one, ?_⟩
  · rw [mem_weightPiece.1 hb.mem_one, Sl2Braiding.zpow_index, Sl2Braiding.weight_datum,
      Finsupp.single_eq_same, mul_one, mul_one, zpow_ofNat, Units.val_pow_eq_pow_val]
  · rw [mem_weightPiece.1 hb.mem_one, Sl2Braiding.zpow_index, Sl2Braiding.weight_datum,
      Finsupp.single_eq_same, one_mul, mul_neg_one, zpow_neg, zpow_ofNat,
      Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
  · rw [mem_weightPiece.1 hb.mem_neg_one, Sl2Braiding.zpow_index, Sl2Braiding.weight_datum,
      Finsupp.single_eq_same, mul_one, mul_neg_one, zpow_neg, zpow_ofNat,
      Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]

variable [CharZero k]

/-- The braiding of a doublet with itself. -/
theorem IsDoublet.braiding_apply {M : OIntRep Sl2Braiding.datum (s ^ Sl2Braiding.datum.index)}
    {b : Module.Basis (Fin 2) k M.V} (hb : IsDoublet b) :
    braiding M M (b 0 ⊗ₜ b 0) = (s : k)⁻¹ • (b 0 ⊗ₜ b 0) ∧
      braiding M M (b 0 ⊗ₜ b 1) = (s : k) • (b 1 ⊗ₜ b 0) ∧
      braiding M M (b 1 ⊗ₜ b 0) =
        (s : k) • (b 0 ⊗ₜ b 1) + ((s : k)⁻¹ - (s : k) ^ 3) • (b 1 ⊗ₜ b 0) ∧
      braiding M M (b 1 ⊗ₜ b 1) = (s : k)⁻¹ • (b 1 ⊗ₜ b 1) := by
  have hR := (isKasselRMatrix_kasselRMatrix Sl2Braiding.datum s).isBasicRMatrix
  obtain ⟨hvv, hvw, hwv⟩ := hR.apply_doublets (a := (1 : k)) (b := (1 : k)) hb.mem_one hb.E_zero
    hb.mem_one hb.mem_neg_one (hb.F_zero.trans (one_smul k _).symm)
    (hb.F_zero.trans (one_smul k _).symm)
  have hww := hR.apply_tmul_of_lowest hb.mem_neg_one hb.mem_neg_one fun _ => hb.F_one
  rw [one_smul, one_mul, one_mul] at hwv
  have hc : ∀ x, braiding M M x = TensorProduct.comm k M.V M.V
      ((kasselRMatrix Sl2Braiding.datum s).1 M M x) := fun x => by
    rw [braiding_eq_exchange]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hc, hvv, map_smul, TensorProduct.comm_tmul]
    simp
  · rw [hc, hvw, map_smul, TensorProduct.comm_tmul]
  · rw [hc, hwv]
    simp [zpow_ofNat]
  · rw [hc, hww, map_smul, TensorProduct.comm_tmul, Sl2Braiding.scaledWeightForm_datum]
    simp

/-- **The values of a universal K-matrix on a doublet** of quantum `sl₂`, `q = s²`, with basis `v`,
`w = F v`: a scalar with square `s⁻⁶`, or `w ↦ z v` and `v ↦ x v + y w` with `y z = -s⁻²`. -/
theorem apply_doublet {K : completion Sl2Braiding.datum (s ^ Sl2Braiding.datum.index)}
    (hK : IsUnit K)
    (hΔ : ∀ M N : OIntRep Sl2Braiding.datum (s ^ Sl2Braiding.datum.index),
      (K.1 (M.tensor N) : M.V ⊗[k] N.V →ₗ[k] M.V ⊗[k] N.V) =
        (K.1 M).rTensor N.V ∘ₗ braiding N M ∘ₗ (K.1 N).rTensor M.V ∘ₗ braiding M N)
    {M : OIntRep Sl2Braiding.datum (s ^ Sl2Braiding.datum.index)} {b : Module.Basis (Fin 2) k M.V}
    (hb : IsDoublet b) :
    (∃ a : k, a ^ 2 * (s : k) ^ 6 = 1 ∧ K.1 M (b 0) = a • b 0 ∧ K.1 M (b 1) = a • b 1) ∨
      ∃ x y z : k, y * z * (s : k) ^ 2 = -1 ∧ K.1 M (b 0) = x • b 0 + y • b 1 ∧
        K.1 M (b 1) = z • b 0 := by
  obtain ⟨hvv, hvw, hwv, hww⟩ := hb.braiding_apply
  refine doublet_cases b (s := (s : k)) (fun h => inv_sq_ne_sq (s := s)
    (inv_eq_of_mul_eq_one_right ((pow_add _ 2 2).symm.trans h))) s.ne_zero hvv hvw hwv hww ?_
  refine Eq.trans ?_ (apply_of_invariant hK (fun e f => ?_) (M := M.tensor M)
    (m := b 0 ⊗ₜ b 1 - (s : k) ^ 2 • (b 1 ⊗ₜ b 0)) (fun _ => ?_) (fun _ => ?_) ?_)
  · exact (LinearMap.congr_fun (hΔ M M) _).symm
  · exact LinearMap.congr_fun (hΔ unit unit) _
  · change tensorRho M.ρ M.ρ (Uq.E k _ _ ()) (b 0 ⊗ₜ b 1 - (s : k) ^ 2 • (b 1 ⊗ₜ b 0)) = 0
    rw [map_sub, map_smul, tensorRho_E_tmul, tensorRho_E_tmul, hb.E_zero, hb.E_one, hb.rho_K.1,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_add, add_zero,
      TensorProduct.smul_tmul', sub_self]
  · change tensorRho M.ρ M.ρ (Uq.F k _ _ ()) (b 0 ⊗ₜ b 1 - (s : k) ^ 2 • (b 1 ⊗ₜ b 0)) = 0
    rw [map_sub, map_smul, tensorRho_F_tmul, tensorRho_F_tmul, hb.F_zero, hb.F_one,
      hb.rho_K.2.2.1, TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_add, add_zero,
      TensorProduct.tmul_smul, sub_self]
  · have h1 := tmul_mem_weightSpace hb.mem_one hb.mem_neg_one
    have h2 := tmul_mem_weightSpace hb.mem_neg_one hb.mem_one
    rw [show ((fun _ => 1) + fun _ => -1 : Unit → ℤ) = 0 from
      funext fun _ => add_neg_cancel (1 : ℤ)] at h1
    rw [show ((fun _ => -1) + fun _ => 1 : Unit → ℤ) = 0 from
      funext fun _ => neg_add_cancel (1 : ℤ)] at h2
    exact sub_mem h1 (Submodule.smul_mem _ _ h2)

end SlTwo

end FurtherTheory
