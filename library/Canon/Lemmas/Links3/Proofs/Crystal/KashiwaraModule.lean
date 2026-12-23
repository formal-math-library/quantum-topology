/-
Kashiwara's operators on integrable modules in the two parts of the library.
-/
import Canon.Bridge.Proofs.QuantumGroup.Datum
import Canon.Bridge.Proofs.QuantumGroup.QNumber
import Canon.Crystal.KashiwaraModule
import Canon.Lemmas.Crystal.UqStringSum
import Canon.Lemmas.QuantumGroup.TypeOne
import Canon.Other.Proofs.QuantumGroup.Crystal.Basic
import Canon.QuantumGroup.RootLattice

/-!
# Kashiwara's operators on integrable modules in the two parts of the library

The generic quantum groups of the root lattice of a Cartan datum are presented by the same
generators `E_i`, `F_i` and `K_μ` in the two parts of the library. A linear isomorphism of an integrable
module over the one onto a module over the other that commutes with the generators `E_i`, `F_i`
and `K_i` also commutes with the Kashiwara operators.

## Main statements

* `Published3.Links.KashiwaraModule.map_kashiwaraF`,
  `Published3.Links.KashiwaraModule.map_kashiwaraE`
-/

noncomputable section

namespace Published3.Links.KashiwaraModule

open QuantumGroup

/-- The parameter `q` of `ℚ(q)`, as a unit. -/
abbrev q : (RatFunc ℚ)ˣ := Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero

variable {I : Type*} {C : CartanDatum I}

section Weight

variable {W : Type*} [AddCommGroup W] [Module (RatFunc ℚ) W]
  [Module (Uq (RatFunc ℚ) q (RootDatum.rootLattice C)) W]
  [IsScalarTower (RatFunc ℚ) (Uq (RatFunc ℚ) q (RootDatum.rootLattice C)) W]

/-- A vector on which every `K_i` acts as `q_i ^ x i` has the weight with coordinates `x`. -/
theorem mem_weightSpace_weight {x : I → ℤ} {v : W}
    (hv : ∀ i, Uq.K (RatFunc ℚ) q (RootDatum.rootLattice C)
        ((RootDatum.rootLattice C).root i) • v =
      (((q ^ C.d i) ^ x i : (RatFunc ℚ)ˣ) : RatFunc ℚ) • v) :
    v ∈ weightSpace q (RootDatum.rootLattice C) W (C.weight x) := by
  let S : AddSubgroup (I →₀ ℤ) :=
    { carrier := {μ | Uq.K (RatFunc ℚ) q (RootDatum.rootLattice C) μ • v =
        ((q ^ C.weight x μ : (RatFunc ℚ)ˣ) : RatFunc ℚ) • v}
      zero_mem' := by simp [Uq.K_zero]
      add_mem' := fun {a b} ha hb => by
        rw [Set.mem_ofPred_eq] at ha hb ⊢
        rw [← Uq.K_mul_K, mul_smul, hb, smul_comm, ha, smul_smul, ← Units.val_mul, ← zpow_add,
          map_add, add_comm]
      neg_mem' := fun {a} ha => by
        rw [Set.mem_ofPred_eq] at ha ⊢
        have h := congrArg
          (Uq.K (RatFunc ℚ) q (RootDatum.rootLattice C) (-a) • ·) ha
        simp only [← mul_smul, Uq.K_mul_K, neg_add_cancel, Uq.K_zero, one_smul] at h
        rw [smul_comm] at h
        conv_rhs => rw [h, smul_smul, ← Units.val_mul, ← zpow_add, map_neg, neg_add_cancel,
          zpow_zero, Units.val_one, one_smul] }
  have h : ∀ μ, μ ∈ S := fun μ => by
    induction μ using Finsupp.induction_linear with
    | zero => exact S.zero_mem
    | add a b ha hb => exact S.add_mem ha hb
    | single i m =>
      have hi : Finsupp.single i 1 ∈ S := by
        refine (hv i).trans ?_
        rw [CartanDatum.weight, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_smul,
          zpow_mul, zpow_natCast]
      have := S.zsmul_mem hi m
      rwa [Finsupp.smul_single, smul_eq_mul, mul_one] at this
  exact h

end Weight

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]
  [Module (Canon.QuantumGroup C.toOther.rootLattice Canon.qVar) V]
  [IsScalarTower (RatFunc ℚ) (Canon.QuantumGroup C.toOther.rootLattice Canon.qVar) V]

section Decomposition

open Canon.QuantumGroup Canon.StringDecomposition

variable (hV : IsIntegrable C.toOther Canon.qVar V) {i : I} {n l : ℕ} {u : V} (hn : n ≤ l)
  (hE : (E i : Canon.QuantumGroup C.toOther.rootLattice Canon.qVar) • u = 0)
  (hK : (Ki i : Canon.QuantumGroup C.toOther.rootLattice Canon.qVar) • u =
    ((Canon.qVar ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ l • u)
include hn hE hK

/-- A vector `u` with `E_i u = 0` and `K_i u = q_i ^ l u` is the top of a string of length at
least `n`, for `n ≤ l`. -/
theorem mem_stringTop :
    u ∈ stringTop (actionMap (D := C.toOther) V (E i)) (weightLine C.toOther V i) n :=
  Submodule.mem_iSup_of_mem (l : ℤ) (Submodule.mem_iSup_of_mem (by exact_mod_cast hn)
    ⟨hE, (mem_weightLine i).2 (hK.trans (by rw [zpow_natCast]; rfl))⟩)

/-- The string decomposition of a vector `F_i^(n) u`, for the top `u` of a string. -/
theorem stringEquiv_symm_dividedF_smul :
    (hV.stringEquiv i).symm
        ((dividedF i n : Canon.QuantumGroup C.toOther.rootLattice Canon.qVar) • u) =
      DirectSum.lof (RatFunc ℚ) ℕ
        (fun n => stringTop (actionMap (D := C.toOther) V (E i)) (weightLine C.toOther V i) n) n
        ⟨u, mem_stringTop hn hE hK⟩ := by
  rw [LinearEquiv.symm_apply_eq, IsIntegrable.stringEquiv, LinearEquiv.ofBijective_apply,
    DirectSum.toModule_lof]
  rfl

/-- The operator `f̃_i` takes `F_i^(n) u` to `F_i^(n+1) u`, for the top `u` of a string. -/
theorem kashiwaraF_dividedF_smul :
    hV.kashiwaraF i ((dividedF i n : Canon.QuantumGroup C.toOther.rootLattice Canon.qVar) • u) =
      (dividedF i (n + 1) : Canon.QuantumGroup C.toOther.rootLattice Canon.qVar) • u := by
  rw [IsIntegrable.kashiwaraF, LinearMap.comp_apply, LinearEquiv.coe_coe,
    stringEquiv_symm_dividedF_smul hV hn hE hK, DirectSum.toModule_lof]
  rfl

/-- The operator `ẽ_i` takes `F_i^(n) u` to `F_i^(n-1) u`, for the top `u` of a string, and to
zero if `n = 0`. -/
theorem kashiwaraE_dividedF_smul :
    hV.kashiwaraE i ((dividedF i n : Canon.QuantumGroup C.toOther.rootLattice Canon.qVar) • u) =
      if n = 0 then 0
      else (dividedF i (n - 1) : Canon.QuantumGroup C.toOther.rootLattice Canon.qVar) • u := by
  rw [IsIntegrable.kashiwaraE, LinearMap.comp_apply, LinearEquiv.coe_coe,
    stringEquiv_symm_dividedF_smul hV hn hE hK, DirectSum.toModule_lof]
  split <;> rfl

end Decomposition

variable {W : Type*} [AddCommGroup W] [Module (RatFunc ℚ) W]
  [Module (Uq (RatFunc ℚ) q (RootDatum.rootLattice C)) W]
  (φ : V ≃ₗ[RatFunc ℚ] W)

section Nilpotent

omit [IsScalarTower (RatFunc ℚ) (Canon.QuantumGroup C.toOther.rootLattice Canon.qVar) V]

/-- An isomorphism that commutes with an element of each quantum group commutes with its powers. -/
theorem map_pow_smul {a : Canon.QuantumGroup C.toOther.rootLattice Canon.qVar}
    {b : Uq (RatFunc ℚ) q (RootDatum.rootLattice C)} (h : ∀ v, φ (a • v) = b • φ v)
    (n : ℕ) (v : V) : φ (a ^ n • v) = b ^ n • φ v := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_smul, one_smul]
  | succ n ih => rw [pow_succ', pow_succ', mul_smul, mul_smul, h, ih]

/-- An element that is locally nilpotent on a module is so on an isomorphic one. -/
theorem exists_pow_smul_eq_zero {a : Canon.QuantumGroup C.toOther.rootLattice Canon.qVar}
    {b : Uq (RatFunc ℚ) q (RootDatum.rootLattice C)} (h : ∀ v, φ (a • v) = b • φ v)
    (ha : ∀ v : V, ∃ n : ℕ, a ^ n • v = 0) (w : W) : ∃ n : ℕ, b ^ n • w = 0 := by
  obtain ⟨n, hn⟩ := ha (φ.symm w)
  exact ⟨n, by rw [← φ.apply_symm_apply w, ← map_pow_smul φ h, hn, map_zero]⟩

end Nilpotent

/-- An isomorphism that commutes with `F_i` commutes with its divided powers. -/
theorem map_dividedF_smul {i : I}
    (hF : ∀ v, φ ((Canon.QuantumGroup.F i :
        Canon.QuantumGroup C.toOther.rootLattice Canon.qVar) • v) =
      Uq.F (RatFunc ℚ) q (RootDatum.rootLattice C) i • φ v) (n : ℕ) (v : V) :
    φ ((Canon.QuantumGroup.dividedF i n :
        Canon.QuantumGroup C.toOther.rootLattice Canon.qVar) • v) =
      (qFactorial (q ^ C.d i) n)⁻¹ •
        Uq.F (RatFunc ℚ) q (RootDatum.rootLattice C) i ^ n • φ v := by
  rw [Canon.QuantumGroup.dividedF, smul_assoc, map_smul, map_pow_smul φ hF, otherQFactorial_eq]
  rfl

variable [IsScalarTower (RatFunc ℚ) (Uq (RatFunc ℚ) q (RootDatum.rootLattice C)) W]
  (hE : ∀ i v, φ ((Canon.QuantumGroup.E i :
      Canon.QuantumGroup C.toOther.rootLattice Canon.qVar) • v) =
    Uq.E (RatFunc ℚ) q (RootDatum.rootLattice C) i • φ v)
  (hF : ∀ i v, φ ((Canon.QuantumGroup.F i :
      Canon.QuantumGroup C.toOther.rootLattice Canon.qVar) • v) =
    Uq.F (RatFunc ℚ) q (RootDatum.rootLattice C) i • φ v)
  (hK : ∀ i v, φ ((Canon.QuantumGroup.Ki i :
      Canon.QuantumGroup C.toOther.rootLattice Canon.qVar) • v) =
    Uq.K (RatFunc ℚ) q (RootDatum.rootLattice C)
      ((RootDatum.rootLattice C).root i) • φ v)
  (hV : Canon.QuantumGroup.IsIntegrable C.toOther Canon.qVar V)

include hK hV in
/-- A module isomorphic to an integrable module is of type 1. -/
theorem isTypeOne : IsTypeOne q (RootDatum.rootLattice C) W := by
  refine (isTypeOne_iff_iSup _ _ _).2 (Submodule.eq_top_iff'.2 fun w => ?_)
  have h : ∀ v ∈ ⨆ x, Canon.QuantumGroup.weightSpace C.toOther Canon.qVar V x, φ v ∈
      ⨆ (wt : (I →₀ ℤ) →+ ℤ) (_ : ∀ i, (C.d i : ℤ) ∣ wt ((RootDatum.rootLattice C).root i)),
        weightSpace q (RootDatum.rootLattice C) W wt := fun v hv => by
    induction hv using Submodule.iSup_induction' with
    | mem x v hv =>
      refine Submodule.mem_iSup_of_mem (C.weight x) (Submodule.mem_iSup_of_mem (fun i => ?_) ?_)
      · exact ⟨x i, by
          rw [show (RootDatum.rootLattice C).root i = Finsupp.single i 1 from rfl,
            CartanDatum.weight, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_smul]⟩
      · exact mem_weightSpace_weight fun i => by
          rw [← hK, Canon.QuantumGroup.mem_weightSpace.1 hv i, map_smul]
          rfl
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  rw [← φ.apply_symm_apply w]
  exact h _ (hV.1.symm ▸ Submodule.mem_top)

include hE hF hK

/-- Let `φ` be a linear isomorphism of an integrable module over the quantum group of the one
library onto a module over that of the other, which commutes with the generators `E_i`, `F_i` and
`K_i`. Then `φ` takes the Kashiwara operator `f̃_i` to the Kashiwara operator `f̃_i`. -/
theorem map_kashiwaraF (i : I) (v : V) :
    φ (hV.kashiwaraF i v) = Uq.kashiwaraF q (RootDatum.rootLattice C) W i (φ v) := by
  have h : φ.toLinearMap ∘ₗ hV.kashiwaraF i ∘ₗ φ.symm.toLinearMap =
      Uq.kashiwaraF q (RootDatum.rootLattice C) W i := by
    refine Uq.eq_kashiwaraF_of_strings i (fun m hm h => hm ?_) (isTypeOne φ hK hV)
      (exists_pow_smul_eq_zero φ (hE i) fun v => (hV.2 i v).1)
      (exists_pow_smul_eq_zero φ (hF i) fun v => (hV.2 i v).2) _ fun n l u hn hEu hKu => ?_
    · exact Canon.qi_zpow_injective C.toOther i (h.trans (zpow_zero _).symm)
    · obtain ⟨u, rfl⟩ := φ.surjective u
      rw [← map_dividedF_smul φ (hF i), ← map_dividedF_smul φ (hF i), ← kashiwaraF_dividedF_smul hV
        hn (φ.injective ((hE i u).trans (hEu.trans (map_zero φ).symm)))
        (φ.injective ((hK i u).trans (hKu.trans (map_smul φ _ u).symm)))]
      simp
  rw [← h]
  simp

/-- Let `φ` be a linear isomorphism of an integrable module over the quantum group of the one
library onto a module over that of the other, which commutes with the generators `E_i`, `F_i` and
`K_i`. Then `φ` takes the Kashiwara operator `ẽ_i` to the Kashiwara operator `ẽ_i`. -/
theorem map_kashiwaraE (i : I) (v : V) :
    φ (hV.kashiwaraE i v) = Uq.kashiwaraE q (RootDatum.rootLattice C) W i (φ v) := by
  have h : φ.toLinearMap ∘ₗ hV.kashiwaraE i ∘ₗ φ.symm.toLinearMap =
      Uq.kashiwaraE q (RootDatum.rootLattice C) W i := by
    refine Uq.eq_kashiwaraE_of_strings i (fun m hm h => hm ?_) (isTypeOne φ hK hV)
      (exists_pow_smul_eq_zero φ (hE i) fun v => (hV.2 i v).1)
      (exists_pow_smul_eq_zero φ (hF i) fun v => (hV.2 i v).2) _ (fun l u hEu hKu => ?_)
      fun n l u hn hEu hKu => ?_
    · exact Canon.qi_zpow_injective C.toOther i (h.trans (zpow_zero _).symm)
    all_goals
      obtain ⟨u, rfl⟩ := φ.surjective u
      have hEu' := φ.injective ((hE i u).trans (hEu.trans (map_zero φ).symm))
      have hKu' := φ.injective ((hK i u).trans (hKu.trans (map_smul φ _ u).symm))
    · have h0 := kashiwaraE_dividedF_smul hV (Nat.zero_le l) hEu' hKu'
      rw [if_pos rfl, Canon.QuantumGroup.dividedF, Canon.qFactorial_zero, inv_one, one_smul,
        pow_zero, one_smul] at h0
      simp [h0]
    · have h1 := kashiwaraE_dividedF_smul hV hn hEu' hKu'
      rw [← map_dividedF_smul φ (hF i), ← map_dividedF_smul φ (hF i)]
      simp [h1]
  rw [← h]
  simp

end Published3.Links.KashiwaraModule
