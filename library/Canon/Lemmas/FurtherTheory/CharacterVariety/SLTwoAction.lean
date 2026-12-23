/-
The action of SL₂ on the representations of quantum SL₂ at q = 1.
-/
import Canon.Lemmas.ChainFactorization.CharacterVariety.SLTwoPoint
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.ExpTriple
import Canon.Lemmas.FurtherTheory.CharacterVariety.SLTwoHom

/-!
# The action of `SL₂` on the representations of quantum `SL₂` at `q = 1`

At `q = 1` the elements `E`, `F` and the degree make an object of finite rank a representation of
the Lie algebra of `SL₂`.  It integrates to the group.

* `FurtherTheory.slTwoAction V`: the action of `SL(2, ℂ)` on an object, with `exp (s E)` and
  `exp (t F)` as the values at the transvections.
* `FurtherTheory.comp_slTwoAction`, `FurtherTheory.slTwoAction_tensorObj`: it commutes with the
  morphisms and respects tensor products.
* `FurtherTheory.slTwoAction_slTwoVector`: on the vector representation it is the tautological one.
-/

open CategoryTheory TensorProduct QuantumGroup Matrix.SpecialLinearGroup ChainFactorization
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory

open QuantumGroup.ReductiveDatum (sl2)

/-- A complex algebra as a rational one. -/
@[implicit_reducible]
def ratAlgebra (A : Type*) [Ring A] [Algebra ℂ A] : Algebra ℚ A :=
  Algebra.compHom A (algebraMap ℚ ℂ)

attribute [local instance] ratAlgebra

theorem rat_smul_eq {A : Type*} [Ring A] [Algebra ℂ A] (r : ℚ) (a : A) : r • a = (r : ℂ) • a :=
  rfl

variable (V W : FreeLusztigRep sl2 ℂ ((1 : ℂˣ) ^ 2))

/-- The divided power `F = F^(1)` of `SL₂`. -/
abbrev slTwoF : RestrictedUq sl2.latticeDatum ℂ ((1 : ℂˣ) ^ 2) :=
  RestrictedUq.F sl2.latticeDatum ℂ ((1 : ℂˣ) ^ 2) 0 1

/-- The degree as an operator. -/
def degreeOperator : Module.End ℂ V.obj.V :=
  V.obj.degreeScale fun x : ℤ => (x : ℂ)

section

variable {V}

theorem degreeOperator_of_mem {x : ℤ} {v : V.obj.V} (hv : v ∈ V.obj.weight x) :
    degreeOperator V v = (x : ℂ) • v :=
  V.obj.degreeScale_of_mem _ hv

theorem rho_E_mem {x : ℤ} {v : V.obj.V} (hv : v ∈ V.obj.weight x) :
    V.obj.ρ slTwoE v ∈ V.obj.weight (x + 2) := by
  have h := V.obj.E_mem 0 1 x v hv
  rwa [one_smul] at h

theorem rho_F_mem {x : ℤ} {v : V.obj.V} (hv : v ∈ V.obj.weight x) :
    V.obj.ρ slTwoF v ∈ V.obj.weight (x - 2) := by
  have h := V.obj.F_mem 0 1 x v hv
  rwa [one_smul] at h

end

theorem rho_E_mul_F_sub :
    V.obj.ρ slTwoE * V.obj.ρ slTwoF - V.obj.ρ slTwoF * V.obj.ρ slTwoE = degreeOperator V := by
  rw [← map_mul, ← map_mul, ← map_sub, RestrictedUq.E_mul_F_sub]
  refine V.obj.linearMap_ext fun x v hv => ?_
  rw [V.obj.kBinomial_apply _ _ _ _ _ hv, degreeOperator_of_mem hv]
  have h1 : ∀ m : ℤ, qBinomialInt (1 : ℂˣ) m 1 = (m : ℂ) := fun m => by
    rw [← qInt_one_unit]
    unfold qBinomialInt
    split_ifs with hm
    · rw [qBinomial_one_right, Int.toNat_of_nonneg hm]
    · rw [qBinomial_one_right, pow_one, neg_one_mul, ← qInt_neg, Nat.add_sub_cancel,
        Int.toNat_of_nonneg (by omega), neg_neg]
  refine congrArg (· • v) ?_
  rw [one_pow, one_pow, h1, add_zero]
  rfl

theorem degreeOperator_mul_E_sub :
    degreeOperator V * V.obj.ρ slTwoE - V.obj.ρ slTwoE * degreeOperator V =
      (2 : ℚ) • V.obj.ρ slTwoE := by
  refine V.obj.linearMap_ext fun x v hv => ?_
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, degreeOperator_of_mem hv,
    degreeOperator_of_mem (rho_E_mem hv), map_smul, ← sub_smul, rat_smul_eq, LinearMap.smul_apply]
  push_cast
  rw [add_sub_cancel_left]

theorem degreeOperator_mul_F_sub :
    degreeOperator V * V.obj.ρ slTwoF - V.obj.ρ slTwoF * degreeOperator V =
      -((2 : ℚ) • V.obj.ρ slTwoF) := by
  refine V.obj.linearMap_ext fun x v hv => ?_
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, degreeOperator_of_mem hv,
    degreeOperator_of_mem (rho_F_mem hv), map_smul, ← sub_smul, rat_smul_eq, LinearMap.neg_apply,
    LinearMap.smul_apply, ← neg_smul]
  push_cast
  rw [sub_sub_cancel_left]

theorem isNilpotent_rho_E : IsNilpotent (V.obj.ρ slTwoE) := by
  have := V.property.1
  exact isNilpotent_of_lie_eq_smul (k := ℂ) (c := 2) two_ne_zero (degreeOperator_mul_E_sub V)

theorem isNilpotent_rho_F : IsNilpotent (V.obj.ρ slTwoF) := by
  have := V.property.1
  refine isNilpotent_of_lie_eq_smul (k := ℂ) (c := -2) (neg_ne_zero.2 two_ne_zero)
    ((degreeOperator_mul_F_sub V).trans ?_)
  rw [neg_smul]
  rfl

/-- The morphisms commute with the exponentials. -/
theorem exp_comp_hom {V W : FreeLusztigRep sl2 ℂ ((1 : ℂˣ) ^ 2)} (f : V ⟶ W)
    {h : RestrictedUq sl2.latticeDatum ℂ ((1 : ℂˣ) ^ 2)} (hV : IsNilpotent (V.obj.ρ h))
    (hW : IsNilpotent (W.obj.ρ h)) (s : ℂ) :
    f.hom.1 ∘ₗ IsNilpotent.exp (s • V.obj.ρ h) = IsNilpotent.exp (s • W.obj.ρ h) ∘ₗ f.hom.1 := by
  obtain ⟨n, hn⟩ := hV.smul s
  obtain ⟨m, hm⟩ := hW.smul s
  have hc : ∀ i : ℕ, f.hom.1 ∘ₗ (s • V.obj.ρ h) ^ i = ((s • W.obj.ρ h) ^ i) ∘ₗ f.hom.1 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ' (s • V.obj.ρ h), pow_succ' (s • W.obj.ρ h), Module.End.mul_eq_comp,
        Module.End.mul_eq_comp,
        ← LinearMap.comp_assoc, LinearMap.comp_smul, f.hom.2.1 h, LinearMap.comp_assoc, ← ih]
      rfl
  rw [IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (le_max_left n m) hn),
    IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (le_max_right n m) hm)]
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, rat_smul_eq, LinearMap.smul_apply,
    map_smul]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (LinearMap.congr_fun (hc i) v)

/-- The torus, as operators. -/
def torusOperator : ℂ →* Module.End ℂ V.obj.V where
  toFun u := V.obj.degreeScale fun x : ℤ => u ^ x
  map_one' := V.obj.linearMap_ext fun x v hv => by
    rw [V.obj.degreeScale_of_mem _ hv, one_zpow, one_smul, Module.End.one_apply]
  map_mul' u u' := V.obj.linearMap_ext fun x v hv => by
    rw [Module.End.mul_apply, V.obj.degreeScale_of_mem _ hv, V.obj.degreeScale_of_mem _ hv,
      map_smul, V.obj.degreeScale_of_mem _ hv, smul_smul, mul_zpow, mul_comm]

variable {V} in
theorem torusOperator_of_mem (u : ℂ) {x : ℤ} {v : V.obj.V} (hv : v ∈ V.obj.weight x) :
    torusOperator V u v = u ^ x • v :=
  V.obj.degreeScale_of_mem _ hv

variable {V} in
/-- The degrees are the eigenspaces of the degree operator. -/
theorem mem_weight_of_degreeOperator {x : ℤ} {v : V.obj.V} (hv : degreeOperator V v = (x : ℂ) • v) :
    v ∈ V.obj.weight x := by
  have hp : ∀ y : ℤ, y ≠ x → V.obj.proj y v = 0 := fun y hy => by
    have h1 : V.obj.proj y (degreeOperator V v) = (y : ℂ) • V.obj.proj y v := by
      refine LinearMap.congr_fun (f := V.obj.proj y ∘ₗ degreeOperator V)
        (g := (y : ℂ) • V.obj.proj y) (V.obj.linearMap_ext fun z w hw => ?_) v
      rw [LinearMap.comp_apply, degreeOperator_of_mem hw, map_smul, LinearMap.smul_apply]
      by_cases hz : z = y
      · rw [hz]
      · rw [V.obj.proj_of_mem_of_ne hw hz, smul_zero, smul_zero]
    rw [hv, map_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero, sub_eq_zero] at h1
    exact h1.resolve_left fun h => hy (by exact_mod_cast h.symm)
  rw [← V.obj.finsum_proj v, finsum_eq_single _ x hp]
  exact V.obj.proj_mem x v

/-- The product `exp E · exp (-F) · exp E` of an `sl₂`-triple carries `H` to `-H`. -/
theorem exp_triple_mul_weight {A : Type*} [Ring A] [Algebra ℚ A] {E F H : A} (hE : IsNilpotent E)
    (hF : IsNilpotent F) (hEF : E * F - F * E = H) (hHE : H * E - E * H = (2 : ℚ) • E)
    (hHF : H * F - F * H = -((2 : ℚ) • F)) :
    IsNilpotent.exp E * IsNilpotent.exp (-F) * IsNilpotent.exp E * H =
      -H * (IsNilpotent.exp E * IsNilpotent.exp (-F) * IsNilpotent.exp E) := by
  set w := IsNilpotent.exp E * IsNilpotent.exp (-F) * IsNilpotent.exp E with hw
  clear_value w
  have h1 : w * E = -F * w := hw ▸ IsNilpotent.exp_triple_mul hE hF hEF hHE hHF
  have h2 : w = IsNilpotent.exp (-F) * IsNilpotent.exp E * IsNilpotent.exp (-F) := by
    have e := IsNilpotent.exp_mul_eq_mul_exp hE hF.neg h1
    calc w = w * IsNilpotent.exp E * IsNilpotent.exp (-E) := by
          rw [mul_assoc, IsNilpotent.exp_mul_exp_neg_self hE, mul_one]
      _ = IsNilpotent.exp (-F) * IsNilpotent.exp E * IsNilpotent.exp (-F) *
          (IsNilpotent.exp E * IsNilpotent.exp (-E)) := by
            rw [e, hw]; simp only [mul_assoc]
      _ = _ := by rw [IsNilpotent.exp_mul_exp_neg_self hE, mul_one]
  have h3 : w * F = -E * w := by
    have e := IsNilpotent.exp_triple_mul (E := -F) (F := -E) (H := -H) hF.neg hE.neg
      (by rw [← hEF]; noncomm_ring) (by rw [smul_neg, ← hHF]; noncomm_ring)
      (by rw [smul_neg, neg_neg, ← hHE]; noncomm_ring)
    rw [neg_neg, ← h2, mul_neg] at e
    rw [neg_mul, ← e, neg_neg]
  calc w * H = w * E * F - w * F * E := by rw [← hEF, mul_sub, mul_assoc, mul_assoc]
    _ = -F * (w * F) - -E * (w * E) := by
        rw [← mul_assoc, ← mul_assoc, ← h1, ← h3]
    _ = -H * w := by rw [h1, h3, ← hEF]; noncomm_ring

/-- **The group `SL(2, ℂ)` acts on the objects of finite rank of `Rep_q(SL₂)` at `q = 1`.** -/
theorem exists_slTwoAction : ∃ φ : SL(2, ℂ) →* Module.End ℂ V.obj.V,
    (∀ s : ℂ, φ (transvection zero_ne_one s) = IsNilpotent.exp (s • V.obj.ρ slTwoE)) ∧
      ∀ t : ℂ, φ (transvection one_ne_zero t) = IsNilpotent.exp (t • V.obj.ρ slTwoF) := by
  have hE := isNilpotent_rho_E V
  have hF := isNilpotent_rho_F V
  have hadd : ∀ {X : Module.End ℂ V.obj.V}, IsNilpotent X → ∀ s t : ℂ,
      IsNilpotent.exp ((s + t) • X) = IsNilpotent.exp (s • X) * IsNilpotent.exp (t • X) :=
    fun {X} hX s t => by
      rw [add_smul, IsNilpotent.exp_add_of_commute
        (((Commute.refl X).smul_left s).smul_right t) (hX.smul s) (hX.smul t)]
  have hone : (1 : ℂ) • V.obj.ρ slTwoE = V.obj.ρ slTwoE := one_smul _ _
  have hneg : (-1 : ℂ) • V.obj.ρ slTwoF = -V.obj.ρ slTwoF := neg_one_smul _ _
  have hwE := IsNilpotent.exp_triple_mul hE hF (rho_E_mul_F_sub V) (degreeOperator_mul_E_sub V)
    (degreeOperator_mul_F_sub V)
  refine exists_monoidHom_slTwo (fun a => ?_) (torusOperator V) ?_ (hadd hE) ?_ (hadd hF)
    (fun u s hu => ?_) (fun s => ?_) fun u hu => ?_
  · obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self a
    exact ⟨z, hz⟩
  · rw [zero_smul, IsNilpotent.exp_zero]
  · rw [zero_smul, IsNilpotent.exp_zero]
  · refine IsNilpotent.exp_mul_eq_mul_exp (hE.smul s) (hE.smul _)
      (V.obj.linearMap_ext fun x v hv => ?_)
    rw [Module.End.mul_apply, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      map_smul, torusOperator_of_mem u hv, torusOperator_of_mem u (rho_E_mem hv), map_smul,
      smul_smul, smul_smul, zpow_add₀ hu, zpow_ofNat]
    congr 1
    ring
  · rw [hone, hneg]
    refine IsNilpotent.exp_mul_eq_mul_exp (hE.smul s) (hF.smul _) ?_
    rw [mul_smul_comm, hwE, neg_smul, neg_mul, smul_neg, neg_mul, smul_mul_assoc]
  · rw [hone, hneg]
    have hwH := exp_triple_mul_weight hE hF (rho_E_mul_F_sub V) (degreeOperator_mul_E_sub V)
      (degreeOperator_mul_F_sub V)
    generalize IsNilpotent.exp (V.obj.ρ slTwoE) * IsNilpotent.exp (-V.obj.ρ slTwoF) *
      IsNilpotent.exp (V.obj.ρ slTwoE) = w at hwH ⊢
    refine V.obj.linearMap_ext fun x v hv => ?_
    have hm : w v ∈ V.obj.weight (-x) := by
      refine mem_weight_of_degreeOperator ?_
      have e := LinearMap.congr_fun hwH v
      rw [Module.End.mul_apply, degreeOperator_of_mem hv, map_smul, neg_mul, LinearMap.neg_apply,
        Module.End.mul_apply] at e
      rw [Int.cast_neg, neg_smul, e, neg_neg]
    rw [Module.End.mul_apply, Module.End.mul_apply, torusOperator_of_mem u hv, map_smul,
      torusOperator_of_mem _ hm, inv_zpow, zpow_neg, inv_inv]

/-- The action of `SL(2, ℂ)` on an object of finite rank at `q = 1`. -/
def slTwoAction : SL(2, ℂ) →* Module.End ℂ V.obj.V :=
  (exists_slTwoAction V).choose

theorem slTwoAction_upper (s : ℂ) :
    slTwoAction V (transvection zero_ne_one s) = IsNilpotent.exp (s • V.obj.ρ slTwoE) :=
  (exists_slTwoAction V).choose_spec.1 s

theorem slTwoAction_lower (t : ℂ) :
    slTwoAction V (transvection one_ne_zero t) = IsNilpotent.exp (t • V.obj.ρ slTwoF) :=
  (exists_slTwoAction V).choose_spec.2 t

/-- A property of matrices of `SL(2, ℂ)` that holds for the two kinds of transvections and for
products holds for all. -/
theorem slTwo_induction {P : SL(2, ℂ) → Prop}
    (upper : ∀ s : ℂ, P (transvection zero_ne_one s))
    (lower : ∀ t : ℂ, P (transvection one_ne_zero t)) (mul : ∀ a b, P a → P b → P (a * b))
    (a : SL(2, ℂ)) : P a := by
  induction a using Matrix.SL2.transvection_induction with
  | htransvec i j hij c =>
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact upper c
    · exact lower c
    · exact absurd rfl hij
  | hmul a b ha hb => exact mul a b ha hb

variable {V W} in
/-- The morphisms commute with the action. -/
theorem comp_slTwoAction (f : V ⟶ W) (a : SL(2, ℂ)) :
    f.hom.1 ∘ₗ slTwoAction V a = slTwoAction W a ∘ₗ f.hom.1 := by
  induction a using slTwo_induction with
  | upper s =>
    rw [slTwoAction_upper, slTwoAction_upper]
    exact exp_comp_hom f (isNilpotent_rho_E V) (isNilpotent_rho_E W) s
  | lower t =>
    rw [slTwoAction_lower, slTwoAction_lower]
    exact exp_comp_hom f (isNilpotent_rho_F V) (isNilpotent_rho_F W) t
  | mul a b ha hb =>
    rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
      ha, LinearMap.comp_assoc, hb, LinearMap.comp_assoc]

/-- On an object with trivial action the group acts trivially. -/
theorem slTwoAction_of_trivial
    (hV : ∀ h v, V.obj.ρ h v = Coalgebra.counit (R := ℂ) h • v) (a : SL(2, ℂ)) :
    slTwoAction V a = 1 := by
  induction a using slTwo_induction with
  | upper s =>
    have h : V.obj.ρ slTwoE = 0 := LinearMap.ext fun v => by
      rw [hV, RestrictedUq.counit_E]
      simp
    rw [slTwoAction_upper, h, smul_zero, IsNilpotent.exp_zero]
  | lower t =>
    have h : V.obj.ρ slTwoF = 0 := LinearMap.ext fun v => by
      rw [hV, RestrictedUq.counit_F]
      simp
    rw [slTwoAction_lower, h, smul_zero, IsNilpotent.exp_zero]
  | mul a b ha hb => rw [map_mul, ha, hb, one_mul]

theorem rho_tensor_slTwoF :
    ClassicalPoint.tensorRho V W slTwoF =
      TensorProduct.map (V.obj.ρ slTwoF) 1 + TensorProduct.map 1 (W.obj.ρ slTwoF) := by
  refine TensorProduct.ext' fun v w => ?_
  refine (LusztigRep.tensor_F_one_apply_tmul V.obj W.obj 0 v w).trans ?_
  rw [rho_K_eq_one, add_comm]
  rfl

/-- The exponential of `X ⊗ 1 + 1 ⊗ Y`. -/
theorem exp_map_add_map {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {X : Module.End ℂ M} {Y : Module.End ℂ N} (hX : IsNilpotent X) (hY : IsNilpotent Y) (s : ℂ) :
    IsNilpotent.exp (s • (TensorProduct.map X 1 + TensorProduct.map 1 Y)) =
      TensorProduct.map (IsNilpotent.exp (s • X)) (IsNilpotent.exp (s • Y)) := by
  let L : Module.End ℂ M →ₐ[ℂ] Module.End ℂ (M ⊗[ℂ] N) := Module.End.rTensorAlgHom ℂ M N
  let R : Module.End ℂ N →ₐ[ℂ] Module.End ℂ (M ⊗[ℂ] N) := Module.End.lTensorAlgHom ℂ N M
  have hc : Commute (L (s • X)) (R (s • Y)) := TensorProduct.ext' fun m n => rfl
  calc IsNilpotent.exp (s • (TensorProduct.map X 1 + TensorProduct.map 1 Y))
      = IsNilpotent.exp (L (s • X) + R (s • Y)) := by rw [smul_add, map_smul, map_smul]; rfl
    _ = L (IsNilpotent.exp (s • X)) * R (IsNilpotent.exp (s • Y)) := by
        rw [IsNilpotent.exp_add_of_commute hc ((hX.smul s).map L) ((hY.smul s).map R),
          IsNilpotent.map_exp (hX.smul s) L, IsNilpotent.map_exp (hY.smul s) R]
    _ = TensorProduct.map (IsNilpotent.exp (s • X)) (IsNilpotent.exp (s • Y)) :=
        TensorProduct.ext' fun m n => rfl

/-- The action on a tensor product. -/
theorem slTwoAction_tensorObj (a : SL(2, ℂ)) :
    (show Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) from
      slTwoAction (ModuliGenerators.tensorObj V W) a) =
      TensorProduct.map (slTwoAction V a) (slTwoAction W a) := by
  induction a using slTwo_induction with
  | upper s =>
    rw [slTwoAction_upper V, slTwoAction_upper W,
      ← exp_map_add_map (isNilpotent_rho_E V) (isNilpotent_rho_E W), ← rho_tensor_slTwoE]
    exact slTwoAction_upper (ModuliGenerators.tensorObj V W) s
  | lower t =>
    rw [slTwoAction_lower V, slTwoAction_lower W,
      ← exp_map_add_map (isNilpotent_rho_F V) (isNilpotent_rho_F W), ← rho_tensor_slTwoF]
    exact slTwoAction_lower (ModuliGenerators.tensorObj V W) t
  | mul a b ha hb =>
    rw [map_mul (slTwoAction V), map_mul (slTwoAction W), TensorProduct.map_mul, ← ha, ← hb]
    exact map_mul (slTwoAction (ModuliGenerators.tensorObj V W)) a b

/-- The vector representation as an object of finite rank. -/
abbrev slTwoVector : FreeLusztigRep sl2 ℂ ((1 : ℂˣ) ^ 2) :=
  ⟨LusztigRep.sl2Vector ℂ ((1 : ℂˣ) ^ 2), inferInstanceAs (Module.Finite ℂ (Fin 2 → ℂ)),
    inferInstanceAs (Module.Free ℂ (Fin 2 → ℂ))⟩

theorem exp_eq_one_add {A : Type*} [Ring A] [Algebra ℂ A] {X : A} (hX : X * X = 0) :
    IsNilpotent.exp X = 1 + X := by
  rw [IsNilpotent.exp_eq_sum (k := 2) (by rw [pow_two, hX])]
  simp [Finset.sum_range_succ]

/-- The exponential of a multiple of an elementary matrix. -/
theorem exp_smul_of_eq_single {i j : Fin 2} (hij : i ≠ j)
    {h : RestrictedUq sl2.latticeDatum ℂ ((1 : ℂˣ) ^ 2)}
    (hh : ∀ v : Fin 2 → ℂ, slTwoVector.obj.ρ h v = Pi.single i (v j)) (s : ℂ) :
    (show Module.End ℂ (Fin 2 → ℂ) from IsNilpotent.exp (s • slTwoVector.obj.ρ h)) =
      Matrix.toLin' (transvection hij s : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hsq : s • slTwoVector.obj.ρ h * s • slTwoVector.obj.ρ h = 0 := by
    rw [smul_mul_smul_comm]
    refine smul_eq_zero_of_right _ (LinearMap.ext fun v => ?_)
    rw [Module.End.mul_apply, hh v]
    refine (hh _).trans ?_
    rw [Pi.single_eq_of_ne hij.symm, Pi.single_zero]
    rfl
  refine (exp_eq_one_add hsq).trans (LinearMap.ext fun v => ?_)
  rw [Matrix.toLin'_apply, transvection_coe, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.single_mulVec_eq]
  refine congrArg (v + ·) ((congrArg (s • ·) (hh v)).trans ?_)
  ext k
  by_cases hk : k = i
  · subst hk
    simp
  · simp [hk]

/-- A linear map on the vector representation in terms of its values on the basis. -/
theorem slTwoVector_rho_apply {h : RestrictedUq sl2.latticeDatum ℂ ((1 : ℂˣ) ^ 2)}
    {x y : Fin 2 → ℂ} (hx : slTwoVector.obj.ρ h (Pi.single 0 1 : Fin 2 → ℂ) = x)
    (hy : slTwoVector.obj.ρ h (Pi.single 1 1 : Fin 2 → ℂ) = y) (v : Fin 2 → ℂ) :
    slTwoVector.obj.ρ h v = v 0 • x + v 1 • y := by
  conv_lhs => rw [LusztigRep.sl2Vector_eq_add ℂ v]
  refine (map_add _ _ _).trans (congrArg₂ (fun a b : Fin 2 → ℂ => a + b) ?_ ?_)
  · exact (map_smul (slTwoVector.obj.ρ h) _ _).trans (congrArg (v 0 • ·) hx)
  · exact (map_smul (slTwoVector.obj.ρ h) _ _).trans (congrArg (v 1 • ·) hy)

/-- On the vector representation the action is the tautological one. -/
theorem slTwoAction_slTwoVector (a : SL(2, ℂ)) :
    (show Module.End ℂ (Fin 2 → ℂ) from slTwoAction slTwoVector a) =
      Matrix.toLin' (a : Matrix (Fin 2) (Fin 2) ℂ) := by
  induction a using slTwo_induction with
  | upper s =>
    refine (slTwoAction_upper slTwoVector s).trans
      (exp_smul_of_eq_single zero_ne_one (fun v => ?_) s)
    refine (slTwoVector_rho_apply (LusztigRep.sl2Vector_E_single_zero ℂ _ 0 one_ne_zero)
      (LusztigRep.sl2Vector_E_single_one ℂ _ 0) v).trans ?_
    rw [smul_zero, zero_add, ← Pi.single_smul, smul_eq_mul, mul_one]
  | lower t =>
    refine (slTwoAction_lower slTwoVector t).trans
      (exp_smul_of_eq_single one_ne_zero (fun v => ?_) t)
    refine (slTwoVector_rho_apply (LusztigRep.sl2Vector_F_single_zero ℂ _ 0)
      (LusztigRep.sl2Vector_F_single_one ℂ _ 0) v).trans ?_
    rw [smul_zero, add_zero, ← Pi.single_smul, smul_eq_mul, mul_one]
  | mul a b ha hb =>
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.toLin'_mul, ← ha, ← hb]
    exact map_mul (slTwoAction slTwoVector) a b

end FurtherTheory
