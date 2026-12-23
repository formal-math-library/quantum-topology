import Canon.Algebra.Lie.Bialgebra.Dressing
import Canon.Lemmas.Hopf.GeneralLinearTwo
import Canon.Lemmas.Lie.YangBaxterTriple
import Mathlib.Algebra.DualNumber

/-!
# The Lie algebra of `GL₂` with its standard r-matrix

`GL₂` over `ℚ` as a group object, its four elementary tangent vectors with their brackets and
invariant fields, and the standard classical r-matrix
`½ (E₀₀ ⊗ E₀₀ + E₁₁ ⊗ E₁₁) + E₁₀ ⊗ E₀₁`, whose symmetrisation is the Casimir tensor of the trace
form.

## Main results

* `HopfAlgebra.GLTwoExample.isClassicalYangBaxter_rStd`,
  `HopfAlgebra.GLTwoExample.isInvariantPairing_rStd`,
  `HopfAlgebra.GLTwoExample.isAdInvariant_rStd`: the r-matrix is that of a factorizable structure.
-/

open TensorProduct CategoryTheory Opposite HopfPoint

noncomputable section

namespace HopfAlgebra.GLTwoExample

/-- `GL₂` over `ℚ` as a group object. -/
abbrev GL2 : Grp (CommAlgCat.{0} ℚ)ᵒᵖ := Grp.mk (op (CommAlgCat.of ℚ (GLTwo ℚ)))

/-- The functions on `GL₂`. -/
abbrev O : Type := FunctionAlgebra ℚ GL2

/-- The Lie algebra of `GL₂`. -/
abbrev gl : Type := TangentLieAlgebra ℚ GL2

/-- The matrix entry as a function. -/
def u (i j : Fin 2) : O := GLTwo.x i j

theorem comul_u (i j : Fin 2) : Coalgebra.comul (R := ℚ) (u i j) = ∑ l, u i l ⊗ₜ[ℚ] u l j :=
  GLTwo.comul_x i j

theorem counit_u (i j : Fin 2) : Coalgebra.counit (R := ℚ) (u i j) = if i = j then 1 else 0 :=
  GLTwo.counit_x i j

theorem algHom_ext_u {A : Type} [CommRing A] [Algebra ℚ A] {φ ψ : O →ₐ[ℚ] A}
    (h : ∀ i j, φ (u i j) = ψ (u i j)) : φ = ψ :=
  GLTwo.algHom_ext h

/-- The point of `GL₂` over the dual numbers at the unit, in the direction `E a b`. -/
def point (a b : Fin 2) : O →ₐ[ℚ] DualNumber ℚ :=
  GLTwo.lift (fun i j => TrivSqZeroExt.inl (if i = j then 1 else 0) +
      TrivSqZeroExt.inr (if i = a ∧ j = b then 1 else 0)) (by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    simp [apply_ite TrivSqZeroExt.fst])

theorem point_u (a b i j : Fin 2) :
    point a b (u i j) = TrivSqZeroExt.inl (if i = j then (1 : ℚ) else 0) +
      TrivSqZeroExt.inr (if i = a ∧ j = b then 1 else 0) :=
  GLTwo.lift_x _ _ i j

/-- The point is at the unit. -/
theorem fst_point (a b : Fin 2) (f : O) :
    (point a b f).fst = Coalgebra.counit (R := ℚ) f := by
  have h : (TrivSqZeroExt.fstHom ℚ ℚ ℚ).comp (point a b) = Bialgebra.counitAlgHom ℚ O := by
    refine algHom_ext_u fun i j => ?_
    rw [AlgHom.comp_apply, point_u, Bialgebra.counitAlgHom_apply, counit_u]
    simp [apply_ite TrivSqZeroExt.fst]
  exact AlgHom.congr_fun h f

/-- The linear form of `E a b`. -/
def derivE (a b : Fin 2) : O →ₗ[ℚ] ℚ :=
  (TrivSqZeroExt.sndHom ℚ ℚ).restrictScalars ℚ ∘ₗ (point a b).toLinearMap

/-- The elementary tangent vector. -/
def E (a b : Fin 2) : gl :=
  ⟨WithConv.toConv (derivE a b), fun f g => by
    show derivE a b (f * g) =
      Coalgebra.counit (R := ℚ) f * derivE a b g + derivE a b f * Coalgebra.counit (R := ℚ) g
    simp only [derivE, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
      LinearMap.coe_restrictScalars, TrivSqZeroExt.sndHom_apply, TrivSqZeroExt.snd_mul, fst_point,
      smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]⟩

theorem toDual_E (a b i j : Fin 2) :
    TangentLieAlgebra.toDual ℚ GL2 (E a b) (u i j) = if i = a ∧ j = b then 1 else 0 := by
  show derivE a b (u i j) = _
  simp only [derivE, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    LinearMap.coe_restrictScalars, TrivSqZeroExt.sndHom_apply, point_u, TrivSqZeroExt.snd_add,
    TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]

/-- A tangent vector is determined by its values on the matrix entries. -/
theorem ext_u {X Y : gl} (h : ∀ i j, TangentLieAlgebra.toDual ℚ GL2 X (u i j) =
    TangentLieAlgebra.toDual ℚ GL2 Y (u i j)) : X = Y := by
  have hpoint : ∀ (Z : gl), ∃ φ : O →ₐ[ℚ] DualNumber ℚ, ∀ f, φ f =
      TrivSqZeroExt.inl (Coalgebra.counit (R := ℚ) f) +
        TrivSqZeroExt.inr (TangentLieAlgebra.toDual ℚ GL2 Z f) := by
    intro Z
    have hZ : ∀ f g, TangentLieAlgebra.toDual ℚ GL2 Z (f * g) =
        Coalgebra.counit (R := ℚ) f * TangentLieAlgebra.toDual ℚ GL2 Z g +
          TangentLieAlgebra.toDual ℚ GL2 Z f * Coalgebra.counit (R := ℚ) g := Z.2
    have h1 : TangentLieAlgebra.toDual ℚ GL2 Z 1 = 0 := by simpa using hZ 1 1
    refine ⟨AlgHom.ofLinearMap
      { toFun := fun f => TrivSqZeroExt.inl (Coalgebra.counit (R := ℚ) f) +
          TrivSqZeroExt.inr (TangentLieAlgebra.toDual ℚ GL2 Z f)
        map_add' := fun f g => by simp only [map_add, TrivSqZeroExt.inl_add,
          TrivSqZeroExt.inr_add]; abel
        map_smul' := fun c f => by simp only [map_smul, RingHom.id_apply, TrivSqZeroExt.inl_smul,
          TrivSqZeroExt.inr_smul, smul_add] }
      (by rw [LinearMap.coe_mk, AddHom.coe_mk, Bialgebra.counit_one, h1, TrivSqZeroExt.inr_zero,
        add_zero, TrivSqZeroExt.inl_one])
      (fun f g => by
        refine TrivSqZeroExt.ext ?_ ?_
        · simp only [LinearMap.coe_mk, AddHom.coe_mk, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
            TrivSqZeroExt.fst_inr, TrivSqZeroExt.fst_mul, Bialgebra.counit_mul, add_zero]
        · simp only [LinearMap.coe_mk, AddHom.coe_mk, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
            TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add,
            TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, zero_add, hZ, smul_eq_mul,
            MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]), fun f => rfl⟩
  obtain ⟨φ, hφ⟩ := hpoint X
  obtain ⟨ψ, hψ⟩ := hpoint Y
  have e : φ = ψ := algHom_ext_u fun i j => by rw [hφ, hψ]; exact congrArg _ (by rw [h i j])
  refine Subtype.ext (congrArg WithConv.toConv (LinearMap.ext fun f => ?_))
  have := congrArg TrivSqZeroExt.snd (AlgHom.congr_fun e f)
  rw [hφ, hψ] at this
  simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add] at this
  exact this

/-- A tangent vector in the basis `E a b`. -/
theorem eq_sum (X : gl) :
    X = ∑ a, ∑ b, TangentLieAlgebra.toDual ℚ GL2 X (u a b) • E a b := by
  refine ext_u fun i j => ?_
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, toDual_E]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]

/-- The bracket on a matrix entry is the commutator of matrices. -/
theorem toDual_lie_u (X Y : gl) (i j : Fin 2) :
    TangentLieAlgebra.toDual ℚ GL2 ⁅X, Y⁆ (u i j) =
      ∑ l, (TangentLieAlgebra.toDual ℚ GL2 X (u i l) * TangentLieAlgebra.toDual ℚ GL2 Y (u l j) -
        TangentLieAlgebra.toDual ℚ GL2 Y (u i l) * TangentLieAlgebra.toDual ℚ GL2 X (u l j)) := by
  show ((LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (TangentLieAlgebra.toDual ℚ GL2 X)
      (TangentLieAlgebra.toDual ℚ GL2 Y) ∘ₗ Coalgebra.comul) -
    (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (TangentLieAlgebra.toDual ℚ GL2 Y)
      (TangentLieAlgebra.toDual ℚ GL2 X) ∘ₗ Coalgebra.comul)) (u i j) = _
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, comul_u]
  simp

/-- The brackets of the elementary tangent vectors. -/
theorem lie_E (a b c d : Fin 2) :
    ⁅E a b, E c d⁆ = (if b = c then E a d else 0) - (if d = a then E c b else 0) := by
  refine ext_u fun i j => ?_
  rw [toDual_lie_u]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases i <;> fin_cases j <;>
    simp [toDual_E]

/-- The right-invariant field of `E a b` on an entry: a row operation. -/
theorem rightField_E (a b i j : Fin 2) :
    rightInvariantField GL2 (E a b) (u i j) = if i = a then u b j else 0 := by
  simp only [rightInvariantField, LinearMap.comp_apply, coactionField, LinearMap.mk₂_apply]
  erw [comul_u]
  simp only [map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, toDual_E]
  fin_cases a <;> fin_cases b <;> fin_cases i <;> simp

/-- The left-invariant field of `E a b` on an entry: a column operation. -/
theorem leftField_E (a b i j : Fin 2) :
    leftInvariantField GL2 (E a b) (u i j) = if j = b then u i a else 0 := by
  simp only [leftInvariantField, LinearMap.comp_apply, coactionField, LinearMap.mk₂_apply,
    LinearEquiv.coe_coe]
  erw [comul_u]
  simp only [map_sum, TensorProduct.comm_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
    toDual_E]
  fin_cases a <;> fin_cases b <;> fin_cases j <;> simp

/-- Two derivations of the functions that agree on the entries are equal. -/
theorem deriv_ext {D D' : O →ₗ[ℚ] O} (hD : ∀ f g, D (f * g) = f * D g + D f * g)
    (hD' : ∀ f g, D' (f * g) = f * D' g + D' f * g) (h : ∀ i j, D (u i j) = D' (u i j)) :
    D = D' := by
  have hpoint : ∀ (D : O →ₗ[ℚ] O), (∀ f g, D (f * g) = f * D g + D f * g) →
      ∃ φ : O →ₐ[ℚ] DualNumber O, ∀ f,
        φ f = TrivSqZeroExt.inl f + TrivSqZeroExt.inr (D f) := by
    intro D hD
    have h1 : D 1 = 0 := by simpa using hD 1 1
    refine ⟨AlgHom.ofLinearMap
      { toFun := fun f => TrivSqZeroExt.inl f + TrivSqZeroExt.inr (D f)
        map_add' := fun f g => by ext <;> simp
        map_smul' := fun c f => by ext <;> simp } (by ext <;> simp [h1])
      (fun f g => by ext <;> simp [hD, mul_comm]), fun f => rfl⟩
  obtain ⟨φ, hφ⟩ := hpoint D hD
  obtain ⟨ψ, hψ⟩ := hpoint D' hD'
  have e : φ = ψ := algHom_ext_u fun i j => by rw [hφ, hψ]; exact congrArg _ (by rw [h i j])
  refine LinearMap.ext fun f => ?_
  have := congrArg TrivSqZeroExt.snd (AlgHom.congr_fun e f)
  rw [hφ, hψ] at this
  simpa using this

/-- The standard classical r-matrix of `GL₂`. -/
def rStd : gl ⊗[ℚ] gl :=
  (1 / 2 : ℚ) • (E 0 0 ⊗ₜ[ℚ] E 0 0 + E 1 1 ⊗ₜ[ℚ] E 1 1) + E 1 0 ⊗ₜ[ℚ] E 0 1

/-- Its symmetrisation is the Casimir tensor of the trace form. -/
theorem rStd_add_comm : rStd + TensorProduct.comm ℚ gl gl rStd =
    ∑ a, ∑ b, E a b ⊗ₜ[ℚ] E b a := by
  simp only [rStd, map_add, map_smul, TensorProduct.comm_tmul, Fin.sum_univ_two]
  module

theorem isClassicalYangBaxter_rStd : LieAlgebra.IsClassicalYangBaxter ℚ rStd := by
  show LieAlgebra.classicalYangBaxter ℚ rStd = 0
  simp only [LieAlgebra.classicalYangBaxter_eq_triple, LieAlgebra.yangBaxterTriple, rStd, map_add,
    map_smul, LinearMap.add_apply, LinearMap.smul_apply, LieAlgebra.legBracketOne_tmul,
    LieAlgebra.legBracketTwo_tmul, LieAlgebra.legBracketThree_tmul, lie_E]
  simp only [Fin.isValue, Fin.reduceEq, if_true, if_false, sub_zero, zero_sub, sub_self,
    tmul_zero, zero_tmul, tmul_sub, sub_tmul, tmul_neg, neg_tmul]
  module

theorem isInvariantPairing_rStd :
    LieAlgebra.IsInvariantPairing ℚ (rStd + TensorProduct.comm ℚ gl gl rStd) := by
  rw [rStd_add_comm]
  have hc : ∀ a b : Fin 2, ⁅E a b, ∑ c, ∑ d, E c d ⊗ₜ[ℚ] E d c⁆ = 0 := by
    intro a b
    simp only [Fin.sum_univ_two, lie_add, TensorProduct.LieModule.lie_tmul_right, lie_E]
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq, if_true, if_false,
        sub_zero, zero_sub, sub_tmul, tmul_sub, tmul_neg, neg_tmul, tmul_zero, zero_tmul] <;>
      module
  have hsharp : ∀ ξ : Module.Dual ℚ gl,
      TensorProduct.lid ℚ gl (ξ.rTensor gl (∑ c, ∑ d, E c d ⊗ₜ[ℚ] E d c)) =
        ∑ c, ∑ d, ξ (E c d) • E d c := fun ξ => by simp
  refine ⟨?_, fun X => ?_, fun ξ η h => ?_, fun X => ?_⟩
  · simp only [map_sum, TensorProduct.comm_tmul]
    exact Finset.sum_comm
  · rw [eq_sum X]
    simp only [sum_lie, smul_lie, hc, smul_zero, Finset.sum_const_zero]
  · simp only [hsharp] at h
    refine LinearMap.ext fun X => ?_
    rw [eq_sum X]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    congr 1
    have h' := congrArg (fun Z : gl => TangentLieAlgebra.toDual ℚ GL2 Z (u b a)) h
    revert h'
    fin_cases a <;> fin_cases b <;> simp [toDual_E]
  · refine ⟨∑ a, ∑ b, TangentLieAlgebra.toDual ℚ GL2 X (u a b) •
      (LinearMap.applyₗ (u b a) ∘ₗ TangentLieAlgebra.toDual ℚ GL2 : Module.Dual ℚ gl), ?_⟩
    show TensorProduct.lid ℚ gl (LinearMap.rTensor gl _ _) = X
    rw [hsharp]
    conv_rhs => rw [eq_sum X]
    simp [Fin.sum_univ_two, toDual_E]
    abel

theorem isAdInvariant_rStd : IsAdInvariant GL2 (rStd + TensorProduct.comm ℚ gl gl rStd) := by
  intro f h
  rw [rStd_add_comm]
  simp only [map_sum, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.flip_apply,
    LinearMap.mul_apply']
  let D : (gl →ₗ[ℚ] O →ₗ[ℚ] O) → O → O →ₗ[ℚ] O := fun w g =>
    ∑ a, ∑ b, LinearMap.mulRight ℚ (w (E b a) g) ∘ₗ w (E a b)
  have hD : ∀ (w : gl →ₗ[ℚ] O →ₗ[ℚ] O) (g : O),
      (∀ X f g, w X (f * g) = f * w X g + w X f * g) →
      ∀ p q, D w g (p * q) = p * D w g q + D w g p * q := by
    intro w g hw p q
    simp only [D, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulRight_apply, hw,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hgen : ∀ i j k l, D (rightInvariantField GL2) (u k l) (u i j) =
      D (leftInvariantField GL2) (u k l) (u i j) := by
    intro i j k l
    simp only [D, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulRight_apply]
    show (∑ a, ∑ b, rightInvariantField GL2 (E a b) (u i j) *
        rightInvariantField GL2 (E b a) (u k l) : O) =
      ∑ a, ∑ b, leftInvariantField GL2 (E a b) (u i j) * leftInvariantField GL2 (E b a) (u k l)
    simp only [rightField_E, leftField_E, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp <;> ring
  have hswap : ∀ (w : gl →ₗ[ℚ] O →ₗ[ℚ] O) (p q : O), D w q p = D w p q := by
    intro w p q
    simp only [D, Fin.sum_univ_two, LinearMap.add_apply]
    show (_ : O) = _
    simp
    ring
  have hk : ∀ k l, D (rightInvariantField GL2) (u k l) = D (leftInvariantField GL2) (u k l) :=
    fun k l => deriv_ext (hD _ _ (rightInvariantField_mul GL2))
      (hD _ _ (leftInvariantField_mul GL2)) fun i j => hgen i j k l
  have hall : D (rightInvariantField GL2) h = D (leftInvariantField GL2) h :=
    deriv_ext (hD _ _ (rightInvariantField_mul GL2)) (hD _ _ (leftInvariantField_mul GL2))
      fun i j => by rw [hswap, hswap (leftInvariantField GL2), hk]
  simpa only [D, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulRight_apply] using
    LinearMap.congr_fun hall f

end HopfAlgebra.GLTwoExample

end
