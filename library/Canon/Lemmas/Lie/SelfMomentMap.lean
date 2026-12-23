import Canon.Lemmas.Lie.CiliatedJacobi
import Canon.Lemmas.Lie.InvariantFields
import Canon.Algebra.Lie.Bialgebra.Dressing
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# A factorizable Poisson-Lie group and its conjugation action

Let `c` be an invariant symmetric element of `𝔤 ⊗ 𝔤` and `t` a classical twist of it.  The bracket
of `t^L - t^R` makes `G` a Poisson group, the bracket of Semenov-Tian-Shansky of `-c` minus the
image of `t` under conjugation is a Poisson bracket on `G`, and conjugation is a Poisson action of
the first on the second.

The last two facts are identities between convolution products of the tautological points `g`, `p`
of `G × G` and the tangent vectors at the unit: a left-invariant field is right multiplication
by its vector, a right-invariant one left multiplication.

## Main definitions

* `HopfAlgebra.twistGroup`: the Poisson group of the twist.
* `HopfAlgebra.selfBracket`: the bracket on the group acted on by conjugation.

## Main results

* `HopfAlgebra.selfBracket_jacobi`: the Jacobi identity.
* `HopfAlgebra.coaction_selfBracket`: conjugation is a Poisson action.
-/

open TensorProduct WithConv
open scoped Coalgebra

noncomputable section

universe u w

namespace HopfAlgebra

variable {R : Type u} [CommRing R] {G : CategoryTheory.Grp (CommAlgCat.{u} R)ᵒᵖ}
  {B : Type w} [CommRing B] [Algebra R B]


variable (B) in
/-- A tangent vector as an element of the convolution ring of `B`-valued forms. -/
abbrev vectorConv (X : TangentLieAlgebra R G) : WithConv (FunctionAlgebra R G →ₗ[R] B) :=
  toConv (Algebra.linearMap R B ∘ₗ TangentLieAlgebra.toDual R G X)

/-- An algebra map as an element of the convolution ring. -/
abbrev pointConv (φ : FunctionAlgebra R G →ₐ[R] B) : WithConv (FunctionAlgebra R G →ₗ[R] B) :=
    toConv φ.toLinearMap

theorem point_leftInvariantField (φ : FunctionAlgebra R G →ₐ[R] B) (X : TangentLieAlgebra R G) (f :
    FunctionAlgebra R G) :
    φ (leftInvariantField G X f) = (pointConv φ * vectorConv B X) f := by
  rw [(ℛ R f).convMul_apply]
  simp only [leftInvariantField, coactionField, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.mk₂_apply, LinearEquiv.coe_coe]
  rw [← (ℛ R f).eq]
  simp [Algebra.smul_def, mul_comm]

theorem point_rightInvariantField (φ : FunctionAlgebra R G →ₐ[R] B) (X : TangentLieAlgebra R G) (f
    : FunctionAlgebra R G) :
    φ (rightInvariantField G X f) = (vectorConv B X * pointConv φ) f := by
  rw [(ℛ R f).convMul_apply]
  simp only [rightInvariantField, coactionField, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.mk₂_apply]
  rw [← (ℛ R f).eq]
  simp [Algebra.smul_def]

section Bilinear

variable {ι : Type*} {S : Finset ι} {P Q P' Q' : ι → WithConv (FunctionAlgebra R G →ₗ[R] B)}

theorem sum_mul_conv_left (h : ∀ f k : FunctionAlgebra R G, ∑ i ∈ S, P i f * Q i k = ∑ i ∈ S, P' i
    f * Q' i k)
    (u v : WithConv (FunctionAlgebra R G →ₗ[R] B)) (f k : FunctionAlgebra R G) :
    ∑ i ∈ S, (u * P i) f * (v * Q i) k = ∑ i ∈ S, (u * P' i) f * (v * Q' i) k := by
  have e : ∀ P Q : ι → WithConv (FunctionAlgebra R G →ₗ[R] B), ∑ i ∈ S, (u * P i) f * (v * Q i) k =
      ∑ a ∈ (ℛ R f).index, ∑ b ∈ (ℛ R k).index,
        u ((ℛ R f).left a) * v ((ℛ R k).left b) *
          ∑ i ∈ S, P i ((ℛ R f).right a) *
            Q i ((ℛ R k).right b) := fun P Q => by
    simp only [(ℛ R f).convMul_apply,
      (ℛ R k).convMul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun b _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun i _ => by ring
  simp only [e, h]

theorem sum_mul_conv_right (h : ∀ f k : FunctionAlgebra R G, ∑ i ∈ S, P i f * Q i k = ∑ i ∈ S, P' i
    f * Q' i k)
    (u v : WithConv (FunctionAlgebra R G →ₗ[R] B)) (f k : FunctionAlgebra R G) :
    ∑ i ∈ S, (P i * u) f * (Q i * v) k = ∑ i ∈ S, (P' i * u) f * (Q' i * v) k := by
  have e : ∀ P Q : ι → WithConv (FunctionAlgebra R G →ₗ[R] B), ∑ i ∈ S, (P i * u) f * (Q i * v) k =
      ∑ a ∈ (ℛ R f).index, ∑ b ∈ (ℛ R k).index,
        u ((ℛ R f).right a) * v ((ℛ R k).right b) *
          ∑ i ∈ S, P i ((ℛ R f).left a) *
            Q i ((ℛ R k).left b) := fun P Q => by
    simp only [(ℛ R f).convMul_apply,
      (ℛ R k).convMul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun b _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun i _ => by ring
  simp only [e, h]

end Bilinear

theorem conv_mul_neg (u v : WithConv (FunctionAlgebra R G →ₗ[R] B)) : u * -v = -(u * v) := mul_neg
    u v

theorem post_convMul (D : B →ₗ[R] B) (hD : ∀ a b, D (a * b) = a * D b + D a * b)
    (u v : WithConv (FunctionAlgebra R G →ₗ[R] B)) :
    toConv (D ∘ₗ (u * v).ofConv) = toConv (D ∘ₗ u.ofConv) * v + u * toConv (D ∘ₗ v.ofConv) := by
  refine WithConv.ofConv_injective (LinearMap.ext fun f => ?_)
  show D ((u * v) f) = (toConv (D ∘ₗ u.ofConv) * v) f + (u * toConv (D ∘ₗ v.ofConv)) f
  simp only [(ℛ R f).convMul_apply, map_sum, hD, Finset.sum_add_distrib]
  exact add_comm _ _

theorem post_one (D : B →ₗ[R] B) (hD : ∀ a b, D (a * b) = a * D b + D a * b) :
    toConv (D ∘ₗ (1 : WithConv (FunctionAlgebra R G →ₗ[R] B)).ofConv) = 0 := by
  have h1 : D 1 = 0 := by simpa using hD 1 1
  refine WithConv.ofConv_injective (LinearMap.ext fun f => ?_)
  show D ((1 : WithConv (FunctionAlgebra R G →ₗ[R] B)) f) = 0
  rw [LinearMap.convOne_apply, Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]

section Tensor

variable {C : Type w} [CommRing C] [Algebra R C]

theorem lTensor_mul_of_leibniz (D : B →ₗ[R] B) (hD : ∀ a b, D (a * b) = a * D b + D a * b)
    (x y : C ⊗[R] B) :
    D.lTensor C (x * y) = x * D.lTensor C y + D.lTensor C x * y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']; abel
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']; abel
    | tmul a' b' => simp [hD, TensorProduct.tmul_add]

theorem rTensor_mul_of_leibniz (D : B →ₗ[R] B) (hD : ∀ a b, D (a * b) = a * D b + D a * b)
    (x y : B ⊗[R] C) :
    D.rTensor C (x * y) = x * D.rTensor C y + D.rTensor C x * y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']; abel
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']; abel
    | tmul a' b' => simp [hD, TensorProduct.add_tmul]

theorem map_mul_lift_sum {ι : Type*} (S : Finset ι) (U W : ι → B →ₗ[R] B)
    (π : B →ₗ[R] B →ₗ[R] B) (hπ : ∀ a b, π a b = ∑ i ∈ S, U i a * W i b) (x y : C ⊗[R] B) :
    TensorProduct.map (LinearMap.mul' R C) (TensorProduct.lift π)
        (tensorTensorTensorComm R _ _ _ _ (x ⊗ₜ y)) =
      ∑ i ∈ S, (U i).lTensor C x * (W i).lTensor C y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx', add_mul,
      Finset.sum_add_distrib]
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy', mul_add,
        Finset.sum_add_distrib]
    | tmul a' b' => simp [hπ, TensorProduct.tmul_sum]

theorem map_lift_mul_sum {ι : Type*} (S : Finset ι) (U W : ι → B →ₗ[R] B)
    (π : B →ₗ[R] B →ₗ[R] B) (hπ : ∀ a b, π a b = ∑ i ∈ S, U i a * W i b) (x y : B ⊗[R] C) :
    TensorProduct.map (TensorProduct.lift π) (LinearMap.mul' R C)
        (tensorTensorTensorComm R _ _ _ _ (x ⊗ₜ y)) =
      ∑ i ∈ S, (U i).rTensor C x * (W i).rTensor C y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx', add_mul,
      Finset.sum_add_distrib]
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy', mul_add,
        Finset.sum_add_distrib]
    | tmul a' b' => simp [hπ, TensorProduct.sum_tmul]

end Tensor

/-- The tautological point `g` of `G × G`. -/
abbrev pointFst (R : Type u) [CommRing R] (G : CategoryTheory.Grp (CommAlgCat.{u} R)ᵒᵖ) :
    WithConv (FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G ⊗[R] FunctionAlgebra R G) :=
  pointConv Algebra.TensorProduct.includeLeft

/-- The tautological point `p` of `G × G`. -/
abbrev pointSnd (R : Type u) [CommRing R] (G : CategoryTheory.Grp (CommAlgCat.{u} R)ᵒᵖ) :
    WithConv (FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G ⊗[R] FunctionAlgebra R G) :=
  pointConv Algebra.TensorProduct.includeRight

/-- The inverse of the point `g`. -/
abbrev pointFstInv (R : Type u) [CommRing R] (G : CategoryTheory.Grp (CommAlgCat.{u} R)ᵒᵖ) :
    WithConv (FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G ⊗[R] FunctionAlgebra R G) :=
  pointConv ((Algebra.TensorProduct.includeLeft :
    FunctionAlgebra R G →ₐ[R] FunctionAlgebra R G ⊗[R] FunctionAlgebra R G).comp
      (antipodeAlgHom R (FunctionAlgebra R G)))


/-- A tangent vector as an element of the convolution ring over `G × G`. -/
abbrev vectorPair (X : TangentLieAlgebra R G) :
    WithConv (FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G ⊗[R] FunctionAlgebra R G) :=
  vectorConv (FunctionAlgebra R G ⊗[R] FunctionAlgebra R G) X

theorem pointFst_mul_inv : (pointFst R G) * (pointFstInv R G) = 1 ∧ (pointFstInv R G) * (pointFst R
    G) = 1 := by
  let ι : FunctionAlgebra R G →ₐ[R] FunctionAlgebra R G ⊗[R] FunctionAlgebra R G :=
      Algebra.TensorProduct.includeLeft
  have h1 : ∀ u v : WithConv (FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G), u * v = 1 →
      toConv (ι.toLinearMap ∘ₗ u.ofConv) * toConv (ι.toLinearMap ∘ₗ v.ofConv) =
        (1 : WithConv (FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G ⊗[R] FunctionAlgebra R G)) :=
            by
    intro u v huv
    refine WithConv.ofConv_injective ?_
    rw [← LinearMap.algHom_comp_convMul_distrib, huv]
    ext f
    show ι ((1 : WithConv (FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G)) f) = (1 : WithConv
        (FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G ⊗[R] FunctionAlgebra R G)) f
    rw [LinearMap.convOne_apply, LinearMap.convOne_apply, AlgHom.commutes]
  exact ⟨h1 (toConv LinearMap.id) (toConv (antipode R)) LinearMap.id_mul_antipode,
    h1 (toConv (antipode R)) (toConv LinearMap.id) LinearMap.antipode_mul_id⟩

theorem lTensor_left_pointFst (X : TangentLieAlgebra R G) :
    toConv ((leftInvariantField G X).lTensor (FunctionAlgebra R G) ∘ₗ ((pointFst R G)).ofConv) = 0 ∧
      toConv ((rightInvariantField G X).lTensor (FunctionAlgebra R G) ∘ₗ ((pointFst R G)).ofConv) =
          0 ∧
      toConv ((leftInvariantField G X).lTensor (FunctionAlgebra R G) ∘ₗ ((pointFstInv R G)).ofConv)
          = 0 ∧
      toConv ((rightInvariantField G X).lTensor (FunctionAlgebra R G) ∘ₗ ((pointFstInv R
          G)).ofConv) = 0 := by
  have hL : leftInvariantField G X 1 = 0 := by simpa using leftInvariantField_mul G X 1 1
  have hR : rightInvariantField G X 1 = 0 := by simpa using rightInvariantField_mul G X 1 1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine WithConv.ofConv_injective (LinearMap.ext fun f => ?_) <;>
    simp [hL, hR]

theorem lTensor_pointSnd (X : TangentLieAlgebra R G) :
    toConv ((leftInvariantField G X).lTensor (FunctionAlgebra R G) ∘ₗ ((pointSnd R G)).ofConv) =
        (pointSnd R G) * vectorPair X ∧
      toConv ((rightInvariantField G X).lTensor (FunctionAlgebra R G) ∘ₗ ((pointSnd R G)).ofConv) =
          vectorPair X * (pointSnd R G) := by
  refine ⟨?_, ?_⟩ <;> refine WithConv.ofConv_injective (LinearMap.ext fun f => ?_)
  · exact (point_leftInvariantField (Algebra.TensorProduct.includeRight : FunctionAlgebra R G →ₐ[R]
      FunctionAlgebra R G ⊗[R] FunctionAlgebra R G) X f)
  · exact (point_rightInvariantField (Algebra.TensorProduct.includeRight : FunctionAlgebra R G
      →ₐ[R] FunctionAlgebra R G ⊗[R] FunctionAlgebra R G) X f)

theorem rTensor_pointFst (X : TangentLieAlgebra R G) :
    toConv ((leftInvariantField G X).rTensor (FunctionAlgebra R G) ∘ₗ ((pointFst R G)).ofConv) =
        (pointFst R G) * vectorPair X ∧
      toConv ((rightInvariantField G X).rTensor (FunctionAlgebra R G) ∘ₗ ((pointFst R G)).ofConv) =
          vectorPair X * (pointFst R G) ∧
      toConv ((leftInvariantField G X).rTensor (FunctionAlgebra R G) ∘ₗ ((pointSnd R G)).ofConv) =
          0 ∧
      toConv ((rightInvariantField G X).rTensor (FunctionAlgebra R G) ∘ₗ ((pointSnd R G)).ofConv) =
          0 := by
  have hL : leftInvariantField G X 1 = 0 := by simpa using leftInvariantField_mul G X 1 1
  have hR : rightInvariantField G X 1 = 0 := by simpa using rightInvariantField_mul G X 1 1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine WithConv.ofConv_injective (LinearMap.ext fun f => ?_)
  · exact (point_leftInvariantField (Algebra.TensorProduct.includeLeft : FunctionAlgebra R G →ₐ[R]
      FunctionAlgebra R G ⊗[R] FunctionAlgebra R G) X f)
  · exact (point_rightInvariantField (Algebra.TensorProduct.includeLeft : FunctionAlgebra R G →ₐ[R]
      FunctionAlgebra R G ⊗[R] FunctionAlgebra R G) X f)
  · simp [hL]
  · simp [hR]

theorem rTensor_pointFstInv (X : TangentLieAlgebra R G) :
    toConv ((leftInvariantField G X).rTensor (FunctionAlgebra R G) ∘ₗ ((pointFstInv R G)).ofConv) =
        -(vectorPair X * (pointFstInv R G)) ∧
      toConv ((rightInvariantField G X).rTensor (FunctionAlgebra R G) ∘ₗ ((pointFstInv R
          G)).ofConv) = -((pointFstInv R G) * vectorPair X) := by
  obtain ⟨hgi, hig⟩ := pointFst_mul_inv (R := R) (G := G)
  have key : ∀ (D : FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G), (∀ a b, D (a * b) = a * D b + D
      a * b) →
      toConv (D.rTensor (FunctionAlgebra R G) ∘ₗ ((pointFstInv R G)).ofConv) = -((pointFstInv R G)
          * toConv (D.rTensor (FunctionAlgebra R G) ∘ₗ ((pointFst R G)).ofConv) * (pointFstInv R
          G)) := by
    intro D hD
    have h := post_convMul (D.rTensor (FunctionAlgebra R G)) (rTensor_mul_of_leibniz D hD)
        (pointFst R G) (pointFstInv R G)
    rw [hgi, post_one _ (rTensor_mul_of_leibniz D hD)] at h
    calc toConv (D.rTensor (FunctionAlgebra R G) ∘ₗ ((pointFstInv R G)).ofConv) =
        (pointFstInv R G) * ((pointFst R G) * toConv (D.rTensor (FunctionAlgebra R G) ∘ₗ
            ((pointFstInv R G)).ofConv)) := by rw [← mul_assoc, hig, one_mul]
      _ = (pointFstInv R G) * -(toConv (D.rTensor (FunctionAlgebra R G) ∘ₗ ((pointFst R G)).ofConv)
          * (pointFstInv R G)) := by
          rw [eq_neg_of_add_eq_zero_right h.symm]
      _ = _ := by rw [conv_mul_neg, mul_assoc]
  obtain ⟨hl, hr, -, -⟩ := rTensor_pointFst X
  constructor
  · rw [key _ (leftInvariantField_mul G X), hl, ← mul_assoc, hig, one_mul]
  · rw [key _ (rightInvariantField_mul G X), hr, mul_assoc, mul_assoc, hgi, mul_one]

section Structures

variable (c t : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G)

/-- The bracket of the bivector `t^L - t^R`. -/
def twistBracket : FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G :=
  LieAlgebra.bivectorBracket (leftInvariantField G) (leftInvariantField G) t -
    LieAlgebra.bivectorBracket (rightInvariantField G) (rightInvariantField G) t

/-- The bracket of Semenov-Tian-Shansky of `-c` minus the image of `t` under conjugation. -/
def selfBracket : FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G :=
  LieAlgebra.bivectorBracket (leftInvariantField G) (rightInvariantField G) c -
      LieAlgebra.bivectorBracket (rightInvariantField G) (leftInvariantField G) c -
    LieAlgebra.bivectorBracket (rightInvariantField G - leftInvariantField G)
      (rightInvariantField G - leftInvariantField G) t

/-- Minus the right-invariant and the left-invariant fields. -/
def twoFields (v : Fin 2) : TangentLieAlgebra R G →ₗ[R] FunctionAlgebra R G →ₗ[R] FunctionAlgebra R
    G :=
  if v = 0 then -rightInvariantField G else leftInvariantField G

theorem twoFields_mul (v : Fin 2) (X : TangentLieAlgebra R G) (f g : FunctionAlgebra R G) :
    twoFields v X (f * g) = f * twoFields v X g + twoFields v X f * g := by
  unfold twoFields
  split_ifs
  · simp only [LinearMap.neg_apply, rightInvariantField_mul]; ring
  · exact leftInvariantField_mul G X f g

theorem twoFields_lie (v w : Fin 2) (X Y : TangentLieAlgebra R G) (f : FunctionAlgebra R G) :
    twoFields v X (twoFields w Y f) - twoFields w Y (twoFields v X f) =
      if v = w then twoFields v ⁅X, Y⁆ f else 0 := by
  fin_cases v <;> fin_cases w <;>
    simp [twoFields, rightInvariantField_lie, leftInvariantField_lie,
      rightInvariantField_leftInvariantField]

theorem bivectorBracket_neg_left {L B' : Type*} [AddCommGroup L] [Module R L] [CommRing B']
    [Algebra R B'] (U W : L →ₗ[R] B' →ₗ[R] B') (s : L ⊗[R] L) (f g : B') :
    LieAlgebra.bivectorBracket (-U) W s f g = -LieAlgebra.bivectorBracket U W s f g ∧
        LieAlgebra.bivectorBracket U (-W) s f g = -LieAlgebra.bivectorBracket U W s f g := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s s' hs hs' => simp only [map_add, LinearMap.add_apply, hs, hs', neg_add, and_self]
  | tmul x y => simp

theorem bivectorBracket_sub (U W : TangentLieAlgebra R G →ₗ[R] FunctionAlgebra R G →ₗ[R]
    FunctionAlgebra R G) (s : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G) (f g :
    FunctionAlgebra R G) :
    LieAlgebra.bivectorBracket (U - W) (U - W) s f g =
      LieAlgebra.bivectorBracket U U s f g - LieAlgebra.bivectorBracket U W s f g -
          LieAlgebra.bivectorBracket W U s f g + LieAlgebra.bivectorBracket W W s f g := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s s' hs hs' => simp only [map_add, LinearMap.add_apply, hs, hs']; ring
  | tmul x y => simp; ring

theorem twistBracket_eq : twistBracket t = LieAlgebra.halfEdgeBracket (twoFields (G := G))
    (fun v w : Fin 2 => if v = w then (if v = 0 then -t else t) else 0) := by
  refine LinearMap.ext₂ fun f g => ?_
  rw [LieAlgebra.halfEdgeBracket_apply]
  simp [twistBracket, twoFields, Fin.sum_univ_two, bivectorBracket_neg_left]
  ring

theorem selfBracket_eq : selfBracket c t = LieAlgebra.halfEdgeBracket (twoFields (G := G))
    (fun v w : Fin 2 => -t + LieAlgebra.orderSign R v w • c) := by
  refine LinearMap.ext₂ fun f g => ?_
  rw [LieAlgebra.halfEdgeBracket_apply]
  simp [selfBracket, twoFields, Fin.sum_univ_two, LieAlgebra.orderSign, bivectorBracket_neg_left,
    bivectorBracket_sub]
  ring

variable {c t}

theorem bivectorBracket_fields_eq (hAd : IsAdInvariant G c) :
    LieAlgebra.bivectorBracket (rightInvariantField G) (rightInvariantField G) c =
      LieAlgebra.bivectorBracket (leftInvariantField G) (leftInvariantField G) c := by
  refine LinearMap.ext₂ fun a b => ?_
  have e : ∀ (u : TangentLieAlgebra R G →ₗ[R] FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G) (s :
      TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G), LieAlgebra.bivectorBracket u u s a b =
      TensorProduct.lift ((LinearMap.mul R _).compl₁₂ (u.flip a) (u.flip b)) s := by
    intro u s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s s' hs hs' => simp only [map_add, LinearMap.add_apply, hs, hs']
    | tmul x y => simp
  rw [e, e, hAd a b]

theorem sum_trivectorValue_twoFields (hcs : TensorProduct.comm R _ _ c = c)
    (hAd : IsAdInvariant G c) (f g h : FunctionAlgebra R G) :
    ∑ v : Fin 2, LieAlgebra.trivectorValue (twoFields v) (twoFields v) (twoFields v) f g h
      (LieAlgebra.cartanTrivector R c) = 0 := by
  have hneg : ∀ (u : TangentLieAlgebra R G →ₗ[R] FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G) X,
      LieAlgebra.trivectorValue (-u) (-u) (-u) f g h X =
      -LieAlgebra.trivectorValue u u u f g h X := by
    intro u X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X Y hX hY => simp only [map_add, hX, hY, neg_add]
    | tmul x yz =>
      induction yz using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz, neg_add]
      | tmul y z => simp
  rw [Fin.sum_univ_two]
  simp only [twoFields, if_true, one_ne_zero, if_false, hneg]
  rw [LieAlgebra.trivectorValue_cartanTrivector_eq rightInvariantField_lie leftInvariantField_lie
    rightInvariantField_leftInvariantField hcs (bivectorBracket_fields_eq hAd), neg_add_cancel]

theorem twist_facts (ht : LieAlgebra.IsClassicalTwist R c t) :
    TensorProduct.comm R _ _ t = -t ∧ TensorProduct.comm R _ _ c = c ∧
      (∀ x : TangentLieAlgebra R G, ⁅x, c⁆ = 0) ∧
      LieAlgebra.classicalYangBaxter R t = -LieAlgebra.cartanTrivector R c :=
  ⟨comm_eq_neg_of_mem_span ht.2.1, ht.1.1, ht.1.2.1, ht.2.2⟩

theorem classicalYangBaxter_neg (t : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G) :
    LieAlgebra.classicalYangBaxter R (-t) = LieAlgebra.classicalYangBaxter R t := by
  simp [LieAlgebra.classicalYangBaxter, TensorProduct.neg_tmul, TensorProduct.tmul_neg]

theorem twistBracket_swap (ht : LieAlgebra.IsClassicalTwist R c t) (f g : FunctionAlgebra R G) :
    twistBracket t f g = -twistBracket t g f := by
  obtain ⟨hts, -, -, -⟩ := twist_facts ht
  rw [twistBracket_eq]
  refine LieAlgebra.halfEdgeBracket_swap (fun v w => ?_) f g
  rcases eq_or_ne v w with rfl | hvw
  · rw [if_pos rfl]; split_ifs <;> simp [hts]
  · rw [if_neg hvw, if_neg hvw.symm]; simp

theorem twistBracket_jacobi (ht : LieAlgebra.IsClassicalTwist R c t) (hAd : IsAdInvariant G c)
    (f g h : FunctionAlgebra R G) : twistBracket t f (twistBracket t g h) + twistBracket t g
        (twistBracket t h f) +
      twistBracket t h (twistBracket t f g) = 0 := by
  obtain ⟨hts, hcs, -, hyb⟩ := twist_facts ht
  simp only [twistBracket_eq]
  rw [LieAlgebra.halfEdgeBracket_jacobiator (fun v w => ?_) twoFields_mul twoFields_lie]
  · have key : ∀ v : Fin 2, LieAlgebra.yangBaxterTriple R (if v = 0 then -t else t)
        (if v = 0 then -t else t) (if v = 0 then -t else t) =
          -LieAlgebra.cartanTrivector R c := by
      intro v
      rw [← LieAlgebra.classicalYangBaxter_eq_triple]
      split_ifs <;> simp [classicalYangBaxter_neg, hyb]
    calc _ = ∑ a : Fin 2, LieAlgebra.trivectorValue (twoFields a) (twoFields a) (twoFields a) f g h
          (-LieAlgebra.cartanTrivector R c) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single a ?_ (by simp), Finset.sum_eq_single a ?_ (by simp)]
          · simp only [if_true, key]
          · intro d _ hd; simp [LieAlgebra.yangBaxterTriple, Ne.symm hd]
          · intro b _ hb
            refine Finset.sum_eq_zero fun d _ => ?_
            rcases eq_or_ne a d with rfl | had
            · simp [LieAlgebra.yangBaxterTriple, hb, Ne.symm hb]
            · simp [LieAlgebra.yangBaxterTriple, Ne.symm hb, had]
      _ = 0 := by simp [sum_trivectorValue_twoFields hcs hAd]
  · rcases eq_or_ne v w with rfl | hvw
    · rw [if_pos rfl]; split_ifs <;> simp [hts]
    · rw [if_neg hvw, if_neg hvw.symm]; simp

theorem selfBracket_swap (ht : LieAlgebra.IsClassicalTwist R c t) (f g : FunctionAlgebra R G) :
    selfBracket c t f g = -selfBracket c t g f := by
  obtain ⟨hts, hcs, -, -⟩ := twist_facts ht
  rw [selfBracket_eq]
  refine LieAlgebra.halfEdgeBracket_swap (fun v w => ?_) f g
  rw [map_add, map_neg, map_smul, hts, hcs, LieAlgebra.orderSign_swap, neg_smul, neg_add]

theorem selfBracket_jacobi (ht : LieAlgebra.IsClassicalTwist R c t) (hAd : IsAdInvariant G c)
    (f g h : FunctionAlgebra R G) :
    selfBracket c t f (selfBracket c t g h) + selfBracket c t g (selfBracket c t h f) +
      selfBracket c t h (selfBracket c t f g) = 0 := by
  obtain ⟨hts, hcs, hinv, hyb⟩ := twist_facts ht
  have hnt : TensorProduct.comm R _ _ (-t) = -(-t) := by rw [map_neg, hts]
  have hr : LieAlgebra.IsClassicalYangBaxter R (-t + c) := by
    have h := LieAlgebra.yangBaxterTriple_add_smul hinv hnt 1 1 1
    rw [one_smul, ← LieAlgebra.classicalYangBaxter_eq_triple, classicalYangBaxter_neg, hyb] at h
    rw [LieAlgebra.IsClassicalYangBaxter, h]
    simp
  rw [selfBracket_eq]
  have hJ := LieAlgebra.halfEdgeBracket_ordered_jacobiator (α := twoFields (G := G)) hnt hcs hinv
    hr twoFields_mul twoFields_lie f g h
  simp only [sum_trivectorValue_twoFields hcs hAd, neg_zero] at hJ
  exact hJ

theorem twistBracket_apply {ι : Type*} {T : Finset ι} {p q : ι → TangentLieAlgebra R G}
    (hT : t = ∑ i ∈ T, p i ⊗ₜ q i) (f g : FunctionAlgebra R G) :
    twistBracket t f g = ∑ i ∈ T, leftInvariantField G (p i) f * leftInvariantField G (q i) g -
      ∑ i ∈ T, rightInvariantField G (p i) f * rightInvariantField G (q i) g := by
  simp [twistBracket, hT, LinearMap.sum_apply]

/-- The comultiplication is a Poisson map for the bracket of a twist. -/
theorem comul_twistBracket (f g : FunctionAlgebra R G) :
    Coalgebra.comul (R := R) (twistBracket t f g) =
      (TensorProduct.map (LinearMap.mul' R (FunctionAlgebra R G)) (TensorProduct.lift (twistBracket
          t)) +
        TensorProduct.map (TensorProduct.lift (twistBracket t)) (LinearMap.mul' R (FunctionAlgebra
            R G)))
      (tensorTensorTensorComm R _ _ _ _ (Coalgebra.comul f ⊗ₜ Coalgebra.comul g)) := by
  obtain ⟨T, hT⟩ := TensorProduct.exists_finset t
  set L := fun i : TangentLieAlgebra R G => leftInvariantField G i
  set Rf := fun i : TangentLieAlgebra R G => rightInvariantField G i
  let ν : FunctionAlgebra R G →ₐ[R] FunctionAlgebra R G ⊗[R] FunctionAlgebra R G :=
      Bialgebra.comulAlgHom R (FunctionAlgebra R G)
  have hν : pointConv ν = (pointFst R G) * (pointSnd R G) := by
    refine WithConv.ofConv_injective (LinearMap.ext fun x => ?_)
    show Coalgebra.comul x = ((pointFst R G) * (pointSnd R G)) x
    rw [(ℛ R x).convMul_apply]
    simp [Algebra.TensorProduct.tmul_mul_tmul, (ℛ R x).eq]
  have hsplit : ∀ a b : FunctionAlgebra R G, twistBracket t a b =
      ∑ i ∈ T.disjSum T, (Sum.elim (fun j => L j.1) (fun j => -Rf j.1) i) a *
        (Sum.elim (fun j => L j.2) (fun j => Rf j.2) i) b := by
    intro a b
    rw [twistBracket_apply hT, Finset.sum_disjSum]
    simp [L, Rf, sub_eq_add_neg]
  have hpt : ∀ (D : FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G) x, D.lTensor (FunctionAlgebra R
      G) (Coalgebra.comul (R := R) x) =
      (toConv (D.lTensor (FunctionAlgebra R G) ∘ₗ ((pointFst R G) * (pointSnd R G)).ofConv)) x ∧
      D.rTensor (FunctionAlgebra R G) (Coalgebra.comul (R := R) x) =
      (toConv (D.rTensor (FunctionAlgebra R G) ∘ₗ ((pointFst R G) * (pointSnd R G)).ofConv)) x :=
          fun D x => by
    rw [← hν]; exact ⟨rfl, rfl⟩
  have e1 : ∀ X x, (L X).lTensor (FunctionAlgebra R G) (Coalgebra.comul (R := R) x) = ((pointFst R
      G) * (pointSnd R G) * vectorPair X) x := by
    intro X x
    rw [(hpt _ x).1, post_convMul _ (lTensor_mul_of_leibniz _ (leftInvariantField_mul G X)),
      (lTensor_left_pointFst X).1, (lTensor_pointSnd X).1, zero_mul, zero_add, mul_assoc]
  have e2 : ∀ X x, (Rf X).lTensor (FunctionAlgebra R G) (Coalgebra.comul (R := R) x) = ((pointFst R
      G) * vectorPair X * (pointSnd R G)) x := by
    intro X x
    rw [(hpt _ x).1, post_convMul _ (lTensor_mul_of_leibniz _ (rightInvariantField_mul G X)),
      (lTensor_left_pointFst X).2.1, (lTensor_pointSnd X).2, zero_mul, zero_add, mul_assoc]
  have e3 : ∀ X x, (L X).rTensor (FunctionAlgebra R G) (Coalgebra.comul (R := R) x) = ((pointFst R
      G) * vectorPair X * (pointSnd R G)) x := by
    intro X x
    rw [(hpt _ x).2, post_convMul _ (rTensor_mul_of_leibniz _ (leftInvariantField_mul G X)),
      (rTensor_pointFst X).1, (rTensor_pointFst X).2.2.1, mul_zero, add_zero]
  have e4 : ∀ X x, (Rf X).rTensor (FunctionAlgebra R G) (Coalgebra.comul (R := R) x) = (vectorPair
      X * (pointFst R G) * (pointSnd R G)) x := by
    intro X x
    rw [(hpt _ x).2, post_convMul _ (rTensor_mul_of_leibniz _ (rightInvariantField_mul G X)),
      (rTensor_pointFst X).2.1, (rTensor_pointFst X).2.2.2, mul_zero, add_zero]
  have f1 : ∀ X x, Coalgebra.comul (R := R) (L X x) = ((pointFst R G) * (pointSnd R G) * vectorPair
      X) x := fun X x => by
    rw [← hν]; exact point_leftInvariantField ν X x
  have f2 : ∀ X x, Coalgebra.comul (R := R) (Rf X x) = (vectorPair X * (pointFst R G) * (pointSnd R
      G)) x := fun X x => by
    rw [mul_assoc, ← hν]; exact point_rightInvariantField ν X x
  rw [LinearMap.add_apply, map_mul_lift_sum _ _ _ _ hsplit, map_lift_mul_sum _ _ _ _ hsplit,
    twistBracket_apply hT]
  simp only [map_sub, map_sum, Bialgebra.comul_mul, Finset.sum_disjSum, Sum.elim_inl,
    Sum.elim_inr, LinearMap.lTensor_neg, LinearMap.rTensor_neg, LinearMap.neg_apply,
    e1, e2, e3, e4, neg_mul, Finset.sum_neg_distrib]
  simp only [L, Rf] at f1 f2
  simp only [f1, f2]
  ring

/-- Conjugation is a Poisson action of the group of the twist on the self bracket. -/
theorem coaction_selfBracket (hAd : IsAdInvariant G c) (ρ : FunctionAlgebra R G →ₐ[R]
    FunctionAlgebra R G ⊗[R] FunctionAlgebra R G)
    (hρ : pointConv ρ = (pointFst R G) * (pointSnd R G) * (pointFstInv R G)) (f k : FunctionAlgebra
        R G) :
    ρ (selfBracket c t f k) =
      (TensorProduct.map (LinearMap.mul' R (FunctionAlgebra R G)) (TensorProduct.lift (selfBracket
          c t)) +
        TensorProduct.map (TensorProduct.lift (twistBracket t)) (LinearMap.mul' R (FunctionAlgebra
            R G)))
      (tensorTensorTensorComm R _ _ _ _ (ρ f ⊗ₜ ρ k)) := by
  obtain ⟨hgi, hig⟩ := pointFst_mul_inv (R := R) (G := G)
  obtain ⟨T, hT⟩ := TensorProduct.exists_finset t
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset c
  set L := fun i : TangentLieAlgebra R G => leftInvariantField G i
  set Rf := fun i : TangentLieAlgebra R G => rightInvariantField G i
  have hPsplit : ∀ a b : FunctionAlgebra R G, twistBracket t a b =
      ∑ i ∈ T.disjSum T, (Sum.elim (fun j => L j.1) (fun j => -Rf j.1) i) a *
        (Sum.elim (fun j => L j.2) (fun j => Rf j.2) i) b := by
    intro a b
    rw [twistBracket_apply hT, Finset.sum_disjSum]
    simp [L, Rf, sub_eq_add_neg]
  have hπ : ∀ a b : FunctionAlgebra R G, selfBracket c t a b =
      ∑ i ∈ S, L i.1 a * Rf i.2 b - ∑ i ∈ S, Rf i.1 a * L i.2 b -
        ∑ i ∈ T, (Rf i.1 - L i.1) a * (Rf i.2 - L i.2) b := by
    intro a b
    simp [selfBracket, hS, hT, LinearMap.sum_apply, L, Rf]
  have hπsplit : ∀ a b : FunctionAlgebra R G, selfBracket c t a b =
      ∑ i ∈ (S.disjSum S).disjSum T,
        (Sum.elim (Sum.elim (fun j => L j.1) (fun j => -Rf j.1))
          (fun j => -(Rf j.1 - L j.1)) i) a *
        (Sum.elim (Sum.elim (fun j => Rf j.2) (fun j => L j.2))
          (fun j => Rf j.2 - L j.2) i) b := by
    intro a b
    rw [hπ]
    simp [Finset.sum_disjSum, sub_eq_add_neg, add_mul, mul_add, Finset.sum_add_distrib]
    abel
  have hpt : ∀ (D : FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G) x, D.lTensor (FunctionAlgebra R
      G) (ρ x) =
      (toConv (D.lTensor (FunctionAlgebra R G) ∘ₗ ((pointFst R G) * (pointSnd R G) * (pointFstInv R
          G)).ofConv)) x ∧
      D.rTensor (FunctionAlgebra R G) (ρ x) = (toConv (D.rTensor (FunctionAlgebra R G) ∘ₗ
          ((pointFst R G) * (pointSnd R G) * (pointFstInv R G)).ofConv)) x := fun D x => by
    rw [← hρ]; exact ⟨rfl, rfl⟩
  -- the fields on the variety and on the group
  have e1 : ∀ X x, (L X).lTensor (FunctionAlgebra R G) (ρ x) = ((pointFst R G) * ((pointSnd R G) *
      vectorPair X) * (pointFstInv R G)) x := by
    intro X x
    have hD := lTensor_mul_of_leibniz (C := FunctionAlgebra R G) _ (leftInvariantField_mul G X)
    rw [(hpt _ x).1, post_convMul _ hD, post_convMul _ hD, (lTensor_left_pointFst X).1,
      (lTensor_pointSnd X).1, (lTensor_left_pointFst X).2.2.1, zero_mul, zero_add, mul_zero,
      add_zero]
  have e2 : ∀ X x, (Rf X).lTensor (FunctionAlgebra R G) (ρ x) = ((pointFst R G) * (vectorPair X *
      (pointSnd R G)) * (pointFstInv R G)) x := by
    intro X x
    have hD := lTensor_mul_of_leibniz (C := FunctionAlgebra R G) _ (rightInvariantField_mul G X)
    rw [(hpt _ x).1, post_convMul _ hD, post_convMul _ hD, (lTensor_left_pointFst X).2.1,
      (lTensor_pointSnd X).2, (lTensor_left_pointFst X).2.2.2, zero_mul, zero_add, mul_zero,
      add_zero]
  have e3 : ∀ X x, (L X).rTensor (FunctionAlgebra R G) (ρ x) =
      ((pointFst R G) * (vectorPair X * (pointSnd R G)) * (pointFstInv R G) - (pointFst R G) *
          ((pointSnd R G) * vectorPair X) * (pointFstInv R G)) x := by
    intro X x
    have hD := rTensor_mul_of_leibniz (C := FunctionAlgebra R G) _ (leftInvariantField_mul G X)
    rw [(hpt _ x).2, post_convMul _ hD, post_convMul _ hD, (rTensor_pointFst X).1,
      (rTensor_pointFst X).2.2.1, (rTensor_pointFstInv X).1, mul_zero, add_zero, conv_mul_neg,
      ← sub_eq_add_neg]
    simp only [mul_assoc]
  have e4 : ∀ X x, (Rf X).rTensor (FunctionAlgebra R G) (ρ x) =
      (vectorPair X * ((pointFst R G) * (pointSnd R G) * (pointFstInv R G)) - (pointFst R G) *
          (pointSnd R G) * (pointFstInv R G) * vectorPair X) x := by
    intro X x
    have hD := rTensor_mul_of_leibniz (C := FunctionAlgebra R G) _ (rightInvariantField_mul G X)
    rw [(hpt _ x).2, post_convMul _ hD, post_convMul _ hD, (rTensor_pointFst X).2.1,
      (rTensor_pointFst X).2.2.2, (rTensor_pointFstInv X).2, mul_zero, add_zero, conv_mul_neg,
      ← sub_eq_add_neg]
    simp only [mul_assoc]
  have f1 : ∀ X x, ρ (L X x) = ((pointFst R G) * (pointSnd R G) * (pointFstInv R G) * vectorPair X)
      x := fun X x => by
    rw [← hρ]; exact point_leftInvariantField ρ X x
  have f2 : ∀ X x, ρ (Rf X x) = (vectorPair X * ((pointFst R G) * (pointSnd R G) * (pointFstInv R
      G))) x := fun X x => by
    rw [← hρ]; exact point_rightInvariantField ρ X x
  -- invariance of `c` at the point `g`
  have hg : ∀ a b, ∑ i ∈ S, (vectorPair i.1 * (pointFst R G)) a * (vectorPair i.2 * (pointFst R G))
      b =
      ∑ i ∈ S, ((pointFst R G) * vectorPair i.1) a * ((pointFst R G) * vectorPair i.2) b := by
    intro a b
    have h := congrArg (Algebra.TensorProduct.includeLeft : FunctionAlgebra R G →ₐ[R]
        FunctionAlgebra R G ⊗[R] FunctionAlgebra R G) (hAd a b)
    simp only [hS, map_sum, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.flip_apply,
      LinearMap.mul_apply', map_mul, point_leftInvariantField, point_rightInvariantField] at h
    exact h
  have hc1 : ∑ i ∈ S, ((pointFst R G) * (pointSnd R G) * (pointFstInv R G) * vectorPair i.1) f *
      (vectorPair i.2 * ((pointFst R G) * (pointSnd R G) * (pointFstInv R G))) k =
      ∑ i ∈ S, ((pointFst R G) * ((pointSnd R G) * vectorPair i.1) * (pointFstInv R G)) f *
          ((pointFst R G) * (vectorPair i.2 * (pointSnd R G)) * (pointFstInv R G)) k := by
    have h := sum_mul_conv_right (sum_mul_conv_left hg ((pointFst R G) * (pointSnd R G) *
        (pointFstInv R G)) 1) (pointFstInv R G) ((pointSnd R G) * (pointFstInv R G)) f k
    simpa only [mul_assoc, one_mul, hgi, mul_one, ← mul_assoc (pointFstInv R G) (pointFst R G),
        hig] using h
  have hc2 : ∑ i ∈ S, (vectorPair i.1 * ((pointFst R G) * (pointSnd R G) * (pointFstInv R G))) f *
      ((pointFst R G) * (pointSnd R G) * (pointFstInv R G) * vectorPair i.2) k =
      ∑ i ∈ S, ((pointFst R G) * (vectorPair i.1 * (pointSnd R G)) * (pointFstInv R G)) f *
          ((pointFst R G) * ((pointSnd R G) * vectorPair i.2) * (pointFstInv R G)) k := by
    have h := sum_mul_conv_right (sum_mul_conv_left hg 1 ((pointFst R G) * (pointSnd R G) *
        (pointFstInv R G))) ((pointSnd R G) * (pointFstInv R G)) (pointFstInv R G) f k
    simpa only [mul_assoc, one_mul, hgi, mul_one, ← mul_assoc (pointFstInv R G) (pointFst R G),
        hig] using h
  rw [LinearMap.add_apply, map_mul_lift_sum _ _ _ _ hπsplit, map_lift_mul_sum _ _ _ _ hPsplit,
    hπ]
  simp only [map_sub, map_sum, map_mul, LinearMap.sub_apply, Finset.sum_disjSum, Sum.elim_inl,
    Sum.elim_inr, LinearMap.lTensor_neg, LinearMap.rTensor_neg, LinearMap.neg_apply,
    LinearMap.lTensor_sub, e1, e2, e3, e4, f1, f2, hc1, hc2]
  show _ = _
  simp only [WithConv.ofConv_sub, LinearMap.sub_apply, neg_mul, Finset.sum_neg_distrib]
  ring

end Structures

section Group

variable (c t : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G) [Invertible (2 : R)]

/-- The Poisson group of a classical twist. -/
def twistGroup (ht : LieAlgebra.IsClassicalTwist R c t) (hAd : IsAdInvariant G c) :
    PoissonGroup R G where
  bracket := twistBracket t
  bracket_self f := by
    refine (smul_eq_zero_iff_eq (isUnit_of_invertible (2 : R)).unit).1 ?_
    rw [Units.smul_def, IsUnit.unit_spec, two_smul]
    nth_rw 2 [twistBracket_swap ht f f]
    exact add_neg_cancel _
  jacobi a b d := by
    have h := twistBracket_jacobi ht hAd a b d
    rw [twistBracket_swap ht d (twistBracket t a b), twistBracket_swap ht d a, map_neg] at h
    linear_combination h
  leibniz a b d := by
    rw [twistBracket_eq]
    exact LieAlgebra.halfEdgeBracket_leibniz twoFields_mul a b d
  comul_bracket a b := comul_twistBracket a b

/-- The self bracket as a Poisson algebra. -/
def selfPoisson (ht : LieAlgebra.IsClassicalTwist R c t) (hAd : IsAdInvariant G c) :
    PoissonAlgebra R (FunctionAlgebra R G) where
  bracket := selfBracket c t
  bracket_self f := by
    refine (smul_eq_zero_iff_eq (isUnit_of_invertible (2 : R)).unit).1 ?_
    rw [Units.smul_def, IsUnit.unit_spec, two_smul]
    nth_rw 2 [selfBracket_swap ht f f]
    exact add_neg_cancel _
  jacobi a b d := by
    have h := selfBracket_jacobi ht hAd a b d
    rw [selfBracket_swap ht d (selfBracket c t a b), selfBracket_swap ht d a, map_neg] at h
    linear_combination h
  leibniz a b d := by
    rw [selfBracket_eq]
    exact LieAlgebra.halfEdgeBracket_leibniz twoFields_mul a b d

end Group

end HopfAlgebra

end
