import Canon.Algebra.Lie.Bialgebra.QuasiPoisson
import Canon.Lemmas.Lie.HalfEdgeBracket

/-!
# Invariant vector fields and the trivector of an invariant tensor

The right-invariant fields of an affine group reverse the bracket of the Lie algebra, the
left-invariant fields preserve it, and the two families commute.  For two commuting actions of
this kind with the same bivector of a symmetric tensor `c`, the trivectors of `[c₁₂, c₁₃]` in the
two actions agree.

## Main results

* `HopfAlgebra.rightInvariantField_lie`, `HopfAlgebra.leftInvariantField_lie`: the brackets.
* `HopfAlgebra.rightInvariantField_leftInvariantField`: the two families commute.
* `LieAlgebra.trivectorValue_cartanTrivector_eq`: the two trivectors agree.
-/

open TensorProduct

noncomputable section

namespace LieAlgebra

variable {R : Type*} [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L]
  {B : Type*} [CommRing B] [Algebra R B]

/-- A tensor of three legs is evaluated on a bracket of two tensors by a middle form. -/
theorem trivectorValue_legBracketOne (u v w : L →ₗ[R] B →ₗ[R] B) (f g h : B) (s t : L ⊗[R] L) :
    trivectorValue u v w f g h (legBracketOne R s t) =
      middleForm (v.flip g) (w.flip h)
        ((LieModule.toEnd R L L : L →ₗ[R] Module.End R L).compr₂ (u.flip f))
        (TensorProduct.comm R L L s) t := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s s' hs hs' => simp only [map_add, LinearMap.add_apply, hs, hs']
  | tmul x y =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | tmul p q => simp; ring

/-- The middle form is linear in its middle map. -/
theorem middleForm_sub (u z : L →ₗ[R] B) (m m' : L →ₗ[R] L →ₗ[R] B) (s t : L ⊗[R] L) :
    middleForm u z (m - m') s t = middleForm u z m s t - middleForm u z m' s t := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s s' hs hs' => simp only [map_add, LinearMap.add_apply, hs, hs']; ring
  | tmul x y =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => simp only [map_add, ht, ht']; ring
    | tmul p q => simp; ring

/-- Reading the middle form from the other end. -/
theorem middleForm_comm (u z : L →ₗ[R] B) (m : L →ₗ[R] L →ₗ[R] B) (s t : L ⊗[R] L) :
    middleForm u z m s t =
      middleForm z u m.flip (TensorProduct.comm R L L t) (TensorProduct.comm R L L s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s s' hs hs' => simp only [map_add, LinearMap.add_apply, hs, hs']
  | tmul x y =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => simp only [map_add, LinearMap.add_apply, ht, ht']
    | tmul p q => simp; ring

/-- Two actions with the same bivector of `c` may replace each other in the first two legs of a
middle form with an outer derivative. -/
theorem middleForm_congr_left {U W : L →ₗ[R] B →ₗ[R] B} {c : L ⊗[R] L}
    (hUW : bivectorBracket U U c = bivectorBracket W W c) (z : L →ₗ[R] B) (m : L →ₗ[R] B)
    (g : B) (t : L ⊗[R] L) :
    middleForm (U.flip g) z (U.compl₂ m) c t = middleForm (W.flip g) z (W.compl₂ m) c t := by
  have key : ∀ (V : L →ₗ[R] B →ₗ[R] B) (p q : L), middleForm (V.flip g) z (V.compl₂ m) c (p ⊗ₜ q) =
      bivectorBracket V V c g (m p) * z q := by
    intro V p q
    clear hUW
    induction c using TensorProduct.induction_on with
    | zero => simp
    | add s s' hs hs' => simp only [map_add, LinearMap.add_apply, hs, hs', add_mul]
    | tmul x y => simp
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul p q => rw [key, key, hUW]

/-- For commuting actions `A`, reversing brackets, and `A'`, preserving them, with the same
bivector of a symmetric tensor `c`, the trivectors of `c` in the two actions agree. -/
theorem trivectorValue_cartanTrivector_eq {A A' : L →ₗ[R] B →ₗ[R] B}
    (hA : ∀ x y f, A ⁅x, y⁆ f = A y (A x f) - A x (A y f))
    (hA' : ∀ x y f, A' ⁅x, y⁆ f = A' x (A' y f) - A' y (A' x f))
    (hAA' : ∀ x y f, A x (A' y f) = A' y (A x f)) {c : L ⊗[R] L}
    (hc : TensorProduct.comm R L L c = c)
    (hinv : bivectorBracket A A c = bivectorBracket A' A' c) (f g h : B) :
    trivectorValue A A A f g h (cartanTrivector R c) =
      trivectorValue A' A' A' f g h (cartanTrivector R c) := by
  have hA₂ : (LieModule.toEnd R L L : L →ₗ[R] Module.End R L).compr₂ (A.flip f) =
      (A.compl₂ (A.flip f)).flip - A.compl₂ (A.flip f) := by
    ext x y; simp [hA]
  have hA'₂ : (LieModule.toEnd R L L : L →ₗ[R] Module.End R L).compr₂ (A'.flip f) =
      A'.compl₂ (A'.flip f) - (A'.compl₂ (A'.flip f)).flip := by
    ext x y; simp [hA']
  have hmix : (A'.compl₂ (A.flip f)).flip = A.compl₂ (A'.flip f) := by
    ext x y; simp [hAA']
  have hflip : ∀ (U : L →ₗ[R] B →ₗ[R] B) (g h : B), middleForm (U.flip g) (U.flip h)
      (U.compl₂ (U.flip f)).flip c c = middleForm (U.flip h) (U.flip g) (U.compl₂ (U.flip f)) c c := by
    intro U g h
    rw [middleForm_comm (m := (U.compl₂ (U.flip f)).flip), hc, LinearMap.flip_flip]
  have hswap : ∀ g h : B, middleForm (A'.flip g) (A.flip h) (A'.compl₂ (A.flip f)) c c =
      middleForm (A.flip h) (A'.flip g) (A.compl₂ (A'.flip f)) c c := by
    intro g h
    rw [middleForm_comm, hc, hmix]
  rw [cartanTrivector_eq_legBracketOne, trivectorValue_legBracketOne,
    trivectorValue_legBracketOne, hc, hA₂, hA'₂, middleForm_sub, middleForm_sub, hflip, hflip,
    middleForm_congr_left hinv (A.flip h) (A.flip f) g c,
    middleForm_congr_left hinv (A.flip g) (A.flip f) h c,
    ← middleForm_congr_left hinv (A'.flip h) (A'.flip f) g c,
    ← middleForm_congr_left hinv (A'.flip g) (A'.flip f) h c, hswap, hswap]

end LieAlgebra

namespace HopfAlgebra

section Coaction

variable {R : Type*} [CommRing R] {H : Type*} [AddCommGroup H] [Module R H] [Coalgebra R H]

/-- Applying `E` and then `D` in the first leg of the coproduct applies `E ⊗ D` to it. -/
theorem coactionField_comul_comp (D E : Module.Dual R H) (f : H) :
    coactionField Coalgebra.comul D (coactionField Coalgebra.comul E f) =
      coactionField Coalgebra.comul
        (LinearMap.mul' R R ∘ₗ TensorProduct.map E D ∘ₗ Coalgebra.comul) f := by
  have h1 : ∀ x : H ⊗[R] H, Coalgebra.comul (R := R) (TensorProduct.lid R H (E.rTensor H x)) =
      TensorProduct.lid R _ (E.rTensor _ ((Coalgebra.comul (R := R) (A := H)).lTensor H x)) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp
  have h2 : ∀ x : (H ⊗[R] H) ⊗[R] H, TensorProduct.lid R H (D.rTensor H
      (TensorProduct.lid R _ (E.rTensor _ (TensorProduct.assoc R H H H x)))) =
        TensorProduct.lid R H ((LinearMap.mul' R R ∘ₗ TensorProduct.map E D).rTensor H x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul z c =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
      | tmul a b => simp [smul_smul]
  simp only [coactionField, LinearMap.mk₂_apply]
  rw [h1, ← Coalgebra.coassoc_apply, h2]
  simp only [LinearMap.rTensor_comp_apply, ← LinearMap.comp_assoc]

/-- Applying `E` and then `D` in the last leg of the coproduct applies `D ⊗ E` to it. -/
theorem coactionField_comm_comul_comp (D E : Module.Dual R H) (f : H) :
    coactionField ((TensorProduct.comm R H H).toLinearMap ∘ₗ Coalgebra.comul) D
        (coactionField ((TensorProduct.comm R H H).toLinearMap ∘ₗ Coalgebra.comul) E f) =
      coactionField ((TensorProduct.comm R H H).toLinearMap ∘ₗ Coalgebra.comul)
        (LinearMap.mul' R R ∘ₗ TensorProduct.map D E ∘ₗ Coalgebra.comul) f := by
  have h1 : ∀ x : H ⊗[R] H, Coalgebra.comul (R := R)
      (TensorProduct.lid R H (E.rTensor H (TensorProduct.comm R H H x))) =
      TensorProduct.rid R _ (E.lTensor _ ((Coalgebra.comul (R := R) (A := H)).rTensor H x)) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp
  have h2 : ∀ x : H ⊗[R] (H ⊗[R] H), TensorProduct.lid R H (D.rTensor H (TensorProduct.comm R H H
      (TensorProduct.rid R _ (E.lTensor _ ((TensorProduct.assoc R H H H).symm x))))) =
        TensorProduct.lid R H ((LinearMap.mul' R R ∘ₗ TensorProduct.map D E).rTensor H
          (TensorProduct.comm R H (H ⊗[R] H) x)) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a z =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add b c hb hc => simp only [TensorProduct.tmul_add, map_add, hb, hc]
      | tmul b c => simp [smul_smul, mul_comm]
  have h3 : ∀ x : H ⊗[R] H, TensorProduct.comm R H (H ⊗[R] H)
      ((Coalgebra.comul (R := R) (A := H)).lTensor H x) =
        (Coalgebra.comul (R := R) (A := H)).rTensor H (TensorProduct.comm R H H x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp
  simp only [coactionField, LinearMap.mk₂_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply]
  rw [h1, ← Coalgebra.coassoc_symm_apply, h2, h3]
  simp only [← LinearMap.rTensor_comp_apply, LinearMap.comp_assoc]

/-- The fields of the two legs of the coproduct commute. -/
theorem coactionField_comul_comm (D E : Module.Dual R H) (f : H) :
    coactionField Coalgebra.comul D
        (coactionField ((TensorProduct.comm R H H).toLinearMap ∘ₗ Coalgebra.comul) E f) =
      coactionField ((TensorProduct.comm R H H).toLinearMap ∘ₗ Coalgebra.comul) E
        (coactionField Coalgebra.comul D f) := by
  have h1 : ∀ x : H ⊗[R] H, Coalgebra.comul (R := R)
      (TensorProduct.lid R H (E.rTensor H (TensorProduct.comm R H H x))) =
      TensorProduct.rid R _ (E.lTensor _ ((Coalgebra.comul (R := R) (A := H)).rTensor H x)) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp
  have h1' : ∀ x : H ⊗[R] H, Coalgebra.comul (R := R) (TensorProduct.lid R H (D.rTensor H x)) =
      TensorProduct.lid R _ (D.rTensor _ ((Coalgebra.comul (R := R) (A := H)).lTensor H x)) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp
  have h2 : ∀ x : (H ⊗[R] H) ⊗[R] H,
      TensorProduct.lid R H (D.rTensor H (TensorProduct.rid R _ (E.lTensor _ x))) =
        TensorProduct.lid R H (E.rTensor H (TensorProduct.comm R H H
          (TensorProduct.lid R _ (D.rTensor _ (TensorProduct.assoc R H H H x))))) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul z c =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
      | tmul a b => simp [smul_smul, mul_comm]
  simp only [coactionField, LinearMap.mk₂_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply]
  rw [h1, h1', h2, Coalgebra.coassoc_apply]

end Coaction

universe u

variable {R : Type u} [CommRing R] {G : CategoryTheory.Grp (CommAlgCat.{u} R)ᵒᵖ}

/-- The bracket of tangent vectors is the commutator of convolutions. -/
theorem toDual_lie (X Y : TangentLieAlgebra R G) :
    TangentLieAlgebra.toDual R G ⁅X, Y⁆ =
      LinearMap.mul' R R ∘ₗ
          TensorProduct.map (TangentLieAlgebra.toDual R G X) (TangentLieAlgebra.toDual R G Y) ∘ₗ
            Coalgebra.comul -
        LinearMap.mul' R R ∘ₗ
          TensorProduct.map (TangentLieAlgebra.toDual R G Y) (TangentLieAlgebra.toDual R G X) ∘ₗ
            Coalgebra.comul :=
  rfl

/-- Right-invariant fields reverse the bracket. -/
theorem rightInvariantField_lie (X Y : TangentLieAlgebra R G) (f : FunctionAlgebra R G) :
    rightInvariantField G ⁅X, Y⁆ f =
      rightInvariantField G Y (rightInvariantField G X f) -
        rightInvariantField G X (rightInvariantField G Y f) := by
  simp only [rightInvariantField, LinearMap.comp_apply, toDual_lie, map_sub, LinearMap.sub_apply,
    coactionField_comul_comp]

/-- Left-invariant fields preserve the bracket. -/
theorem leftInvariantField_lie (X Y : TangentLieAlgebra R G) (f : FunctionAlgebra R G) :
    leftInvariantField G ⁅X, Y⁆ f =
      leftInvariantField G X (leftInvariantField G Y f) -
        leftInvariantField G Y (leftInvariantField G X f) := by
  simp only [leftInvariantField, LinearMap.comp_apply, toDual_lie, map_sub, LinearMap.sub_apply,
    coactionField_comm_comul_comp]

/-- A right-invariant field commutes with a left-invariant field. -/
theorem rightInvariantField_leftInvariantField (X Y : TangentLieAlgebra R G)
    (f : FunctionAlgebra R G) :
    rightInvariantField G X (leftInvariantField G Y f) =
      leftInvariantField G Y (rightInvariantField G X f) :=
  coactionField_comul_comm _ _ f

end HopfAlgebra
