/-
Bijections between bimodules that are linear along isomorphisms of algebras.
-/
import Canon.Lemmas.Morita.Monoidal
import Canon.Morita.Companion

/-!
# Bimodules marked by an isomorphism of algebras

A bimodule `f : A ⟶ B` is marked by an isomorphism of algebras `e : A ≃ B` when it is `A` itself,
with `B` acting through `e⁻¹`. In a composite of bimodules such a factor can be left out, if the
actions on the other factors are changed along `e`. So the composite `f ≫ X ≫ T` of a marked
bimodule, a bimodule `X` and a composite `T` of marked bimodules around a bimodule `P` is a
relative tensor product of `X` and `P`.

## Main definitions

* `FurtherTheorems.FrobeniusTheories.Coordinate f e`: a marking of `f` by `e`.
* `FurtherTheorems.FrobeniusTheories.SemilinearIso e e' T P`: a bijection `T ≃ P` that is linear
  along `e` on the left and along `e'` on the right.
* `FurtherTheorems.FrobeniusTheories.SemilinearIso.pairMap`,
  `FurtherTheorems.FrobeniusTheories.SemilinearIso.liftPair`: the elements of `f ≫ X ≫ T` given by
  an element of `X` and an element of `P`, and the linear maps out of `f ≫ X ≫ T`.
* `FurtherTheorems.FrobeniusTheories.isoIdOfPair`: an isomorphism of `f ≫ X ≫ T` with an identity.
-/

universe u

open CategoryTheory Bicategory MulOpposite Morita Morita.Alg2 Morita.Bimodule
open scoped TensorProduct

namespace FurtherTheorems.FrobeniusTheories

variable {k : Type u} [CommRing k]

/-- The coordinate of a bimodule `f` marked by an isomorphism of algebras `e : A ≃ B`: a linear
bijection with `A` that turns the actions of `A` and `B` on `f` into multiplications, through
`e⁻¹` for `B`. -/
structure Coordinate {A B : Alg2.{u} k} (f : A ⟶ B) (e : A.carrier ≃ₐ[k] B.carrier) where
  /-- The bijection. -/
  toEquiv : f.carrier ≃ₗ[k] A.carrier
  /-- It turns the left action into the multiplication. -/
  map_lsmul' : ∀ a x, toEquiv (f.str.lsmul a x) = a * toEquiv x
  /-- It turns the right action into the multiplication. -/
  map_rsmul' : ∀ b x, toEquiv (f.str.rsmul (op (e b)) x) = toEquiv x * b

/-- A bijection from a bimodule `T` to a bimodule `P` that is linear along isomorphisms of the
algebras on the left and on the right. -/
structure SemilinearIso {A B C D : Alg2.{u} k} (e : A.carrier ≃ₐ[k] B.carrier)
    (e' : C.carrier ≃ₐ[k] D.carrier) (T : A ⟶ C) (P : B ⟶ D) where
  /-- The bijection. -/
  toEquiv : T.carrier ≃ₗ[k] P.carrier
  /-- It is linear along `e`. -/
  map_lsmul' : ∀ a t, toEquiv (T.str.lsmul a t) = P.str.lsmul (e a) (toEquiv t)
  /-- It is linear along `e'`. -/
  map_rsmul' : ∀ c t, toEquiv (T.str.rsmul (op c) t) = P.str.rsmul (op (e' c)) (toEquiv t)

namespace Coordinate

variable {A B A' B' : Alg2.{u} k}

/-- The companion of an isomorphism of algebras is marked by it. -/
def ofCompanion (e : A.carrier ≃ₐ[k] B.carrier) : Coordinate (companion e) e where
  toEquiv := LinearEquiv.refl k A.carrier
  map_lsmul' _ _ := rfl
  map_rsmul' b (x : A.carrier) := by
    show x * e.symm (e b) = x * b
    rw [AlgEquiv.symm_apply_apply]

/-- The identity bimodule is marked by the identity. -/
def id (A : Alg2.{u} k) : Coordinate (𝟙 A) (AlgEquiv.refl : A.carrier ≃ₐ[k] A.carrier) where
  toEquiv := LinearEquiv.refl k A.carrier
  map_lsmul' _ _ := rfl
  map_rsmul' _ _ := rfl

/-- A tensor product of marked bimodules is marked by the tensor product. -/
def tensor {f : A ⟶ B} {g : A' ⟶ B'} {e : A.carrier ≃ₐ[k] B.carrier}
    {e' : A'.carrier ≃ₐ[k] B'.carrier} (φ : Coordinate f e) (ψ : Coordinate g e') :
    Coordinate (A := tensorObj A A') (B := tensorObj B B') (tensorHom f g)
      (Algebra.TensorProduct.congr e e') where
  toEquiv := TensorProduct.congr φ.toEquiv ψ.toEquiv
  map_lsmul' a x := LinearMap.congr_fun₂
    (f := (tensorHom f g).str.lsmul.toLinearMap.compr₂
      (TensorProduct.congr φ.toEquiv ψ.toEquiv).toLinearMap)
    (g := (LinearMap.mul k (A.carrier ⊗[k] A'.carrier)).compl₂
      (TensorProduct.congr φ.toEquiv ψ.toEquiv).toLinearMap)
    (TensorProduct.ext' fun a a' => TensorProduct.ext' fun x x' => by
      show φ.toEquiv (f.str.lsmul a x) ⊗ₜ[k] ψ.toEquiv (g.str.lsmul a' x') =
        (a ⊗ₜ[k] a') * (φ.toEquiv x ⊗ₜ[k] ψ.toEquiv x')
      rw [φ.map_lsmul', ψ.map_lsmul', Algebra.TensorProduct.tmul_mul_tmul]) a x
  map_rsmul' b x := LinearMap.congr_fun₂
    (f := ((tensorHom f g).str.rsmul.toLinearMap ∘ₗ (opLinearEquiv k).toLinearMap ∘ₗ
      (Algebra.TensorProduct.congr e e').toLinearMap).compr₂
        (TensorProduct.congr φ.toEquiv ψ.toEquiv).toLinearMap)
    (g := ((LinearMap.mul k (A.carrier ⊗[k] A'.carrier)).flip).compl₂
      (TensorProduct.congr φ.toEquiv ψ.toEquiv).toLinearMap)
    (TensorProduct.ext' fun a a' => TensorProduct.ext' fun x x' => by
      show φ.toEquiv (f.str.rsmul (op (e a)) x) ⊗ₜ[k] ψ.toEquiv (g.str.rsmul (op (e' a')) x') =
        (φ.toEquiv x ⊗ₜ[k] ψ.toEquiv x') * (a ⊗ₜ[k] a')
      rw [φ.map_rsmul', ψ.map_rsmul', Algebra.TensorProduct.tmul_mul_tmul]) b x

end Coordinate

namespace SemilinearIso

variable {A B C D A' B' : Alg2.{u} k}

theorem symm_lsmul {e : A.carrier ≃ₐ[k] B.carrier} {e' : C.carrier ≃ₐ[k] D.carrier} {T : A ⟶ C}
    {P : B ⟶ D} (θ : SemilinearIso e e' T P) (a : A.carrier) (p : P.carrier) :
    θ.toEquiv.symm (P.str.lsmul (e a) p) = T.str.lsmul a (θ.toEquiv.symm p) := by
  rw [LinearEquiv.symm_apply_eq, θ.map_lsmul', LinearEquiv.apply_symm_apply]

theorem symm_rsmul {e : A.carrier ≃ₐ[k] B.carrier} {e' : C.carrier ≃ₐ[k] D.carrier} {T : A ⟶ C}
    {P : B ⟶ D} (θ : SemilinearIso e e' T P) (c : C.carrier) (p : P.carrier) :
    θ.toEquiv.symm (P.str.rsmul (op (e' c)) p) = T.str.rsmul (op c) (θ.toEquiv.symm p) := by
  rw [LinearEquiv.symm_apply_eq, θ.map_rsmul', LinearEquiv.apply_symm_apply]

/-- The composite of two semilinear bijections. -/
def trans {e : A.carrier ≃ₐ[k] B.carrier} {e' : C.carrier ≃ₐ[k] D.carrier} {T : A ⟶ C}
    {P : B ⟶ D} {f : B.carrier ≃ₐ[k] A'.carrier} {f' : D.carrier ≃ₐ[k] B'.carrier} {Q : A' ⟶ B'}
    (θ : SemilinearIso e e' T P) (θ' : SemilinearIso f f' P Q) :
    SemilinearIso (e.trans f) (e'.trans f') T Q where
  toEquiv := θ.toEquiv.trans θ'.toEquiv
  map_lsmul' a t := (congrArg θ'.toEquiv (θ.map_lsmul' a t)).trans (θ'.map_lsmul' _ _)
  map_rsmul' c t := (congrArg θ'.toEquiv (θ.map_rsmul' c t)).trans (θ'.map_rsmul' _ _)

theorem lsmul_mul (P : A ⟶ C) (a b : A.carrier) (p : P.carrier) :
    P.str.lsmul (a * b) p = P.str.lsmul a (P.str.lsmul b p) := by
  rw [map_mul, Module.End.mul_apply]

theorem rsmul_mul (P : C ⟶ A) (a b : A.carrier) (p : P.carrier) :
    P.str.rsmul (op (a * b)) p = P.str.rsmul (op b) (P.str.rsmul (op a) p) := by
  rw [op_mul, map_mul, Module.End.mul_apply]

theorem lsmul_one (P : A ⟶ C) (p : P.carrier) : P.str.lsmul (1 : A.carrier) p = p := by
  rw [map_one, Module.End.one_apply]

theorem rsmul_one (P : C ⟶ A) (p : P.carrier) : P.str.rsmul (op (1 : A.carrier)) p = p := by
  rw [op_one, map_one, Module.End.one_apply]

section Absorb

variable {f : A ⟶ B} {e : A.carrier ≃ₐ[k] B.carrier} (φ : Coordinate f e)

/-- The map `x ⊗ p ↦ e (φ x) · p` out of a composite whose first factor is marked by `e`. -/
def absorbMap (P : B ⟶ C) : (f ≫ P).carrier →ₗ[k] P.carrier :=
  Tensor.lift (s := f.str) (t := P.str)
    (P.str.lsmul.toLinearMap ∘ₗ e.toLinearMap ∘ₗ φ.toEquiv.toLinearMap)
    fun b x p => by
      obtain ⟨a, rfl⟩ := e.surjective b
      show P.str.lsmul (e (φ.toEquiv (f.str.rsmul (op (e a)) x))) p =
        P.str.lsmul (e (φ.toEquiv x)) (P.str.lsmul (e a) p)
      rw [φ.map_rsmul', map_mul, lsmul_mul]

theorem absorbMap_tmul (P : B ⟶ C) (x : f.carrier) (p : P.carrier) :
    absorbMap φ P (tmul f.str P.str x p) = P.str.lsmul (e (φ.toEquiv x)) p :=
  rfl

theorem tmul_symm_one (P : B ⟶ C) (x : f.carrier) (p : P.carrier) :
    tmul f.str P.str (φ.toEquiv.symm 1) (P.str.lsmul (e (φ.toEquiv x)) p) =
      tmul f.str P.str x p := by
  rw [← tmul_rsmul]
  congr 2
  apply φ.toEquiv.injective
  rw [φ.map_rsmul', LinearEquiv.apply_symm_apply, one_mul]

/-- A marked bimodule on the left of a composite can be left out: `x ⊗ p ↦ e (φ x) · p`. -/
def absorb (P : B ⟶ C) : SemilinearIso e AlgEquiv.refl (f ≫ P) P where
  toEquiv := LinearEquiv.ofLinearMap (absorbMap φ P) (tmul f.str P.str (φ.toEquiv.symm 1))
    (LinearMap.ext fun p => by
      rw [LinearMap.comp_apply, absorbMap_tmul, LinearEquiv.apply_symm_apply, map_one, lsmul_one,
        LinearMap.id_apply])
    (Tensor.ext (LinearMap.ext₂ fun x p => tmul_symm_one φ P x p))
  map_lsmul' a t := by
    show absorbMap φ P _ = P.str.lsmul (e a) (absorbMap φ P t)
    induction t using Tensor.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul x p =>
      rw [comp_lsmul_tmul, absorbMap_tmul, absorbMap_tmul, φ.map_lsmul', map_mul, lsmul_mul]
  map_rsmul' c t := by
    show absorbMap φ P _ = P.str.rsmul (op c) (absorbMap φ P t)
    induction t using Tensor.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul x p => rw [comp_rsmul_tmul, absorbMap_tmul, absorbMap_tmul, P.str.lsmul_rsmul]

/-- The map `p ⊗ x ↦ p · φ x` out of a composite whose second factor is marked. -/
def absorbRightMap (P : C ⟶ A) : (P ≫ f).carrier →ₗ[k] P.carrier :=
  Tensor.lift (s := P.str) (t := f.str)
    (P.str.rsmul.toLinearMap ∘ₗ (opLinearEquiv k).toLinearMap ∘ₗ φ.toEquiv.toLinearMap).flip
    fun b p x => by
      show P.str.rsmul (op (φ.toEquiv x)) (P.str.rsmul (op b) p) =
        P.str.rsmul (op (φ.toEquiv (f.str.lsmul b x))) p
      rw [φ.map_lsmul', rsmul_mul]

theorem absorbRightMap_tmul (P : C ⟶ A) (p : P.carrier) (x : f.carrier) :
    absorbRightMap φ P (tmul P.str f.str p x) = P.str.rsmul (op (φ.toEquiv x)) p :=
  rfl

theorem tmul_rsmul_symm_one (P : C ⟶ A) (p : P.carrier) (x : f.carrier) :
    tmul P.str f.str (P.str.rsmul (op (φ.toEquiv x)) p) (φ.toEquiv.symm 1) =
      tmul P.str f.str p x := by
  rw [tmul_rsmul]
  congr 1
  apply φ.toEquiv.injective
  rw [φ.map_lsmul', LinearEquiv.apply_symm_apply, mul_one]

/-- A marked bimodule on the right of a composite can be left out: `p ⊗ x ↦ p · φ x`. -/
def absorbRight (P : C ⟶ A) : SemilinearIso AlgEquiv.refl e.symm (P ≫ f) P where
  toEquiv := LinearEquiv.ofLinearMap (absorbRightMap φ P)
    ((tmul P.str f.str).flip (φ.toEquiv.symm 1))
    (LinearMap.ext fun p => by
      rw [LinearMap.comp_apply, LinearMap.flip_apply, absorbRightMap_tmul,
        LinearEquiv.apply_symm_apply, rsmul_one, LinearMap.id_apply])
    (Tensor.ext (LinearMap.ext₂ fun p x => tmul_rsmul_symm_one φ P p x))
  map_lsmul' a t := by
    show absorbRightMap φ P _ = P.str.lsmul a (absorbRightMap φ P t)
    induction t using Tensor.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul p x => rw [comp_lsmul_tmul, absorbRightMap_tmul, absorbRightMap_tmul, P.str.lsmul_rsmul]
  map_rsmul' c t := by
    show absorbRightMap φ P _ = P.str.rsmul (op (e.symm c)) (absorbRightMap φ P t)
    induction t using Tensor.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul p x =>
      obtain ⟨a, rfl⟩ := e.surjective c
      rw [comp_rsmul_tmul, absorbRightMap_tmul, absorbRightMap_tmul, φ.map_rsmul', rsmul_mul,
        AlgEquiv.symm_apply_apply]

end Absorb

section Balanced

variable {f : A ⟶ B} {e₁ : A.carrier ≃ₐ[k] B.carrier} (φ : Coordinate f e₁) (X : B ⟶ C)
  {T : C ⟶ D} {P : A' ⟶ B'} {e : C.carrier ≃ₐ[k] A'.carrier} {e' : D.carrier ≃ₐ[k] B'.carrier}
  (θ : SemilinearIso e e' T P) {V : Type*} [AddCommGroup V] [Module k V]

/-- The element of `f ≫ X ≫ T` given by an element of `X` and an element of `P`. -/
def pairMap : X.carrier →ₗ[k] P.carrier →ₗ[k] (f ≫ X ≫ T).carrier :=
  ((tmul X.str T.str).compl₂ θ.toEquiv.symm.toLinearMap).compr₂
    (tmul f.str (X ≫ T).str (φ.toEquiv.symm 1))

theorem pairMap_apply (x : X.carrier) (p : P.carrier) :
    pairMap φ X θ x p = tmul f.str (X ≫ T).str (φ.toEquiv.symm 1)
      (tmul X.str T.str x (θ.toEquiv.symm p)) :=
  rfl

theorem pairMap_rsmul_left (c : C.carrier) (x : X.carrier) (p : P.carrier) :
    pairMap φ X θ (X.str.rsmul (op c) x) p = pairMap φ X θ x (P.str.lsmul (e c) p) := by
  rw [pairMap_apply, pairMap_apply, θ.symm_lsmul, tmul_rsmul]

theorem lsmul_pairMap (a : A.carrier) (x : X.carrier) (p : P.carrier) :
    (f ≫ X ≫ T).str.lsmul a (pairMap φ X θ x p) = pairMap φ X θ (X.str.lsmul (e₁ a) x) p := by
  have h : f.str.lsmul a (φ.toEquiv.symm 1) = f.str.rsmul (op (e₁ a)) (φ.toEquiv.symm 1) :=
    φ.toEquiv.injective (by
      rw [φ.map_lsmul', φ.map_rsmul', LinearEquiv.apply_symm_apply, mul_one, one_mul])
  rw [pairMap_apply, pairMap_apply, comp_lsmul_tmul, h, tmul_rsmul, comp_lsmul_tmul]

theorem rsmul_pairMap (d : D.carrier) (x : X.carrier) (p : P.carrier) :
    (f ≫ X ≫ T).str.rsmul (op d) (pairMap φ X θ x p) =
      pairMap φ X θ x (P.str.rsmul (op (e' d)) p) := by
  rw [pairMap_apply, pairMap_apply, comp_rsmul_tmul, comp_rsmul_tmul, θ.symm_rsmul]

/-- The linear map out of `X ≫ T` given by a balanced bilinear map on `X` and `P`. -/
def liftBalanced (β : X.carrier →ₗ[k] P.carrier →ₗ[k] V)
    (hβ : ∀ c x p, β (X.str.rsmul (op c) x) p = β x (P.str.lsmul (e c) p)) :
    (X ≫ T).carrier →ₗ[k] V :=
  Tensor.lift (s := X.str) (t := T.str) (β.compl₂ θ.toEquiv.toLinearMap) fun c x t => by
    show β _ (θ.toEquiv t) = β x (θ.toEquiv _)
    rw [hβ, θ.map_lsmul']

/-- The linear map out of `f ≫ X ≫ T` given by a balanced bilinear map on `X` and `P`. -/
def liftPair (β : X.carrier →ₗ[k] P.carrier →ₗ[k] V)
    (hβ : ∀ c x p, β (X.str.rsmul (op c) x) p = β x (P.str.lsmul (e c) p)) :
    (f ≫ X ≫ T).carrier →ₗ[k] V :=
  liftBalanced X θ β hβ ∘ₗ absorbMap φ (X ≫ T)

theorem liftPair_pairMap (β : X.carrier →ₗ[k] P.carrier →ₗ[k] V)
    (hβ : ∀ c x p, β (X.str.rsmul (op c) x) p = β x (P.str.lsmul (e c) p))
    (x : X.carrier) (p : P.carrier) : liftPair φ X θ β hβ (pairMap φ X θ x p) = β x p := by
  show liftBalanced X θ β hβ (absorbMap φ (X ≫ T) (pairMap φ X θ x p)) = _
  rw [pairMap_apply, absorbMap_tmul, LinearEquiv.apply_symm_apply, map_one, lsmul_one]
  show β x (θ.toEquiv (θ.toEquiv.symm p)) = β x p
  rw [LinearEquiv.apply_symm_apply]

/-- Linear maps out of `f ≫ X ≫ T` that agree on the elements given by pairs are equal. -/
theorem pairMap_ext {F G : (f ≫ X ≫ T).carrier →ₗ[k] V}
    (h : ∀ x p, F (pairMap φ X θ x p) = G (pairMap φ X θ x p)) : F = G := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨y, rfl⟩ := (absorb φ (X ≫ T)).toEquiv.symm.surjective z
  refine LinearMap.congr_fun (f := F ∘ₗ (absorb φ (X ≫ T)).toEquiv.symm.toLinearMap)
    (g := G ∘ₗ (absorb φ (X ≫ T)).toEquiv.symm.toLinearMap) ?_ y
  refine Tensor.ext (LinearMap.ext₂ fun x t => ?_)
  have hx := h x (θ.toEquiv t)
  rw [pairMap_apply, LinearEquiv.symm_apply_apply] at hx
  exact hx

end Balanced

end SemilinearIso

section IsoId

variable {A B C A' B' : Alg2.{u} k} {f : A ⟶ B} {e₁ : A.carrier ≃ₐ[k] B.carrier}
  (φ : Coordinate f e₁) (X : B ⟶ C)
  {T : C ⟶ A} {P : A' ⟶ B'} {e : C.carrier ≃ₐ[k] A'.carrier} {e' : A.carrier ≃ₐ[k] B'.carrier}
  (θ : SemilinearIso e e' T P)

open SemilinearIso in
/-- The composite `f ≫ X ≫ T` is isomorphic to the identity of `A` if there is a balanced bilinear
map `β` on `X` and `P` with values in `A` that respects the actions of `A` and every element given
by a pair is the multiple by the value of `β` of the element given by one pair with value `1`. -/
def isoIdOfPair (β : X.carrier →ₗ[k] P.carrier →ₗ[k] A.carrier)
    (hβ : ∀ c x p, β (X.str.rsmul (op c) x) p = β x (P.str.lsmul (e c) p))
    (hl : ∀ a x p, β (X.str.lsmul (e₁ a) x) p = a * β x p)
    (hr : ∀ a x p, β x (P.str.rsmul (op (e' a)) p) = β x p * a)
    (x₀ : X.carrier) (p₀ : P.carrier) (h₁ : β x₀ p₀ = 1)
    (h : ∀ x p, pairMap φ X θ x p =
      (f ≫ X ≫ T).str.lsmul (β x p) (pairMap φ X θ x₀ p₀)) :
    f ≫ X ≫ T ≅ 𝟙 A := by
  have hL : ∀ a z, liftPair φ X θ β hβ ((f ≫ X ≫ T).str.lsmul a z) =
      a * liftPair φ X θ β hβ z := fun a =>
    LinearMap.congr_fun (f := liftPair φ X θ β hβ ∘ₗ (f ≫ X ≫ T).str.lsmul a)
      (g := LinearMap.mulLeft k a ∘ₗ liftPair φ X θ β hβ) (pairMap_ext φ X θ fun x p => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, lsmul_pairMap, liftPair_pairMap,
          liftPair_pairMap, hl, LinearMap.mulLeft_apply])
  have hR : ∀ a z, liftPair φ X θ β hβ ((f ≫ X ≫ T).str.rsmul (op a) z) =
      liftPair φ X θ β hβ z * a := fun a =>
    LinearMap.congr_fun (f := liftPair φ X θ β hβ ∘ₗ (f ≫ X ≫ T).str.rsmul (op a))
      (g := LinearMap.mulRight k a ∘ₗ liftPair φ X θ β hβ) (pairMap_ext φ X θ fun x p => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, rsmul_pairMap, liftPair_pairMap,
          liftPair_pairMap, hr, LinearMap.mulRight_apply])
  exact BimoduleCat.isoMk (M := f ≫ X ≫ T) (N := 𝟙 A)
    (LinearEquiv.ofLinearMap (liftPair φ X θ β hβ)
      ((f ≫ X ≫ T).str.lsmul.toLinearMap.flip (pairMap φ X θ x₀ p₀))
      (LinearMap.ext fun (a : A.carrier) =>
        (hL a _).trans (by rw [liftPair_pairMap, h₁, mul_one]))
      (pairMap_ext φ X θ fun x p => by
        rw [LinearMap.comp_apply, liftPair_pairMap, LinearMap.id_apply, h x p]
        rfl))
    ⟨hL, fun a z => hR a.unop z⟩

end IsoId

section
variable {A B U V W C D C' D' : Alg2.{u} k} {M : A ⟶ tensorObj U V} {N : B ⟶ W}
  {M' : C ⟶ C'} {N' : D ⟶ D'}
  {e : ((U.carrier ⊗[k] V.carrier) ⊗[k] W.carrier) ≃ₐ[k] (C.carrier ⊗[k] D.carrier)}
  {Q : Type*} [AddCommGroup Q] [Module k Q]
  {β : (tensorHom M N).carrier →ₗ[k] (tensorHom M' N').carrier →ₗ[k] Q}

/-- A bilinear map on two tensor products of bimodules is balanced over `(U ⊗ V) ⊗ W` if it is
balanced on pure tensors. -/
theorem balanced_of_tmul'
    (h : ∀ (u : U.carrier) (v : V.carrier) (w : W.carrier) (x : M.carrier) (y : N.carrier)
      (x' : M'.carrier) (y' : N'.carrier),
      β (M.str.rsmul (op (u ⊗ₜ[k] v)) x ⊗ₜ[k] N.str.rsmul (op w) y) (x' ⊗ₜ[k] y') =
        β (x ⊗ₜ[k] y) ((tensorHom M' N').str.lsmul (e ((u ⊗ₜ[k] v) ⊗ₜ[k] w)) (x' ⊗ₜ[k] y')))
    (c : (U.carrier ⊗[k] V.carrier) ⊗[k] W.carrier) (x : (tensorHom M N).carrier)
    (p : (tensorHom M' N').carrier) :
    β ((tensorHom M N).str.rsmul (op c) x) p = β x ((tensorHom M' N').str.lsmul (e c) p) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul x y =>
    induction p using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul x' y' =>
      induction c using TensorProduct.induction_on with
      | zero => simp only [op_zero, map_zero, LinearMap.zero_apply]
      | add c₁ c₂ h₁ h₂ => simp only [op_add, map_add, LinearMap.add_apply, h₁, h₂]
      | tmul c w =>
        induction c using TensorProduct.induction_on with
        | zero => simp only [TensorProduct.zero_tmul, op_zero, map_zero, LinearMap.zero_apply]
        | add c₁ c₂ h₁ h₂ =>
          simp only [TensorProduct.add_tmul, op_add, map_add, LinearMap.add_apply, h₁, h₂]
        | tmul u v => exact h u v w x y x' y'

end

section
variable {A B U V W C D C' D' : Alg2.{u} k} {M : A ⟶ U} {N : B ⟶ tensorObj V W}
  {M' : C ⟶ C'} {N' : D ⟶ D'}
  {e : (U.carrier ⊗[k] (V.carrier ⊗[k] W.carrier)) ≃ₐ[k] (C.carrier ⊗[k] D.carrier)}
  {Q : Type*} [AddCommGroup Q] [Module k Q]
  {β : (tensorHom M N).carrier →ₗ[k] (tensorHom M' N').carrier →ₗ[k] Q}

/-- A bilinear map on two tensor products of bimodules is balanced over `U ⊗ (V ⊗ W)` if it is
balanced on pure tensors. -/
theorem balanced_of_tmul
    (h : ∀ (u : U.carrier) (v : V.carrier) (w : W.carrier) (x : M.carrier) (y : N.carrier)
      (x' : M'.carrier) (y' : N'.carrier),
      β (M.str.rsmul (op u) x ⊗ₜ[k] N.str.rsmul (op (v ⊗ₜ[k] w)) y) (x' ⊗ₜ[k] y') =
        β (x ⊗ₜ[k] y) ((tensorHom M' N').str.lsmul (e (u ⊗ₜ[k] (v ⊗ₜ[k] w))) (x' ⊗ₜ[k] y')))
    (c : U.carrier ⊗[k] (V.carrier ⊗[k] W.carrier)) (x : (tensorHom M N).carrier)
    (p : (tensorHom M' N').carrier) :
    β ((tensorHom M N).str.rsmul (op c) x) p = β x ((tensorHom M' N').str.lsmul (e c) p) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul x y =>
    induction p using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul x' y' =>
      induction c using TensorProduct.induction_on with
      | zero => simp only [op_zero, map_zero, LinearMap.zero_apply]
      | add c₁ c₂ h₁ h₂ => simp only [op_add, map_add, LinearMap.add_apply, h₁, h₂]
      | tmul u c =>
        induction c using TensorProduct.induction_on with
        | zero => simp only [TensorProduct.tmul_zero, op_zero, map_zero, LinearMap.zero_apply]
        | add c₁ c₂ h₁ h₂ =>
          simp only [TensorProduct.tmul_add, op_add, map_add, LinearMap.add_apply, h₁, h₂]
        | tmul v w => exact h u v w x y x' y'

end

end FurtherTheorems.FrobeniusTheories
