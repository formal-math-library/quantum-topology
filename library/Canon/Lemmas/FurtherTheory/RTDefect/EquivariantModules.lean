/-
Cyclic multimodules as equivariant modules over a tensor product.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.Multimodule

/-!
# Cyclic multimodules as equivariant modules

A cyclic multimodule over a list of signed algebras is a module over the tensor product of the list
with automorphisms for the rotations that leave the list as it is.

## Main definitions

* `FurtherTheory.RTDefect.Equivariance`: such automorphisms of a module over the tensor product.

## Main results

* `FurtherTheory.RTDefect.CyclicMultimodule.exists_equiv_equivariance`: the comparison.
* `FurtherTheory.RTDefect.CyclicMultimodule.exists_equiv_of_empty`: the empty list.
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

universe u v w t

namespace FurtherTheory.RTDefect

variable {k : Type u} [CommRing k] {B : LinearRibbonCat.{v, w} k} {L : Type t}
  {alg : L → Mon B.Obj} {n : ℕ} {list : Fin n → L × ℤˣ}

/-- The action of the factor `i` of the tensor product of a list of signed algebras on a module over
this product. -/
def factorAction (N : CategoryTheory.Mod B.Obj
      (tensorAlgebra fun i => signedAlgebra B alg (list i)).X)
    (i : Fin n) {a : L × ℤˣ} (h : list i = a) : (signedAlgebra B alg a).X ⊗ N.X ⟶ N.X :=
  (h ▸ factorHom (fun i => signedAlgebra B alg (list i)) i : signedAlgebra B alg a ⟶ _).hom ▷ N.X ≫
    N.mod.smul

/-- An equivariance of a module over the tensor product of a list of signed algebras, for the
rotations that leave the list as it is: automorphisms that compose like the rotations, with the
twist of the module for the full turn.  They carry the action of each factor to that of the factor
`p` places further on, which is taken once around the module if it stands beyond the end of the
list. -/
structure Equivariance (N : CategoryTheory.Mod B.Obj
    (tensorAlgebra fun i => signedAlgebra B alg (list i)).X) where
  /-- The automorphism of a rotation. -/
  rotation : ∀ p ≤ n, (∀ i, list ((finRotate n ^ p) i) = list i) → (N.X ≅ N.X)
  rotation_zero : ∀ hp h, rotation 0 hp h = Iso.refl N.X
  rotation_add : ∀ p q hp hq hpq h h' h'',
    rotation (p + q) hpq h'' = rotation p hp h ≪≫ rotation q hq h'
  rotation_full : ∀ hp h, rotation n hp h = B.twist.app N.X
  rotation_act : ∀ p hp h i,
    factorAction N i rfl ≫ (rotation p hp h).hom = _ ◁ (rotation p hp h).hom ≫
      (turnedAction B)^[(i + p) / n] (factorAction N ((finRotate n ^ p) i) (h i))

/-- Equivariant modules with the same module and the same automorphisms are equal. -/
theorem Equivariance.sigma_ext {N N' : CategoryTheory.Mod B.Obj
      (tensorAlgebra fun i => signedAlgebra B alg (list i)).X} (h : N = N')
    {E : Equivariance N} {E' : Equivariance N'} (hr : HEq E.rotation E'.rotation) :
    (⟨N, E⟩ : Σ N, Equivariance N) = ⟨N', E'⟩ := by
  subst h
  cases E
  cases E'
  cases hr
  rfl

namespace CyclicMultimodule

/-- The action of a factor is that of the algebra in its place. -/
theorem factorAction_toMod (M : CyclicMultimodule B alg list) (i : Fin n) {a : L × ℤˣ}
    (h : list i = a) : factorAction M.toMod i h = (M.act i h).smul := by
  subst h
  exact factorHom_jointAction _ M.isAction M.act_comm i

/-- The cyclic multimodule of an equivariant module over the tensor product. -/
def ofEquivariance (N : CategoryTheory.Mod B.Obj
      (tensorAlgebra fun i => signedAlgebra B alg (list i)).X) (E : Equivariance N) :
    CyclicMultimodule B alg list where
  obj := N.X
  act i _ hi :=
    have h : IsAction _ N.mod.smul := ⟨N.mod.one_smul, N.mod.mul_smul⟩
    { smul := factorAction N i hi
      one_smul := (h.restrict _).1
      mul_smul := (h.restrict _).2 }
  act_comm := IsAction.comm_factorHom _ ⟨N.mod.one_smul, N.mod.mul_smul⟩
  rotation := E.rotation
  rotation_zero := E.rotation_zero
  rotation_add := E.rotation_add
  rotation_full := E.rotation_full
  rotation_act := E.rotation_act

/-- Its module over the tensor product is the given one. -/
theorem toMod_ofEquivariance (N : CategoryTheory.Mod B.Obj
      (tensorAlgebra fun i => signedAlgebra B alg (list i)).X) (E : Equivariance N) :
    (ofEquivariance N E).toMod = N :=
  congrArg (@CategoryTheory.Mod.mk _ _ _ _ _ _ _ _ N.X) (ModObj.ext _ _
    (IsAction.eq_jointAction _ ⟨N.mod.one_smul, N.mod.mul_smul⟩).symm)

/-- The equivariance of the module of a cyclic multimodule. -/
def equivariance (M : CyclicMultimodule B alg list) : Equivariance M.toMod where
  rotation := M.rotation
  rotation_zero := M.rotation_zero
  rotation_add := M.rotation_add
  rotation_full := M.rotation_full
  rotation_act p hp h i := by
    rw [factorAction_toMod, factorAction_toMod]
    exact M.rotation_act p hp h i

/-- Cyclic multimodules as equivariant modules over the tensor product of their list. -/
def equivEquivariance (list : Fin n → L × ℤˣ) : CyclicMultimodule B alg list ≃
    Σ N : CategoryTheory.Mod B.Obj (tensorAlgebra fun i => signedAlgebra B alg (list i)).X,
      Equivariance N where
  toFun M := ⟨M.toMod, M.equivariance⟩
  invFun N := ofEquivariance N.1 N.2
  left_inv M := ext' rfl (heq_of_eq (funext fun i => funext fun _ => funext fun h =>
    ModObj.ext _ _ (M.factorAction_toMod i h))) HEq.rfl
  right_inv N := Equivariance.sigma_ext (toMod_ofEquivariance N.1 N.2) HEq.rfl

/-- **Cyclic multimodules are the equivariant modules over the tensor product** of the list of
signed algebras, each algebra acting through its factor. -/
theorem exists_equiv_equivariance (list : Fin n → L × ℤˣ) :
    ∃ e : CyclicMultimodule B alg list ≃
        Σ N : CategoryTheory.Mod B.Obj (tensorAlgebra fun i => signedAlgebra B alg (list i)).X,
          Equivariance N,
      ∀ M, (e M).1.X = M.obj ∧ (∀ i, HEq (factorAction (e M).1 i rfl) (M.act i rfl).smul) ∧
        ∀ p hp h, HEq ((e M).2.rotation p hp h) (M.rotation p hp h) :=
  ⟨equivEquivariance list, fun M => ⟨rfl, fun i => heq_of_eq (M.factorAction_toMod i rfl),
    fun _ _ _ => HEq.rfl⟩⟩

/-- Cyclic multimodules over an empty list as objects of trivial twist. -/
def equivOfEmpty (list : Fin 0 → L × ℤˣ) :
    CyclicMultimodule B alg list ≃ {X : B.Obj // B.twist.hom.app X = 𝟙 X} where
  toFun M := ⟨M.obj, congrArg Iso.hom ((M.rotation_full le_rfl fun i => i.elim0).symm.trans
    (M.rotation_zero le_rfl fun i => i.elim0))⟩
  invFun X := ofEmpty list X.1 X.2
  left_inv M := ext' rfl (heq_of_eq (funext fun i => i.elim0)) (heq_of_eq (by
    funext p hp h
    obtain rfl := Nat.le_zero.1 hp
    exact (M.rotation_zero hp h).symm))
  right_inv _ := rfl

/-- **Over the empty list cyclic multimodules are the objects of trivial twist.** -/
theorem exists_equiv_of_empty (list : Fin 0 → L × ℤˣ) :
    ∃ e : CyclicMultimodule B alg list ≃ {X : B.Obj // B.twist.hom.app X = 𝟙 X},
      ∀ M, (e M).1 = M.obj :=
  ⟨equivOfEmpty list, fun _ => rfl⟩

end CyclicMultimodule

end FurtherTheory.RTDefect

end
