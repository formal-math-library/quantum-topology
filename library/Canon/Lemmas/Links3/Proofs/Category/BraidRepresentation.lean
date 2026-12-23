import Canon.BraidRep.Basic
import Canon.Bridge.Proofs.Braid.Group
import Canon.Other.Proofs.Category.BraidRepresentation
import Mathlib.CategoryTheory.Conj

/-!
# Two braid group representations on tensor powers

For an object `X` of a braided monoidal category, `BraidRep.rep X n` and
`Canon.tensorPowBraidRep X n` both let the braid group `B_n` act on the `n`-th tensor power of `X`,
each for its own presentation of the braid group and its own recursion of the tensor power.

## Main results

* `tensorPow_eq`: the tensor powers are the same objects.
* `conjAut_rep`: the representations are the same, the isomorphism of the two braid groups being
  the one that keeps Artin's generators.
-/

open CategoryTheory MonoidalCategory

namespace Published3.Links.BraidRep

universe v u

variable {C : Type u} [Category.{v} C]

/-- Conjugation by the identity does nothing. -/
theorem conjAut_eqToIso_refl {Y : C} (h : Y = Y) (f : Aut Y) : (eqToIso h).conjAut f = f := by
  rw [Iso.conjAut_apply]
  exact Iso.ext ((Category.id_comp _).trans (Category.comp_id _))

variable [MonoidalCategory C]

/-- The two definitions of the `n`-th tensor power of an object give the same object. -/
theorem tensorPow_eq (X : C) (n : ℕ) : _root_.BraidRep.tensorPow X n = Canon.tensorPow X n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (X ⊗ ·) ih

/-- Conjugation by an equality of objects is compatible with a tensor factor on the left. -/
theorem conjAut_whiskerLeftIso (X : C) {Y Z : C} (h : Y = Z) (h' : X ⊗ Y = X ⊗ Z) (f : Aut Y) :
    (eqToIso h').conjAut (whiskerLeftIso X f) = whiskerLeftIso X ((eqToIso h).conjAut f) := by
  subst h
  exact (conjAut_eqToIso_refl h' _).trans
    (congrArg (whiskerLeftIso X) (conjAut_eqToIso_refl rfl f).symm)

variable [BraidedCategory C]

/-- The braiding of the first two factors of `X ⊗ X ⊗ Y` is the same in both definitions. -/
theorem conjAut_braidFirst (X : C) {Y Z : C} (h : Y = Z) (h' : X ⊗ X ⊗ Y = X ⊗ X ⊗ Z) :
    (eqToIso h').conjAut (_root_.BraidRep.braidFirst X Y) = Canon.headBraiding X Z := by
  subst h
  exact conjAut_eqToIso_refl _ _

/-- The automorphism of the tensor power by which a generator acts is the same in both
definitions. -/
theorem conjAut_gen (X : C) : ∀ (n : ℕ) (i : Fin n),
    (eqToIso (tensorPow_eq X (n + 1))).conjAut (_root_.BraidRep.gen X n i) =
      Canon.tensorPowBraiding X (n + 1) i
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero => exact conjAut_braidFirst X (tensorPow_eq X n) _
    | succ j =>
      refine (conjAut_whiskerLeftIso X (tensorPow_eq X (n + 1)) _ _).trans ?_
      rw [conjAut_gen X n j]
      rfl

/-- **The representations agree**: a braid acts on the `n`-th tensor power of `X` by the same
automorphism in `BraidRep.rep` and in `Canon.tensorPowBraidRep`, when the two braid groups are
identified by the isomorphism that keeps Artin's generators. -/
theorem conjAut_rep (X : C) (n : ℕ) (b : Braid.BraidGroup n) :
    (eqToIso (tensorPow_eq X n)).conjAut (_root_.BraidRep.rep X n b) =
      Canon.tensorPowBraidRep X n (Bridge.Braid.groupEquiv n b) := by
  suffices h : (eqToIso (tensorPow_eq X n)).conjAut.toMonoidHom.comp (_root_.BraidRep.rep X n) =
      (Canon.tensorPowBraidRep X n).comp (Bridge.Braid.groupEquiv n).toMonoidHom from
    DFunLike.congr_fun h b
  refine Braid.BraidGroup.hom_ext fun i => ?_
  match n with
  | 0 => exact i.elim0
  | n + 1 =>
    have h₁ : _root_.BraidRep.rep X (n + 1) (Braid.BraidGroup.σ i) = _root_.BraidRep.gen X n i :=
      Braid.BraidGroup.lift_σ (n := n + 1) _ (_root_.BraidRep.gen_comm X n)
        (_root_.BraidRep.gen_braid X n) i
    have h₂ : Canon.tensorPowBraidRep X (n + 1) (Canon.BraidGroup.σ i) =
        Canon.tensorPowBraiding X (n + 1) i := Canon.BraidGroup.lift_σ _ _ _ i
    simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
      Bridge.Braid.groupEquiv_σ, h₁, h₂]
    exact conjAut_gen X n i

end Published3.Links.BraidRep
