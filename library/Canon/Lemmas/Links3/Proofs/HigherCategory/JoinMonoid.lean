/-
Semilattices as symmetric monoidal infinity-categories.
-/
import Canon.Lemmas.Links3.HigherCategory.OrderedTuples
import Canon.Lemmas.Links3.Proofs.HigherCategory.MonoidalQuasicategory
import Canon.Other.Proofs.Lemmas.HigherCategory.Semilattice.Quasicategory
import Mathlib.CategoryTheory.Limits.Lattice

/-!
# Semilattices as symmetric monoidal infinity-categories

The proofs make a join-semilattice `P` with a least element into a symmetric monoidal quasicategory
by the nerves of the powers of `P`.  This is the official coCartesian structure on `P`, up to
isomorphism: the joins are the coproducts in `P`.

## Main results

* `Published3.Links.JoinMonoid.toCanonGamma_comp_supDiagram`: the nerves of the powers of `P`.
* `Published3.Links.JoinMonoid.supMonoidalIso`: the symmetric monoidal structures agree.
-/

universe u

open CategoryTheory MonoidalCategory Limits HigherCat HigherCat.Bridge

namespace Published3.Links

/-- A partially ordered set `P` with finite joins as an ordered commutative monoid, written
additively: the sum of two elements is their join, and zero is the least element. -/
def JoinMonoid (P : Type u) : Type u :=
  P

namespace JoinMonoid

section Monoid

variable {P : Type u} [SemilatticeSup P]

instance : PartialOrder (JoinMonoid P) :=
  inferInstanceAs (PartialOrder P)

instance : Add (JoinMonoid P) :=
  ⟨(· ⊔ · : P → P → P)⟩

instance [OrderBot P] : Zero (JoinMonoid P) :=
  ⟨(⊥ : P)⟩

instance [OrderBot P] : AddCommMonoid (JoinMonoid P) where
  add_assoc := sup_assoc (α := P)
  zero_add := bot_sup_eq (α := P)
  add_zero := sup_bot_eq (α := P)
  add_comm := sup_comm (α := P)
  nsmul := nsmulRec

instance [OrderBot P] : IsOrderedAddMonoid (JoinMonoid P) where
  add_le_add_left _ _ h := sup_le_sup_right (α := P) h

end Monoid

variable {P : Type} [SemilatticeSup P] [OrderBot P]

/-- Finite sums in the monoid of joins are joins. -/
theorem sum_eq_sup {ι : Type*} (s : Finset ι) (v : ι → JoinMonoid P) :
    ∑ i ∈ s, v i = Finset.sup (α := P) s v := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    exact (Finset.sum_insert ha).trans
      ((congrArg (v a + ·) ih).trans (Finset.sup_insert (α := P) (f := v)).symm)

/-- The joins over the preimages are the sums over the fibres. -/
theorem supPush_eq_map {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k) (v : Fin m → P) :
    Canon.supPush P (toCanonGamma.map f) v =
      (Published2.GammaMonoid.gammaSet.obj (AddCommMonCat.of (JoinMonoid P))).map f v := by
  funext (j : Fin k)
  have h (x : Fin (k + 1)) : finSuccEquiv _ x = some j ↔ x = j.succ := by
    rw [← finSuccEquiv_succ, (finSuccEquiv _).injective.eq_iff]
  let g : Fin m → Fin (k + 1) := fun i => f.hom.toFun i.succ
  let u : Fin m → JoinMonoid P := v
  change (Finset.univ.filter fun i => finSuccEquiv _ (g i) = some j).sup v =
    ∑ i with g i = j.succ, u i
  rw [sum_eq_sup]
  simp only [h]
  rfl

/-- A diagram with no further simplicial directions is constant in them. -/
theorem diagramEquiv₀_eq (D : Canon.SegalGamma ⥤ SSet.{u}) :
    MonoidalQuasicategory.diagramEquiv₀ D =
      (toCanonGamma ⋙ D) ⋙ CategoryTheory.Functor.const _ := by
  have h (m : SegalGamma) : (MonoidalQuasicategory.diagramEquiv₀ D).obj m =
      (CategoryTheory.Functor.const _).obj (D.obj (toCanonGamma.obj m)) :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (D.map_id _)
  refine CategoryTheory.Functor.ext h fun m k f => NatTrans.ext (funext fun K => ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

variable (P)

/-- **Γ-spaces**: the diagram of a semilattice consists of the nerves of its powers. -/
theorem toCanonGamma_comp_supDiagram : toCanonGamma ⋙ Canon.supDiagram P =
    OrderedSums.powers (JoinMonoid P) ⋙ preordToCat ⋙ nerveFunctor := by
  refine CategoryTheory.Functor.hext (fun m => rfl) fun m k f => heq_of_eq ?_
  refine NatTrans.ext (funext fun l => ConcreteCategory.hom_ext _ _ fun s => ?_)
  exact nerve.ext_of_isThin (funext fun i => supPush_eq_map f _)

/-- **Symmetric monoidal structures**: the symmetric monoidal quasicategory of a semilattice is the
official coCartesian one. -/
noncomputable def supMonoidalIso : (MonoidalQuasicategory.equiv (Canon.supMonoidal P)).diagram ≅
    (MonoidalHigherCategory.coCartesian P).diagram :=
  let : MonoidalCategory (JoinMonoid P) := monoidalOfHasFiniteCoproducts P
  let : SymmetricCategory (JoinMonoid P) := symmetricOfHasFiniteCoproducts P
  have h₀ : (⊥_ P) = (⊥ : P) := le_antisymm (leOfHom (initial.to _)) bot_le
  let i := OrderedSums.gammaCategoryIso (M := JoinMonoid P) h₀
    (CompleteLattice.coprod_eq_sup (α := P))
  eqToIso ((diagramEquiv₀_eq _).trans
    (congrArg (· ⋙ CategoryTheory.Functor.const _) (toCanonGamma_comp_supDiagram P))) ≪≫
      Functor.isoWhiskerRight (Functor.isoWhiskerRight i nerveFunctor) _

end JoinMonoid

end Published3.Links
