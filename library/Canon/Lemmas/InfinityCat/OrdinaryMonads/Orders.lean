import Canon.Lemmas.InfinityCat.KanExtension.ColimitCriterion
import Canon.Lemmas.InfinityCat.OrdinaryMonads.Comonads

/-!
# Monads and comonads on the nerve of a partial order

The monads on the nerve of a partial order are its closure operators: the monotone maps `f` with
`x ≤ f x` and `f (f x) = f x`.  An element carries a module exactly when it is closed.  Dually the
comonads are the monotone maps `f` with `f x ≤ x` and `f (f x) = f x`, and an element carries a
comodule exactly when it is fixed.

## Main results

* `InfinityCat.OrdinaryMonads.exists_monadEndofunctor_iff`,
  `InfinityCat.OrdinaryMonads.exists_comonadEndofunctor_iff`: endofunctors of a category.
* `InfinityCat.OrdinaryMonads.exists_monad_order_iff`,
  `InfinityCat.OrdinaryMonads.exists_comonad_order_iff`: maps of a partial order.
* `InfinityCat.OrdinaryMonads.exists_module_iff`, `InfinityCat.OrdinaryMonads.exists_comodule_iff`:
  elements with modules and comodules.
-/

universe v u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat.OrdinaryMonads

section Category

variable {C : Type (max u v)} [Category.{v} C] (F : C ⥤ C)

/-- The endofunctors of a category that underlie monads on its nerve are those that underlie
ordinary monads. -/
theorem exists_monadEndofunctor_iff :
    (∃ T : (monads (nerve C)) _⦋0⦌, monadEndofunctor (nerve C) T = nerveMap F) ↔
      ∃ T : CategoryTheory.Monad C, T.toFunctor = F := by
  constructor
  · rintro ⟨T', hT'⟩
    obtain ⟨T, -, hT, -⟩ := exists_ordinaryMonad T'
    exact ⟨T, NerveCone.nerveMap_injective (hT.symm.trans hT')⟩
  · rintro ⟨T, rfl⟩
    exact ⟨nerveMonad T, monadEndofunctor_nerveMonad T⟩

/-- The endofunctors of a category that underlie comonads on its nerve are those that underlie
ordinary comonads. -/
theorem exists_comonadEndofunctor_iff :
    (∃ T : (comonads (nerve C)) _⦋0⦌, comonadEndofunctor (nerve C) T = nerveMap F) ↔
      ∃ W : CategoryTheory.Comonad C, W.toFunctor = F := by
  constructor
  · rintro ⟨T', hT'⟩
    obtain ⟨W, -, hW, -⟩ := exists_ordinaryComonad T'
    exact ⟨W, NerveCone.nerveMap_injective (hW.symm.trans hT')⟩
  · rintro ⟨W, rfl⟩
    obtain ⟨T, -, hT, -⟩ := exists_comonad_of_ordinary W
    exact ⟨T, hT⟩

end Category

variable {P : Type u} [PartialOrder P]

/-- A monotone map of a partial order underlies a monad exactly when it is a closure operator. -/
theorem exists_monad_order_iff (f : P →o P) :
    (∃ T : (monads (nerve P)) _⦋0⦌, monadEndofunctor (nerve P) T = nerveMap f.monotone.functor) ↔
      (∀ x, x ≤ f x) ∧ ∀ x, f (f x) = f x := by
  refine (exists_monadEndofunctor_iff.{u, u} f.monotone.functor).trans ⟨?_, fun h => ?_⟩
  · rintro ⟨T, hT⟩
    have hf : ∀ x, T.obj x = f x := fun x => congrArg (fun F : P ⥤ P => F.obj x) hT
    have hη : ∀ x, x ≤ f x := fun x => (T.η.app x).le.trans_eq (hf x)
    have hμ := fun x => (T.μ.app x).le
    refine ⟨hη, fun x => le_antisymm ?_ (hη (f x))⟩
    rw [← hf x, ← hf (T.obj x)]
    exact hμ x
  · exact ⟨{ toFunctor := f.monotone.functor
             η := { app := fun x => homOfLE (h.1 x) }
             μ := { app := fun x => homOfLE (h.2 x).le } }, rfl⟩

/-- A monotone map of a partial order underlies a comonad exactly when it is idempotent and lies
below the identity. -/
theorem exists_comonad_order_iff (f : P →o P) :
    (∃ T : (comonads (nerve P)) _⦋0⦌,
        comonadEndofunctor (nerve P) T = nerveMap f.monotone.functor) ↔
      (∀ x, f x ≤ x) ∧ ∀ x, f (f x) = f x := by
  refine (exists_comonadEndofunctor_iff.{u, u} f.monotone.functor).trans ⟨?_, fun h => ?_⟩
  · rintro ⟨W, hW⟩
    have hf : ∀ x, W.obj x = f x := fun x => congrArg (fun F : P ⥤ P => F.obj x) hW
    have hε : ∀ x, f x ≤ x := fun x => (hf x).symm.trans_le (W.ε.app x).le
    have hδ := fun x => (W.δ.app x).le
    refine ⟨hε, fun x => le_antisymm (hε (f x)) ?_⟩
    rw [← hf x, ← hf (W.obj x)]
    exact hδ x
  · exact ⟨{ toFunctor := f.monotone.functor
             ε := { app := fun x => homOfLE (h.1 x) }
             δ := { app := fun x => homOfLE (h.2 x).ge } }, rfl⟩

/-- Over a monad on the nerve of a partial order exactly the fixed elements carry modules. -/
theorem exists_module_iff (T : (monads (nerve P)) _⦋0⦌) (x : (nerve P) _⦋0⦌) :
    (∃ M : (monadModules (nerve P) T) _⦋0⦌, (monadModulesForget (nerve P) T).app _ M = x) ↔
      (monadEndofunctor (nerve P) T).app _ x = x := by
  constructor
  · rintro ⟨M, rfl⟩
    obtain ⟨T₀, L, hT, hL⟩ := exists_ordinaryMonad.{u, u} T
    let A : T₀.Algebra := nerveEquiv (L.app _ M)
    have hA : (monadModulesForget (nerve P) T).app _ M = nerveEquiv.symm A.A :=
      (congrArg (fun φ : monadModules (nerve P) T ⟶ nerve P => φ.app _ M) hL).symm.trans
        (ComposableArrows.ext₀ rfl)
    rw [hA, hT]
    exact ComposableArrows.ext₀ (le_antisymm A.a.le (T₀.η.app A.A).le)
  · intro hx
    obtain ⟨free, F', F, α, hF', hF, -⟩ := exists_free.{u, u} T
    refine ⟨free.hom.app _ x, (congrArg (fun φ : nerve P ⟶ nerve P => φ.app _ x) hF').trans
      (Eq.trans ?_ ((congrArg (fun φ : nerve P ⟶ nerve P => φ.app _ x) hF).symm.trans hx))⟩
    exact ComposableArrows.ext₀ (le_antisymm (α.hom.app _).le (α.inv.app _).le)

/-- Over a comonad on the nerve of a partial order exactly the fixed elements carry comodules. -/
theorem exists_comodule_iff (T : (comonads (nerve P)) _⦋0⦌) (x : (nerve P) _⦋0⦌) :
    (∃ M : (comonadComodules (nerve P) T) _⦋0⦌,
        (comonadComodulesForget (nerve P) T).app _ M = x) ↔
      (comonadEndofunctor (nerve P) T).app _ x = x := by
  constructor
  · rintro ⟨M, rfl⟩
    obtain ⟨W, L, hW, hL⟩ := exists_ordinaryComonad.{u, u} T
    let A : W.Coalgebra := nerveEquiv (L.app _ M)
    have hA : (comonadComodulesForget (nerve P) T).app _ M = nerveEquiv.symm A.A :=
      (congrArg (fun φ : comonadComodules (nerve P) T ⟶ nerve P => φ.app _ M) hL).symm.trans
        (ComposableArrows.ext₀ rfl)
    rw [hA, hW]
    exact ComposableArrows.ext₀ (le_antisymm (W.ε.app A.A).le A.a.le)
  · intro hx
    obtain ⟨cofree, F', F, α, hF', hF, -⟩ := exists_nerve_cofree.{u, u} T
    refine ⟨cofree.hom.app _ x, (congrArg (fun φ : nerve P ⟶ nerve P => φ.app _ x) hF').trans
      (Eq.trans ?_ ((congrArg (fun φ : nerve P ⟶ nerve P => φ.app _ x) hF).symm.trans hx))⟩
    exact ComposableArrows.ext₀ (le_antisymm (α.hom.app _).le (α.inv.app _).le)

end InfinityCat.OrdinaryMonads
