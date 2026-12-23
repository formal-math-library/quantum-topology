import Canon.Lemmas.InfinityCat.Monadicity.ComparisonFree
import Canon.Lemmas.InfinityCat.Monadicity.FreeEndofunctor
import Canon.Lemmas.InfinityCat.Monadicity.FreeModule
import Canon.Lemmas.InfinityCat.OrdinaryMonads.Algebras
import Canon.Lemmas.InfinityCat.OrdinaryMonads.Nerve

/-!
# Monads on the nerve of a category

The monads on the nerve of a category are the ordinary monads on the category, and the modules
over such a monad are the algebras: an ordinary monad `T` gives a monad on the nerve with the
nerve of `T` as its endofunctor, over which every algebra of `T` is a module and every module an
algebra; and the endofunctor of every monad on the nerve underlies an ordinary monad.

## Main definitions and results

* `InfinityCat.OrdinaryMonads.nerveMonad`: the monad of an ordinary monad.
* `InfinityCat.OrdinaryMonads.nerveAlgebras`: algebras as modules.
* `InfinityCat.OrdinaryMonads.exists_toAlgebras`: modules as algebras.
* `InfinityCat.OrdinaryMonads.exists_ordinaryMonad`: every monad on the nerve is ordinary.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace InfinityCat.OrdinaryMonads

variable {C : Type (max u v)} [Category.{v} C]

/-! ### The monad of an ordinary monad -/

/-- The monad on the nerve of a category given by an ordinary monad. -/
def nerveMonad (T : CategoryTheory.Monad C) : (monads (nerve C)) _⦋0⦌ :=
  (nerveQCatAdjunction T.adj).monad

/-- The endofunctor of the monad is the nerve of the ordinary monad. -/
theorem monadEndofunctor_nerveMonad (T : CategoryTheory.Monad C) :
    monadEndofunctor (nerve C) (nerveMonad T) = nerveMap T.toFunctor :=
  (nerveQCatAdjunction T.adj).monadEndofunctor_monad

/-- Algebras of an ordinary monad as modules over its monad on the nerve. -/
def nerveAlgebras (T : CategoryTheory.Monad C) :
    nerve T.Algebra ⟶ monadModules (nerve C) (nerveMonad T) :=
  (nerveQCatAdjunction T.adj).comparison

/-- An algebra as a module has the same underlying object. -/
theorem nerveAlgebras_forget (T : CategoryTheory.Monad C) :
    nerveAlgebras T ≫ monadModulesForget (nerve C) (nerveMonad T) = nerveMap T.forget :=
  (nerveQCatAdjunction T.adj).comparison_forget

/-- The modules over a monad on a quasicategory form a quasicategory. -/
theorem quasicategory_monadModules {X : SSet.{u}} [Quasicategory X] (T : (monads X) _⦋0⦌) :
    Quasicategory (monadModules X T) :=
  have := Monadicity.innerFibration_evaluationAction X
  quasicategory_leftModulesOver _ T

/-- The free algebra on an object, as a module, is free on it. -/
theorem exists_isUniversalArrow (T : CategoryTheory.Monad C) (x : C) :
    ∃ (e : Edge (nerveEquiv.symm x) ((nerveMap T.forget).app _ (nerveEquiv.symm (T.free.obj x))))
      (η : Edge (nerveEquiv.symm x) ((monadModulesForget (nerve C) (nerveMonad T)).app _
        ((nerveAlgebras T).app _ (nerveEquiv.symm (T.free.obj x))))),
      IsUniversalArrow (nerveMap T.forget) e ∧
        IsUniversalArrow (monadModulesForget (nerve C) (nerveMonad T)) η ∧ η.edge = e.edge := by
  obtain ⟨e, η, η₁, he, hη, ⟨s⟩, hi⟩ :=
    (nerveQCatAdjunction T.adj).exists_free_comparison (nerveEquiv.symm x)
  have hη' := Monadicity.isUniversalArrow_monadModulesForget (C := nerve C) η η₁ s hi
  have key : ∀ z, (nerveMap T.free).app (op ⦋0⦌) (nerveEquiv.symm x) = z →
      ∃ (e : Edge (nerveEquiv.symm x) ((nerveMap T.forget).app _ z))
        (η : Edge (nerveEquiv.symm x) ((monadModulesForget (nerve C) (nerveMonad T)).app _
          ((nerveAlgebras T).app _ z))),
      IsUniversalArrow (nerveMap T.forget) e ∧
        IsUniversalArrow (monadModulesForget (nerve C) (nerveMonad T)) η ∧ η.edge = e.edge := by
    rintro _ rfl
    exact ⟨e, η, he, hη', hη⟩
  exact key _ (ComposableArrows.ext₀ rfl)

/-- **Modules over the monad of an ordinary monad are algebras**: the map from the nerve of the
algebras to the modules is a section of a map over the nerve of the category. -/
theorem exists_toAlgebras (T : CategoryTheory.Monad C) :
    ∃ L : monadModules (nerve C) (nerveMonad T) ⟶ nerve T.Algebra,
      L ≫ nerveMap T.forget = monadModulesForget (nerve C) (nerveMonad T) ∧
        nerveAlgebras T ≫ L = 𝟙 _ := by
  have := quasicategory_monadModules (nerveMonad T)
  let U := monadModulesForget (nerve C) (nerveMonad T)
  let K : T.Algebra ⥤ ((truncation 2).obj (monadModules (nerve C)
      (nerveMonad T))).HomotopyCategory :=
    nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map (nerveAlgebras T))
  have hKU : T.forget = K ⋙ indexFunctor U :=
    (nerveToHo_comp_indexFunctor_nerveMap T.forget).symm.trans
      ((congrArg (nerveToHo ⋙ ·) ((congrArg indexFunctor (nerveAlgebras_forget T).symm).trans
        (mapHomotopyCategory_comp_indexFunctor _ _).symm)).trans (Functor.assoc _ _ _).symm)
  obtain ⟨Φ, hΦ, hKΦ⟩ := exists_toAlgebra hKU fun x h => by
    obtain ⟨e, η, he, hη, hηe⟩ := exists_isUniversalArrow T x
    let z : (nerve T.Algebra) _⦋0⦌ := nerveEquiv.symm (T.free.obj x)
    let u : x ⟶ T.forget.obj (T.free.obj x) := nerve.homEquiv e
    have hb : (nerveMap T.forget).app (op ⦋0⦌) z = U.app _ ((nerveAlgebras T).app (op ⦋0⦌) z) :=
      congrArg (fun φ : nerve T.Algebra ⟶ nerve C => φ.app (op ⦋0⦌) z)
        (nerveAlgebras_forget T).symm
    refine bijective_unit T.adj u ?_ ?_
    · have : e = nerveArrow T.forget u := Edge.ext
        ((nerve.mk₁_homEquiv_apply e).trans (ComposableArrows.mk₁_hom _)).symm
      rw [this] at he
      exact he.bijective_nerve
    · refine (congrArg Function.Bijective (funext fun g => ?_)).mp
        (bijective_comp_indexFunctor hη h)
      refine (congrArg (· ≫ (indexFunctor U).map g)
        (homEquiv_eq_comp_eqToHom hb e η hηe)).trans ?_
      refine (Category.assoc _ _ _).trans (congrArg (u ≫ ·) ?_)
      exact congrArg (· ≫ (indexFunctor U).map g) (eqToHom_app hKU _).symm
  obtain ⟨L, hL, hLG⟩ := exists_map_of_functor (C := C) Φ
  refine ⟨L, hLG T.forget _ hΦ, hom_ext_of_app_one fun s => ?_⟩
  obtain ⟨A, B, f, rfl⟩ := ComposableArrows.mk₁_surjective s
  refine (hL ((nerve.edgeMk f).map (nerveAlgebras T))).trans ?_
  exact congrArg (fun F : T.Algebra ⥤ T.Algebra => ComposableArrows.mk₁ (F.map f)) hKΦ

/-! ### Every monad on a nerve is ordinary -/

/-- A monad is isomorphic to its transports. -/
def transportIso (T : CategoryTheory.Monad C) {F : C ⥤ C} (i : T.toFunctor ≅ F) :
    T ≅ T.transport i :=
  MonadIso.mk i (fun _ => rfl) fun X => by
    simp [CategoryTheory.Monad.transport, ← Functor.map_comp_assoc]

/-- Over a monad on the nerve of a category there are free modules, with the endofunctor of the
monad as underlying functor up to isomorphism. -/
theorem exists_free (T' : (monads (nerve C)) _⦋0⦌) :
    ∃ (free : nerveQCat C ⟶ ⟨monadModules (nerve C) T', quasicategory_monadModules T'⟩)
      (F' F : C ⥤ C) (_ : F' ≅ F), free.hom ≫ monadModulesForget (nerve C) T' = nerveMap F' ∧
        monadEndofunctor (nerve C) T' = nerveMap F ∧
          Nonempty (InfinityCat.Adjunction free
            (ObjectProperty.homMk (monadModulesForget (nerve C) T') : _ ⟶ nerveQCat C)) := by
  obtain ⟨free, a, h⟩ := Monadicity.exists_freeAdjunction (C := nerveQCat C)
    (T := T') (quasicategory_monadModules T') (Monadicity.exists_freeModule T')
  obtain ⟨F', F, α, hF', hF⟩ := exists_iso_of_areNaturallyEquivalent h
  exact ⟨free, F', F, α, hF', hF, a⟩

/-- **Every monad on the nerve of a category is an ordinary monad**, whose algebras its modules
are. -/
theorem exists_ordinaryMonad (T' : (monads (nerve C)) _⦋0⦌) :
    ∃ (T : CategoryTheory.Monad C) (L : monadModules (nerve C) T' ⟶ nerve T.Algebra),
      monadEndofunctor (nerve C) T' = nerveMap T.toFunctor ∧
        L ≫ nerveMap T.forget = monadModulesForget (nerve C) T' := by
  obtain ⟨free, F', F, α, hF', hF, ⟨adj⟩⟩ := exists_free T'
  let a := rightIndexAdjunction adj
  let i : a.toMonad.toFunctor ≅ F :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft nerveToHo
      (eqToIso ((mapHomotopyCategory_comp_indexFunctor _ _).trans (congrArg indexFunctor hF'))) ≪≫
        eqToIso (nerveToHo_comp_indexFunctor_nerveMap F') ≪≫ α
  obtain ⟨L, -, hL⟩ := exists_map_of_functor (C := C) (Monad.comparison a ⋙
    Monad.algebraFunctorOfMonadHom (transportIso a.toMonad i).inv)
  exact ⟨a.toMonad.transport i, L, hF, hL _ _ rfl⟩

end InfinityCat.OrdinaryMonads
