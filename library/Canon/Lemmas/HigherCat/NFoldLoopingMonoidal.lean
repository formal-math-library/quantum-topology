import Canon.HigherCat.Hybrid
import Canon.HigherCat.NFoldLooping
import Canon.Lemmas.HigherCat.LoopGammaMonoidal
import Canon.Lemmas.HigherCat.LoopingCompletion
import Canon.Lemmas.HigherCat.LoopingHybrid

/-!
# The n-fold looping of a symmetric monoidal fold Segal space

The `n`-fold looping of `Canon.HigherCat.NFoldLooping` is the looping of
`Canon.HigherCat.LoopGamma` after the `n + 1` directions are renumbered as `1 + n`, in the same
order. Renumbering along an equality of numbers changes nothing, so the properties of loopings
pass to the `n`-fold looping: it is symmetric monoidal when the given `Γ`-object is, its values
are hybrid when the given values are, it does not depend, up to levelwise weak homotopy
equivalence, on the base object within its path component, and the map induced on it by a
completion map is a completion map.

## Main results

* `HigherCat.IsSymmetricMonoidal.nFoldLoopGamma`: the `n`-fold looping of a symmetric monoidal
  (n+1)-fold Segal space is a symmetric monoidal Segal space.
* `HigherCat.IsHybrid.nFoldLoopGamma_obj`: the values of the `n`-fold looping of a `Γ`-object
  with m-hybrid values are (m-n)-hybrid.
* `HigherCat.exists_nFoldLoopGamma_span`: the `n`-fold loopings at two base objects in the same
  path component are joined by a span of levelwise weak homotopy equivalences.
* `HigherCat.IsCompletion.nFoldLoopGammaMap_app`: a component of the map of `n`-fold loopings
  induced by a map of `Γ`-objects is a completion map when the component of the map is.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

/-- Renumbering the directions of an a-uple simplicial space along an equality `a = b`, in the
same order, keeps it an n-fold Segal space. -/
theorem IsNFoldSegal.cast_comp {a b : ℕ} (h : a = b) {X : NUpleSimplicialSpace.{u} a}
    (hX : IsNFoldSegal X) :
    IsNFoldSegal (show NUpleSimplicialSpace.{u} b from
      (Functor.pi' fun j : Fin a =>
        Pi.eval (fun _ : Fin b => SimplexCategory) (Fin.cast h j)).op ⋙ X) := by
  subst h
  exact hX

/-- Renumbering the directions of an a-uple simplicial space along an equality `a = b`, in the
same order, keeps it an m-hybrid Segal space. -/
theorem IsHybrid.cast_comp {a b : ℕ} (h : a = b) {m : ℕ} {X : NUpleSimplicialSpace.{u} a}
    (hX : IsHybrid m X) :
    IsHybrid m (show NUpleSimplicialSpace.{u} b from
      (Functor.pi' fun j : Fin a =>
        Pi.eval (fun _ : Fin b => SimplexCategory) (Fin.cast h j)).op ⋙ X) := by
  subst h
  exact hX

/-- Renumbering the directions along an equality `a = b`, in the same order, keeps a completion
map a completion map. -/
theorem IsCompletion.cast_comp {a b : ℕ} (h : a = b) {X Y : NUpleSimplicialSpace.{u} a}
    {i : X ⟶ Y} (hi : IsCompletion i) :
    IsCompletion (X := show NUpleSimplicialSpace.{u} b from
        (Functor.pi' fun j : Fin a =>
          Pi.eval (fun _ : Fin b => SimplexCategory) (Fin.cast h j)).op ⋙ X)
      (Y := show NUpleSimplicialSpace.{u} b from
        (Functor.pi' fun j : Fin a =>
          Pi.eval (fun _ : Fin b => SimplexCategory) (Fin.cast h j)).op ⋙ Y)
      (Functor.whiskerLeft (Functor.pi' fun j : Fin a =>
        Pi.eval (fun _ : Fin b => SimplexCategory) (Fin.cast h j)).op i) := by
  subst h
  exact hi

variable {n : ℕ}

/-- Renumbering the `n + 1` directions of a symmetric monoidal (n+1)-fold Segal space as `1 + n`
directions gives a symmetric monoidal (1+n)-fold Segal space. -/
theorem IsSymmetricMonoidal.comp_renumberFunctor
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (hA : IsSymmetricMonoidal A) :
    IsSymmetricMonoidal (A ⋙ renumberFunctor n) :=
  ⟨fun m => (hA.1 m).cast_comp (Nat.add_comm n 1), fun m _ => hA.2 m (op _)⟩

/-- The `n`-fold looping of a symmetric monoidal (n+1)-fold Segal space `A`, at the images of
any object `e` of `A⟨0⟩`, is a symmetric monoidal Segal space. -/
theorem IsSymmetricMonoidal.nFoldLoopGamma
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (hA : IsSymmetricMonoidal A)
    (e : (A.obj (0 : ℕ)).Obj) : IsSymmetricMonoidal (nFoldLoopGamma n A e) :=
  hA.comp_renumberFunctor.loopGamma e

/-- If a value `A⟨m⟩` of a `Γ`-object is an m'-hybrid (n+1)-fold Segal space, then the value at
`⟨m⟩` of the `n`-fold looping of `A` is an (m'-n)-hybrid Segal space. -/
theorem IsHybrid.nFoldLoopGamma_obj {m' : ℕ}
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) (e : (A.obj (0 : ℕ)).Obj)
    (m : SegalGamma) (hA : IsHybrid m' (A.obj m)) :
    IsHybrid (m' - n) ((nFoldLoopGamma n A e).obj m) :=
  IsHybrid.iteratedLooping n (hA.cast_comp (Nat.add_comm n 1)) _

/-- The `n`-fold loopings at base objects in the same path component. Let `A` be a functor from
Segal's category `Γ` to (n+1)-uple simplicial spaces with Kan levels, and let `e`, `e'` be two
objects of `A⟨0⟩` in the same path component of the space of objects. Then the `n`-fold loopings
of `A` at `e` and at `e'` are joined by a span of maps of functors out of `Γ` that are weak
homotopy equivalences in every level of every value. -/
theorem exists_nFoldLoopGamma_span (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1))
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M)) {e e' : (A.obj (0 : ℕ)).Obj}
    (h : SSet.π₀.mk e = SSet.π₀.mk e') :
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1) (p : B ⟶ nFoldLoopGamma n A e)
      (q : B ⟶ nFoldLoopGamma n A e'),
      (∀ m K, IsWeakEquivalence ((p.app m).app K)) ∧
        ∀ m K, IsWeakEquivalence ((q.app m).app K) :=
  exists_loopGamma_span n (A ⋙ renumberFunctor n) (fun m _ => kA m _) h

/-- Looping a completion of `Γ`-objects: if the component at `⟨m⟩` of a map `Z` of `Γ`-objects
of (n+1)-uple simplicial spaces is a completion map, then so is the component at `⟨m⟩` of the
map that `Z` induces on `n`-fold loopings. -/
theorem IsCompletion.nFoldLoopGammaMap_app {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (Z : A ⟶ A') {e : (A.obj (0 : ℕ)).Obj} {e' : (A'.obj (0 : ℕ)).Obj}
    (h : ((Z.app (0 : ℕ)).app (op fun _ : Fin (n + 1) => ⦋0⦌)).app (op ⦋0⦌) e = e')
    (m : SegalGamma) (hZ : IsCompletion (Z.app m)) :
    IsCompletion ((nFoldLoopGammaMap n Z h).app m) :=
  (hZ.cast_comp (Nat.add_comm n 1)).iteratedLoopingMap n _

end HigherCat
