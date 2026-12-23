/-
Families over products with simplices as functors into the universe.
-/
import Canon.Lemmas.InfinityCat.LeftStraighten.Universe
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!
# Families over products with simplices

For a small simplicial set `S` the families over `S ⊗ Δ[n]` with a given property on simplices
form a large simplicial set, natural in `S` by restriction.  It is the simplicial set of
functors from `S` into the universe of families with that property.  For left families this is
the source of rigidified left fibrations in straightening.

## Main definitions and results

* `InfinityCat.LeftStraighten.Family.familyCategory`: the simplicial set.
* `InfinityCat.LeftStraighten.Family.familyCategoryIso`: it is `Fun(S, universe)`.
* `InfinityCat.LeftStraighten.Family.familyCategoryPull`: naturality in `S`, with
  `familyCategoryIso_hom_pre`.
* `InfinityCat.LeftStraighten.Family.leftUniverse`, `IsLeft.property`: the case of left families.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet

namespace InfinityCat.LeftStraighten.Family

variable {P : ∀ n : SimplexCategory, Family (SSet.stdSimplex.{u}.obj n) → Prop}
  {hP : ∀ {m n : SimplexCategory} (f : m ⟶ n) (e : Family (SSet.stdSimplex.{u}.obj n)),
    P n e → P m (e.pull (SSet.stdSimplex.map f))}
  {S T : SSet.{u}}

variable (P) in
/-- A family has the property on every simplex of its base. -/
def OnSimplices {B : SSet.{u}} (e : Family B) : Prop :=
  ∀ {d : SimplexCategoryᵒᵖ} (b : B.obj d), P d.unop (e.pull (yonedaEquiv.symm b))

/-- The property on simplices is stable under restriction. -/
theorem OnSimplices.pull {B B' : SSet.{u}} {e : Family B} (he : OnSimplices P e) (g : B' ⟶ B) :
    OnSimplices P (e.pull g) := fun b => by
  rw [pull_pull, yonedaEquiv_symm_comp]
  exact he _

variable (P S) in
/-- The families over the products of `S` with simplices that have the property on simplices. -/
def familyCategory : SSet.{u + 1} where
  obj n := {e : Family (S ⊗ SSet.stdSimplex.{u}.obj n.unop) // OnSimplices P e}
  map θ := ↾fun e => ⟨e.1.pull (S ◁ SSet.stdSimplex.map θ.unop), OnSimplices.pull e.2 _⟩
  map_id n := ConcreteCategory.hom_ext _ _ fun e => Subtype.ext <| by
    change e.1.pull (S ◁ SSet.stdSimplex.map (𝟙 n.unop)) = e.1
    exact (congrArg e.1.pull ((congrArg (S ◁ ·) (SSet.stdSimplex.map_id n.unop)).trans
      (MonoidalCategory.whiskerLeft_id _ _))).trans (pull_id _)
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun e => Subtype.ext <| by
    exact (congrArg e.1.pull ((congrArg (S ◁ ·) (SSet.stdSimplex.map_comp θ'.unop θ.unop)).trans
      (MonoidalCategory.whiskerLeft_comp _ _ _))).trans (pull_pull _ _ _).symm

/-- Restriction of families along a map of bases. -/
def familyCategoryPull (f : T ⟶ S) : familyCategory P S ⟶ familyCategory P T where
  app n := ↾fun e => ⟨e.1.pull (f ▷ SSet.stdSimplex.obj n.unop), OnSimplices.pull e.2 _⟩
  naturality n m θ := ConcreteCategory.hom_ext _ _ fun e => Subtype.ext <| by
    change (e.1.pull (S ◁ SSet.stdSimplex.map θ.unop)).pull _ =
      (e.1.pull (f ▷ _)).pull (T ◁ SSet.stdSimplex.map θ.unop)
    rw [pull_pull, pull_pull, whisker_exchange]

/-- A lifted product with a simplex is the lift of the product. -/
def uliftTensorIso (S : SSet.{u}) (n : SimplexCategory) :
    SSet.uliftFunctor.{u + 1, u}.obj S ⊗ SSet.stdSimplex.{u + 1}.obj n ≅
      SSet.uliftFunctor.{u + 1, u}.obj (S ⊗ SSet.stdSimplex.{u}.obj n) where
  hom := { app := fun m => ↾fun z => ⟨(z.1.down, stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.2))⟩
           naturality := fun _ _ _ => rfl }
  inv := { app := fun m => ↾fun z => (⟨z.down.1⟩, stdSimplex.objEquiv.symm
             (stdSimplex.objEquiv z.down.2))
           naturality := fun _ _ _ => rfl }
  hom_inv_id := by
    ext m z <;> rfl
  inv_hom_id := by
    ext m z
    rfl

/-- The identification of lifted products is natural in the simplex. -/
theorem whiskerLeft_uliftTensorIso_hom (S : SSet.{u}) {m n : SimplexCategory} (θ : m ⟶ n) :
    (SSet.uliftFunctor.{u + 1, u}.obj S ◁ SSet.stdSimplex.map θ) ≫ (uliftTensorIso S n).hom =
      (uliftTensorIso S m).hom ≫
        SSet.uliftFunctor.{u + 1, u}.map (S ◁ SSet.stdSimplex.map θ) := by
  ext m z
  rfl

/-- The identification of lifted products is natural in the simplicial set. -/
theorem whiskerRight_uliftTensorIso_hom (f : T ⟶ S) (n : SimplexCategory) :
    (SSet.uliftFunctor.{u + 1, u}.map f ▷ SSet.stdSimplex.obj n) ≫ (uliftTensorIso S n).hom =
      (uliftTensorIso T n).hom ≫
        SSet.uliftFunctor.{u + 1, u}.map (f ▷ SSet.stdSimplex.obj n) := by
  ext m z
  rfl

/-- Families over `S ⊗ Δ[n]` are the simplices of the functors from `S` into the universe. -/
noncomputable def familyCategoryEquiv (n : SimplexCategoryᵒᵖ) :
    (familyCategory P S).obj n ≃
      ((ihom (SSet.uliftFunctor.{u + 1, u}.obj S)).obj (universeOf P hP)).obj n :=
  universeEquiv.symm.trans (((uliftTensorIso S n.unop).symm.homFromEquiv).trans
    (((ihom.adjunction _).homEquiv _ _).trans SSet.yonedaEquiv))

/-- The simplex of functors attached to a family. -/
theorem familyCategoryEquiv_apply (n : SimplexCategoryᵒᵖ) (e : (familyCategory P S).obj n) :
    familyCategoryEquiv (hP := hP) n e =
      yonedaEquiv (curry ((uliftTensorIso S n.unop).hom ≫ classify hP e.1 e.2)) :=
  rfl

/-- Classifying maps of restricted families. -/
theorem classify_pull {K L : SSet.{u}} (g : L ⟶ K) (e : Family K) (he : OnSimplices P e) :
    SSet.uliftFunctor.{u + 1, u}.map g ≫ classify hP e he = classify hP (e.pull g) (he.pull g) :=
  universeEquiv.injective <| Subtype.ext <| by
    rw [universeEquiv_map]
    exact (congrArg (fun e' => e'.pull g) (classified_classify e he)).trans
      (classified_classify _ _).symm

/-- The families over products with simplices are the functors into the universe. -/
noncomputable def familyCategoryIso (S : SSet.{u}) :
    familyCategory P S ≅
      (ihom (SSet.uliftFunctor.{u + 1, u}.obj S)).obj (universeOf P hP) :=
  NatIso.ofComponents (fun n => (familyCategoryEquiv n).toIso) fun {n m} θ =>
    ConcreteCategory.hom_ext _ _ fun e => by
      change familyCategoryEquiv m ((familyCategory P S).map θ e) =
        ((ihom (SSet.uliftFunctor.{u + 1, u}.obj S)).obj (universeOf P hP)).map θ.unop.op
          (familyCategoryEquiv n e)
      rw [familyCategoryEquiv_apply, familyCategoryEquiv_apply]
      refine Eq.trans ?_ (SSet.yonedaEquiv_naturality θ.unop _).symm
      rw [← curry_natural_left, ← Category.assoc, whiskerLeft_uliftTensorIso_hom, Category.assoc,
        classify_pull]
      rfl

/-- The identification with functors into the universe is natural in the simplicial set. -/
theorem familyCategoryIso_hom_pre (f : T ⟶ S) :
    (familyCategoryIso (P := P) (hP := hP) S).hom ≫
        (pre (SSet.uliftFunctor.{u + 1, u}.map f)).app (universeOf P hP) =
      familyCategoryPull f ≫ (familyCategoryIso T).hom := by
  refine NatTrans.ext <| funext fun n => ConcreteCategory.hom_ext _ _ fun e => ?_
  change ((pre (SSet.uliftFunctor.{u + 1, u}.map f)).app (universeOf P hP)).app n
      (familyCategoryEquiv n e) =
    familyCategoryEquiv n ((familyCategoryPull f).app n e)
  rw [familyCategoryEquiv_apply, familyCategoryEquiv_apply]
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg yonedaEquiv ?_)
  rw [curry_pre_app, ← Category.assoc, whiskerRight_uliftTensorIso_hom, Category.assoc,
    classify_pull]
  rfl

section Left

/-- Being left is stable under restriction along maps of simplices. -/
theorem IsLeft.property {m n : SimplexCategory} (f : m ⟶ n)
    (e : Family (SSet.stdSimplex.{u}.obj n)) (he : e.IsLeft) :
    (e.pull (SSet.stdSimplex.map f)).IsLeft :=
  he.pull _

/-- The universe of left families. -/
def leftUniverse : SSet.{u + 1} :=
  universeOf (fun _ e => e.IsLeft) IsLeft.property

/-- Having left restrictions to all simplices is being left. -/
theorem onSimplices_isLeft_iff {B : SSet.{u}} (e : Family B) :
    OnSimplices (fun _ e => e.IsLeft) e ↔ e.IsLeft :=
  (isLeft_iff_forall_simplex e).symm

end Left

end InfinityCat.LeftStraighten.Family
