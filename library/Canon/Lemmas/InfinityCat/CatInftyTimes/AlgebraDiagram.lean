import Canon.InfinityCat.PresentableOperations
import Canon.Lemmas.InfinityCat.CatInftyTimes.Product

/-!
# The diagram of infinity-categories of a section of the operad of presentable categories

A map `A : N(Fin_*) ⟶ Pr^{L,⊗}` over `N(Fin_*)`, composed with the inclusion in the Cartesian
operad and the product map, is a diagram of infinity-categories on the small simplicial set
`N(Fin_*)`: it takes `{*, 1, …, n}` to the product of the `n` members.

## Main definitions

* `InfinityCat.NFin.ofULift`: the lift of `N(Fin_*)` of one universe to that of the next.
* `InfinityCat.PrLTensor.diagram A`: the diagram, with `InfinityCat.PrLTensor.members A k` the
  family at a vertex `k` and `InfinityCat.PrLTensor.diagramFunctor A a` the functor at an edge.
-/

universe w v u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat

/-- The functor between the categories of pointed finite sets of two universes that keeps points
and maps. -/
def FinPtd.changeUniverse : FinPtd.{u} ⥤ FinPtd.{v} where
  obj n := FinPtd.of n.card
  map f := f

/-- The map of nerves of pointed finite sets from the lift of one universe to the next. -/
def NFin.ofULift : SSet.uliftFunctor.{u + 1, u}.obj NFin.{u} ⟶ NFin.{u + 1} where
  app d := ↾fun x => (x.down : (nerve FinPtd.{u}).obj d) ⋙ FinPtd.changeUniverse
  naturality _ _ _ := rfl

namespace PrLTensor

variable (A : NFin.{u + 1} ⟶ PrLTensor.{w, u})

/-- The diagram of infinity-categories of a map to the operad of presentable
infinity-categories. -/
def diagram : SSet.uliftFunctor.{u + 1, u}.obj NFin.{u} ⟶ CatInfty.{u} :=
  NFin.ofULift ≫ A ≫ inclusion ≫ CatInftyTimes.product

/-- The family of presentable infinity-categories at a vertex. -/
def members (k : NFin.{u + 1} _⦋0⦌) : PresentableFamily.subcategory.{w, u}.Obj :=
  EnrichedFunctor.obj (A.app _ k) ⟨⟨0⟩⟩

/-- The value of the diagram at a vertex is the product of the members there. -/
theorem obj_diagram (k : NFin.{u} _⦋0⦌) :
    (CatInfty.obj ((diagram A).app (op ⦋0⦌) ⟨k⟩)).obj =
      piSSet (CatFamily.member (PresentableFamily.toCatFamily
        (members A (NFin.ofULift.app (op ⦋0⦌) ⟨k⟩)))) :=
  rfl

/-- The functor between the products that the diagram gives at an edge. -/
def diagramFunctor {s t : NFin.{u} _⦋0⦌} (a : Edge s t) :
    (CatInfty.obj ((diagram A).app (op ⦋0⦌) ⟨s⟩)).obj ⟶
      (CatInfty.obj ((diagram A).app (op ⦋0⦌) ⟨t⟩)).obj :=
  (CatInfty.functor ((Edge.mk (X := SSet.uliftFunctor.{u + 1, u}.obj NFin.{u}) (ULift.up a.edge)
    (congrArg ULift.up a.src_eq) (congrArg ULift.up a.tgt_eq)).map (diagram A))).hom

variable {A}

/-- For a section over `N(Fin_*)` the family at `{*, 1, …, n}` has `n` members. -/
theorem card_members (hA : A ≫ proj = 𝟙 _) (n : ℕ) :
    (members A (NFin.pt n)).1 = n := by
  have h := congrArg (fun φ : NFin.{u + 1} ⟶ NFin.{u + 1} => (nerveEquiv (φ.app _ (NFin.pt n))).card) hA
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · exact congrArg FinPtd.card (nerveEquiv.apply_symm_apply _)

end PrLTensor

end InfinityCat
