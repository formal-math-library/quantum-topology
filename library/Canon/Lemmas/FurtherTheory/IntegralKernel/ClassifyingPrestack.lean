import Canon.DerivedGeometry.PointPrestack
import Canon.DerivedGeometry.PrestackFibreProduct
import Canon.Lemmas.FurtherTheory.IntegralKernel.TwoPoints
import Canon.Lemmas.InfinityCat.PathFibreProduct.OfPath
import Canon.Lemmas.InfinityCat.PullbackHomotopyIndex
import Mathlib.CategoryTheory.SingleObj

/-!
# The classifying prestack of a group and its loops

The constant prestack whose value is the nerve of a group has one point and the elements of the
group as loops.  So the fibre product of its base point with itself has a point for each element,
all with the same two projections.

## Main definitions and results

* `FurtherTheory.IntegralKernel.classifyingPrestack`, with its base point `basePoint` and the maps
  `classifyingMap` of homomorphisms.
* `FurtherTheory.IntegralKernel.loopPoint`: the point of an element in the fibre product.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open DerivedGeometry

noncomputable section

namespace FurtherTheory.IntegralKernel

variable (k : Type u) [CommRing k] (G H : Type (u + 1)) [Group G] [Group H]

/-- The constant prestack with the nerve of a group as value. -/
def classifyingPrestack : Prestack k :=
  ⟨Over.mk (fst (animatedAlgebras k) (nerve (SingleObj G))),
    have := HigherCat.kanComplex_nerve_of_groupoid (SingleObj G)
    leftFibrations_fst _ _⟩

/-- Its base point. -/
def basePoint : Prestack.point k ⟶ classifyingPrestack k G :=
  ObjectProperty.homMk (Over.homMk
    (lift (𝟙 _) (SSet.const (nerveEquiv.symm (SingleObj.star G)))) (lift_fst _ _))

variable {G H}

/-- The map of classifying prestacks of a homomorphism. -/
def classifyingMap (φ : G →* H) : classifyingPrestack k G ⟶ classifyingPrestack k H :=
  ObjectProperty.homMk (Over.homMk (animatedAlgebras k ◁ nerveMap φ.toFunctor)
    (whiskerLeft_fst _ _))

/-- The maps of classifying prestacks keep the base points. -/
theorem basePoint_classifyingMap (φ : G →* H) :
    𝟙 _ ≫ basePoint k H = basePoint k G ≫ classifyingMap k φ := by
  have key : (SSet.const (nerveEquiv.symm (SingleObj.star H)) : animatedAlgebras k ⟶ _) =
      SSet.const (nerveEquiv.symm (SingleObj.star G)) ≫ nerveMap φ.toFunctor :=
    (congrArg SSet.const ((nerveEquiv (C := SingleObj H)).injective
      (Subsingleton.elim (α := Unit) _ _))).trans (SSet.const_comp _ _).symm
  exact (Category.id_comp _).trans (ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    ((congrArg (lift (𝟙 (animatedAlgebras k))) key).trans (lift_whiskerLeft _ _ _).symm)))

/-- The edge of an element. -/
def loopEdge (x : G) : (nerve (SingleObj G) : SSet.{u + 1}) _⦋1⦌ :=
  ComposableArrows.mk₁ (X₀ := SingleObj.star G) (X₁ := SingleObj.star G) x

/-- An element as a homotopy from the base point to itself. -/
def loopHomotopy (x : G) :
    (Prestack.point k).obj.left ⊗ Δ[1] ⟶ (classifyingPrestack k G).obj.left :=
  (Prestack.point k).obj.left ◁ SSet.yonedaEquiv.symm (loopEdge x)

/-- A homomorphism takes the loop of an element to that of its image. -/
theorem loopHomotopy_classifyingMap (φ : G →* H) (x : G) :
    loopHomotopy k x ≫ (classifyingMap k φ).hom.left = loopHomotopy k (φ x) := by
  refine (whiskerLeft_comp _ _ _).symm.trans (congrArg ((Prestack.point k).obj.left ◁ ·) ?_)
  rw [yonedaEquiv_symm_comp]
  exact congrArg _ (nerveMap_app_mk₁ _ _)

/-- Different elements give different loops. -/
theorem loopHomotopy_injective : Function.Injective (loopHomotopy (G := G) k) := fun x y e => by
  have h := congrArg (fun m : _ ⟶ (classifyingPrestack k G).obj.left =>
    lift (SSet.const (animatedAlgebras.ofAlgebra k)) (𝟙 _) ≫ m ≫ snd _ _) e
  have hl : ∀ z : G, lift (SSet.const (animatedAlgebras.ofAlgebra k)) (𝟙 _) ≫ loopHomotopy k z ≫
      snd _ _ = SSet.yonedaEquiv.symm (loopEdge z) := fun z =>
    (congrArg (_ ≫ ·) (whiskerLeft_snd _ _)).trans
      ((lift_snd_assoc _ _ _).trans (Category.id_comp _))
  exact congrArg (fun w : ComposableArrows (SingleObj G) 1 => w.map' 0 1)
    (SSet.yonedaEquiv.symm.injective ((hl x).symm.trans (h.trans (hl y))))

/-- A loop starts and ends at the base point. -/
theorem ends_loopHomotopy (x : G) (j : Fin 2) :
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ loopHomotopy k x =
      (𝟙 (Prestack.point k).obj : _ ⟶ _).left ≫ (basePoint k G).hom.left := by
  refine (lift_whiskerLeft _ _ _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  exact congrArg (lift (𝟙 _)) ((SSet.const_comp _ _).trans
    (congrArg SSet.const (ComposableArrows.ext₀ rfl)))

/-- The point of an element in the fibre product of the base point with itself. -/
def loopPoint (x : G) :
    Prestack.point k ⟶ Prestack.fibreProduct (basePoint k G) (basePoint k G) :=
  ObjectProperty.homMk (InfinityCat.pathFibreProduct.ofPath (𝟙 _) (𝟙 _) (loopHomotopy k x)
    ((whiskerLeft_fst _ _).trans (Category.comp_id _).symm) (ends_loopHomotopy k x 0)
    (ends_loopHomotopy k x 1))

/-- It lies over the one point of the first factor. -/
theorem loopPoint_fst (x : G) :
    loopPoint k x ≫ Prestack.fibreProduct.fst (basePoint k G) (basePoint k G) = 𝟙 _ :=
  ObjectProperty.hom_ext _ (InfinityCat.pathFibreProduct.ofPath_fst _ _ _ _
    (ends_loopHomotopy k x 0) (ends_loopHomotopy k x 1))

/-- It lies over the one point of the second factor. -/
theorem loopPoint_snd (x : G) :
    loopPoint k x ≫ Prestack.fibreProduct.snd (basePoint k G) (basePoint k G) = 𝟙 _ :=
  ObjectProperty.hom_ext _ (InfinityCat.pathFibreProduct.ofPath_snd _ _ _ _
    (ends_loopHomotopy k x 0) (ends_loopHomotopy k x 1))

/-- Its path is the loop of the element. -/
theorem loopPoint_homotopy (x : G) :
    (loopPoint k x).hom.left ▷ Δ[1] ≫
        InfinityCat.pathFibreProduct.homotopy (basePoint k G).hom (basePoint k G).hom =
      loopHomotopy k x :=
  InfinityCat.pathFibreProduct.ofPath_homotopy _ _ _ _ (ends_loopHomotopy k x 0)
    (ends_loopHomotopy k x 1)

/-- Different elements give different points. -/
theorem loopPoint_injective : Function.Injective (loopPoint (G := G) k) := fun x y e => by
  apply loopHomotopy_injective k
  rw [← loopPoint_homotopy k x, e, loopPoint_homotopy]

end FurtherTheory.IntegralKernel

end
