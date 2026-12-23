import Canon.LanglandsStatement.CentralTwist
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClassifyingPairs
import Canon.Lemmas.LanglandsTheory.RepresentationTests.TwistAutomorphism

/-!
# The action of a commutative group on its classifying prestack by multiplication

For a commutative affine group, being its own centre, two trivial bundles over the same algebra
multiply: along an edge the automorphisms multiply.  This is the action of the centre.

## Main definitions and results

* `LanglandsTheory.CentralProduct.productAction`: the action.
* `LanglandsTheory.CentralProduct.classifyingPair_productAction`: on trivial torsors it is that of
  the centre.
* `LanglandsTheory.CentralProduct.exists_edgeElement_mul`: automorphisms multiply.
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory DerivedGeometry InfinityCat
  CartesianMonoidalCategory LanglandsStatement
open LanglandsStatement.CentralTwistFixtures LanglandsTheory.TwistAutomorphism

noncomputable section

namespace LanglandsTheory.CentralProduct

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

variable (k H) in
/-- The chains of bundles of a point of the classifying prestack. -/
def bundleChain : (reducedClassifying k H).points ⟶
    (ClassicalPrestack.classifying (affineGroupFunctor k H)).points :=
  Subfunctor.ι _ ≫ fst _ _

/-- A chain lies over the reduced quotient of its algebra. -/
theorem bundleChain_projection :
    bundleChain k H ≫ (ClassicalPrestack.classifying (affineGroupFunctor k H)).pointsProjection =
      (reducedClassifying k H).proj ≫ animatedAlgebras.reducedPiZero k :=
  (isPullback_fibreProduct _ _).w.trans (Category.assoc _ _ _)

variable (k H) in
/-- The pairs of chains over the same algebras. -/
def pairChain : pullback (reducedClassifying k H).proj (reducedClassifying k H).proj ⟶
    (ClassicalPrestack.classifying
      (ClassicalPrestack.groupSquare (affineGroupFunctor k H))).points :=
  (ClassicalPrestack.isPullback_classifyingPairs (affineGroupFunctor k H)).lift
    (pullback.snd _ _ ≫ bundleChain k H) (pullback.fst _ _ ≫ bundleChain k H)
    (by simp only [Category.assoc, bundleChain_projection, pullback.condition_assoc])

/-- The first chain of a pair. -/
theorem pairChain_fst : pairChain k H ≫ ClassicalPrestack.pointsMap
    (ClassicalPrestack.classifyingHom (ClassicalPrestack.groupFst (affineGroupFunctor k H))) =
      pullback.fst _ _ ≫ bundleChain k H :=
  (ClassicalPrestack.isPullback_classifyingPairs _).lift_snd _ _ _

/-- The second chain of a pair. -/
theorem pairChain_snd : pairChain k H ≫ ClassicalPrestack.pointsMap
    (ClassicalPrestack.classifyingHom (ClassicalPrestack.groupSnd (affineGroupFunctor k H))) =
      pullback.snd _ _ ≫ bundleChain k H :=
  (ClassicalPrestack.isPullback_classifyingPairs _).lift_fst _ _ _

variable (hG : ∀ (R : CommAlgCat.{u} k) (a b : (affineGroupFunctor k H).obj R), a * b = b * a)

/-- The products of pairs of chains. -/
def productChain : pullback (reducedClassifying k H).proj (reducedClassifying k H).proj ⟶
    (ClassicalPrestack.classifying (affineGroupFunctor k H)).points :=
  pairChain k H ≫ ClassicalPrestack.pointsMap
    (ClassicalPrestack.classifyingHom (ClassicalPrestack.groupMul (affineGroupFunctor k H) hG))

/-- A product lies over the algebras of its factors. -/
theorem productChain_projection :
    productChain hG ≫ (ClassicalPrestack.classifying (affineGroupFunctor k H)).pointsProjection =
      (pullback.fst _ _ ≫ (reducedClassifying k H).proj) ≫ animatedAlgebras.reducedPiZero k := by
  rw [Category.assoc, ← bundleChain_projection, productChain, Category.assoc,
    ClassicalPrestack.pointsMap_pointsProjection]
  refine Eq.trans ?_ ((congrArg (· ≫ _) pairChain_fst).trans (Category.assoc _ _ _))
  rw [Category.assoc, ClassicalPrestack.pointsMap_pointsProjection]

/-- **Multiplication** of trivial bundles over the same algebra. -/
def productAction :
    Over.mk (pullback.fst (reducedClassifying k H).proj (reducedClassifying k H).proj ≫
      (reducedClassifying k H).proj) ⟶ (reducedClassifying k H).obj :=
  Over.homMk
    (SSet.Subcomplex.lift
      (lift (productChain hG) (pullback.fst _ _ ≫ (reducedClassifying k H).proj))
      (by
        rintro d _ ⟨z, rfl⟩
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (productChain_projection hG) d) z))
    ((SSet.Subcomplex.lift_ι_assoc _ _ _).trans (lift_snd _ _))

/-- The chain of a product. -/
theorem productAction_bundleChain :
    (productAction hG).left ≫ bundleChain k H = productChain hG :=
  rfl

/-- Along an edge the automorphisms multiply. -/
theorem exists_edgeElement_mul
    (w : (Δ[1] : SSet.{u + 1}) ⟶
      pullback (reducedClassifying k H).proj (reducedClassifying k H).proj) :
    ∃ (R : CommAlgCat.{u} k) (a b : (affineGroupFunctor k H).obj R),
      edgeElement (w ≫ pullback.fst _ _) = ⟨R, a⟩ ∧ edgeElement (w ≫ pullback.snd _ _) = ⟨R, b⟩ ∧
        edgeElement (w ≫ (productAction hG).left) = ⟨R, a * b⟩ := by
  let c : ComposableArrows (ActedFunctor.QuotientPoint (ActedFunctor.point
      (ClassicalPrestack.groupSquare (affineGroupFunctor k H)))) 1 :=
    SSet.yonedaEquiv (w ≫ pairChain k H)
  have key : ∀ (φ : ClassicalPrestack.groupSquare (affineGroupFunctor k H) ⟶
        affineGroupFunctor k H)
      (f : pullback (reducedClassifying k H).proj (reducedClassifying k H).proj ⟶
        (reducedClassifying k H).points),
      f ≫ bundleChain k H =
          pairChain k H ≫ ClassicalPrestack.pointsMap (ClassicalPrestack.classifyingHom φ) →
        edgeElement (w ≫ f) = ⟨(c.obj 1).base, (φ.app _).hom (c.map' 0 1).elem⟩ := by
    intro φ f hf
    refine congrArg chainElement (a₂ := (ClassicalPrestack.pointsMap
      (ClassicalPrestack.classifyingHom φ)).app (op ⦋1⦌) c) ?_
    refine Eq.trans (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans
      ((congrArg (w ≫ ·) hf).trans (Category.assoc _ _ _).symm))) ?_
    exact SSet.yonedaEquiv_comp _ _
  refine ⟨(c.obj 1).base, (c.map' 0 1).elem.1, (c.map' 0 1).elem.2,
    key (ClassicalPrestack.groupFst _) _ ?_, key (ClassicalPrestack.groupSnd _) _ ?_,
    key (ClassicalPrestack.groupMul _ hG) _ (productAction_bundleChain hG)⟩
  · exact pairChain_fst.symm
  · exact pairChain_snd.symm

variable (k H) in
/-- The pairs over the reduced quotient of a point of the classifying prestack of pairs. -/
def pairReduction :
    ActedFunctor.QuotientPoint (ActedFunctor.point
        (groupProd (affineGroupFunctor k H) (affineGroupFunctor k H))) ⥤
      ActedFunctor.QuotientPoint (ActedFunctor.point
        (ClassicalPrestack.groupSquare (affineGroupFunctor k H))) where
  obj a := ⟨(discreteReduction k).obj a.base, PUnit.unit⟩
  map {_ b} f := ⟨(discreteReduction k).map f.base,
    (((affineGroupFunctor k H).map ((toDiscreteReduction k).app b.base) f.elem.1),
      ((affineGroupFunctor k H).map ((toDiscreteReduction k).app b.base) f.elem.2)), rfl⟩
  map_id _ := ActedFunctor.QuotientPoint.Hom.ext ((discreteReduction k).map_id _)
    (Prod.ext (map_one _) (map_one _))
  map_comp {_ _ _} f g := ActedFunctor.QuotientPoint.Hom.ext ((discreteReduction k).map_comp _ _)
    (Prod.ext
      (congrArg ActedFunctor.QuotientPoint.Hom.elem ((classifyingReduction k H).map_comp
        ((classifyingMap productFst).toFunctor.map f)
        ((classifyingMap productFst).toFunctor.map g)))
      (congrArg ActedFunctor.QuotientPoint.Hom.elem ((classifyingReduction k H).map_comp
        ((classifyingMap productSnd).toFunctor.map f)
        ((classifyingMap productSnd).toFunctor.map g))))

/-- The chain of the reduction of a point. -/
theorem toReducedClassifying_bundleChain :
    (toReducedClassifying k H).left ≫ bundleChain k H = nerveMap (classifyingReduction k H) :=
  rfl

/-- Multiplying after reduction is reducing the product. -/
theorem pairReduction_mul (hi : IsCentreInclusion (BialgHom.id k H)) :
    pairReduction k H ⋙ (ClassicalPrestack.classifyingHom
        (ClassicalPrestack.groupMul (affineGroupFunctor k H)
          fun R a b => hi.commute R a b)).toFunctor =
      (classifyingMap (centreMultiplication hi)).toFunctor ⋙ classifyingReduction k H := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun _ b f => heq_of_eq ?_
  exact ActedFunctor.QuotientPoint.Hom.ext rfl
    (map_mul ((affineGroupFunctor k H).map ((toDiscreteReduction k).app b.base)).hom f.elem.1
      f.elem.2).symm

/-- The same on chains. -/
theorem nerveMap_pairReduction (hi : IsCentreInclusion (BialgHom.id k H)) :
    nerveMap (pairReduction k H) ≫ ClassicalPrestack.pointsMap (ClassicalPrestack.classifyingHom
        (ClassicalPrestack.groupMul (affineGroupFunctor k H) fun R a b => hi.commute R a b)) =
      (ClassicalPrestack.animatedPointsMap (classifyingMap (centreMultiplication hi))).left ≫
        nerveMap (classifyingReduction k H) :=
  congrArg nerveMap (pairReduction_mul hi)

/-- **For a commutative group, its own centre, the action multiplies trivial torsors.** -/
theorem classifyingPair_productAction (hi : IsCentreInclusion (BialgHom.id k H)) :
    classifyingPair (toReducedClassifying k H) (toReducedClassifying k H) ≫
        (productAction fun R a b => hi.commute R a b).left =
      (ClassicalPrestack.animatedPointsMap (classifyingMap (centreMultiplication hi))).left ≫
        (toReducedClassifying k H).left := by
  let hG : ∀ (R : CommAlgCat.{u} k) (a b : (affineGroupFunctor k H).obj R), a * b = b * a :=
    fun R a b => hi.commute R a b
  refine (isPullback_fibreProduct _ _).hom_ext ?_ ?_
  · have hp : classifyingPair (toReducedClassifying k H) (toReducedClassifying k H) ≫
        pairChain k H = nerveMap (pairReduction k H) := by
      refine (ClassicalPrestack.isPullback_classifyingPairs _).hom_ext ?_ ?_
      · rw [Category.assoc, pairChain_snd, classifyingPair, pullback.lift_snd_assoc,
          Category.assoc]
        rw [toReducedClassifying_bundleChain]
        rfl
      · rw [Category.assoc, pairChain_fst, classifyingPair, pullback.lift_fst_assoc,
          Category.assoc]
        rw [toReducedClassifying_bundleChain]
        rfl
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (productAction_bundleChain hG)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hp).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) toReducedClassifying_bundleChain)).symm
    exact nerveMap_pairReduction hi
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w (productAction hG))).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Over.w (toReducedClassifying k H))).trans (Over.w _))).symm
    refine (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (_ ≫ ·) (Over.w (toReducedClassifying k H))).trans (Over.w _)

end LanglandsTheory.CentralProduct

end
