import Canon.DerivedGeometry.ClassifyingStack
import Canon.InfinityCat.MappingFibration
import Canon.LanglandsStatement.LocalSystem
import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiscreteClauses
import Canon.Lemmas.InfinityCat.ElementsOver

/-!
# Prestacks on which twists are seen

* The classifying prestack of the reduced algebras, with the map to it from the classifying
  prestack of an affine group.
* Two points over every algebra, the local systems on `Spec k` with one of these values, and the
  injectivity of the latter in the value.
-/

namespace LanglandsStatement.CentralTwistFixtures

universe u

open CategoryTheory Limits Opposite Simplicial DerivedGeometry InfinityCat AlgebraicGeometry
open scoped MonoidalCategory

noncomputable section

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

variable (k) in
/-- The algebras `(π₀ R)_red` of discrete animated algebras. -/
def discreteReduction : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k :=
  ((AlgebraPresheaf.IsProductPreserving k).lift (animatedAlgebras.componentsPoints k)
      (animatedAlgebras.isProductPreserving_componentsPoints k) ⋙
    AlgebraPresheaf.toAlgebra k) ⋙ CommAlgCat.nilradicalReduction k

variable (k) in
/-- They are the reduced quotients of discrete animated algebras. -/
theorem ofAlgebraFunctor_reducedPiZero :
    animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.reducedPiZero k =
      nerveMap (discreteReduction k) := by
  have h : animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.piZero k =
      nerveMap ((AlgebraPresheaf.IsProductPreserving k).lift (animatedAlgebras.componentsPoints k)
        (animatedAlgebras.isProductPreserving_componentsPoints k) ⋙
          AlgebraPresheaf.toAlgebra k) :=
    (congrArg (animatedAlgebras.ofAlgebraFunctor k ≫ ·) (piZero_eq k)).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ nerveMap (AlgebraPresheaf.toAlgebra k))
          (ofAlgebraFunctor_componentsModel k)).trans rfl))
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ nerveMap (CommAlgCat.nilradicalReduction k)) h).trans rfl)

variable (k) in
/-- The value at the discrete animated algebra `k`. -/
theorem reducedPiZero_mk₀ :
    (animatedAlgebras.reducedPiZero k).app (op ⦋0⦌) ((animatedAlgebras.ofAlgebraFunctor k).app _
      (ComposableArrows.mk₀ (CommAlgCat.of k k))) =
        ComposableArrows.mk₀ ((discreteReduction k).obj (CommAlgCat.of k k)) :=
  (congrArg (fun φ => φ.app (op ⦋0⦌) (ComposableArrows.mk₀ (CommAlgCat.of k k)))
    (ofAlgebraFunctor_reducedPiZero k)).trans (nerveMap_app_mk₀ (discreteReduction k) _)

variable (k) in
/-- The presheaves of components of discrete spaces of points are those of points. -/
def componentsLiftIso :
    (AlgebraPresheaf.IsProductPreserving k).lift (animatedAlgebras.componentsPoints k)
        (animatedAlgebras.isProductPreserving_componentsPoints k) ≅
      AlgebraPresheaf.toPresheaves k :=
  NatIso.ofComponents
    (fun A => (AlgebraPresheaf.IsProductPreserving k).isoMk
      ((animatedAlgebras.componentsPointsIso k).app A))
    fun g => ObjectProperty.hom_ext _ ((animatedAlgebras.componentsPointsIso k).hom.naturality g)

variable (k) in
/-- An algebra maps to the reduced quotient of its `π₀`. -/
def toDiscreteReduction : 𝟭 (CommAlgCat.{u} k) ⟶ discreteReduction k :=
  CommAlgCat.toReduction k ≫ Functor.whiskerRight
    (Functor.isoWhiskerRight (componentsLiftIso k) (AlgebraPresheaf.toAlgebra k) ≪≫
      AlgebraPresheaf.toAlgebraPointsIso k).inv (CommAlgCat.nilradicalReduction k)

variable (k H) in
/-- The classifying prestack carried to reduced algebras. -/
def classifyingReduction :
    ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H)) ⥤
      ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H)) where
  obj a := ⟨(discreteReduction k).obj a.base, PUnit.unit⟩
  map {a b} f := ⟨(discreteReduction k).map f.base,
    (affineGroupFunctor k H).map ((toDiscreteReduction k).app b.base) f.elem, rfl⟩
  map_id a := ActedFunctor.QuotientPoint.Hom.ext ((discreteReduction k).map_id _) (map_one _)
  map_comp {a b c} f g := ActedFunctor.QuotientPoint.Hom.ext ((discreteReduction k).map_comp _ _)
    (by
      change (affineGroupFunctor k H).map _ (g.elem * (affineGroupFunctor k H).map g.base f.elem) =
        _ * (affineGroupFunctor k H).map _ ((affineGroupFunctor k H).map _ f.elem)
      rw [map_mul, ← Functor.map_comp_apply, ← Functor.map_comp_apply,
        ← (toDiscreteReduction k).naturality]
      rfl)

variable (k H) in
/-- The classifying prestack of the reduced algebras: a prestack on which the group acts. -/
abbrev reducedClassifying : Prestack k :=
  (ClassicalPrestack.classifying (affineGroupFunctor k H)).deRham

variable (k H) in
/-- The map to it from the classifying prestack. -/
def toReducedClassifying : classifyingPoints k H ⟶ (reducedClassifying k H).obj :=
  Over.homMk
    (SSet.Subcomplex.lift
      (CartesianMonoidalCategory.lift (nerveMap (classifyingReduction k H))
        (classifyingPoints k H).hom)
      (by
        rintro d _ ⟨σ, rfl⟩
        exact (congrArg (fun φ => φ.app d ((ClassicalPrestack.classifying
          (affineGroupFunctor k H)).pointsProjection.app d σ))
            (ofAlgebraFunctor_reducedPiZero k)).symm))
    ((SSet.Subcomplex.lift_ι_assoc _ _ _).trans (CartesianMonoidalCategory.lift_snd _ _))

variable (k) in
/-- Two points over every algebra. -/
def twoPoints : Prestack k :=
  ⟨nerveElements (animatedAlgebras.reducedPiZero k)
    ((Functor.const (CommAlgCat.{u} k)).obj (ULift.{u + 1} Bool)),
    leftFibrations_elementsOver _ _⟩

variable (k) in
/-- The section of each of the two points. -/
def pointSection (b : Bool) : animatedAlgebras k ⟶ (twoPoints k).points :=
  pullback.lift (𝟙 _)
    (animatedAlgebras.reducedPiZero k ≫ nerveMap
      ({ obj := fun R => ⟨R, ⟨b⟩⟩, map := fun f => ⟨f, rfl⟩ } :
        CommAlgCat.{u} k ⥤ ((Functor.const (CommAlgCat.{u} k)).obj (ULift.{u + 1} Bool)).Elements))
    (by rw [Category.id_comp, Category.assoc]; rfl)

/-- The section lies over its algebra. -/
theorem pointSection_proj (b : Bool) : pointSection k b ≫ (twoPoints k).proj = 𝟙 _ :=
  pullback.lift_fst _ _ _

variable (k) in
/-- The scheme `Spec k`. -/
abbrev spectrum : Over (Spec (CommRingCat.of k)) := Over.mk (𝟙 _)

variable (k) in
/-- The local system on `Spec k` with value one of the two points. -/
def constantSystem (b : Bool) : schemeDeRham (spectrum k) ⟶ twoPoints k :=
  ObjectProperty.homMk (Over.homMk ((schemeDeRham (spectrum k)).proj ≫ pointSection k b)
    (by rw [Category.assoc, pointSection_proj, Category.comp_id]))

section ConstantPoint

variable {S : SSet.{u + 1}} (N : Over S) (q : S ⟶ animatedAlgebras k)
  (σ : SSet.stdSimplex.obj ⦋0⦌ ⟶ S)

/-- Over a point of a base, the map from a family of neighbourhoods with one of the two values. -/
def constantPoint (b : Bool) :
    (mappingFibration N ((Over.pullback q).obj (twoPoints k).obj)).left.obj (op ⦋0⦌) :=
  MappingSimplex.mk σ
    (Over.homMk (pullback.lift (Over.hom _ ≫ q ≫ pointSection k b) (Over.hom _)
      (by
        simp only [Category.assoc]
        exact congrArg (_ ≫ ·)
          ((congrArg (q ≫ ·) (pointSection_proj b)).trans (Category.comp_id _))))
      (pullback.lift_snd _ _ _))

/-- Where a neighbourhood has a point a constant map gives back its value. -/
theorem constantPoint_injective (z : SSet.stdSimplex.obj ⦋0⦌ ⟶ N.left) (hz : z ≫ N.hom = σ) :
    Function.Injective (constantPoint N q σ) := fun b b' h => by
  have hT : pullback.lift (𝟙 _) z (by rw [Category.id_comp]; exact hz.symm) ≫
      constantTriple N σ ≫ ((arrowsOut N).obj (Over.mk σ)).hom = σ := by
    refine ((Category.assoc _ _ _).symm.trans ?_)
    change (_ ≫ _) ≫ pullback.snd _ _ ≫ N.hom = _
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ N.hom) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans (pullback.lift_snd _ _ _)))).trans hz
  have hm : ∀ c : Bool, (pullback.fst (twoPoints k).proj q).app _
      (mappingFibration.evalSimplex (constantPoint N q σ c) z hz) =
      (pointSection k c).app _ (q.app _ (SSet.yonedaEquiv σ)) := fun c => by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans (Eq.trans (congrArg SSet.yonedaEquiv ?_)
      (SSet.yonedaEquiv_comp σ (q ≫ pointSection k c)))
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)))).trans ?_)
    exact ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm).trans
      (congrArg (· ≫ q ≫ pointSection k c) hT)
  have hval : ∀ (c : Bool) (A : (animatedAlgebras k).obj (op ⦋0⦌)),
      (pullback.snd (animatedAlgebras.reducedPiZero k) _).app _ ((pointSection k c).app _ A) =
      (nerveMap ({ obj := fun R => ⟨R, ⟨c⟩⟩, map := fun f => ⟨f, rfl⟩ } :
        CommAlgCat.{u} k ⥤ ((Functor.const (CommAlgCat.{u} k)).obj
          (ULift.{u + 1} Bool)).Elements)).app _ ((animatedAlgebras.reducedPiZero k).app _ A) :=
    fun c A => congrArg (fun φ : animatedAlgebras k ⟶ _ => φ.app (op ⦋0⦌) A)
      (pullback.lift_snd _ _ _)
  have hb := congrArg (fun y => (pullback.fst (twoPoints k).proj q).app _ y)
    (mappingFibration.evalSimplex_congr (z := z) (h := hz) (h' := hz) h rfl)
  exact congrArg (fun y : ComposableArrows _ 0 => (y.obj 0).2.down)
    ((hval b _).symm.trans ((congrArg ((pullback.snd (animatedAlgebras.reducedPiZero k) _).app _)
      (((hm b).symm.trans hb).trans (hm b'))).trans (hval b' _)))

end ConstantPoint

variable (k) in
/-- A local system on `Spec k` over the discrete algebra `k` with one value. -/
def constantSimplex (b : Bool) :
    (mappingFibration (schemeDeRham (spectrum k)).obj
      ((Over.pullback (𝟙 (animatedAlgebras k))).obj (twoPoints k).obj)).left.obj (op ⦋0⦌) :=
  constantPoint (schemeDeRham (spectrum k)).obj (𝟙 _)
    (SSet.yonedaEquiv.symm ((animatedAlgebras.ofAlgebraFunctor k).app _
      (ComposableArrows.mk₀ (CommAlgCat.of k k)))) b

variable (k) in
/-- The value of a constant local system at the point of `Spec k` gives back the constant. -/
theorem constantSimplex_injective : Function.Injective (constantSimplex k) := by
  let A := (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
    (ComposableArrows.mk₀ (CommAlgCat.of k k))
  let R := (discreteReduction k).obj (CommAlgCat.of k k)
  let pt : ((Scheme.schemePoints (CommRingCat.of k)).obj (spectrum k)).Elements :=
    ⟨R, Over.homMk (((algSpec (CommRingCat.of k)).obj (op R)).hom) (Category.comp_id _)⟩
  let z : (schemeDeRham (spectrum k)).points.obj (op ⦋0⦌) :=
    ⟨(ComposableArrows.mk₀ pt, A), (ComposableArrows.ext₀ rfl).trans (reducedPiZero_mk₀ k).symm⟩
  exact constantPoint_injective _ _ _ (SSet.yonedaEquiv.symm z) (SSet.yonedaEquiv.injective (by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (SSet.yonedaEquiv.apply_symm_apply A).symm))

end

end LanglandsStatement.CentralTwistFixtures
