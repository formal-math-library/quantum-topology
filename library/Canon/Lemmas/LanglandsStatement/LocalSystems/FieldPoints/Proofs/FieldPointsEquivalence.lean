import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.GeneralLinear.Loops
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.TorsorFibres
import Canon.Lemmas.LanglandsStatement.CentralTwistFixtures
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.FibreSections
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.FieldsAssembly
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteRigidified.Proofs.FinitePointsLocality
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.Proofs.ClassifyingLoops

/-!
# The field points of the stack of local systems

The classical points of the de Rham prestack of a smooth curve generate it, so over an ordinary
algebra a point of the stack of local systems is a section of torsors along the tensor products
with the algebras of the classical points, which is a bundle with connection.  Hence the points
over fields are the bundles with connection.

## Main results

* `LanglandsStatement.exists_classifyingFamily_connectionTorsors`: over an ordinary algebra the
  points of the stack are the bundles with connection.
* `LanglandsStatement.exists_isEquivalenceOver_fieldPoints`: for any map from the torsors to the
  classifying prestack that is a weak equivalence on the fibres over ordinary algebras.
* `LanglandsStatement.exists_fieldPoints_of_isClassifyingStack`: for a classifying stack.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry ClassicalLanglands DerivedGeometry InfinityCat InfinityCat.mappingFibration
open InfinityCat.LeftLocalization SSet.ArrowRetraction

namespace InfinityCat

/-- Maps of elements of inverse transformations are inverse. -/
theorem elementsMap_comp_eq_id {C : Type*} [Category C] {F G : C ⥤ Type u} (α : F ⟶ G)
    (β : G ⟶ F) (h : α ≫ β = 𝟙 F) :
    CategoryOfElements.map α ⋙ CategoryOfElements.map β = 𝟭 F.Elements := by
  have e : ∀ a : F.Elements,
      (CategoryOfElements.map β).obj ((CategoryOfElements.map α).obj a) = a :=
    fun a => congrArg (Sigma.mk a.1)
      (ConcreteCategory.congr_hom (NatTrans.congr_app h a.1) a.2)
  refine CategoryTheory.Functor.ext e fun a b f => Subtype.ext ?_
  change f.1 = (eqToHom (e a) ≫ f ≫ eqToHom (e b).symm).1
  rw [CategoryOfElements.comp_val, CategoryOfElements.comp_val]
  have hval : ∀ {x y : F.Elements} (q : x = y), (eqToHom q).1 = eqToHom (congrArg Sigma.fst q) :=
    fun q => by subst q; rfl
  rw [hval, hval]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- An isomorphism of functors gives an isomorphism on the nerves of their elements. -/
theorem isIso_nerveMap_elementsMap {C : Type*} [Category C] {F G : C ⥤ Type u} (α : F ⟶ G)
    [IsIso α] : IsIso (nerveMap (CategoryOfElements.map α)) :=
  ⟨nerveMap (CategoryOfElements.map (inv α)),
    congrArg nerveMap (elementsMap_comp_eq_id α (inv α) (IsIso.hom_inv_id α)),
    congrArg nerveMap (elementsMap_comp_eq_id (inv α) α (IsIso.inv_hom_id α))⟩

end InfinityCat

namespace LanglandsStatement

open CentralTwistFixtures

variable {k : Type u} [Field k] [CharZero k]

variable (k) in
/-- The reduced quotients of discrete animated algebras are the reductions. -/
def discreteReductionIso : discreteReduction k ≅ CommAlgCat.nilradicalReduction k :=
  Functor.isoWhiskerRight
    (Functor.isoWhiskerRight (componentsLiftIso k) (AlgebraPresheaf.toAlgebra k) ≪≫
      AlgebraPresheaf.toAlgebraPointsIso k) (CommAlgCat.nilradicalReduction k) ≪≫
    Functor.leftUnitor _

variable (X : Over (Spec (CommRingCat.of k)))

/-- Classical points as points of finite type in the reductions of discrete animated algebras. -/
def toFinitePoints : ReductionPoint X ⥤ PointedPoints.FinitePoints (discreteReduction k) X :=
  CategoryOfElements.map (Functor.whiskerRight (Functor.whiskerLeft
    (DeRhamLine.finiteTypeAlgebras k).ι (discreteReductionIso k).inv)
      ((Scheme.schemePoints (CommRingCat.of k)).obj X))

omit [CharZero k] in
/-- It is an isomorphism on nerves. -/
theorem isIso_nerveMap_toFinitePoints : IsIso (nerveMap (toFinitePoints X)) :=
  isIso_nerveMap_elementsMap _

/-- The classical points among the points of the de Rham prestack. -/
def classicalPointsMap :
    Over.mk (nerveMap (ReductionPoint.forget X) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      (schemeDeRham X).obj :=
  Over.homMk (nerveMap (toFinitePoints X) ≫ nerveMap PointedPoints.incl ≫
      PointedPoints.toDeRham (ofAlgebraFunctor_reducedPiZero k)) (by
    rw [Category.assoc, Category.assoc, PointedPoints.toDeRham_hom]
    rfl)

/-- **The classical points generate.** -/
theorem isLocalAlong_classicalPointsMap [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    {V : Over (animatedAlgebras k : SSet.{u + 1})} (hV : SSet.leftFibrations V.hom) :
    SSet.IsLocalAlong (classicalPointsMap X) V := by
  have := isIso_nerveMap_toFinitePoints X
  let l : Over.mk (nerveMap (ReductionPoint.forget X) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      Over.mk (nerveMap (PointedPoints.incl (Ψ := discreteReduction k) (X := X)) ≫
        nerveMap PointedPoints.alg ≫ animatedAlgebras.ofAlgebraFunctor k) :=
    Over.homMk (nerveMap (toFinitePoints X)) rfl
  have h₂ : SSet.IsLocalAlong l V :=
    SSet.isLocalAlong_of_leftAnodyne _ (MorphismProperty.of_isIso _ (nerveMap (toFinitePoints X)))
      hV
  have e : classicalPointsMap X =
      l ≫ Over.homMk (nerveMap PointedPoints.incl ≫
        PointedPoints.toDeRham (ofAlgebraFunctor_reducedPiZero k))
          (by rw [Category.assoc, PointedPoints.toDeRham_hom]; rfl) :=
    Over.OverMorphism.ext rfl
  rw [e]
  exact h₂.comp (PointedPoints.isLocalAlong_incl (ofAlgebraFunctor_reducedPiZero k)
    (isEquivalence_toAnimated k) hV)

variable {X} [IsAlgClosed k] [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- **The bundles with connection of a property are classified in the stack of local systems**, and
over every algebra over which all bundles have the property they are its whole fibre. -/
theorem exists_classifyingFamily_connectionTorsors
    (P : ObjectProperty (LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))))
    {BG : Prestack k} (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj)
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (ρ : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left)
    (hρ : ρ ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _))
    (hρc : constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρ =
      pullback.fst (schemeDeRham X).obj.hom (𝟙 _)) :
    ∃ f : Over.mk (nerveMap (propertyAlgebras P) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
        (localSystems X BG).obj,
      IsClassifyingFamily (propertyAlgebras P) (ReductionPoint.forget X) ψ ρ hρ
          (classicalPointsMap X) (propertyTorsors P) f ∧
        ∀ R : CommAlgCat.{u} k, (∀ A, A.toBunPoint.algebra = R → P A) →
          HigherCat.IsWeakEquivalence (familyAt (propertyAlgebras P) R
            Functor.Fiber.fiberInclusion Functor.Fiber.fiberInclusion_comp_eq_const f) := by
  have := animatedAlgebras.quasicategory k
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have hflat : ∀ z, Module.Flat k ((ReductionPoint.forget X).obj z) := fun _ => inferInstance
  have hu : ∀ s, SSet.IsLocalAlong (classicalPointsMap X)
      (mappingFibration (Over.mk (sliceEnd s)) BG.obj) := fun s =>
    isLocalAlong_classicalPointsMap X (leftFibrations_hom BG.property)
  have hE := isEquivalence_toAnimated k
  obtain ⟨f, hf⟩ := exists_isClassifyingFamily (propertyAlgebras P) (ReductionPoint.forget X)
    (propertyTorsors_forget P) ψ ρ hρ (classicalPointsMap X) hE hflat
    (schemeDeRham X).property hρc hu
  exact ⟨f, hf, fun R hP =>
    hf.isWeakEquivalence_familyAt (hΦ := propertyTorsors_forget P) (R := R)
      (x := Functor.Fiber.fiberInclusion) (hx := Functor.Fiber.fiberInclusion_comp_eq_const)
      hE hflat (schemeDeRham X).property hρc hu hψ
      (isEquivalence_curried_connectionTorsors P R hP)⟩

/-- **The points over fields of the stack of local systems are the bundles with connection**, and
the map classifies their torsors at the classical points. -/
theorem exists_isEquivalenceOver_fieldPoints {BG : Prestack k}
    (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj)
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (ρ : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left)
    (hρ : ρ ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _))
    (hρc : constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρ =
      pullback.fst (schemeDeRham X).obj.hom (𝟙 _)) :
    ∃ (f : Over.mk (nerveMap (propertyAlgebras (fieldBundles X H)) ≫
          animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X BG).obj)
      (e : (nerve (fieldBundles X H).FullSubcategory : SSet.{u + 1}) ⟶
        pullback (localSystems X BG).proj
          (nerveMap ((fieldAlgebras k).ι ⋙ Functor.const SimplexCategoryᵒᵖ) ≫
            animatedAlgebras.ofSimplicialAlgebraFunctor k)),
      IsEquivalenceOver (nerveMap (toField X H)) (pullback.snd _ _) e ∧
        AreNaturallyEquivalent f.left (e ≫ pullback.fst _ _) ∧
        IsClassifyingFamily (propertyAlgebras (fieldBundles X H)) (ReductionPoint.forget X) ψ ρ hρ
          (classicalPointsMap X) (propertyTorsors (fieldBundles X H)) f := by
  obtain ⟨f, hf, hfR⟩ :=
    exists_classifyingFamily_connectionTorsors (fieldBundles X H) ψ hψ ρ hρ hρc
  obtain ⟨e, he, hef⟩ := exists_isEquivalenceOver_fields BG f fun R hR =>
    hfR R fun A hA => by
      change IsField A.toBunPoint.algebra
      rw [hA]
      exact hR
  exact ⟨f, e, he, hef, hf⟩

/-- **For a classifying stack of a connected reductive group the points over fields of the stack
of local systems are the bundles with connection.** -/
theorem exists_fieldPoints_of_isClassifyingStack [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k H) {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
    (hη : IsClassifyingStack k H η) :
    ∃ (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj)
      (ρ : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left)
      (hρ : ρ ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _))
      (f : Over.mk (nerveMap (propertyAlgebras (fieldBundles X H)) ≫
          animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X BG).obj)
      (e : (nerve (fieldBundles X H).FullSubcategory : SSet.{u + 1}) ⟶
        pullback (localSystems X BG).proj
          (nerveMap ((fieldAlgebras k).ι ⋙ Functor.const SimplexCategoryᵒᵖ) ≫
            animatedAlgebras.ofSimplicialAlgebraFunctor k)),
      (AreNaturallyEquivalentOver BG.obj.hom
          (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left ∧
        constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρ =
          pullback.fst (schemeDeRham X).obj.hom (𝟙 _)) ∧
      IsEquivalenceOver (nerveMap (toField X H)) (pullback.snd _ _) e ∧
        AreNaturallyEquivalent f.left (e ≫ pullback.fst _ _) ∧
        IsClassifyingFamily (propertyAlgebras (fieldBundles X H)) (ReductionPoint.forget X) ψ ρ hρ
          (classicalPointsMap X) (propertyTorsors (fieldBundles X H)) f := by
  have hT := isEquivalence_toAnimated k
  obtain ⟨ψ, hψη, hψ⟩ := exists_torsorsMap_fibrewise hT hη
    (ProjectiveLine.isInitialOver_torsorArrows_of_isClassifyingStack hT hG
      exists_generalLinear_loops hη)
  obtain ⟨ρ, hρ, hρc⟩ := exists_transport (schemeDeRham X).property
  obtain ⟨f, e, h⟩ := exists_isEquivalenceOver_fieldPoints ψ hψ ρ hρ hρc
  exact ⟨ψ, ρ, hρ, f, e, ⟨hψη, hρc⟩, h⟩

end LanglandsStatement

end
