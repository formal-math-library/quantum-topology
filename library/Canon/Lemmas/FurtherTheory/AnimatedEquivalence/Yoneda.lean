import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.AnimatedDG.PointsAtObject
import Canon.Lemmas.DerivedGeometry.AnimatedDG.PolynomialCycles
import Canon.Lemmas.FurtherTheory.AnimatedEquivalence.Representable
import Canon.Lemmas.FurtherTheory.AnimatedEquivalence.UniversalHom
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowTransport
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.UniversalPairs
import Canon.Lemmas.InfinityCat.SpacesPointsComposition
import Canon.Lemmas.InfinityCat.UniversalArrowFullPart
import Canon.Lemmas.SSet.ComponentSubcomplex

/-!
# Polynomial algebras corepresent the values of animated algebras

Over a `ℚ`-algebra `k` the variables of a polynomial algebra `k[a]` are a point of its functor of
points at `a`.  This point is universal for evaluation at `a`, both on animated algebras and on
commutative dg algebras.  So the restricted Yoneda functor `toAnimated k` is an equivalence on the
mapping spaces out of `k[a]`.

See more: Lurie, *Higher topos theory*, Proposition 5.1.3.1; *Spectral algebraic geometry*,
Proposition 25.1.2.2.

## Main results

* `AnimatedEquivalence.isUniversalArrow_comp_of_isFullyFaithful`: universal arrows in full parts.
* `AnimatedEquivalence.exists_isUniversalArrow_animatedValue`: the universal point.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SimplicialCategory CoherentNerve InfinityCat DerivedGeometry

noncomputable section

namespace FurtherTheory.AnimatedEquivalence

/-- An arrow universal for `K` is universal for the restriction of `K` along a fully faithful
functor. -/
theorem isUniversalArrow_comp_of_isFullyFaithful {D W V : SSet.{u}} [SSet.Quasicategory D]
    [SSet.Quasicategory W] [SSet.Quasicategory V] {H : D ⟶ W} (hH : IsFullyFaithful H) {K : W ⟶ V}
    {c : V _⦋0⦌} {d : D _⦋0⦌} {η : SSet.Edge c (K.app _ (H.app _ d))} (hη : IsUniversalArrow K η)
    (e : SSet.Edge c ((H ≫ K).app _ d)) (he : e.edge = η.edge) : IsUniversalArrow (H ≫ K) e := by
  obtain rfl : e = η := SSet.Edge.ext he
  exact IsUniversalArrow.comp_fullyFaithful hH hη

variable {k : Type u} [CommRing k]

/-- The one-point Kan complex. -/
abbrev onePoint : KanComplexes.{u} :=
  SSet.kanComplexNerve.point.{u}.obj ⟨⟨0⟩⟩

instance (c : SimplexCategoryᵒᵖ) : Unique (onePoint.{u}.obj.obj c) :=
  SSet.stdSimplex.objEquiv.unique

/-- The tautological point of the polynomials in `a`. -/
def variablesPoint (a : PolynomialAlgebraCat k) :
    onePoint.{u} ⟶ (enrichedPointsAt a).obj ((polynomialInclusion k).obj a) :=
  ObjectProperty.homMk
    { app := fun d => ↾fun _ => tautologicalPoint a d
      naturality := fun d d' θ => by
        ext z
        exact AlgHom.ext fun x => Subtype.ext
          (formsAlgMap_constForms (S := (polynomialDGAlgebra k a.arity).1) θ x).symm }

/-- Maps out of the polynomials in `a` are the points of the value at `a`. -/
theorem isUniversalHom_variablesPoint (a : PolynomialAlgebraCat k) :
    IsUniversalHom (enrichedPointsAt a) (variablesPoint a) := by
  intro S d
  have hp : ∀ φ : (sHom ((polynomialInclusion k).obj a) S).obj d,
      SSet.pointValue (Z := onePoint.{u}.obj) (X := pointsSpace S.1 a)
        (sComp (constSimplex (variablesPoint a) d)
          (((enrichedPointsAt a).map ((polynomialInclusion k).obj a) S).app d φ)) =
      (CommDGAlgCat.degreeZeroCycles.map (φ.1.app d (𝟙 d))).hom.comp (tautologicalPoint a d) :=
    fun φ => rfl
  refine ⟨fun φ ψ h => ?_, fun w => ?_⟩
  · rw [← simplexOfPoint_postcomp φ, ← simplexOfPoint_postcomp ψ]
    exact congrArg simplexOfPoint ((hp φ).symm.trans ((congrArg (fun w =>
      SSet.pointValue (Z := onePoint.{u}.obj) (X := pointsSpace S.1 a) w) h).trans (hp ψ)))
  · let x := SSet.pointValue (Z := onePoint.{u}.obj) (X := pointsSpace S.1 a) w
    refine ⟨simplexOfPoint x, ?_⟩
    refine Eq.trans (SSet.pointSimplex_pointValue (Z := onePoint.{u}.obj) _).symm
      (Eq.trans (congrArg SSet.pointSimplex ?_) (SSet.pointSimplex_pointValue _))
    exact (hp (simplexOfPoint x)).trans
      ((bijective_simplexOfPoint (S := S) a d).1 (simplexOfPoint_postcomp (simplexOfPoint x)))

variable (k) in
/-- The value of an animated algebra at the polynomials in `a`. -/
def animatedValue (a : PolynomialAlgebraCat k) :
    animatedAlgebras k ⟶ SSet.infinityCategoryOfSpaces.{u} :=
  animatedAlgebras.ι k ≫ SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex a)

/-- The value of the restricted Yoneda functor at the polynomials in `a`. -/
theorem toPresheaves_comp_valueAt (a : PolynomialAlgebraCat k) :
    toPresheaves k ≫ SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex a) =
      mapOfEnriched (enrichedPointsAt a) := by
  ext d σ
  exact toPresheaves_evalAt a d σ

variable [Algebra ℚ k]

/-- Maps of polynomial algebras are the points of the polynomials in `a`. -/
theorem bijective_variablesPoint (a : PolynomialAlgebraCat k)
    (b : AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ) (c : SimplexCategoryᵒᵖ) :
    Function.Bijective fun f : AsSmall.up.obj (op a) ⟶ b => (variablesPoint a ≫
      (AsSmall.down ⋙ cyclePoints (polynomialDGAlgebra k a.arity).1).map f).hom.app c default := by
  let e := AlgEquiv.ofBijective (tautologicalPoint a c) (bijective_tautologicalPoint a c)
  refine ⟨fun f g h => ULift.ext f g (Quiver.Hom.unop_inj (AlgHom.ext fun z =>
    e.injective (AlgHom.congr_fun h z))), fun x => ?_⟩
  let g : (AsSmall.down.obj b).unop ⟶ a :=
    e.symm.toAlgHom.comp (show (AsSmall.down.obj b).unop.Ring →ₐ[k] _ from x)
  exact ⟨AsSmall.up.map g.op, AlgHom.ext fun z => e.apply_symm_apply _⟩

/-- **The Yoneda lemma for polynomial algebras.**  One edge from the point to the value at `a` of
the animated algebra of `k[a]` is universal for evaluation at `a` on dg algebras and on animated
algebras. -/
theorem exists_isUniversalArrow_animatedValue (a : PolynomialAlgebraCat k) :
    ∃ e : SSet.Edge (vertexOf onePoint.{u}) ((animatedValue k a).app _
        ((toAnimated k).app _ (vertexOf ((polynomialInclusion k).obj a)))),
      IsUniversalArrow (toAnimated k ≫ animatedValue k a) e ∧
        IsUniversalArrow (animatedValue k a) e := by
  have : SSet.Quasicategory (SimplicialNerve KanComplexes.{u}) :=
    SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have : SSet.Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : ∀ P Q : SemifreeObj k, SSet.KanComplex (sHom P Q) := fun P Q =>
    kanComplex_mapsUnderForms Q.1 P.2
  have : ∀ A B : KanComplexes.{u}, SSet.KanComplex (sHom A B) := fun A B =>
    have : SSet.KanComplex B.obj := B.property
    inferInstanceAs (SSet.KanComplex ((ihom A.obj).obj B.obj))
  have : ∀ b : AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ,
      Nonempty (AsSmall.up.obj (op a) ⟶ b) := fun b =>
    ⟨AsSmall.up.map (show (AsSmall.down.obj b).unop ⟶ a from MvPolynomial.aeval 0).op⟩
  let G := AsSmall.down ⋙ cyclePoints (polynomialDGAlgebra k a.arity).1
  let v : (DGAlgebra k) _⦋0⦌ := vertexOf ((polynomialInclusion k).obj a)
  let x := variablesPoint a
  have hv : (toPresheaves k).app _ v = SSet.diagramVertex (nerveToCoherent G) :=
    (SSet.diagramVertex_homOfVertex_eq _).symm.trans
      (congrArg SSet.diagramVertex (toPresheaves_vertex v))
  have key : ∀ w, w = SSet.diagramVertex (nerveToCoherent G) →
      ∀ e : SSet.Edge (vertexOf onePoint.{u}) ((valueAt (AsSmall.up.obj (op a))).app _ w),
        e.edge = (ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ x) →
          IsUniversalArrow (valueAt (AsSmall.up.obj (op a))) e := by
    rintro _ rfl e he
    exact isUniversalArrow_valueAt (a := AsSmall.up.obj (op a)) G x
      (bijective_variablesPoint a) e he
  let e : SSet.Edge (vertexOf onePoint.{u}) ((SSet.evalAt SSet.infinityCategoryOfSpaces.{u}
      (opVertex a)).app _ ((toPresheaves k).app _ v)) :=
    ((nerve.edgeMk x).map (ofNerve KanComplexes.{u})).ofEq rfl
      (toPresheaves_evalAt_vertexOf a ((polynomialInclusion k).obj a)).symm
  refine ⟨e, ?_, ?_⟩
  · have hc : toAnimated k ≫ animatedValue k a = mapOfEnriched (enrichedPointsAt a) :=
      toPresheaves_comp_valueAt a
    have key' : ∀ (U : DGAlgebra k ⟶ SSet.infinityCategoryOfSpaces.{u})
        (_ : U = mapOfEnriched (enrichedPointsAt a))
        (e : SSet.Edge (vertexOf onePoint.{u}) (U.app _ v))
        (_ : e.edge = (ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ x)), IsUniversalArrow U e := by
      rintro _ rfl e he
      exact (isUniversalHom_variablesPoint a).isUniversalArrow e he
    exact key' _ hc _ rfl
  · have h := key _ hv e rfl
    exact isUniversalArrow_comp_of_isFullyFaithful (H := animatedAlgebras.ι k)
      (d := (toAnimated k).app _ v) (η := e) (isFullyFaithful_fullSubcomplex_ι _) h e rfl

end FurtherTheory.AnimatedEquivalence
