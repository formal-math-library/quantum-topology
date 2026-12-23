import Canon.Lemmas.DerivedGeometry.IndProper.LineDeRhamEdges
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Charts
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.PolynomialPower

/-!
# The dg points of the de Rham prestack of affine space

A map from the polynomial algebra to a semifree algebra `S` gives a dg point of the de Rham prestack
of affine space over `S`, the end of an edge out of the identity.  Every dg point arises so, and two
maps give one point exactly when their values on the variables differ by nilpotent classes.

## Main results

* `DerivedGeometry.SpacePoints.isDiscreteLeftFibration_algebra`: dg points have unique lifts;
* `DerivedGeometry.SpacePoints.exists_edge`: every dg point is the point of a map;
* `DerivedGeometry.SpacePoints.eq_iff`: maps with the same point.
-/

universe u

open CategoryTheory Simplicial Opposite SSet CommDGAlgCat InfinityCat

noncomputable section

namespace DerivedGeometry.SpacePoints

open DGExamples (polynomialDesc polynomialDesc_X)

variable {k : Type u} [Field k] {n : ℕ}

/-- The dg points of the de Rham prestack of affine space have unique lifts. -/
theorem isDiscreteLeftFibration_algebra :
    IsDiscreteLeftFibration (Prestack.dgPoints.algebra (affineSpacePrestack k n).deRham) :=
  (Prestack.isDiscreteLeftFibration_functorDeRham
    (coyoneda.obj (op (affineSpaceRing k n)))).of_isPullback
      (Prestack.isPullback_dgPoints (affineSpacePrestack k n).deRham)

/-- Maps out of the cycles of the polynomial algebra are given by the values of the variables. -/
theorem zeroCycles_hom_ext {A : Type*} [Semiring A] [Algebra k A]
    {f g : (polynomialDGAlgebra k n).1.zeroCycles →ₐ[k] A}
    (h : ∀ i, f (polynomialCoordinate k n i) = g (polynomialCoordinate k n i)) : f = g := by
  let e : MvPolynomial (Fin n) k →ₐ[k] (polynomialDGAlgebra k n).1.zeroCycles :=
    MvPolynomial.aeval (polynomialCoordinate k n)
  have he : (zeroCycles (polynomialDGAlgebra k n).1).val.comp e = AlgHom.id k _ :=
    MvPolynomial.algHom_ext fun i => congrArg Subtype.val (MvPolynomial.aeval_X _ _)
  have hfg : f.comp e = g.comp e := MvPolynomial.algHom_ext fun i => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.aeval_X, h]
  refine AlgHom.ext fun z => ?_
  have hz : e z.1 = z := Subtype.ext (AlgHom.congr_fun he z.1)
  rw [← hz]
  exact AlgHom.congr_fun hfg z.1

/-- The map from the components of an animated algebra to their reduced quotient. -/
def toReduced (A : (animatedAlgebras k) _⦋0⦌) :
    ((animatedAlgebras.piZero k).app _ A).obj 0 ⟶
      ((animatedAlgebras.reducedPiZero k).app _ A).obj 0 :=
  (CommAlgCat.toReduction k).app (((animatedAlgebras.piZero k).app _ A).obj 0)

/-- Every element of the reduced quotient is a class. -/
theorem toReduced_surjective (A : (animatedAlgebras k) _⦋0⦌) :
    Function.Surjective (toReduced A).hom :=
  Ideal.Quotient.mk_surjective (I := nilradical (((animatedAlgebras.piZero k).app _ A).obj 0))

/-- The value of a variable in the algebra of affine space. -/
abbrev variableClass (i : Fin n) : affineSpaceRing k n :=
  (toReduced ((toAnimated k).app _ (affineSpaceAlgebra k n))).hom
    (piZeroClass (affineSpaceAlgebra k n) 0 (polynomialCoordinate k n i))

/-- Maps out of the algebra of affine space are given by the values of the variables. -/
theorem ring_hom_ext {R : CommAlgCat.{u} k} {f g : affineSpaceRing k n ⟶ R}
    (h : ∀ i, f.hom (variableClass i) = g.hom (variableClass i)) : f = g := by
  let p := (toReduced ((toAnimated k).app _ (affineSpaceAlgebra k n))).hom.comp
    (piZeroClass (affineSpaceAlgebra k n) 0)
  have hfg : f.hom.comp p = g.hom.comp p := zeroCycles_hom_ext h
  refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
  obtain ⟨y, rfl⟩ := toReduced_surjective _ x
  obtain ⟨z, rfl⟩ := surjective_piZeroClass (affineSpaceAlgebra k n) 0 y
  exact AlgHom.congr_fun hfg z

/-- A coordinate of affine space, as a map of functors of points. -/
def coordinate (i : Fin n) :
    coyoneda.obj (op (affineSpaceRing k n)) ⟶ forget (CommAlgCat.{u} k) where
  app R := TypeCat.ofHom fun f => f.hom (variableClass i)

/-- A coordinate of affine space on dg points of de Rham prestacks. -/
abbrev coordinatePoints (i : Fin n) :
    (Prestack.dgPoints (affineSpacePrestack k n).deRham : SSet.{u + 1}) ⟶
      Prestack.dgPoints (ClassicalPrestack.affineLine k).deRham :=
  Prestack.dgPointsMap (ClassicalPrestack.deRhamMap
    (ClassicalPrestack.ofFunctorMap (coordinate i)))

/-- A dg point is determined by its algebra and its coordinates. -/
theorem eq_of_coordinatePoints
    {x y : (Prestack.dgPoints (affineSpacePrestack k n).deRham : SSet.{u + 1}) _⦋0⦌}
    (h : (Prestack.dgPoints.algebra _).app _ x = (Prestack.dgPoints.algebra _).app _ y)
    (hc : ∀ i, (coordinatePoints i).app _ x = (coordinatePoints i).app _ y) : x = y := by
  obtain ⟨⟨⟨⟨(σ : ComposableArrows (affineSpacePrestack k n).obj 0), a⟩, hσ⟩, s⟩, ha⟩ := x
  obtain ⟨⟨⟨⟨(τ : ComposableArrows (affineSpacePrestack k n).obj 0), b⟩, hτ⟩, t⟩, hb⟩ := y
  obtain rfl : s = t := h
  obtain rfl : a = (toAnimated k).app _ s := ha
  obtain rfl : b = (toAnimated k).app _ s := hb
  have h₀ : (σ.obj 0).1 = (τ.obj 0).1 :=
    (congrArg (fun e : ComposableArrows (CommAlgCat.{u} k) 0 => e.obj 0) hσ).trans
      (congrArg (fun e : ComposableArrows (CommAlgCat.{u} k) 0 => e.obj 0) hτ).symm
  have hc' : ∀ i, (CategoryOfElements.map (coordinate i)).obj (σ.obj 0) =
      (CategoryOfElements.map (coordinate i)).obj (τ.obj 0) := fun i =>
    congrArg (fun w : (Prestack.dgPoints (ClassicalPrestack.affineLine k).deRham :
      SSet.{u + 1}) _⦋0⦌ =>
        (w.1.1.1.1 : ComposableArrows (ClassicalPrestack.affineLine k).obj 0).obj 0) (hc i)
  have key : σ.obj 0 = τ.obj 0 := by
    revert h₀ hc'
    generalize σ.obj 0 = p, τ.obj 0 = q
    obtain ⟨R, f⟩ := p
    obtain ⟨R', f'⟩ := q
    rintro (rfl : R = R') hc'
    exact congrArg (Sigma.mk R) (ring_hom_ext fun i => eq_of_heq (Sigma.mk.inj (hc' i)).2)
  exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (ComposableArrows.ext₀ key) rfl)) rfl)

/-- An element over the reduced ring of an algebra, as a dg point of the de Rham prestack. -/
def elementPoint (G : CommAlgCat.{u} k ⥤ Type u) (v : (DGAlgebra k) _⦋0⦌)
    (x : G.obj (((animatedAlgebras.reducedPiZero k).app _ ((toAnimated k).app _ v)).obj 0)) :
    (Prestack.dgPoints (ClassicalPrestack.ofFunctor G).deRham : SSet.{u + 1}) _⦋0⦌ :=
  ⟨(⟨(ComposableArrows.mk₀ (⟨_, x⟩ : G.Elements), (toAnimated k).app _ v),
    ComposableArrows.ext₀ rfl⟩, v), rfl⟩

/-- Maps of functors act on elements. -/
theorem dgPointsMap_elementPoint {G G' : CommAlgCat.{u} k ⥤ Type u} (α : G ⟶ G')
    (v : (DGAlgebra k) _⦋0⦌)
    (x : G.obj (((animatedAlgebras.reducedPiZero k).app _ ((toAnimated k).app _ v)).obj 0)) :
    (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap
      (ClassicalPrestack.ofFunctorMap α))).app _ (elementPoint G v x) =
      elementPoint G' v (α.app _ x) :=
  Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (ComposableArrows.ext₀ rfl) rfl)) rfl)

/-- The coordinates of the identity are the variables. -/
theorem coordinatePoints_chart (i : Fin n) :
    (coordinatePoints i).app _ (affineSpaceChart k n) =
      LinePoints.pointAt (polynomialDGAlgebra k n) (polynomialCoordinate k n i) :=
  dgPointsMap_elementPoint (coordinate i) (affineSpaceAlgebra k n) (𝟙 _)

variable {S : {R : CommDGAlgCat.{u} k // IsSemifree R}} {φ φ' : (polynomialDGAlgebra k n).1 ⟶ S.1}
  {y y' : (Prestack.dgPoints (affineSpacePrestack k n).deRham : SSet.{u + 1}) _⦋0⦌}

/-- The coordinates of the end of an edge out of the identity. -/
theorem coordinatePoints_of_edge (e : Edge (affineSpaceChart k n) y)
    (he : (Prestack.dgPoints.algebra _).app _ e.edge = (algebraEdge φ).edge) (i : Fin n) :
    (coordinatePoints i).app _ y =
      LinePoints.pointAt S (zeroCyclesMap φ (polynomialCoordinate k n i)) :=
  LinePoints.eq_pointAt_of_edge φ (e.map (coordinatePoints i)) (coordinatePoints_chart i)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (Prestack.dgPointsMap_algebra _) (op ⦋1⦌))
      e.edge).trans he)

/-- The algebra of the end of an edge. -/
theorem algebra_of_edge {x : (Prestack.dgPoints (affineSpacePrestack k n).deRham :
      SSet.{u + 1}) _⦋0⦌} (e : Edge x y)
    (he : (Prestack.dgPoints.algebra _).app _ e.edge = (algebraEdge φ).edge) :
    (Prestack.dgPoints.algebra _).app _ y = algebraVertex S :=
  (e.map (Prestack.dgPoints.algebra _)).tgt_eq.symm.trans
    ((congrArg ((DGAlgebra k).δ 0) he).trans (algebraEdge φ).tgt_eq)

/-- **Two maps give one point exactly when their values on the variables differ by nilpotent
classes.** -/
theorem eq_iff [Algebra ℚ k] (e : Edge (affineSpaceChart k n) y)
    (he : (Prestack.dgPoints.algebra _).app _ e.edge = (algebraEdge φ).edge)
    (e' : Edge (affineSpaceChart k n) y')
    (he' : (Prestack.dgPoints.algebra _).app _ e'.edge = (algebraEdge φ').edge) :
    y = y' ↔ ∀ i, IsNilpotent (CommDGAlgCat.toZeroHomology _
      (zeroCyclesMap φ' (polynomialCoordinate k n i) -
        zeroCyclesMap φ (polynomialCoordinate k n i))) := by
  have h := coordinatePoints_of_edge e he
  have h' := coordinatePoints_of_edge e' he'
  refine ⟨fun hy i => LinePoints.pointAt_eq_iff.1 ((h i).symm.trans ((congrArg _ hy).trans (h' i))),
    fun hn => eq_of_coordinatePoints ((algebra_of_edge e he).trans (algebra_of_edge e' he').symm)
      fun i => (h i).trans ((LinePoints.pointAt_eq_iff.2 (hn i)).trans (h' i).symm)⟩

/-- **Every dg point is the end of an edge out of the identity.** -/
theorem exists_edge [Algebra ℚ k] (hy : (Prestack.dgPoints.algebra _).app _ y = algebraVertex S) :
    ∃ (φ : (polynomialDGAlgebra k n).1 ⟶ S.1) (e : Edge (affineSpaceChart k n) y),
      (Prestack.dgPoints.algebra _).app _ e.edge = (algebraEdge φ).edge := by
  choose z hz using fun i => LinePoints.exists_eq_pointAt (R := S)
    (y := (coordinatePoints i).app _ y) ((ConcreteCategory.congr_hom (NatTrans.congr_app
      (Prestack.dgPointsMap_algebra _) (op ⦋0⦌)) y).trans hy)
  obtain ⟨e, ⟨he, he₀⟩, -⟩ := isDiscreteLeftFibration_algebra 1
    (algebraEdge (polynomialDesc z)).edge (affineSpaceChart k n)
    ((algebraEdge (polynomialDesc z)).src_eq.symm.trans (vertexOf_zero_one _).symm)
  let e' : Edge (affineSpaceChart k n) _ := Edge.mk e ((vertexOf_zero_one e).symm.trans he₀) rfl
  have hy' : (Prestack.dgPoints (affineSpacePrestack k n).deRham : SSet.{u + 1}).δ 0 e = y :=
    eq_of_coordinatePoints ((algebra_of_edge e' he).trans hy.symm) fun i => by
      rw [hz, coordinatePoints_of_edge e' he]
      exact congrArg (LinePoints.pointAt S) (Subtype.ext (polynomialDesc_X z i))
  exact ⟨_, Edge.mk e ((vertexOf_zero_one e).symm.trans he₀) hy', he⟩

end DerivedGeometry.SpacePoints
