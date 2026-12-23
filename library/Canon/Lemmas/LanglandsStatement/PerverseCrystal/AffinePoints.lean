import Canon.Lemmas.DerivedGeometry.IndProper.ReducedComponents
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.OriginCrystal
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.PolynomialPower

/-!
# Points of affine space over a semifree algebra

A map from the polynomials to a semifree algebra `S` is a point of the de Rham prestack of affine
space over `S`, with an edge from the identity of affine space.  Every point over `S` is of this
form, and it depends only on the map to the reduced homology of `S`.

## Main definitions and results

* `DerivedGeometry.pointOfMap`, `DerivedGeometry.exists_eq_pointOfMap`: the point of a map.
* `DerivedGeometry.exists_edge_pointOfMap`: the edge from the identity.
* `DerivedGeometry.affineSpaceCoordinate_pointOfMap`: its coordinates.
-/

universe u

open CategoryTheory CommDGAlgCat Opposite Simplicial

noncomputable section

namespace DerivedGeometry

open ClassicalPrestack DGExamples

variable {k : Type u} [Field k] {n : ℕ} {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The map of reduced homology given by a map of semifree algebras. -/
def reducedMap (p : R.1 ⟶ S.1) : reducedComponents R ⟶ reducedComponents S :=
  (exists_reducedPiZero_algebraEdge p).choose

theorem reducedMap_apply (p : R.1 ⟶ S.1) (a : zeroCycles R.1) :
    (reducedMap p).hom (toReducedComponents R a) = toReducedComponents S (zeroCyclesMap p a) :=
  (exists_reducedPiZero_algebraEdge p).choose_spec.2 a

/-- It is the only one compatible with the map on cycles. -/
theorem eq_reducedMap {p : R.1 ⟶ S.1} {r : reducedComponents R ⟶ reducedComponents S}
    (h : ∀ a, r.hom (toReducedComponents R a) = toReducedComponents S (zeroCyclesMap p a)) :
    r = reducedMap p :=
  CommAlgCat.hom_ext (AlgHom.ext fun x => by
    obtain ⟨a, rfl⟩ := surjective_toReducedComponents R x
    rw [h, reducedMap_apply])

/-- The point of affine space given by a map out of its reduced homology. -/
def reducedPoint (r : reducedComponents (polynomialDGAlgebra k n) ⟶ reducedComponents S) :
    (Prestack.dgPoints (affineSpacePrestack k n).deRham : SSet.{u + 1}) _⦋0⦌ :=
  ⟨(⟨(ComposableArrows.mk₀ (⟨reducedComponents S, r⟩ : (affineSpacePrestack k n).obj),
        (toAnimated k).app _ (algebraVertex S)), ComposableArrows.ext₀ rfl⟩, algebraVertex S), rfl⟩

variable (p : (polynomialDGAlgebra k n).1 ⟶ S.1)

/-- The point of affine space given by a map out of the polynomials. -/
abbrev pointOfMap : (Prestack.dgPoints (affineSpacePrestack k n).deRham : SSet.{u + 1}) _⦋0⦌ :=
  reducedPoint (reducedMap p)

/-- Maps that agree on the reduced homology give the same point. -/
theorem pointOfMap_congr {p q : (polynomialDGAlgebra k n).1 ⟶ S.1}
    (h : ∀ a, toReducedComponents S (zeroCyclesMap p a) =
      toReducedComponents S (zeroCyclesMap q a)) : pointOfMap p = pointOfMap q :=
  congrArg reducedPoint (eq_reducedMap fun a => (reducedMap_apply p a).trans (h a))

/-- Every point over `S` is the point of a map. -/
theorem exists_eq_pointOfMap
    (y : (Prestack.dgPoints (affineSpacePrestack k n).deRham : SSet.{u + 1}) _⦋0⦌)
    (hy : (Prestack.dgPoints.algebra (affineSpacePrestack k n).deRham).app _ y = algebraVertex S) :
    ∃ p : (polynomialDGAlgebra k n).1 ⟶ S.1, y = pointOfMap p := by
  obtain ⟨⟨⟨⟨a, v⟩, h⟩, s⟩, hs⟩ := y
  obtain rfl : s = algebraVertex S := hy
  obtain rfl : v = (toAnimated k).app _ (algebraVertex S) := hs
  obtain ⟨⟨A, r⟩, rfl⟩ := ComposableArrows.mk₀_surjective a
  obtain rfl : A = reducedComponents S :=
    congrArg (fun t : ComposableArrows (CommAlgCat.{u} k) 0 => t.obj 0) h
  let ι : MvPolynomial (Fin n) k →ₐ[k] zeroCycles (polynomialDGAlgebra k n).1 :=
    (AlgHom.id k _).codRestrict _ fun x => mem_zeroCycles_of_hom (𝟙 _) x
  choose a ha using fun i => surjective_toReducedComponents S
    (r.hom (toReducedComponents _ (polynomialCoordinate k n i)))
  have h : (r.hom.comp (toReducedComponents _)).comp ι =
      ((toReducedComponents S).comp (zeroCyclesMap (polynomialDesc a))).comp ι :=
    MvPolynomial.algHom_ext fun i => (ha i).symm.trans
      (congrArg (toReducedComponents S) (Subtype.ext (polynomialDesc_X a i).symm))
  obtain rfl := eq_reducedMap (R := polynomialDGAlgebra k n) (p := polynomialDesc a) (r := r)
    fun x => AlgHom.congr_fun h x.1
  exact ⟨polynomialDesc a, rfl⟩

/-- The identity of affine space maps to the point of a map. -/
theorem exists_edge_pointOfMap : ∃ e : SSet.Edge (affineSpaceChart k n) (pointOfMap p),
    (Prestack.dgPoints.algebra (affineSpacePrestack k n).deRham).app _ e.edge =
      (algebraEdge p).edge := by
  let φ : affineSpacePoint k n ⟶
      (⟨reducedComponents S, reducedMap p⟩ : (affineSpacePrestack k n).obj) :=
    CategoryOfElements.homMk _ _ (reducedMap p) (Category.id_comp (reducedMap p))
  have hφ : (affineSpacePrestack k n).pointsProjection.app (op ⦋1⦌) (ComposableArrows.mk₁ φ) =
      (animatedAlgebras.reducedPiZero k).app _ ((toAnimated k).app _ (algebraEdge p).edge) :=
    Eq.trans (b := ComposableArrows.mk₁ (reducedMap p))
      (ComposableArrows.ext₁ rfl rfl (by simp; rfl))
      (exists_reducedPiZero_algebraEdge p).choose_spec.1.symm
  let e : (Prestack.dgPoints (affineSpacePrestack k n).deRham : SSet.{u + 1}) _⦋1⦌ :=
    ⟨(⟨(ComposableArrows.mk₁ φ, (toAnimated k).app _ (algebraEdge p).edge), hφ⟩,
      (algebraEdge p).edge), rfl⟩
  refine ⟨SSet.Edge.mk e ?_ ?_, rfl⟩
  · exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (ComposableArrows.ext₀ rfl)
      ((SSet.δ_naturality_apply (toAnimated k) 1 _).symm.trans
        (congrArg _ (algebraEdge p).src_eq)))) (algebraEdge p).src_eq)
  · exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (ComposableArrows.ext₀ rfl)
      ((SSet.δ_naturality_apply (toAnimated k) 0 _).symm.trans
        (congrArg _ (algebraEdge p).tgt_eq)))) (algebraEdge p).tgt_eq)

variable [CharZero k]

/-- Cycles with one class in the homology have one class in the reduced homology. -/
theorem toReducedComponents_eq {a b : zeroCycles S.1}
    (h : CommDGAlgCat.toZeroHomology S.1 a = CommDGAlgCat.toZeroHomology S.1 b) :
    toReducedComponents S a = toReducedComponents S b := by
  obtain ⟨c, hc, hdc⟩ := Ideal.Quotient.eq.1 h
  exact toReducedComponents_eq_of_d_eq S hc hdc

/-- The coordinates are polynomials in the variables. -/
theorem affineSpaceRingEquiv_toReducedComponents (a : zeroCycles (polynomialDGAlgebra k n).1) :
    affineSpaceRingEquiv k n (toReducedComponents (polynomialDGAlgebra k n) a) = a.1 := by
  let e := reducedPiZeroEquiv (affineSpaceAlgebra k n)
  let z : (algebraOf (affineSpaceAlgebra k n)).1.zeroHomology ⧸ nilradical _ :=
    Ideal.Quotient.mk _ (CommDGAlgCat.toZeroHomology _ a)
  let f := (nilradicalQuotientEquiv (zeroHomologyOfAlgebraEquiv k (MvPolynomial (Fin n) k))).trans
    ((Ideal.quotientEquivAlgOfEq k (nilradical_eq_zero (MvPolynomial (Fin n) k))).trans
      (AlgEquiv.quotientBot k _))
  have h : toReducedComponents (polynomialDGAlgebra k n) a = e z := rfl
  have h' : affineSpaceRingEquiv k n (e z) = f (e.symm (e z)) := rfl
  have h'' : f z = a.1 := rfl
  rw [h, h', AlgEquiv.symm_apply_apply, h'']

/-- The coordinates of the point of a map are the values of the variables. -/
theorem affineSpaceCoordinate_pointOfMap (i : Fin n) :
    affineSpaceCoordinate i (classicalPointAt (pointOfMap p)) =
      toReducedComponents S (zeroCyclesMap p (polynomialCoordinate k n i)) := by
  have h : (affineSpaceRingEquiv k n).symm (MvPolynomial.X i) =
      toReducedComponents (polynomialDGAlgebra k n) (polynomialCoordinate k n i) :=
    (AlgEquiv.symm_apply_eq _).2 (affineSpaceRingEquiv_toReducedComponents
      (polynomialCoordinate k n i)).symm
  exact (congrArg (reducedMap p).hom h).trans (reducedMap_apply p _)

end DerivedGeometry
