import Canon.Lemmas.DerivedGeometry.BaseChange.FlatPushout
import Canon.Lemmas.DerivedGeometry.LeftFibrationInitial
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.EtalePoints
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.PointFamilies

/-!
# The cover of affine space over an étale algebra

The dg algebras under the polynomial algebra cover the de Rham prestack of affine space.  Over that
of an étale algebra the cover is equivalent to the dg algebras under a model of this algebra that is
semifree over the polynomial algebra.

## Main results

* `DerivedGeometry.SpacePoints.exists_underSlice_of_etale`
-/

universe u

open CategoryTheory Simplicial Opposite SSet CommDGAlgCat InfinityCat CoherentNerve Limits
open SimplicialCategory (sHom homEquiv')

noncomputable section

namespace DerivedGeometry.SpacePoints

open ClassicalPrestack (classicalPointAt)

variable {k : Type u} [Field k] [CharZero k] {n : ℕ} {B : CommAlgCat.{u} k}
  {φ : underSlice (polynomialObject k n) ⟶
    (Prestack.dgPoints (affineSpacePrestack k n).deRham : SSet.{u + 1})}
  (hφ : φ ≫ Prestack.dgPoints.algebra _ = altSlice.forget _)
  (hφ₀ : φ.app _ (sliceVertex (𝟙 (polynomialObject k n))) = affineSpaceChart k n)

include hφ hφ₀ in
/-- Every dg point is the point of a map. -/
theorem exists_sliceVertex_app_eq {R : (semifreeAlgebras k).Obj}
    {y : (Prestack.dgPoints (affineSpacePrestack k n).deRham : SSet.{u + 1}) _⦋0⦌}
    (hy : (Prestack.dgPoints.algebra _).app _ y = algebraVertex R) :
    ∃ g : (polynomialObject k n).1 ⟶ R.1,
      φ.app _ (sliceVertex (homOfMap (X := polynomialObject k n) (Y := R) g)) = y := by
  obtain ⟨g, e, he⟩ := exists_edge hy
  obtain ⟨e', he'⟩ := exists_edge_cover hφ hφ₀ (Z := R) g
  exact ⟨g, ((eq_iff e he e' he').2 fun i => by
    rw [sub_self, map_zero]
    exact IsNilpotent.zero).symm⟩

omit [CharZero k] in
include hφ₀ in
/-- The cover carries the identity to the identity of affine space. -/
theorem classicalPoints_cover : (ClassicalPrestack.classicalPoints _).app (op ⦋0⦌)
    (φ.app (op ⦋0⦌) (altSlice.edgeVertex (affineSpaceAlgebra k n) (SSet.Edge.id _))) =
      nerveEquiv.symm ⟨affineSpaceRing k n, 𝟙 _⟩ := by
  have h : altSlice.edgeVertex (affineSpaceAlgebra k n) (SSet.Edge.id (affineSpaceAlgebra k n)) =
      sliceVertex (𝟙 (polynomialObject k n)) := by
    refine congrArg (altSlice.edgeVertex (affineSpaceAlgebra k n)) ?_
    have h₁ := SSet.Edge.map_id (nerveEquiv.symm (polynomialObject k n))
      (CoherentNerve.ofNerve (semifreeAlgebras k).Obj)
    rw [← nerve.edgeMk_id] at h₁
    exact h₁.symm
  exact (congrArg (fun x => (ClassicalPrestack.classicalPoints _).app (op ⦋0⦌) (φ.app (op ⦋0⦌) x))
    h).trans (congrArg ((ClassicalPrestack.classicalPoints _).app (op ⦋0⦌)) hφ₀)

/-- The vertex of an invertible map is initial. -/
theorem isStronglyInitial_sliceVertex_homOfMap {P R : (semifreeAlgebras k).Obj} {q : P.1 ⟶ R.1}
    (hq : InfinityCat.IsInvertibleEdge (algebraEdge q)) :
    IsStronglyInitial (sliceVertex (homOfMap (X := P) (Y := R) q)) := by
  have : ∀ X Y : (semifreeAlgebras k).Obj, SSet.KanComplex (sHom X Y) :=
    fun X Y => kanComplex_mapsUnderForms Y.1 X.2
  have : SSet.Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) :=
    quasicategory_dgAlgebra (k := k)
  obtain ⟨e, he⟩ := exists_edge_sliceVertex (homOfMap (X := P) (Y := R) q)
  refine (isStronglyInitial_sliceVertex_id P).of_invertible_forget e ?_
  exact isInvertibleEdge_of_edge_eq (f := algebraEdge q) he.symm hq

include hφ hφ₀ in
/-- **The algebras under a model of an étale algebra** are the fibre product with the cover. -/
theorem exists_underSlice_of_etale {ψ : affineSpaceRing k n ⟶ B} (hψ : ψ.hom.toRingHom.Etale)
    {R : (semifreeAlgebras k).Obj} (hR : ∀ q ≠ 0, Subsingleton (R.1.homologyModule q))
    [IsReduced R.1.zeroHomology] {w : (affinePoints B) _⦋0⦌}
    (hw : (Prestack.dgPoints.algebra _).app _ w = algebraVertex R) [IsIso (classicalPointAt w).2]
    {U : SSet.{u + 1}} {f : U ⟶ affinePoints B} {s : U ⟶ underSlice (polynomialObject k n)}
    (sq : IsPullback f s (affinePointsMap ψ) φ) :
    ∃ (R' : (semifreeAlgebras k).Obj) (ι : (polynomialObject k n).1 ⟶ R'.1) (q : R'.1 ⟶ R.1)
      (t : underSlice R' ⟶ U), IsHomologyBijective q ∧
        InfinityCat.IsInvertibleEdge (algebraEdge q) ∧
        (MorphismProperty.monomorphisms SSet.{u + 1}).rlp t ∧
        t ≫ s = restrictSlice (homOfMap (X := polynomialObject k n) (Y := R') ι) ∧
        f.app _ (t.app _ (sliceVertex (homOfMap (X := R') (Y := R) q))) = w := by
  obtain ⟨g, hg⟩ := exists_sliceVertex_app_eq hφ hφ₀ (R := R) (y := (affinePointsMap ψ).app _ w)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (Prestack.dgPointsMap_algebra _) (op ⦋0⦌))
      w).trans hw)
  obtain ⟨E, q, hq, -, hb, hinv⟩ := CellExtension.exists_semifree_factorization
    (B := polynomialObject k n) (C := R) g
  have hini := isStronglyInitial_sliceVertex_homOfMap hinv
  obtain ⟨κ, hκ, hκw⟩ := (Prestack.leftFibrations_dgPointsAlgebra _).exists_map_of_isStronglyInitial
    (altSlice.forget _) hini w (hw.trans (forget_sliceVertex _).symm)
  let ι : polynomialObject k n ⟶ E.semifreeTotal := homOfMap E.incl
  have hι : (restrictSlice ι).app _ (sliceVertex (homOfMap q)) = sliceVertex (homOfMap g) :=
    (restrictSlice_sliceVertex_homOfMap (X := polynomialObject k n) (Y := E.semifreeTotal)
      E.incl q).trans (congrArg (fun g => sliceVertex (homOfMap g)) hq)
  have hc : κ ≫ affinePointsMap ψ = restrictSlice ι ≫ φ := by
    refine isDiscreteLeftFibration_algebra.hom_ext_of_isStronglyInitial hini ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (κ ≫ ·)
        (Prestack.dgPointsMap_algebra _)).trans (hκ.trans ?_))
      exact ((Category.assoc _ _ _).trans ((congrArg (restrictSlice ι ≫ ·) hφ).trans
        (restrictSlice_forget _))).symm
    · exact (congrArg ((affinePointsMap ψ).app _) hκw).trans
        (hg.symm.trans (congrArg (φ.app _) hι.symm))
  have hd : IsDiscreteLeftFibration s :=
    (isDiscreteLeftFibration_algebra.of_comp ((congrArg IsDiscreteLeftFibration
      (Prestack.dgPointsMap_algebra _)).mpr ((Prestack.isDiscreteLeftFibration_functorDeRham
        (coyoneda.obj (op B))).of_isPullback (Prestack.isPullback_dgPoints _)))).of_isPullback sq
  have ht : sq.lift κ (restrictSlice ι) hc ≫ s = restrictSlice ι := sq.lift_snd _ _ _
  have htf : sq.lift κ (restrictSlice ι) hc ≫ f = κ := sq.lift_fst _ _ _
  have hw' : f.app _ ((sq.lift κ (restrictSlice ι) hc).app _ (sliceVertex (homOfMap q))) = w :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app htf (op ⦋0⦌)) _).trans hκw
  refine ⟨E.semifreeTotal, E.incl, q, sq.lift κ (restrictSlice ι) hc, hb, hinv, ?_, ht, hw'⟩
  have hx : s.app _ ((sq.lift κ (restrictSlice ι) hc).app _ (sliceVertex (homOfMap q))) =
      altSlice.edgeVertex (affineSpaceAlgebra k n) (algebraEdge g) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app ht (op ⦋0⦌)) _).trans hι
  have hP : IsReduced (polynomialObject k n).1.zeroHomology :=
    isReduced_of_injective (zeroHomologyOfAlgebraEquiv k (MvPolynomial (Fin n) k)).toRingHom
      (zeroHomologyOfAlgebraEquiv k (MvPolynomial (Fin n) k)).injective
  refine trivialFibrations_of_isStronglyInitial
    (hd.leftFibrations_of_comp ht (CellExtension.leftFibrations_restrictSlice_incl E)) hini ?_
  exact isStronglyInitial_of_etale (P := polynomialObject k n)
    (fun _ h => subsingleton_homologyModule_ofAlgebra k _ h) hR hφ (classicalPoints_cover hφ₀) hψ sq
    hx hw' hw

end DerivedGeometry.SpacePoints
