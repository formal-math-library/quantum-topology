import Canon.Lemmas.Algebra.Homology.DerivedCategory.SmallHom
import Canon.Lemmas.LanglandsStatement.Whittaker.PolynomialConnections
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.AtlasTwist
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.PlanePoints
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.SheafProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ExponentialModule

/-!
# The exponential crystal is multiplicative

The pullback of the exponential crystal along the sum of the coordinates of the affine plane is the
tensor product of its pullbacks along the coordinates.  This product is a crystal with the unit as
values, so it is the pullback along some polynomial `F`, since all connections on the functions of
the plane are `d + dF`.  On the lines where one coordinate is constant the product is the pullback
along the other, so `F` is the sum of the coordinates up to a constant.

## Main results

* `LanglandsStatement.IsExponentialDModule.isTensorOf_addition`: the addition law.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry SSet Simplicial InfinityCat Opposite
  MvPolynomial InfinityCat.Operators
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedCategory (singleFunctor)
open DerivedGeometry.Prestack (QCoh underlyingPullback structureSheaf qcohProj qcohMonoidal)
open DerivedGeometry.ReductionPoint (schemeDeRhamPrestackMap)
open DerivedGeometry.SmoothCrystals (ClassicalPoint.isEquivalence_restrict_schemeDeRham functionsHom
  PointModels.singleComplex)
open SatakeTheory.CoarseFunctor.Frame (pointRestriction nonempty_iso_pointRestriction)
open SatakeTheory.CoarseFunctor.Joint

namespace LanglandsStatement

variable {k : Type u} [Field k] [CharZero k]

/-- The pullback of a crystal on the affine line along a function on an affine scheme. -/
abbrev linePullback (e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌) {R : Type u} [CommRing R]
    [Algebra k R] (t : R) :
    (QCoh (schemeDeRham ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)))) :
      SSet.{u + 1}) _⦋0⦌ :=
  (pointRestriction (affineLine k) (affineLine.point k (.of k R) t)).app _ e

/-- Pullbacks along functions restrict along homomorphisms. -/
theorem nonempty_linePullback_iso (e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌)
    {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (g : R →ₐ[k] S) (t : R) :
    Nonempty (hoObj ((underlyingPullback (schemeDeRhamPrestackMap
        ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom g).op))).app _ (linePullback e t)) ≅
      hoObj (linePullback e (g t))) :=
  nonempty_iso_pointRestriction (X := affineLine k) (b := affineLine.point k (.of k R) t)
    (c := affineLine.point k (.of k S) (g t)) ⟨CommAlgCat.ofHom g, rfl⟩ e

section Crystals

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {R : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R] {n : ℕ}
  (c : CoordinateSystem k R (Fin n))

include c in
/-- Sheaves with the unit as values are crystals of modules with one generator. -/
theorem exists_crystal_iso_of_hasUnitValues
    {x : (QCoh (schemeDeRham ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)))) :
      SSet.{u + 1}) _⦋0⦌} (hx : HasUnitValues x) :
    ∃ (N : ModuleCat.{u} (differentialOperators k R)) (g : N),
      (Function.Surjective fun r : R => (mulOperator r : differentialOperators k R) • g) ∧
      Nonempty ((crystal k R).obj ((singleFunctor _ 0).obj N) ≅ hoObj x) := by
  let X := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R))
  obtain ⟨σ, _, _, _, _⟩ := c.exists_formallyEtale
  obtain ⟨K, hK, ⟨ψ⟩⟩ := extendsCrystalSections_crystal k R c
  obtain ⟨N, ⟨g, hg⟩, ⟨θ⟩⟩ := exists_single_iso_schemeDeRham (σ := σ) (𝟙 X) hx
  refine ⟨N, g, hg, ?_⟩
  have := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_tensor_NFin (DGAlgebra k)
  have := locallyOfFiniteType_algSpec (CommAlgCat.of k R)
  have := isSeparated_algSpec (CommAlgCat.of k R)
  have Ej : InfinityCat.IsEquivalence (restrictSchemeDeRham (R := R) (𝟙 X)) :=
    isEquivalence_underlyingMap_restrictTo (isCoCartesianFibration_moduleFamilyProj k) _
      (whiskerRight_schemeDeRhamPoints_algebra _)
      (ClassicalPoint.isEquivalence_restrict_schemeDeRham _ (isEquivalence_toAnimated k))
  have := Ej.2.1
  have := isEquivalence_hoFunctor_map Ej
  obtain ⟨φ⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent hK
    (ComposableArrows.mk₀ (PointModels.singleComplex N))
  let χ : hoObj (K.app _ (ComposableArrows.mk₀ (PointModels.singleComplex N))) ≅ hoObj x :=
    (hoFunctor.map (restrictSchemeDeRham (𝟙 X))).toFunctor.preimageIso (φ ≪≫ θ.symm)
  exact ⟨(crystal k R).mapIso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app N) ≪≫
    ψ.app (PointModels.singleComplex N) ≪≫ χ⟩

variable {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialDModule e)

include he c in
/-- The pullback of the exponential crystal along `t` is the functions with the connection
`d + dt`. -/
theorem IsExponentialDModule.nonempty_crystal_iso (t : R) :
    Nonempty ((crystal k R).obj ((singleFunctor _ 0).obj (twistedFunctions (k := k) t)) ≅
      hoObj (linePullback e t)) := by
  obtain ⟨E, g, ⟨i⟩, hg, hd⟩ := exists_exponentialModule he c t
  obtain ⟨j⟩ := nonempty_twistedFunctions_iso_of_coordinates c (N := E) (m := g) (ψ := t)
    ((Function.bijective_iff_existsUnique _).2 hg) hd
  exact ⟨(crystal k R).mapIso ((singleFunctor _ 0).mapIso j) ≪≫ i⟩

end Crystals

section Polynomials

variable {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialDModule e) {n : ℕ}

include he

/-- Pullbacks of the exponential crystal along polynomials are isomorphic if and only if the
polynomials have the same derivatives. -/
theorem IsExponentialDModule.nonempty_iso_iff {s t : MvPolynomial (Fin n) k} :
    Nonempty (hoObj (linePullback e s) ≅ hoObj (linePullback e t)) ↔
      ∀ i, pderiv i s = pderiv i t := by
  have (R : Type u) [CommRing R] [Algebra k R] : HasDerivedCategory.{u}
      (ModuleCat.{u} (differentialOperators k R)) :=
    (DerivedCategory.nonempty_hasDerivedCategory _).some
  have : Algebra.Smooth k (MvPolynomial (Fin n) k) := {}
  let c := polynomialCoordinates k n
  obtain ⟨a⟩ := he.nonempty_crystal_iso c s
  obtain ⟨b⟩ := he.nonempty_crystal_iso c t
  refine ⟨fun ⟨i⟩ j => ?_, fun h => ?_⟩
  · exact nonempty_twistedFunctions_iso_iff.1 ⟨(singleFunctor _ 0).preimageIso
      ((crystal k _).preimageIso (a ≪≫ i ≪≫ b.symm))⟩ j
  · obtain ⟨i⟩ := nonempty_twistedFunctions_iso_iff.2 h
    exact ⟨a.symm ≪≫ (crystal k _).mapIso ((singleFunctor _ 0).mapIso i) ≪≫ b⟩

/-- A sheaf with the unit as values whose product with an invertible sheaf is a pullback of the
exponential crystal is itself a pullback of it. -/
theorem IsExponentialDModule.exists_iso_linePullback {t : MvPolynomial (Fin n) k}
    {x y y' : (QCoh (schemeDeRham ((algSpec (CommRingCat.of k)).obj
      (op (CommAlgCat.of k (MvPolynomial (Fin n) k))))) : SSet.{u + 1}) _⦋0⦌}
    (hx : HasUnitValues x) (h : IsTensorOf (qcohProj _) ![x.1, y.1] (linePullback e t).1)
    (hy : IsTensorOf (qcohProj _) ![y.1, y'.1] (structureSheaf _).1) :
    ∃ F : MvPolynomial (Fin n) k, Nonempty (hoObj x ≅ hoObj (linePullback e F)) := by
  have (R : Type u) [CommRing R] [Algebra k R] : HasDerivedCategory.{u}
      (ModuleCat.{u} (differentialOperators k R)) :=
    (DerivedCategory.nonempty_hasDerivedCategory _).some
  have : Algebra.Smooth k (MvPolynomial (Fin n) k) := {}
  let c := polynomialCoordinates k n
  obtain ⟨N, g, hg, ⟨i⟩⟩ := exists_crystal_iso_of_hasUnitValues c hx
  have hg₀ : g ≠ 0 := by
    rintro rfl
    have hN : IsZero N := by
      have : Subsingleton N := ⟨fun a b => by
        obtain ⟨r, rfl⟩ := hg a
        obtain ⟨s, rfl⟩ := hg b
        exact (smul_zero _).trans (smul_zero _).symm⟩
      exact ModuleCat.isZero_of_subsingleton N
    have h₀ : IsZero (hoObj x) := (IsZero.of_full_of_faithful_of_isZero (crystal k _).inv _
      (((singleFunctor _ 0).map_isZero hN).of_iso
        ((crystal k _).asEquivalence.unitIso.app _).symm)).of_iso i.symm
    have h₁ := subsingleton_hom_of_isTensorOf h hy h₀ (linePullback e t)
    obtain ⟨a⟩ := he.nonempty_crystal_iso c t
    have h₂ : IsZero (twistedFunctions (k := k) t) := (IsZero.iff_id_eq_zero _).2
      ((singleFunctor _ 0).map_injective ((crystal k _).map_injective
        ((a.homCongr a).injective (h₁.elim _ _))))
    have h₃ : Subsingleton (MvPolynomial (Fin n) k) := ModuleCat.subsingleton_of_isZero h₂
    exact not_subsingleton _ h₃
  obtain ⟨F, ⟨j⟩⟩ := exists_twistedFunctions_iso hg₀ hg
  obtain ⟨a⟩ := he.nonempty_crystal_iso c F
  exact ⟨F, ⟨i.symm ≪≫ (crystal k _).mapIso ((singleFunctor _ 0).mapIso j.symm) ≪≫ a⟩⟩

omit n in
/-- Pullbacks of the exponential crystal have the unit as values. -/
theorem IsExponentialDModule.hasUnitValues_linePullback {R : Type u} [CommRing R] [Algebra k R]
    (t : R) : HasUnitValues (linePullback e t) := fun d =>
  Prestack.nonempty_iso_value_structureSheaf_of_isFrame d fun M hM j =>
    he.exists_isFrame_pullback _ d M hM j

/-- Pullbacks of the exponential crystal have inverses. -/
theorem IsExponentialDModule.exists_inverse_linePullback {R : Type u} [CommRing R] [Algebra k R]
    (t : R) : ∃ y : (QCoh (schemeDeRham ((algSpec (CommRingCat.of k)).obj
      (op (CommAlgCat.of k R)))) : SSet.{u + 1}) _⦋0⦌,
      IsTensorOf (qcohProj _) ![(linePullback e t).1, y.1] (structureSheaf _).1 := by
  have := quasicategory_dgAlgebra k
  obtain ⟨y, hy⟩ := he.exists_isTensorWith_pullback
    (deRhamMap (pointFunctor (affineLine k) (𝟙 (pointSpec (affineLine.point k (.of k R) t)))))
  obtain ⟨i⟩ := hy.nonempty_objColour_iso (isCoCartesianFamily_moduleFamilyProj k)
  exact ⟨y, (isTensorOf_pair_iff (C := qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k) _)).2
    ⟨i.symm⟩⟩

/-- The pullback of the exponential crystal along a constant. -/
theorem IsExponentialDModule.nonempty_linePullback_C_iso (a : k) :
    Nonempty (hoObj (structureSheaf _) ≅
      hoObj (linePullback e (C a : MvPolynomial (Fin n) k))) := by
  obtain ⟨y, hy⟩ := he.exists_inverse_linePullback (0 : MvPolynomial (Fin n) k)
  obtain ⟨F, ⟨i⟩⟩ := he.exists_iso_linePullback (x := structureSheaf _) (fun d => ⟨.refl _⟩)
    (isTensorOf_structureSheaf_iff.2 ⟨.refl _⟩) hy
  let g : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k := aeval fun _ => 0
  obtain ⟨i'⟩ := nonempty_iso_classesMap (underlyingPullback (schemeDeRhamPrestackMap
    ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom g).op))) i
  obtain ⟨j⟩ := nonempty_linePullback_iso e g F
  obtain ⟨l⟩ := (he.nonempty_iso_iff (s := g F) (t := C a)).2 fun i => by
    rw [show g F = C (constantCoeff F) from aeval_zero' F, pderiv_C, pderiv_C]
  exact ⟨eqToIso (congrArg hoObj (Prestack.underlyingPullback_structureSheaf _)).symm ≪≫
    i' ≪≫ j ≪≫ l⟩

/-- **The exponential crystal at the sum of two coordinates** is the product. -/
theorem IsExponentialDModule.isTensorOf_add :
    IsTensorOf (qcohProj _) ![(linePullback e (X 0 : MvPolynomial (Fin 2) k)).1,
      (linePullback e (X 1 : MvPolynomial (Fin 2) k)).1]
        (linePullback e (X 0 + X 1 : MvPolynomial (Fin 2) k)).1 := by
  obtain ⟨y, hy⟩ := he.exists_inverse_linePullback (X 1 : MvPolynomial (Fin 2) k)
  obtain ⟨z, hz, hz'⟩ := exists_isTensorOf hy (linePullback e (X 0 : MvPolynomial (Fin 2) k))
  obtain ⟨y', hy'⟩ : ∃ y' : (QCoh (schemeDeRham ((algSpec (CommRingCat.of k)).obj
      (op (CommAlgCat.of k (MvPolynomial (Fin 2) k))))) : SSet.{u + 1}) _⦋0⦌,
      IsTensorOf (qcohProj _) ![y.1, y'.1] (structureSheaf _).1 := ⟨_, isTensorOf_comm hy⟩
  obtain ⟨F, i⟩ := he.exists_iso_linePullback (hasUnitValues_of_isTensorOf hz
    (he.hasUnitValues_linePullback _) (he.hasUnitValues_linePullback _)) hz' hy'
  have hF : IsTensorOf (qcohProj _) ![(linePullback e (X 0 : MvPolynomial (Fin 2) k)).1,
      (linePullback e (X 1 : MvPolynomial (Fin 2) k)).1] (linePullback e F).1 :=
    isTensorOf_congr hz ⟨.refl _⟩ ⟨.refl _⟩ i
  have key (g : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k) :
      IsTensorOf (qcohProj _) ![(linePullback e (g (X 0))).1, (linePullback e (g (X 1))).1]
        (linePullback e (g F)).1 :=
    isTensorOf_congr (isTensorOf_pullback _ hF) (nonempty_linePullback_iso e g _)
      (nonempty_linePullback_iso e g _) (nonempty_linePullback_iso e g _)
  refine isTensorOf_congr hF ⟨.refl _⟩ ⟨.refl _⟩ (he.nonempty_iso_iff.2
    (pderiv_eq_of_lines (fun a j => ?_) fun a j => ?_))
  · have h := key (aeval ![X 0, C a])
    rw [aeval_X, aeval_X] at h
    exact (he.nonempty_iso_iff.1 (isTensorOf_structureSheaf_iff.1 (isTensorOf_comm
      (isTensorOf_congr h ⟨.refl _⟩ ⟨(he.nonempty_linePullback_C_iso a).some.symm⟩ ⟨.refl _⟩)))
        j).symm
  · have h := key (aeval ![C a, X 1])
    rw [aeval_X, aeval_X] at h
    exact (he.nonempty_iso_iff.1 (isTensorOf_structureSheaf_iff.1
      (isTensorOf_congr h ⟨(he.nonempty_linePullback_C_iso a).some.symm⟩ ⟨.refl _⟩ ⟨.refl _⟩)) j).symm

end Polynomials

/-- Functions on the plane pulled back from the spectrum of polynomials. -/
theorem pullback_planeToSpec (e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌)
    {t : MvPolynomial (Fin 2) k} {χ : FunctorToTypes.prod (forget (CommAlgCat.{u} k))
      (forget (CommAlgCat.{u} k)) ⟶ forget (CommAlgCat.{u} k)}
    (h : ∀ (S : CommAlgCat.{u} k) (x : S × S), χ.app S x = aeval ![x.1, x.2] t) :
    (underlyingPullback (deRhamMap (ofFunctorMap (planeToSpec k)))).app _ (linePullback e t) =
      (underlyingPullback (deRhamMap (ofFunctorMap χ))).app _ e :=
  (pullback_twist _ _ e).trans (congrArg (fun G => (underlyingPullback (deRhamMap G)).app _ e)
    (comp_pointFunctor (affineLine.point k (.of k (MvPolynomial (Fin 2) k)) t) (planeToSpec k) χ
      fun S x => ⟨CommAlgCat.ofHom (aeval ![x.1, x.2]), rfl, h S x⟩))

/-- **The exponential crystal is multiplicative**: its pullback along the addition of the affine line
is the product of its pullbacks along the coordinates of the plane. -/
theorem IsExponentialDModule.isTensorOf_addition
    {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialDModule e) :
    IsTensorOf (qcohProj _)
      ![((underlyingPullback (deRhamMap (ofFunctorMap FunctorToTypes.prod.fst))).app _ e).1,
        ((underlyingPullback (deRhamMap (ofFunctorMap FunctorToTypes.prod.snd))).app _ e).1]
      ((underlyingPullback (deRhamMap (ofFunctorMap (addition k)))).app _ e).1 := by
  have h := isTensorOf_pullback (deRhamMap (ofFunctorMap (planeToSpec k))) he.isTensorOf_add
  have h₀ := pullback_planeToSpec e (t := X 0) (χ := FunctorToTypes.prod.fst) fun S x => by
    rw [aeval_X]
    rfl
  have h₁ := pullback_planeToSpec e (t := X 1) (χ := FunctorToTypes.prod.snd) fun S x => by
    rw [aeval_X]
    rfl
  have h₂ := pullback_planeToSpec e (t := X 0 + X 1) (χ := addition k) fun S x => by
    rw [map_add, aeval_X, aeval_X]
    rfl
  exact isTensorOf_congr h ⟨eqToIso (congrArg hoObj h₀)⟩ ⟨eqToIso (congrArg hoObj h₁)⟩
    ⟨eqToIso (congrArg hoObj h₂)⟩

end LanglandsStatement

end
