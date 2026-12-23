import Canon.LanglandsStatement.RankOne.Transform
import Canon.Lemmas.DerivedGeometry.AffineOpenPoints
import Canon.Lemmas.DerivedGeometry.AffineSheaves.InitialPoint
import Canon.Lemmas.DerivedGeometry.Cells.PolynomialExtension
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdges
import Canon.Lemmas.DerivedGeometry.DGModule.TensorPolynomial
import Canon.Lemmas.DerivedGeometry.DGModule.TransportBaseChange
import Canon.Lemmas.DerivedGeometry.DGModule.UnitScalars
import Canon.Lemmas.DerivedGeometry.NegatedSheavesEdge
import Canon.Lemmas.DerivedGeometry.QCohPointValues
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.AdjunctionValue
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.Monadicity.FinalObjects
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionsRestrictionHom
import Canon.Lemmas.InfinityCat.RightAdjointValueRetract
import Canon.Lemmas.LanglandsTheory.RankOne.PointValueUnit
import Canon.Lemmas.LanglandsTheory.RankOne.SkyscraperUnique
import Canon.Lemmas.LanglandsStatement.RankOne.BasePoint

/-!
# Skyscrapers on affine prestacks

If a prestack has a strongly initial dg point over an algebra `R`, its sheaves are the modules
over `R` and pullback along a rational point is base change, so restriction of scalars gives a
skyscraper at every rational point.  It is isomorphic to the structure sheaf only if a class of
degree zero of `R` is determined by its value at the point, which fails on the affine line.

## Main results

* `LanglandsTheory.RankOne.exists_isSkyscraper_of_isStronglyInitial`: existence.
* `LanglandsTheory.RankOne.surjective_algebraMap_of_isSkyscraper_structureSheaf`: when the
  structure sheaf is one.
* `LanglandsTheory.RankOne.exists_isSkyscraper_line`: the affine line.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsTheory.RankOne

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}
  {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}

/-- On values at a strongly initial dg point pullback to a rational point is a base change. -/
theorem exists_baseChange_of_isStronglyInitial
    (hR : (dgPoints.algebra Y).app _ y = algebraVertex R) (hy : IsStronglyInitial y)
    (σ : point k ⟶ Y) :
    ∃ φ : R.1 ⟶ (groundSemifree k).1, AreNaturallyEquivalent
      (underlyingPullback σ ≫
        pointValue (rfl : (dgPoints.algebra (point k)).app _ (groundPoint k) =
          algebraVertex (groundSemifree k)))
      (pointValue hR ≫ moduleCategoryBaseChange φ) := by
  have := quasicategory_dgAlgebra k
  let z := (dgPointsMap σ).app _ (groundPoint k)
  have hz : (dgPoints.algebra Y).app _ z = algebraVertex (groundSemifree k) := rfl
  obtain ⟨e⟩ := hy.nonempty_edge z
  let f : Edge (algebraVertex R) (algebraVertex (groundSemifree k)) :=
    Edge.mk ((dgPoints.algebra Y).app _ e.edge) ((e.map (dgPoints.algebra Y)).src_eq.trans hR)
      ((e.map (dgPoints.algebra Y)).tgt_eq.trans hz)
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq f
  refine ⟨φ, ?_⟩
  rw [underlyingPullback_comp_pointValue σ rfl rfl hz]
  exact areNaturallyEquivalent_pointValue φ hR hz e hφ.symm

/-- **Skyscrapers exist at every rational point of a prestack with a strongly initial dg
point.** -/
theorem exists_isSkyscraper_of_isStronglyInitial
    (hR : (dgPoints.algebra Y).app _ y = algebraVertex R) (hy : IsStronglyInitial y)
    (σ : point k ⟶ Y) : ∃ s, IsSkyscraper σ s := by
  obtain ⟨φ, hφ⟩ := exists_baseChange_of_isStronglyInitial hR hy σ
  obtain ⟨F, F₁, G, hF, hFm, hF₁, -, hqR, hqS, ⟨adj⟩⟩ := exists_transport_restriction φ
  obtain rfl : F₁ = InfinityCat.underlyingMap F hFm.1 := by
    rw [← cancel_mono (underlying (modProj (algebraVertex (groundSemifree k)))).ι, hF₁,
      InfinityCat.underlyingMap_ι]
  obtain ⟨H, ⟨adj'⟩⟩ := exists_rightAdjoint_of_equivalence
    (C := ⟨_, quasicategory_sheaves Y⟩) (D := ⟨_, quasicategory_sheaves (point k)⟩)
    (InducedCategory.homMk (underlyingPullback σ)) adj
    (ΦC := InducedCategory.homMk (pointValue hR))
    (ΦD := InducedCategory.homMk (pointValue rfl))
    (isEquivalence_pointValue (isCoCartesianFibration_moduleFamilyProj k) hR hy)
    isEquivalence_pointValue_groundPoint
    (hφ.trans ((areNaturallyEquivalent_underlyingMap_baseChange φ hF hFm).symm.comp_left _))
  refine ⟨_, structureSheaf (point k), ?_,
    isRightAdjointValueAt_of_adjunction adj' (structureSheaf (point k))⟩
  exact LanglandsStatement.BasePoint.isTensorOf_structureSheaf (point k) ![] fun i => i.elim0

/-- If the structure sheaf is a skyscraper at a rational point, then `H₀(R)` consists of
scalars. -/
theorem surjective_algebraMap_of_isSkyscraper_structureSheaf
    (hR : (dgPoints.algebra Y).app _ y = algebraVertex R) (hy : IsStronglyInitial y)
    {σ : point k ⟶ Y} {s : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hs : IsSkyscraper σ s)
    (i : hoObj s ≅ hoObj (structureSheaf Y)) :
    Function.Surjective (algebraMap k R.1.zeroHomology) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_sheaves Y
  have := quasicategory_sheaves (point k)
  have := quasicategory_moduleCategory R
  have := quasicategory_moduleCategory (groundSemifree k)
  obtain ⟨φ, hφ⟩ := exists_baseChange_of_isStronglyInitial hR hy σ
  obtain ⟨o, -, hv⟩ := hs
  obtain ⟨r₀⟩ := hv.nonempty_representableBy
  let r := Functor.RepresentableBy.ofIsoObj r₀ i.symm
  let F := (hoFunctor.map (pointValue hR)).toFunctor
  let P := (hoFunctor.map (underlyingPullback σ)).toFunctor
  let V := (hoFunctor.map (pointValue (rfl : (dgPoints.algebra (point k)).app _ (groundPoint k) =
    algebraVertex (groundSemifree k)))).toFunctor
  let Φ := (hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor
  have : F.IsEquivalence := InfinityCat.isEquivalence_hoFunctor_map
    (isEquivalence_pointValue (isCoCartesianFibration_moduleFamilyProj k) hR hy)
  have : V.IsEquivalence :=
    InfinityCat.isEquivalence_hoFunctor_map isEquivalence_pointValue_groundPoint
  obtain ⟨E⟩ := hφ.nonempty_iso_hoFunctor
  let E' : P ⋙ V ≅ F ⋙ Φ := (eqToIso (congrArg Cat.Hom.toFunctor
    (hoFunctor.map_comp _ _))).symm ≪≫ E ≪≫
      eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _))
  let j : F.obj (hoObj (structureSheaf Y)) ≅ hoObj (unitObject R) :=
    eqToIso (congrArg hoObj (pointValue_app_structureSheaf hR))
  -- two classes with the same value at the point give the same endomorphism
  have key : ∀ t t' : R.1.zeroHomology,
      CommDGAlgCat.zeroHomologyMap φ t = CommDGAlgCat.zeroHomologyMap φ t' → t = t' := by
    intro t t' h
    refine (bijective_scalarEnd_unitObject (R := R)).1 ?_
    let θ : R.1.zeroHomology → (hoObj (structureSheaf Y) ⟶ hoObj (structureSheaf Y)) :=
      fun t => F.preimage (j.hom ≫ scalarEnd t _ ≫ j.inv)
    have hP : P.map (θ t) = P.map (θ t') := by
      refine V.map_injective ?_
      refine (NatIso.naturality_1 E'.symm (θ t)).symm.trans
        (Eq.trans ?_ (NatIso.naturality_1 E'.symm (θ t')))
      simp [θ, Φ, map_baseChange_scalarEnd, h]
    have hθ : θ t = θ t' := r.homEquiv.injective (by
      refine (r.homEquiv_eq _).trans (Eq.trans ?_ (r.homEquiv_eq _).symm)
      exact congrArg (fun g => (yoneda.obj (hoObj o)).map g.op (r.homEquiv (𝟙 _))) hP)
    simpa [θ] using congrArg (fun g => j.inv ≫ F.map g ≫ j.hom) hθ
  intro t
  obtain ⟨c, hc⟩ := (bijective_algebraMap_zeroHomology_scalars (k := k)).2
    (CommDGAlgCat.zeroHomologyMap φ t)
  exact ⟨c, key _ _ (((CommDGAlgCat.zeroHomologyMap φ).commutes c).trans hc)⟩

/-- **A skyscraper on the affine line.**  Once dg algebras are animated algebras, the spectrum of
the polynomial algebra in one variable has a rational point, a skyscraper at each rational point,
and none of these is isomorphic to the structure sheaf. -/
theorem exists_isSkyscraper_line [Nontrivial k]
    (hT : InfinityCat.IsEquivalence (toAnimated k)) :
    Nonempty (point k ⟶
        Prestack.Spec ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1)))) ∧
      ∀ σ : point k ⟶
          Prestack.Spec ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1))),
        (∃ s, IsSkyscraper σ s) ∧
          ∀ s, IsSkyscraper σ s → IsEmpty (hoObj s ≅ hoObj (structureSheaf _)) := by
  have := quasicategory_dgAlgebra k
  let R := polynomialDGAlgebra k 1
  let Y := Prestack.Spec ((toAnimated k).app _ (algebraVertex R))
  let y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌ :=
    ⟨(Spec.identityPoint ((toAnimated k).app _ (algebraVertex R)), algebraVertex R),
      Spec.proj_identityPoint _⟩
  have hR : (dgPoints.algebra Y).app _ y = algebraVertex R := rfl
  have hy : IsStronglyInitial y := isStronglyInitial_dgPoint_of_point hT Y
    (AffineOpenPoints.isStronglyInitial_identityPoint _)
  let φ : R.1 ⟶ (groundSemifree k).1 := CommDGAlgCat.ofZeroCyclesHom
    (MvPolynomial.aeval fun _ : Fin 1 => (0 : CommDGAlgCat.zeroCycles (groundSemifree k).1))
  obtain ⟨x, hx⟩ := AffineOpenPoints.exists_point_over ((algebraEdge φ).map (toAnimated k))
  obtain ⟨g, hg, -⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial Y.2
    (𝟙 _) (hT.isStronglyInitial_app (isStronglyInitial_groundSemifree k)) x hx
  refine ⟨⟨ObjectProperty.homMk (Over.homMk g hg)⟩, fun σ =>
    ⟨exists_isSkyscraper_of_isStronglyInitial hR hy σ, fun s hs => ⟨fun i => ?_⟩⟩⟩
  obtain ⟨c, hc⟩ := surjective_algebraMap_of_isSkyscraper_structureSheaf hR hy hs i
    ((CommDGAlgCat.zeroHomologyOfAlgebraEquiv k (MvPolynomial (Fin 1) k)).symm (MvPolynomial.X 0))
  have h : MvPolynomial.C c = (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) := by
    rw [← MvPolynomial.algebraMap_eq, ← (CommDGAlgCat.zeroHomologyOfAlgebraEquiv k
      (MvPolynomial (Fin 1) k)).commutes c]
    exact (AlgEquiv.eq_symm_apply _).1 hc
  have h0 := congrArg MvPolynomial.constantCoeff h
  rw [MvPolynomial.constantCoeff_C, MvPolynomial.constantCoeff_X] at h0
  rw [h0, map_zero] at h
  exact MvPolynomial.X_ne_zero 0 h.symm

end LanglandsTheory.RankOne

end
