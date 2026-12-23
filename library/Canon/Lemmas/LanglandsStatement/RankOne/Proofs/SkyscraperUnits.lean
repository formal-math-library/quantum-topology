import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.GeneralLinear.FrameDiscrete
import Canon.Lemmas.DerivedGeometry.LineBundle.Proofs.PointKernels
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.SkyscraperBaseChange

/-!
# Units among the endomorphisms of a line bundle, seen by skyscrapers

A rational dg point of a prestack is the image of the point, as its algebra is initial.  So pullback
to it is the value at that point, and an endomorphism of a line bundle that vanishes there kills a
non-zero map to the skyscraper.  An endomorphism that kills all maps to no skyscraper receiving a non-zero one is
therefore invertible.

## Main results

* `DerivedGeometry.PerfectStacks.IsRationalPoint.exists_point`: the map from the point.
* `DerivedGeometry.PerfectStacks.isIso_of_forall_skyscraper`: units are seen by skyscrapers.
-/

universe w u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet MonoidalCategory InfinityCat
  InfinityCat.Operators

noncomputable section

namespace DerivedGeometry

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k]

/-- A semifree algebra whose only homology is the ground field in degree zero is strongly
initial. -/
theorem isStronglyInitial_algebraVertex_of_bijective {S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (h : ∀ i : ℤ, i ≠ 0 → (DGModule.self S.1.obj).HomologyVanishes i)
    (hk : Function.Bijective (algebraMap k S.1.zeroHomology)) :
    IsStronglyInitial (algebraVertex S) := by
  have := quasicategory_dgAlgebra k
  have hsurj : Function.Surjective (algebraMap k (groundAlgebra k).zeroHomology) := fun q => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨c, hc⟩ := (Function.bijective_id : Function.Bijective (algebraMap k k)).2 a.1
    exact ⟨c, congrArg (Ideal.Quotient.mk _) (Subtype.ext hc)⟩
  have h₀ : Function.Bijective (CommDGAlgCat.zeroHomologyMap (fromGround S.1)) := by
    refine ⟨fun a b hab => ?_, fun q => ?_⟩
    · obtain ⟨c, rfl⟩ := hsurj a
      obtain ⟨d, rfl⟩ := hsurj b
      rw [AlgHom.commutes, AlgHom.commutes] at hab
      exact congrArg _ (hk.1 hab)
    · obtain ⟨c, rfl⟩ := hk.2 q
      exact ⟨algebraMap k _ c, AlgHom.commutes _ c⟩
  have hbij : IsHomologyBijective (fromGround S.1) :=
    isHomologyBijective_of_degree_zero _
      (fun q hq x hx _ => ⟨0, (map_zero _).trans (eq_zero_of_mem_groundDeg k hq hx).symm⟩)
      (fun q hq x hx hdx => (h q hq ⟨hx, hdx⟩).imp fun _ hw => hw.2) h₀
  obtain ⟨I⟩ := (hbij.isInvertibleEdge_algebraEdge (R := groundSemifree k) (S := S)
    ).nonempty_invStruct
  exact (isStronglyInitial_groundSemifree k).of_invStruct I

namespace PerfectStacks

open Prestack

variable {X : Prestack k} {z : (dgPoints X : SSet.{u + 1}) _⦋0⦌}
  {S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- **A rational point is the image of the point.** -/
theorem IsRationalPoint.exists_point (hz : IsRationalPoint z)
    (hS : (dgPoints.algebra X).app _ z = algebraVertex S) :
    ∃ (σ : Prestack.point k ⟶ X) (x : (dgPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌),
      (dgPoints.algebra (Prestack.point k)).app _ x = algebraVertex S ∧ IsStronglyInitial x ∧
        (dgPointsMap σ).app _ x = z := by
  have hS' : algebraOf ((dgPoints.algebra X).app _ z) = S := by rw [hS]; rfl
  subst hS'
  let S := algebraOf ((dgPoints.algebra X).app _ z)
  have hi : IsStronglyInitial (algebraVertex S) :=
    isStronglyInitial_algebraVertex_of_bijective hz.1 hz.2
  let x : (dgPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨((toAnimated k).app _ (algebraVertex S), algebraVertex S), rfl⟩
  obtain ⟨f, hf, hfx⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial X.property (𝟙 _)
    ((isEquivalence_toAnimated k).isStronglyInitial_app hi) z.1.1
    (z.2.trans (congrArg ((toAnimated k).app _) hS))
  refine ⟨ObjectProperty.homMk (Over.homMk f hf), x, rfl,
    (isStronglyInitial_dgPoint_iff (Prestack.point k) trivialFibrations_point x).1 hi, ?_⟩
  exact Subtype.ext (Prod.ext hfx hS.symm)

variable (hY : IsSymmetricMonoidal (qcohProj X))

/-- A sheaf with the unit as monoidal value at a point has the algebra as module there. -/
theorem nonempty_pointValue_iso_unit (hS : (dgPoints.algebra X).app _ z = algebraVertex S)
    {M : (QCoh X : SSet.{u + 1}) _⦋0⦌}
    (j : 𝟙_ _ ≅ (evaluationColours hY z).obj (homotopyClass hY M)) :
    Nonempty ((hoFunctor.map (Prestack.pointValue hS)).toFunctor.obj (hoObj M) ≅
      hoObj (unitObject S)) := by
  let LC := underlyingToColours (qcohTensorCategory X hY)
  have : LC.IsEquivalence := isEquivalence_underlyingToColours _
  obtain ⟨K, -, ⟨eK⟩, ⟨k₁⟩⟩ := exists_pointFunctor_iso hY hS
  exact ⟨(hoFunctor.map (Prestack.pointValue hS)).toFunctor.mapIso (LC.asEquivalence.unitIso.app _) ≪≫
    (eK.app _).symm ≪≫ K.mapIso j.symm ≪≫ k₁⟩

/-- **An endomorphism that vanishes at a rational point kills every map to the skyscraper there**,
and there is a non-zero one when the value of the sheaf there is the unit. -/
theorem exists_forall_skyscraper_map [Preadditive (hoFunctor.obj (QCoh X : SSet.{u + 1}))]
    (hz : IsRationalPoint z) (hS : (dgPoints.algebra X).app _ z = algebraVertex S)
    {M : (QCoh X : SSet.{u + 1}) _⦋0⦌}
    (j : 𝟙_ _ ≅ (evaluationColours hY z).obj (homotopyClass hY M)) (u : hoObj M ⟶ hoObj M)
    (hu : letI := hoPreadditive (isStableCategory_moduleCategory S)
      (hoFunctor.map (Prestack.pointValue hS)).toFunctor.map u = 0) :
    ∃ σ : Prestack.point k ⟶ X, ∀ s, IsSkyscraper σ s →
      (∃ φ : hoObj M ⟶ hoObj s, φ ≠ 0) ∧ ∀ ψ : hoObj M ⟶ hoObj s, u ≫ ψ = 0 := by
  obtain ⟨σ, x, hx, hxi, hσx⟩ := hz.exists_point hS
  refine ⟨σ, fun s hs => ?_⟩
  obtain ⟨o, ho, hso⟩ := hs
  have := quasicategory_dgAlgebra k
  have hst := isStableCategory_qcoh X
  have hpt := isStableCategory_qcoh (Prestack.point k)
  have := hst.quasicategory
  have := hpt.quasicategory
  have := (isStableCategory_moduleCategory S).quasicategory
  let : Preadditive (hoFunctor.obj (moduleCategory S)) :=
    hoPreadditive (isStableCategory_moduleCategory S)
  have := hasFiniteBiproducts_hoFunctor (isStableCategory_moduleCategory S)
  have : HasBinaryBiproducts (hoFunctor.obj (moduleCategory S)) :=
    hasBinaryBiproducts_of_finite_biproducts _
  let : Preadditive (hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})) := hoPreadditive hpt
  let V := (hoFunctor.map (Prestack.pointValue hx)).toFunctor
  let P := (hoFunctor.map (underlyingPullback σ)).toFunctor
  have : V.IsEquivalence := InfinityCat.isEquivalence_hoFunctor_map
    (Prestack.isEquivalence_pointValue (isCoCartesianFibration_moduleFamilyProj k) hx hxi)
  let e : P ⋙ V ≅ (hoFunctor.map (Prestack.pointValue hS)).toFunctor :=
    eqToIso ((congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm.trans
      (congrArg (fun F => (hoFunctor.map F).toFunctor)
        (underlyingPullback_comp_pointValue σ hx hσx hS)))
  have : P.PreservesZeroMorphisms := ⟨fun A B => by
    obtain ⟨w, hw⟩ := hst.exists_zero
    have hw₁ : IsZero (P.obj (hoObj w)) := isZero_hoObj_of_isZeroVertex
      (isZeroVertex_app_of_preservesSmallColimits (preservesSmallColimits_underlyingPullback_field σ)
        hpt.exists_zero hw)
    rw [← zero_comp (X := A) (Y := hoObj w) (f := (0 : hoObj w ⟶ B)), P.map_comp,
      hw₁.eq_of_tgt (P.map 0) 0, zero_comp]⟩
  have hu₀ : P.map u = 0 := V.map_injective (by
    rw [V.map_zero]
    exact (NatIso.naturality_2 e u).symm.trans (by rw [hu, zero_comp, comp_zero]))
  have hY₀ := isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k)
    (Prestack.point k)
  obtain ⟨io⟩ : Nonempty (homotopyClass hY₀ o ≅ 𝟙_ _) :=
    Operators.nonempty_iso_unit_of_isTensorOf (C := qcohTensorCategory (Prestack.point k) hY₀) ho
      (underlyingColour (C := qcohTensorCategory (Prestack.point k) hY₀) o).2
  obtain ⟨iM⟩ := nonempty_pointValue_iso_unit hY hS j
  obtain ⟨iU⟩ := nonempty_pointValue_iso_unit hY₀ hx
    (Functor.Monoidal.εIso (evaluationColours hY₀ x) ≪≫
      (evaluationColours hY₀ x).mapIso io.symm)
  let J : P.obj (hoObj M) ≅ hoObj o := V.preimageIso (e.app _ ≪≫ iM ≪≫ iU.symm)
  obtain ⟨r⟩ := hso.nonempty_representableBy
  let φ : hoObj M ⟶ hoObj s := r.homEquiv.symm J.hom
  have hφ : r.homEquiv φ = J.hom := r.homEquiv.apply_symm_apply _
  have h₀ : r.homEquiv (0 : hoObj M ⟶ hoObj s) = (0 : P.obj (hoObj M) ⟶ hoObj o) := by
    rw [← zero_comp (X := hoObj M) (f := φ), r.homEquiv_comp]
    change P.map 0 ≫ _ = 0
    rw [P.map_zero, zero_comp]
  refine ⟨⟨φ, fun h => ?_⟩, fun ψ => r.homEquiv.injective ?_⟩
  · have hJ : J.hom = 0 := hφ.symm.trans ((congrArg r.homEquiv h).trans h₀)
    have hzero : IsZero (P.obj (hoObj M)) := by
      rw [IsZero.iff_id_eq_zero, ← J.hom_inv_id, hJ, zero_comp]
    have hS' : algebraOf ((dgPoints.algebra X).app _ z) = S := by rw [hS]; rfl
    subst hS'
    have := hz.2.1.nontrivial
    exact not_isZero_unitObject ((V.map_isZero hzero).of_iso (e.app _ ≪≫ iM).symm)
  · rw [r.homEquiv_comp, h₀]
    change P.map u ≫ _ = 0
    rw [hu₀, zero_comp]

variable [IsAlgClosed k] {κ : Type w} {y : κ → (dgPoints X : SSet.{u + 1}) _⦋0⦌}
  (hy : ∀ i, IsAffineOpenPoint X (y i).1.1)
  (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) X.proj x) →
    ∃ i, Nonempty (Edge (y i).1.1 x))
  (hft : ∀ i, Algebra.FiniteType k (schemeRing (y i)))

include hy hcov hft in
/-- **Skyscrapers see the invertible endomorphisms of a line bundle**: an endomorphism is invertible
if, for each skyscraper with a non-zero map to it, some map does not die after the endomorphism. -/
theorem isIso_of_forall_skyscraper [Preadditive (hoFunctor.obj (QCoh X : SSet.{u + 1}))]
    {M : (QCoh X : SSet.{u + 1}) _⦋0⦌} {N : HomotopyQCoh X hY}
    (eM : homotopyClass hY M ⊗ N ≅ 𝟙_ _)
    (hM : ∀ z, IsRationalPoint z →
      Nonempty (𝟙_ _ ≅ (evaluationColours hY z).obj (homotopyClass hY M)))
    (hsky : ∀ σ : Prestack.point k ⟶ X, ∃ s, IsSkyscraper σ s) (u : hoObj M ⟶ hoObj M)
    (hu : ∀ σ s, IsSkyscraper σ s → ∀ φ : hoObj M ⟶ hoObj s, φ ≠ 0 →
      ∃ ψ : hoObj M ⟶ hoObj s, u ≫ ψ ≠ 0) : IsIso u := by
  let LC := underlyingToColours (qcohTensorCategory X hY)
  have : LC.IsEquivalence := isEquivalence_underlyingToColours _
  suffices IsIso (LC.map u) from isIso_of_fully_faithful LC u
  refine isIso_of_forall_point_ne_zero hY hy hcov hft eM hM (LC.map u) fun z S hS hz h => ?_
  let : Preadditive (hoFunctor.obj (moduleCategory S)) :=
    hoPreadditive (isStableCategory_moduleCategory S)
  obtain ⟨j⟩ := hM z hz
  have hv : (hoFunctor.map (Prestack.pointValue hS)).toFunctor.map u = 0 := by
    let F := (hoFunctor.map (Prestack.pointValue hS)).toFunctor
    have e : F.map u ≫ F.map (LC.asEquivalence.unit.app _) =
        F.map (LC.asEquivalence.unit.app _) ≫ F.map (LC.inv.map (LC.map u)) :=
      (F.map_comp _ _).symm.trans ((congrArg F.map
        (LC.asEquivalence.unit.naturality u)).trans (F.map_comp _ _))
    have : IsIso (F.map (LC.asEquivalence.unit.app (hoObj M))) :=
      (F.mapIso (LC.asEquivalence.unitIso.app (hoObj M))).isIso_hom
    exact (cancel_mono (F.map (LC.asEquivalence.unit.app (hoObj M)))).1
      ((e.trans ((congrArg (_ ≫ ·) h).trans comp_zero)).trans zero_comp.symm)
  obtain ⟨σ, hσ⟩ := exists_forall_skyscraper_map hY hz hS j u hv
  obtain ⟨s, hs⟩ := hsky σ
  obtain ⟨⟨φ, hφ⟩, h₀⟩ := hσ s hs
  obtain ⟨ψ, hψ⟩ := hu σ s hs φ hφ
  exact hψ (h₀ ψ)

end PerfectStacks

end DerivedGeometry

end
