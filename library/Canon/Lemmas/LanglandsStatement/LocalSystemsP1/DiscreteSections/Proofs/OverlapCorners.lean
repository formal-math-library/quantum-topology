/-
The square of a split extension at the origin of the adjoint quotient, on the overlap.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.Proofs.AdjointPoints
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.Proofs.LineCorners
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.Proofs.QuotientTransports
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.UniversalTransports
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.Proofs.OverlapFamily
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.Proofs.QuotientComponentsLocal

/-!
# The square of a split extension at the origin, on the overlap

The family of local systems on the overlap of the charts takes, over an ordinary algebra, the
points of `[𝔤/G]` with a small vector to the sections of the universal connection, fully
faithfully.  Over `T ⊕ N` these are the points and the families that are trivial over `T`, so the
family satisfies the conditions over the corners of the square of `T ⊕ N` at the origin.

## Main results

* `LanglandsStatement.ProjectiveLine.squareCorners_overlap`
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry DerivedGeometry InfinityCat InfinityCat.LeftLocalization
open InfinityCat.mappingFibration
open DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint DerivedGeometry.TorsorValues
open HigherCat (reached restrictFull liftFull)
open SSet (leftFibrations overFibreMap edgeClass)

noncomputable section

namespace LanglandsStatement.ProjectiveLine

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]

attribute [local instance] algebraRatOf

/-- The origin over an algebra. -/
abbrev originOver (R : CommAlgCat.{u} k) :
    ActedFunctor.PointsOver (adjointActedFunctor k H) R :=
  ⟨(1 : (pointReduction k H R).ker)⟩

omit [CharZero k] in
/-- The origin has a small vector. -/
theorem convMap_vectorForm_originOver {R : CommAlgCat.{u} k} {T : Type u} [CommRing T]
    [Algebra k T] (f : R →ₐ[k] T) :
    AlgHom.convMap H f (vectorForm (originOver (H := H) R)) = 0 := by
  rw [vectorForm, form_tangentVector_one, map_zero]

omit [CharZero k] in
/-- A point whose vector is killed by a map of algebras goes to the origin. -/
theorem map_eq_one_of_convMap_eq_zero {A T : CommAlgCat.{u} k} (φ : A ⟶ T)
    (x : (pointReduction k H A).ker)
    (hx : AlgHom.convMap H φ.hom (tangentVector x).form = 0) :
    (lieAlgebraFunctor k H).map φ x = (1 : (pointReduction k H T).ker) := by
  refine bijective_tangentVector.1 (tangentVector_ext ?_)
  rw [form_tangentVector_one, ← hx]
  exact WithConv.ofConv_injective (LinearMap.ext fun a ↦ form_tangentVector_map φ x a)

variable {BG Q : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  {η' : (adjointQuotient k H).animatedPoints ⟶ Q.obj}

omit [CharZero k] in
/-- **A point with a small vector is transported to the origin.** -/
theorem transports_pointsFamily_origin {A T : CommAlgCat.{u} k} (φ : A ⟶ T)
    (a : SmallVectors H φ.hom) :
    Transports (discreteClass φ)
      ((pointsFamily A (adjointActedFunctor k H) η').app _ (nerveEquiv.symm a.obj))
      ((pointsFamily T (adjointActedFunctor k H) η').app _ (nerveEquiv.symm (originOver T))) := by
  let m : (ActedFunctor.PointsOver.incl _ A).obj a.obj ⟶
      (ActedFunctor.PointsOver.incl _ T).obj (originOver T) :=
    { base := φ
      elem := 1
      act_map := by
        rw [map_one]
        exact map_eq_one_of_convMap_eq_zero φ a.obj.point a.property }
  exact transports_of_hom (P := ActedFunctor.QuotientPoint.forget (adjointActedFunctor k H)) η' φ m
    rfl rfl ((Category.comp_id φ).symm.trans (Category.id_comp _).symm)
    (fst_app_pointsFamily _ η' A a.obj) (fst_app_pointsFamily _ η' T (originOver T))

variable {z : BG.obj ⟶ Q.obj}

omit [CharZero k] in
/-- **The trivial torsor goes to the component of the origin.** -/
theorem π₀_mk_overFibreMap_origin
    (hz : AreNaturallyEquivalentOver Q.obj.hom (η ≫ z).left
      (ClassicalPrestack.animatedPointsMap (adjointQuotientZero k H) ≫ η').left)
    (R : CommAlgCat.{u} k)
    (v : (nerve (ActedFunctor.PointsOver
      (ActedFunctor.point (affineGroupFunctor k H)) R)) _⦋0⦌) :
    SSet.π₀.mk ((overFibreMap z (discretePoint R)).app _
        ((pointsFamily R (ActedFunctor.point (affineGroupFunctor k H)) η).app _ v)) =
      SSet.π₀.mk ((pointsFamily R (adjointActedFunctor k H) η').app _
        (nerveEquiv.symm (originOver R))) := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective v
  refine Eq.trans (congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app
    (pointsFamily_overFibreMap_comp (ActedFunctor.point (affineGroupFunctor k H)) η R z)
    (op ⦋0⦌)) (nerveEquiv.symm a) :)) ?_
  refine (π₀_mk_pointsFamily_eq (ActedFunctor.point (affineGroupFunctor k H)) R
    (η₂ := ClassicalPrestack.animatedPointsMap (adjointQuotientZero k H) ≫ η') hz a).trans
      (congrArg SSet.π₀.mk (fibre_point_ext ?_))
  refine (fst_app_pointsFamily _ _ R a).trans
    (Eq.trans ?_ (fst_app_pointsFamily _ η' R (originOver R)).symm)
  exact congrArg (η'.left.app (op ⦋0⦌)) (nerveMap_app_mk₀ (adjointQuotientZero k H).toFunctor _)

variable [Algebra.Smooth k H]

/-- **The corners of the square of `T ⊕ N` at the origin on the overlap.** -/
theorem squareCorners_overlap (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hη : SSet.IsUniversalMapTo IsDerivedStack η) (hη' : SSet.IsUniversalMapTo IsDerivedStack η')
    (hz : AreNaturallyEquivalentOver Q.obj.hom (η ≫ z).left
      (ClassicalPrestack.animatedPointsMap (adjointQuotientZero k H) ≫ η').left)
    (hloop : ∀ R : TrivialTorsors k H, IsInitialOver
      (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget BG.obj.left) ≫
        arrowSource BG.obj.left)
      ((torsorArrows η).app _ (universalPair R)))
    (hlZ : IsPostnikovLocal BG.obj)
    {Ψ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k}
    {hΨ : animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.reducedPiZero k = nerveMap Ψ}
    {ε : Ψ ≅ CommAlgCat.nilradicalReduction k}
    {c : Q.obj ⟶ mappingFibration
      (schemeDeRham (pullback (chartIncl k 0) (chartIncl k 1))).obj BG.obj}
    (hc' : AreNaturallyEquivalentOver BG.obj.hom (mappingFibration.uncurry (η' ≫ c)).left
      (chartConnection (Functor.whiskerRight ε.hom ((Scheme.schemePoints (CommRingCat.of k)).obj
        (pullback (chartIncl k 0) (chartIncl k 1))) ≫ overlapUnit k) hΨ ≫ η).left)
    (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
    [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] :
    SquareCorners (splitSquareZero k T N ((0 : ℕ) : ℤ)) c
      ((Over.homMk (sliceEnd (torsorVertex H η)) rfl :
        Over.mk (sliceEnd (torsorVertex H η) ≫ BG.obj.hom) ⟶ BG.obj) ≫ z) := by
  have := animatedAlgebras.quasicategory k
  have hBG : leftFibrations BG.obj.hom := BG.property
  have hQ : leftFibrations Q.obj.hom := Q.property
  have hM := mappingFibration.leftFibrations_hom
    (N := (schemeDeRham (pullback (chartIncl k 0) (chartIncl k 1))).obj) hBG
  have hk := isStronglyInitial_ofAlgebraFunctor_ground k
  have := (isSeparated_and_locallyOfFiniteType_overlap k).1
  have := (isSeparated_and_locallyOfFiniteType_overlap k).2
  have hP : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
      (Over.mk (sliceEnd (torsorVertex H η) ≫ BG.obj.hom)).hom :=
    rlp_slice_torsorVertex H η hBG hk
  obtain ⟨ψ, hψη, hψ⟩ := exists_torsorsMap_fibrewise hT hη hloop
  let cd := isReducedCoordinate_overlap k
  let π : Over.mk (sliceEnd (torsorVertex H η) ≫ BG.obj.hom) ⟶ BG.obj :=
    Over.homMk (sliceEnd (torsorVertex H η)) rfl
  have hps : ∀ A : CommAlgCat.{u} k,
      HigherCat.IsWeakEquivalence (pushedSections cd ε A hΨ BG.obj) := fun A ↦
    isWeakEquivalence_pushedSections cd ε A hΨ BG.obj hT hBG
      (isLocalAlong_pointsMap cd ε hΨ (mappingFibration.leftFibrations_hom hBG)
        ((isUniversalMapTo_restrictedPoints_schemeDeRham hT
          (pullback (chartIncl k 0) (chartIncl k 1))).2.2 _
            (mappingFibration.leftFibrations_hom hBG) trivial))
  -- the map at an algebra on the points with small vectors
  have main : ∀ {A : CommAlgCat.{u} k} {T : Type u} [CommRing T] [Algebra k T] (f : A →ₐ[k] T),
      (∀ x y, f x = 0 → f y = 0 → x * y = 0) →
      HigherCat.IsWeakEquivalence (restrictFull (overFibreMap c (discretePoint A))
        (HigherCat.app_mem_reached_comp
          (nerveMap (smallVectorsIncl H f) ≫ pointsFamily A (adjointActedFunctor k H) η')
          (overFibreMap c (discretePoint A)))) := fun {A T} _ _ f hf ↦
    isWeakEquivalence_restrictFull_universalFamily ε hΨ f η' hψ hψη c hc' (hps A) hf
      (isWeakEquivalence_liftFull_smallVectors hT hη hη' hloop f)
  -- the points from the trivial torsor are in the component of the origin
  have origin : ∀ (R : CommAlgCat.{u} k) (t : (pullback
      (Over.mk (sliceEnd (torsorVertex H η) ≫ BG.obj.hom)).hom
      (SSet.const (X := Δ[0]) (discretePoint R))) _⦋0⦌),
      SSet.π₀.mk ((pointsFamily R (adjointActedFunctor k H) η').app _
        (nerveEquiv.symm (originOver R))) =
      SSet.π₀.mk ((overFibreMap (π ≫ z) _).app _ t) := fun R t ↦ by
    obtain ⟨v, hv⟩ := app_mem_reached_slice_torsorVertex η hBG hk R t
    refine (π₀_mk_overFibreMap_origin hz R v).symm.trans ?_
    refine (congrArg (SSet.mapπ₀ (overFibreMap z _)) hv).trans
      ((SSet.mapπ₀_mk _ _).trans ?_)
    rw [InfinityCat.pathFibreProduct.overFibreMap_comp_eq]
    rfl
  refine squareCorners_splitSquareZero T N hQ hM hP
    (fun σ ↦ restricts_quotientComponents hT hη hη' hz hloop hlZ T N σ)
    ((isPostnikovLocal_chartSystems hT hBG hlZ).2.split T N 0) (fun R t ↦ ?_) fun t ↦ ?_
  · have := kanComplex_fibre_of_leftFibration hQ (discretePoint R)
    have := kanComplex_fibre_of_leftFibration hM (discretePoint R)
    have hid : ∀ x y : R, AlgHom.id k R x = 0 → AlgHom.id k R y = 0 → x * y = 0 :=
      fun x y hx _ ↦ by rw [show x = 0 from hx, zero_mul]
    have h := HigherCat.isWeakEquivalence_pathsMap_of_restrictFull
      (main (AlgHom.id k R) hid)
      (x := (overFibreMap (π ≫ z) _).app _ (SSet.yonedaEquiv t))
      ⟨nerveEquiv.symm ⟨originOver R, convMap_vectorForm_originOver _⟩,
        (congrArg SSet.π₀.mk (congrArg (pointsFamily R _ η' |>.app (op ⦋0⦌))
          (nerveMap_app_mk₀ (smallVectorsIncl H _) _))).trans (origin R (SSet.yonedaEquiv t))⟩
    rwa [← SSet.yonedaEquiv_comp, HigherCat.const_yonedaEquiv] at h
  · let A := CommAlgCat.of k (TrivSqZeroExt T N)
    let φ := splitProjection (k := k) T N
    have hs : Function.Surjective φ.hom := fun x ↦ ⟨TrivSqZeroExt.inl x, rfl⟩
    have hf : ∀ x y, φ.hom x = 0 → φ.hom y = 0 → x * y = 0 := fun x y hx hy ↦
      TrivSqZeroExt.ext ((congrArg (· * y.fst) hx).trans (zero_mul _))
        (by simp [TrivSqZeroExt.snd_mul, show x.fst = 0 from hx, show y.fst = 0 from hy])
    let g := nerveMap (smallVectorsIncl H φ.hom) ≫ pointsFamily A (adjointActedFunctor k H) η'
    let x₀ := (overFibreMap (π ≫ z) (discretePoint (CommAlgCat.of k T))).app (op ⦋0⦌) t
    have hg : ∀ a : SmallVectors H φ.hom,
        Transports (discreteClass φ) (g.app _ (nerveEquiv.symm a)) x₀ := fun a ↦ by
      refine Transports.congr hQ ?_ (congrArg SSet.π₀.mk (congrArg
        (pointsFamily A _ η' |>.app (op ⦋0⦌)) (nerveMap_app_mk₀ _ _).symm)) (origin _ t)
      exact transports_pointsFamily_origin φ a
    have hS : {x | Transports (discreteClass φ) x x₀} = reached g := by
      refine Set.ext fun x ↦ ⟨fun hx ↦ mem_reached_smallVectors_of_transports hT hη hη' hloop φ hs hf
        (hx.congr hQ rfl (origin _ t).symm), ?_⟩
      rintro ⟨v, hv⟩
      obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective v
      exact (hg a).congr hQ hv rfl
    have hT' : {y | Transports (discreteClass φ) y
        ((overFibreMap c (discretePoint (CommAlgCat.of k T))).app _ x₀)} =
        reached (g ≫ overFibreMap c _) := by
      refine Set.ext fun y ↦ ⟨fun hy ↦ ?_, ?_⟩
      · refine mem_reached_overlap_of_transports ε hΨ η' hψη c hc' hψ φ hs hf (hps A) ?_
        exact hy.congr hM rfl (congrArg (SSet.mapπ₀ (overFibreMap c _)) (origin _ t).symm)
      · rintro ⟨v, hv⟩
        obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective v
        exact ((hg a).map c).congr hM hv rfl
    have key : ∀ (S : Set _) (T' : Set _), S = reached g →
        T' = reached (g ≫ overFibreMap c (discretePoint A)) →
        ∀ h : ∀ x ∈ S, (overFibreMap c (discretePoint A)).app _ x ∈ T',
          HigherCat.IsWeakEquivalence
            (restrictFull (S := S) (T := T') (overFibreMap c (discretePoint A)) h) := by
      rintro _ _ rfl rfl h
      exact main φ.hom hf
    exact key _ _ hS hT' _

end LanglandsStatement.ProjectiveLine

end
