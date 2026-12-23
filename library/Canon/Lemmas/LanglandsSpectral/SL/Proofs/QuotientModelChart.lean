import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.ProductSmoothPoints
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.QuotientStackAtlas
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.QuotientChartPoint
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.QuotientModelClasses
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.UnitLocusScheme

/-!
# The chart of a quotient of a unit locus is smooth

In the stack of a scheme the point over a product of affine opens is smooth, and the projection
from the fibre over the trivial torsor to a model of the quotient stack is affine and smooth.  So
the chart of the quotient of a unit locus with smooth localisations is a smooth point, and its
self-intersection is the affine of an ordinary algebra.

## Main results

* `LanglandsSpectral.isSmoothPoint_of_openImmersions`: products of affine opens.
* `LanglandsSpectral.isSmoothPoint_unitLocusChart`: the chart is a smooth point.
* `LanglandsSpectral.exists_discretePoint_relation`: self-intersections of discrete smooth points.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat AlgebraicGeometry
open InfinityCat.LeftLocalization InfinityCat.mappingFibration
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsSpectral

attribute [local instance] DivisionRing.toRatAlgebra

section Scheme

variable {k : Type u} [Field k] [CharZero k] {W : DerivedGeometry.Prestack k}
  {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} [AlgebraicGeometry.IsSeparated X.hom]
  [CompactSpace X.left] {η : (schemeOrdinaryPoints k).obj X ⟶ W.obj}

/-- **The point over a product of affine opens is a smooth point** of the stack of a scheme. -/
theorem isSmoothPoint_of_openImmersions (hη : IsUniversalMapTo IsDerivedStack η)
    (hcl : InfinityCat.IsEquivalence (schemeOnClassicalPoints η)) {n : ℕ}
    {R : CommAlgCat.{u} k} {B : Fin n → CommAlgCat.{u} k} (π : ∀ i, R ⟶ B i)
    (hbij : Function.Bijective fun (a : R) i => (π i).hom a)
    (g : ((Scheme.schemePoints (CommRingCat.of k)).obj X).obj R)
    (j : ∀ i, (algSpec (CommRingCat.of k)).obj (op (B i)) ⟶ X)
    (hj : ∀ i, IsOpenImmersion (j i).left)
    (hg : ∀ i, ((Scheme.schemePoints (CommRingCat.of k)).obj X).map (π i) g = j i) :
    IsSmoothPoint W (η.left.app (op ⦋0⦌) (nerveEquiv.symm
      (((Scheme.schemePoints (CommRingCat.of k)).obj X).elementsMk R g))) := by
  have hT := isEquivalence_toAnimated (k := k)
  have := W.quasicategory_points
  have hdiag := Prestack.hasAffineDiagonal_of_schemeOnClassicalPoints hη hcl
  let F := (Scheme.schemePoints (CommRingCat.of k)).obj X
  have hover : ∀ t : F.Elements,
      W.proj.app _ (η.left.app (op ⦋0⦌) (nerveEquiv.symm t)) = discreteVertex t.1 := fun t =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) _).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌))
        (ComposableArrows.ext₀ rfl))
  let y : DiscretePoint W.proj := ⟨_, R, hover (F.elementsMk R g)⟩
  let x : Fin n → DiscretePoint W.proj := fun i => ⟨_, B i, hover (F.elementsMk (B i) (j i))⟩
  let e : ∀ i, SSet.Edge y.pt (x i).pt := fun i => (nerve.edgeMk
    (CategoryOfElements.homMk (F.elementsMk R g) (F.elementsMk (B i) (j i)) (π i) (hg i))).map
      η.left
  have he : ∀ i, DiscretePoint.hom (e i) = π i := fun i => DiscretePoint.hom_eq_of_edge <| by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋1⦌)) _).trans ?_
    exact congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl rfl)
  have hy : Function.Bijective fun (a : y.R) i => (DiscretePoint.hom (e i)).hom a := by
    simp only [he]
    exact hbij
  obtain ⟨s, c, hs, hc, hst⟩ := exists_pointFunction_schemeOnClassicalPoints η hcl
  refine DiscretePoint.isSmoothPoint_product e hy hT hdiag fun i => ?_
  have := hj i
  obtain ⟨hmem, hinit⟩ := isStronglyInitial_image_of_isOpenImmersion hη c hs hc hst (j i)
  exact Prestack.isSmoothPoint_of_isAffineOpenPoint hT hdiag
    ⟨_, isZariskiOpen_pointLocus hs (j i).left.opensRange, hmem, hinit⟩

end Scheme

/-- **The self-intersection of a smooth point over a discrete algebra is the affine of an ordinary
algebra.** -/
theorem exists_discretePoint_relation {k : Type u} [CommRing k] {W : DerivedGeometry.Prestack k}
    (x : DiscretePoint W.proj) (hx : IsSmoothPoint W x.pt) :
    ∃ q : DiscretePoint (pullback.fst
        (altSlice.forget (SSet.const x.pt : Δ[0] ⟶ W.obj.left))
        (altSlice.forget (SSet.const x.pt : Δ[0] ⟶ W.obj.left)) ≫
      altSlice.forget (SSet.const x.pt : Δ[0] ⟶ W.obj.left) ≫ W.obj.hom),
      IsStronglyInitial q.pt := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory W.obj.left := quasicategory_of_leftFibrations W.property
  let σ := altSlice.forget (SSet.const x.pt : Δ[0] ⟶ W.obj.left)
  have hσ : leftFibrations σ := altSlice.leftFibrations_forget _
  have hp : leftFibrations (pullback.fst σ σ ≫ σ ≫ W.obj.hom) :=
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) σ σ hσ)
      (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hσ W.property)
  obtain ⟨c, hc, hs⟩ := hx.exists_initial x.pt
  let i := (isPullback_fibreProduct σ σ).isoPullback
  let z := i.hom.app (op ⦋0⦌) c
  have hz : IsStronglyInitial z := (isStronglyInitial_app_iff_of_isIso i.hom c).2 hc
  have hend : σ.app _ ((pullback.fst σ σ).app _ z) = σ.app _ c.1.2 :=
    (congrArg (σ.app _) (ConcreteCategory.congr_hom (NatTrans.congr_app
      (IsPullback.isoPullback_hom_fst (isPullback_fibreProduct σ σ)) (op ⦋0⦌)) c)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (isPullback_fibreProduct σ σ).w (op ⦋0⦌)) c)
  have htr : animatedAlgebras.IsTruncated 0
      ((pullback.fst σ σ ≫ σ ≫ W.obj.hom).app _ z) :=
    isTruncated_of_isFlat (((slicePointEdge c.1.2).map W.proj).ofEq x.over
      (congrArg (W.obj.hom.app _) hend.symm)) hs.1 (isTruncated_discreteVertex x.R)
  obtain ⟨q, e, he⟩ := exists_discretePoint_of_isTruncated hp z htr
  have : Quasicategory (pullback σ σ : SSet.{u + 1}) := quasicategory_of_leftFibrations hp
  obtain ⟨I⟩ := IsInvertibleEdge.nonempty_invStruct he
  exact ⟨q, hz.of_invStruct I⟩

section Quotient

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] {A : ActedFunctor (affineGroupFunctor k H)}
  {A₀ : CommAlgCat.{u} k} {ι : Type u} [Finite ι] (f : ι → A₀)
  (hf : ∀ i, Algebra.Smooth k (Localization.Away (f i)))
  (e : ∀ R : CommAlgCat.{u} k,
    A.space.obj R ≃ {x : A₀ ⟶ R // Ideal.span (Set.range fun i => x.hom (f i)) = ⊤})
  (he : ∀ {R S : CommAlgCat.{u} k} (g : R ⟶ S) (x : A.space.obj R),
    (e S (A.space.map g x)).1 = (e R x).1 ≫ g)
  {BG W : DerivedGeometry.Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  (hη : IsClassifyingStack k H η) {η' : (ClassicalPrestack.quotient A).animatedPoints ⟶ W.obj}
  (hη' : IsUniversalMapTo IsDerivedStack η') (φ : W.obj ⟶ BG.obj) (hφ : leftFibrations φ.left)
  (hfac : η'.left ≫ φ.left = nerveMap A.torsorFunctor ≫ η.left)

include hf he hη hη' hφ hfac in
/-- **The chart of the quotient of a unit locus is a smooth point.** -/
theorem isSmoothPoint_unitLocusChart :
    IsSmoothPoint W
      (imagePoint (P := ClassicalPrestack.quotient A) η' (unitLocusChart f e)) := by
  have hT := isEquivalence_toAnimated (k := k)
  have := animatedAlgebras.quasicategory k
  have : Quasicategory BG.obj.left := quasicategory_of_leftFibrations BG.property
  have : Quasicategory W.obj.left := quasicategory_of_leftFibrations W.property
  obtain ⟨X, hsep, -, hqa, eX, heX, hopen⟩ := exists_scheme_unitLocus A₀ f hf
  have : CompactSpace X.left := hqa.1
  let α := unitLocusPointsIso f e he eX heX
  let v := torsorVertex H η
  let σ := sliceEnd v
  let P := modelFibre η φ hφ
  let ηP := schemeFibreMap η φ hfac hφ α
  have hηP := isUniversalMapTo_schemeFibreMap η φ hfac hφ α hη hη'
  have hcl := isEquivalence_schemeOnClassicalPoints hT ηP hηP
  -- the point of the scheme over the product
  obtain ⟨n, ⟨εn⟩⟩ := Finite.exists_equiv_fin ι
  let π : ∀ i, unitLocusProduct f ⟶ CommAlgCat.of k (Localization.Away (f i)) := fun i =>
    CommAlgCat.ofHom (Pi.evalAlgHom k (fun i => Localization.Away (f i)) i)
  have hloc : ∀ i, Ideal.span (Set.range fun l => (unitLocusMap f ≫ π i).hom (f l)) = ⊤ := fun i =>
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩)
      (IsLocalization.Away.algebraMap_isUnit (f i))
  let g := (eX (unitLocusProduct f)).symm ⟨unitLocusMap f, span_unitLocusMap f⟩
  have hP : IsSmoothPoint P (ηP.left.app (op ⦋0⦌) (nerveEquiv.symm
      (((Scheme.schemePoints (CommRingCat.of k)).obj X).elementsMk _ g))) := by
    refine isSmoothPoint_of_openImmersions hηP hcl (fun l => π (εn.symm l)) ?_ g
      (fun l => (eX _).symm ⟨unitLocusMap f ≫ π (εn.symm l), hloc _⟩) (fun l => hopen _ _ ?_)
      fun l => ?_
    · exact (Equiv.piCongrLeft' (fun i => Localization.Away (f i)) εn).bijective
    · exact IsOpenImmersion.of_isLocalization (f (εn.symm l))
    · refine (eX _).injective (Subtype.ext ?_)
      rw [heX, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  -- the projection to the quotient is affine and smooth
  have hσ : leftFibrations σ := leftFibrations_sliceEnd v
  have hσs : IsAffineMorphismWith BG.proj {e | animatedAlgebras.IsSmooth e} σ := by
    obtain ⟨s₀, hs₀, hs₀v⟩ := exists_slice_vertex v
    exact IsAffineMorphismWith.of_isStronglyInitial isSmooth_δ_one
      animatedAlgebras.isSmooth_of_isInvertibleEdge BG.property
      (isSmoothPoint_trivialTorsor hη) (altSlice.leftFibrations_forget _) hσ hs₀
      (isStronglyInitial_identityArrow v) ((sliceEnd_identityArrow v).trans hs₀v.symm)
  have : Quasicategory (slice v) := quasicategory_of_leftFibrations hσ
  have : Quasicategory (pullback φ.left σ) := quasicategory_of_leftFibrations P.property
  have hfs : IsAffineMorphismWith W.proj {e | animatedAlgebras.IsSmooth e}
      (pullback.fst φ.left σ) :=
    IsAffineMorphismWith.of_isPullback isSmooth_δ_one animatedAlgebras.isSmooth_of_isInvertibleEdge
      BG.property (Over.w φ) hσs (IsPullback.of_hasPullback φ.left σ).flip hφ
  have hPW : pullback.fst φ.left σ ≫ W.proj = P.proj := by
    change pullback.fst φ.left σ ≫ W.obj.hom = _
    rw [← Over.w φ, pullback.condition_assoc]
    rfl
  have key := isSmoothPoint_app_of_isAffineMorphismWith (P := P) _ hPW
    (MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) φ.left σ hσ) hfs hP
  refine (congrArg (IsSmoothPoint W) ?_).mp key
  have h : ηP.left ≫ pullback.fst φ.left σ =
      nerveMap (CategoryOfElements.map α.inv) ≫ nerveMap A.atlasFunctor ≫ η'.left :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) _).trans ?_
  refine congrArg (η'.left.app (op ⦋0⦌)) (ComposableArrows.ext₀ ?_)
  change A.atlasFunctor.obj ((CategoryOfElements.map α.inv).obj _) =
    (⟨unitLocusProduct f, (e _).symm ⟨unitLocusMap f, span_unitLocusMap f⟩⟩ : A.QuotientPoint)
  exact congrArg (fun t => (⟨unitLocusProduct f, t⟩ : A.QuotientPoint))
    (congrArg (e _).symm ((eX _).apply_symm_apply _))

end Quotient

end LanglandsSpectral

end
