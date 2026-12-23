import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.ClassicalPointsEquivalence
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.ClassifyingArtin
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.QuotientFibre.Model
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.ReductiveLoops
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.EquivalenceTransfer
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.SchemeStackAtlas

/-!
# The quotient stack of a smooth scheme by a smooth affine group

A stack universal under the points of `[F/G]`, for `F` the points of a separated quasi-compact
smooth scheme and `G` a smooth affine group, fibres over the classifying stack with fibre the
stack of the scheme over the trivial torsor.  Hence it is an Artin stack, and the chart of the
scheme gives a smooth atlas by one discrete smooth algebra.

## Main results

* `LanglandsSpectral.isSmoothPoint_app_of_isAffineMorphismWith`: smooth points along smooth maps.
* `LanglandsSpectral.isArtinStack_quotientModel`: the theorem.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat AlgebraicGeometry
open InfinityCat.LeftLocalization InfinityCat.mappingFibration
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsSpectral

attribute [local instance] DivisionRing.toRatAlgebra

/-- A smooth point goes to a smooth point along a map that is affine with smooth base changes. -/
theorem isSmoothPoint_app_of_isAffineMorphismWith {k : Type u} [CommRing k]
    {P Y : DerivedGeometry.Prestack k} (G : P.points ⟶ Y.points) (hG : G ≫ Y.proj = P.proj)
    (hl : leftFibrations G)
    (hsm : IsAffineMorphismWith Y.proj {e | animatedAlgebras.IsSmooth e} G)
    {x : P.points _⦋0⦌} (hx : IsSmoothPoint P x) : IsSmoothPoint Y (G.app _ x) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory Y.points := quasicategory_of_leftFibrations Y.property
  have : Quasicategory P.points := quasicategory_of_leftFibrations P.property
  let σ := altSlice.forget (SSet.const x : Δ[0] ⟶ P.points)
  have hσ : leftFibrations σ := altSlice.leftFibrations_forget _
  have : Quasicategory (altSlice (SSet.const x : Δ[0] ⟶ P.points)) :=
    quasicategory_of_leftFibrations hσ
  obtain ⟨s, hs, hsx⟩ := exists_slice_vertex x
  obtain ⟨t, ht, htx⟩ := exists_slice_vertex (G.app _ x)
  refine IsAffineMorphismWith.of_isStronglyInitial isSmooth_δ_one
    animatedAlgebras.isSmooth_of_isInvertibleEdge Y.property
    (IsAffineMorphismWith.comp isSmooth_δ_one animatedAlgebras.isSmooth_of_isInvertibleEdge
      Y.property P.property hG hx hsm)
    (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hσ hl)
    (altSlice.leftFibrations_forget _) hs ht ?_
  exact htx.trans (congrArg (G.app _) hsx).symm

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]

omit [CharZero k] in
/-- The strict fibre over the arrows out of a point maps by an equivalence to the fibre product
with the affine of the point. -/
theorem exists_equivalence_pointFibreProduct {S W : Over (animatedAlgebras k)}
    (hS : leftFibrations S.hom)
    (φ : W ⟶ S) (hφ : leftFibrations φ.left) (v : S.left _⦋0⦌) :
    ∃ e : pullback φ.left (sliceEnd v) ⟶ (pointFibreProduct φ.left v : SSet.{u + 1}),
      InfinityCat.IsEquivalence e ∧
      e ≫ (pointFibreProduct φ.left v).ι ≫ CartesianMonoidalCategory.fst _ _ =
        pullback.fst _ _ := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory S.left := quasicategory_of_leftFibrations hS
  have : Quasicategory W.left := quasicategory_of_leftFibrations hφ
  let σ := sliceEnd v
  let τ := altSlice.forget (SSet.const v : Δ[0] ⟶ S.left)
  have hσ : leftFibrations σ := leftFibrations_sliceEnd v
  have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
  obtain ⟨s₀, hs₀, hs₀v⟩ := exists_slice_vertex v
  have hid := isStronglyInitial_identityArrow v
  obtain ⟨g, hg, hgv⟩ := leftFibrations.exists_map_of_isStronglyInitial hτ σ hid s₀
    (hs₀v.trans (sliceEnd_identityArrow v).symm)
  have hge : InfinityCat.IsEquivalence g := leftFibrations.isEquivalence_of_isStronglyInitial
    (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hσ hS)
    (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hτ hS) g
    (by rw [reassoc_of% hg]) hid (hgv.symm ▸ hs₀)
  let top : pullback φ.left σ ⟶ pullback φ.left τ :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ g)
      (by rw [Category.assoc, hg, pullback.condition])
  have sq : IsPullback top (pullback.snd φ.left σ) (pullback.snd φ.left τ) g := by
    refine IsPullback.of_right (h₁₂ := pullback.fst φ.left τ) (h₂₂ := τ) (v₁₃ := φ.left) ?_
      (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback φ.left τ)
    rw [pullback.lift_fst, hg]
    exact IsPullback.of_hasPullback φ.left σ
  have hsnd : leftFibrations (pullback.snd φ.left τ) :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) φ.left τ hφ
  have := quasicategory_of_leftFibrations hτ
  have := quasicategory_of_leftFibrations hsnd
  obtain ⟨-, -, G, -, hG⟩ := id hge
  have htop := ((leftFibrations.isCoCartesianFibration hsnd).exists_isEquivalence_lift_of_isPullback
    sq hge hG.symm).1
  let i := (isPullback_fibreProduct φ.left τ).isoPullback
  have : Quasicategory (DerivedGeometry.fibreProduct φ.left τ : SSet.{u + 1}) :=
    quasicategory_of_leftFibrations (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
      (leftFibrations_of_trivialFibrations (trivialFibrations_of_isIso i.hom)) hsnd)
  refine ⟨top ≫ i.inv, htop.comp (isEquivalence_of_isIso_map i.inv), ?_⟩
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (top ≫ ·) (IsPullback.isoPullback_inv_fst _)).trans ?_
  exact pullback.lift_fst _ _ _

variable [Algebra.Smooth k H] {A : ActedFunctor (affineGroupFunctor k H)}
  {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} [AlgebraicGeometry.IsSeparated X.hom]
  [CompactSpace X.left] [AlgebraicGeometry.Smooth X.hom]

/-- A fibred model of the quotient stack is an Artin stack with one smooth chart. -/
theorem isArtinStack_quotientModel (α : A.space ≅ (Scheme.schemePoints (CommRingCat.of k)).obj X)
    {BG W : DerivedGeometry.Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
    (hη : IsClassifyingStack k H η) {η' : (ClassicalPrestack.quotient A).animatedPoints ⟶ W.obj}
    (hη' : IsUniversalMapTo IsDerivedStack η') (φ : W.obj ⟶ BG.obj) (hφ : leftFibrations φ.left)
    (hfac : η'.left ≫ φ.left = nerveMap A.torsorFunctor ≫ η.left) :
    IsArtinStack W ∧ ∃ x : DiscretePoint W.proj, Algebra.Smooth k x.R ∧
      IsSmoothAtlas W fun _ : PUnit.{u + 2} => x.pt := by
  have hT := isEquivalence_toAnimated (k := k)
  have := animatedAlgebras.quasicategory k
  have : Quasicategory BG.obj.left := quasicategory_of_leftFibrations BG.property
  have : Quasicategory W.obj.left := quasicategory_of_leftFibrations W.property
  let v := torsorVertex H η
  let σ := sliceEnd v
  have hσ : leftFibrations σ := leftFibrations_sliceEnd v
  have hfst : leftFibrations (pullback.fst φ.left σ) :=
    MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) φ.left σ hσ
  have hsnd : leftFibrations (pullback.snd φ.left σ) :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) φ.left σ hφ
  let P : DerivedGeometry.Prestack k :=
    ⟨Over.mk (pullback.snd φ.left σ ≫ σ ≫ BG.obj.hom),
      MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hsnd
        (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hσ BG.property)⟩
  have hPW : pullback.fst φ.left σ ≫ W.proj = P.proj := by
    change pullback.fst φ.left σ ≫ W.obj.hom = _
    rw [← Over.w φ, pullback.condition_assoc]
    rfl
  have : Quasicategory P.obj.left := quasicategory_of_leftFibrations P.property
  -- the stack of the scheme
  have huniv := isUniversalMapTo_quotientFibreMap η φ hfac hη.2.1 hη' hφ
    (isStronglyInitial_ofAlgebraFunctor_ground k)
    (fun V hV => isDerivedStack_relativeMaps_torsorVertex hT η hη.2.1 V hV)
    (fun R => isInitialOver_torsorArrows_of_finiteType hη R)
  let ψ : (schemeOrdinaryPoints k).obj X ⟶ (ClassicalPrestack.ofFunctor A.space).animatedPoints :=
    ClassicalPrestack.animatedPointsMap (ClassicalPrestack.ofFunctorMap α.inv)
  have : IsIso ψ := ⟨ClassicalPrestack.animatedPointsMap (ClassicalPrestack.ofFunctorMap α.hom),
    by
      change ClassicalPrestack.animatedPointsMap (ClassicalPrestack.ofFunctorMap
        (α.inv ≫ α.hom)) = _
      rw [α.inv_hom_id]; rfl,
    by
      change ClassicalPrestack.animatedPointsMap (ClassicalPrestack.ofFunctorMap
        (α.hom ≫ α.inv)) = _
      rw [α.hom_inv_id]; rfl⟩
  let ηP : (schemeOrdinaryPoints k).obj X ⟶ P.obj := ψ ≫ quotientFibreMap η η' φ hfac
  have hηP : IsUniversalMapTo IsDerivedStack ηP :=
    ⟨huniv.1, huniv.2.1, fun V hV hPV =>
      (isLocalAlong_of_isIso hV ψ).comp (huniv.2.2 V hV hPV)⟩
  have hcl := isEquivalence_schemeOnClassicalPoints hT ηP hηP
  obtain ⟨x, hxR, hx⟩ := exists_discrete_isSmoothAtlas_schemeStack hηP hcl
  -- the trivial torsor is smooth and surjective
  have hσs : IsAffineMorphismWith BG.proj {e | animatedAlgebras.IsSmooth e} σ := by
    obtain ⟨s₀, hs₀, hs₀v⟩ := exists_slice_vertex v
    exact IsAffineMorphismWith.of_isStronglyInitial isSmooth_δ_one
      animatedAlgebras.isSmooth_of_isInvertibleEdge BG.property
      (isSmoothPoint_trivialTorsor hη) (altSlice.leftFibrations_forget _) hσ hs₀
      (isStronglyInitial_identityArrow v) ((sliceEnd_identityArrow v).trans hs₀v.symm)
  have : Quasicategory (slice v) := quasicategory_of_leftFibrations hσ
  have : Quasicategory (pullback φ.left σ) := quasicategory_of_leftFibrations hsnd
  have hfs : IsAffineMorphismWith W.proj {e | animatedAlgebras.IsSmooth e}
      (pullback.fst φ.left σ) :=
    IsAffineMorphismWith.of_isPullback isSmooth_δ_one animatedAlgebras.isSmooth_of_isInvertibleEdge
      BG.property (Over.w φ) hσs (IsPullback.of_hasPullback φ.left σ).flip hφ
  have hatlas : IsSmoothAtlas W fun _ : PUnit.{u + 2} => (pullback.fst φ.left σ).app _ x.pt := by
    refine ⟨fun _ => isSmoothPoint_app_of_isAffineMorphismWith (P := P) _ hPW hfst hfs (hx.1 ⟨⟩),
      isJointlySurjective_app (animatedAlgebras.piZero k) (pullback.fst φ.left σ) hPW hx.2
        fun y Q => ?_⟩
    obtain ⟨b, e, he, ⟨d⟩⟩ :=
      exists_covering_edge_trivialTorsor hT hη (φ.left.app _ y)
    obtain ⟨g, hg₁, hg₂⟩ := SSet.leftFibrations.exists_lift_edge hφ y e.edge e.src_eq
    let y' := W.obj.left.δ 0 g
    have hy' : φ.left.app _ y' = b :=
      (SSet.δ_naturality_apply φ.left 0 g).trans ((congrArg _ hg₂).trans e.tgt_eq)
    obtain ⟨a, _, ha, -⟩ := SSet.leftFibrations.exists_edge_lift (q := σ) hσ (identityArrow v)
      (d.ofEq (sliceEnd_identityArrow v).symm rfl)
    obtain ⟨z, hz₁, -⟩ := LeftClass.exists_pullback_vertex (f := φ.left) (g := σ) y' a
      (hy'.trans ha.symm)
    let g' : SSet.Edge y ((pullback.fst φ.left σ).app _ z) := SSet.Edge.mk g hg₁ hz₁.symm
    refine ⟨z, g', ?_⟩
    have hgW : W.proj.app _ g = BG.obj.hom.app _ e.edge := by
      change W.obj.hom.app _ g = _
      rw [← Over.w φ]
      exact congrArg (BG.obj.hom.app _) hg₂
    have hff : (animatedAlgebras.piZeroMap (W.proj.app _ g)).FaithfullyFlat := by
      rw [hgW]
      exact he.2.2
    have h := ((animatedAlgebras.homEquiv_map_piZero_iff (P := fun f => f.FaithfullyFlat)
      RingHom.FaithfullyFlat.respectsIso (g'.map W.proj)).2 hff)
    exact ((RingHom.FaithfullyFlat.iff_flat_and_comap_surjective).1 h).2 Q
  -- the diagonal is affine, the quotient being that of a stack with affine diagonal
  obtain ⟨E, hE, hEfst⟩ := exists_equivalence_pointFibreProduct BG.property φ hφ v
  let F : DerivedGeometry.Prestack k :=
    ⟨basePointFibre φ v, UnitLocusQuotient.leftFibrations_fibre _ _⟩
  have hdiag : HasAffineDiagonal W.proj := by
    have hF : HasAffineDiagonal F.proj :=
      (HasAffineDiagonal.iff_of_isEquivalence P.property F.property (by
        change E ≫ (pointFibreProduct φ.left v).ι ≫ CartesianMonoidalCategory.fst _ _ ≫
          W.obj.hom = _
        rw [← Category.assoc _ _ W.obj.hom, ← Category.assoc E, hEfst]
        exact hPW) hE).1 (hasAffineDiagonal_of_schemeOnClassicalPoints hηP hcl)
    have : Quasicategory F.obj.left := quasicategory_of_leftFibrations F.property
    have hq : IsQuotientStack k H (ObjectProperty.homMk (basePointFibre.fst φ v) : F ⟶ W) :=
      ⟨hη'.2.1, BG, η, φ, 𝟙 _, hη, isEquivalence_of_isIso_map (𝟙 _), Category.id_comp _⟩
    exact hq.hasAffineDiagonal
      (fun _ _ h => isAffineMorphism_forget_trivialTorsor' h)
      (fun p r => AffineDescent.exists_isStronglyInitial_of_etale hT p r) hF
  exact ⟨⟨hη'.2.1, hdiag, _, inferInstance, _, hatlas⟩,
    x.map (pullback.fst φ.left σ) hPW, hxR, hatlas⟩

end LanglandsSpectral

end
