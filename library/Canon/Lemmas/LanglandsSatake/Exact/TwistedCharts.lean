import Canon.Lemmas.LanglandsSatake.Convolution.LiftLocalZero
import Canon.Lemmas.LanglandsSatake.Convolution.PairImage
import Canon.Lemmas.LanglandsSatake.Exact.ConvolutionSatake
import Canon.Lemmas.LanglandsSatake.Exact.TwistedChartGeometry
import Canon.Lemmas.LanglandsSatake.Exact.TwistedPointPairs

/-!
# The charts of a twisted exterior product

For a module `A` of level `N` on the lattices of level `M + N` and a module `B` of level `M`
invariant under the jets, the module `L A ⊠ B` on pairs of a graph and a lattice has, over the map
to pairs of lattices, the charts of `A ⊠ B`: where the first lattice is that of a loop of level `N`
the locus of graphs is a slice times the jets, moved by the shear, and elsewhere the module
vanishes.

## Main results

* `LanglandsSatake.hasTwistedCharts_externalProduct`
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison DerivedCategory LanglandsStatement

open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)

open scoped TensorProduct

namespace LanglandsSatake

attribute [local instance] MatrixRealisation.smooth_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) {M N : ℕ}

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P₀ : HopfAlgebra.BorelTorus k H X)
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (M + N) k))}
  {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient M k))}
  (hA : IsHolonomicDModule A)
  (hA₀ : IsZeroOn A ⟨(closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))ᶜ,
    isClosed_closure.isOpen_compl⟩)
  (hB : IsHolonomicDModule B)
  (hinv : IsInvariantAlong (ρ.ambientAction M)
    (ρ.ambientProjection M (JetAlgebra k H (2 * M))) B)

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- A direct image of a module, read on the spaces beneath smooth varieties. -/
theorem nonempty_directImage_single_congr {Z S₀ T₀ X₀ : SmoothVariety k}
    {S₁ T₁ X₁ : Over (Spec (CommRingCat.of k))} (hS : S₀.obj = S₁) (hT : T₀.obj = T₁)
    (hX : X₀.obj = X₁) {U U' : Z.obj.left.Opens} (hU : U = U') {γ : S₀ ⟶ restrictOpen Z U}
    {γ' : S₀ ⟶ restrictOpen Z U'} (hγ : HEq γ γ') {h : S₀ ⟶ T₀} {h₁ : S₁ ⟶ T₁} (hh : HEq h.hom h₁)
    {j : T₀ ⟶ X₀} {j₁ : T₁ ⟶ X₁} (hj : HEq j.hom j₁)
    {N : SheafOfModules.{u} (differentialOperatorSheaf X₀.obj)}
    {N₁ : SheafOfModules.{u} (differentialOperatorSheaf X₁)} (hN : HEq N N₁)
    {E₀ : SheafOfModules.{u} (differentialOperatorSheaf Z.obj)}
    {M : SheafOfModules.{u} (differentialOperatorSheaf S₀.obj)}
    {M₁ : SheafOfModules.{u} (differentialOperatorSheaf S₁)} (hM : HEq M M₁)
    (e : (shriekPullback (openInclusion Z U).hom).obj ((singleFunctor _ 0).obj E₀) ≅
      (directImage γ.hom).obj ((singleFunctor _ 0).obj M))
    (g : M₁ ≅ (transferBimodule h₁).sheafTensorOnSheaves.obj
      ((transferBimodule j₁).sheafTensorOnSheaves.obj N₁)) :
    Nonempty ((shriekPullback (openInclusion Z U').hom).obj ((singleFunctor _ 0).obj E₀) ≅
      (directImage γ'.hom).obj ((singleFunctor _ 0).obj
      ((transferBimodule h.hom).sheafTensorOnSheaves.obj
        ((transferBimodule j.hom).sheafTensorOnSheaves.obj N)))) := by
  subst hS hT hX hU; cases hγ; cases hh; cases hj; cases hN; cases hM
  exact ⟨e ≪≫ (directImage γ.hom).mapIso ((singleFunctor _ 0).mapIso g)⟩

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- A direct image of an inverse image, read on the spaces beneath smooth varieties. -/
private theorem nonempty_directImage_transferPullback_congr {Z S₀ T₀ X₀ : SmoothVariety k}
    {S₁ T₁ X₁ : Over (Spec (CommRingCat.of k))} (hS : S₀.obj = S₁) (hT : T₀.obj = T₁)
    (hX : X₀.obj = X₁) {U U' : Z.obj.left.Opens} (hU : U = U') {γ : S₀ ⟶ restrictOpen Z U}
    {γ' : S₀ ⟶ restrictOpen Z U'} (hγ : HEq γ γ') {h : S₀ ⟶ T₀} {h₁ : S₁ ⟶ T₁} (hh : HEq h.hom h₁)
    {j : T₀ ⟶ X₀} {j₁ : T₁ ⟶ X₁} (hj : HEq j.hom j₁)
    {N : SheafOfModules.{u} (differentialOperatorSheaf X₀.obj)}
    {N₁ : SheafOfModules.{u} (differentialOperatorSheaf X₁)} (hN : HEq N N₁)
    {E₀ : SheafOfModules.{u} (differentialOperatorSheaf Z.obj)} {p : S₀.obj ⟶ X₁} {p₁ : S₁ ⟶ X₁}
    (hp : HEq p p₁)
    (e : (shriekPullback (openInclusion Z U).hom).obj ((singleFunctor _ 0).obj E₀) ≅
      (directImage γ.hom).obj ((singleFunctor _ 0).obj (transferPullback p N₁)))
    (g : transferPullback p₁ N₁ ≅ (transferBimodule h₁).sheafTensorOnSheaves.obj
      ((transferBimodule j₁).sheafTensorOnSheaves.obj N₁)) :
    Nonempty ((shriekPullback (openInclusion Z U').hom).obj ((singleFunctor _ 0).obj E₀) ≅
      (directImage γ'.hom).obj ((singleFunctor _ 0).obj
      ((transferBimodule h.hom).sheafTensorOnSheaves.obj
        ((transferBimodule j.hom).sheafTensorOnSheaves.obj N)))) := by
  subst hS hT hX hU; cases hγ; cases hh; cases hj; cases hN; cases hp
  exact ⟨e ≪≫ (directImage γ.hom).mapIso ((singleFunctor _ 0).mapIso g)⟩

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))] in
/-- Holonomic modules are quasi-coherent. -/
private theorem isQuasicoherent {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom]
    {E : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hE : IsHolonomicDModule E) :
    isQuasicoherentDModule Y E :=
  hE.isQuasicoherent

include hG P₀ I hA hA₀ hB hinv in
/-- **The twisted exterior product has the charts of the exterior product.** -/
theorem hasTwistedCharts_externalProduct [Algebra.Smooth k (JetAlgebra k H (2 * M))] :
    HasTwistedCharts (X := ambientPair ρ (M + N) M) (T := ambientPair ρ (M + N) (M + N))
      (pairVarietyHom ρ M (M + N))
      ⟨affineJetScheme k H (2 * M), smoothSeparated_baseOver (JetAlgebra k H (2 * M))⟩
      (jetsDimension k H (2 * M))
      (((externalProduct _ _).obj ((graphLift ρ M (M + N)).obj A)).obj B)
      (((externalProduct _ _).obj A).obj B) (IsTwistedPoint ρ) := by
  intro x
  have : Algebra.Smooth k H := hG.1
  let C := closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g})
  have := smooth_graphAmbient ρ M (M + N)
  by_cases hx : (prod.fst : ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k ⟶ _).left
      (pointImage x) ∈ C
  · obtain ⟨R, _, _, _, _, D, u, _, hxu, hq, ⟨hsub, hclosed⟩, hlocus, hd, hj, hz⟩ :=
      exists_twistedChartGeometry ρ hG P₀ M N x hx
    obtain ⟨γ, ι, hγ, hι, hγ', hι', hcomm⟩ := D.exists_jetSliceGeometry u hq hsub hclosed
    obtain ⟨x', hx'⟩ := exists_lift_openInclusion (X := latticePairs ρ (M + N)) x hxu
    let S₁ := parameterSpace (k := k) (R ⊗[k] JetAlgebra k H (2 * M))
    have hS₁ : smoothSeparated k S₁ := smoothSeparated_baseOver (R ⊗[k] JetAlgebra k H (2 * M))
    let V : (graphAmbient ρ M (M + N)).left.Opens :=
      (graphLattice ρ M (M + N)).left ⁻¹ᵁ u.left.opensRange
    have : IsClosedImmersion (IsOpenImmersion.lift V.ι D.jetPointHom.left hsub) := hclosed
    -- the lattice on the slice
    have : SmoothOfRelativeDimension (jetsDimension k H (2 * M))
        (D.jetPointHom ≫ graphLattice ρ M (M + N)).left := by
      rw [Over.comp_left, hq]
      have := smoothOfRelativeDimension_isStableUnderBaseChange.{u}
        (n := jetsDimension k H (2 * M))
      have h : SmoothOfRelativeDimension (jetsDimension k H (2 * M))
          (Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[k] JetAlgebra k H (2 * M))))) :=
        MorphismProperty.of_isPullback (isPullback_SpecMap_of_isPushout _ _ _ _
          (CommRingCat.isPushout_tensorProduct k R (JetAlgebra k H (2 * M)))).flip
          (smoothOfRelativeDimension_jets hG (2 * M))
      exact (Nat.add_zero (jetsDimension k H (2 * M))) ▸ inferInstanceAs
        (SmoothOfRelativeDimension (jetsDimension k H (2 * M) + 0)
          (Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[k] JetAlgebra k H (2 * M)))) ≫ u.left))
    have hLA := isHolonomicDModule_graphLift ρ (a := M) hA
    have hrange : ∀ y ∈ V, y ∈ graphLocus ρ M (M + N) → y ∈ Set.range D.jetPointHom.left :=
      fun y hy hyE =>
        (hlocus.subset ⟨(coe_graphLocus ρ M N).subset hyE, hy⟩).imp fun _ h => h.2
    have hover : ∀ s, D.jetPointHom.left s ∉ graphLocus ρ M (M + N) →
        (graphLattice ρ M (M + N)).left (D.jetPointHom.left s) ∈
          (⟨Cᶜ, isClosed_closure.isOpen_compl⟩ : (ρ.latticeAmbient (M + N) k).left.Opens) := by
      intro s hs hsC
      refine hs ((coe_graphLocus ρ M N).ge (hlocus.ge ⟨s, ?_, rfl⟩).1)
      refine (congrArg (· ∈ C) ?_).mp hsC
      exact (Scheme.Hom.comp_apply _ _ _).symm.trans
        ((congrArg (fun f : Spec _ ⟶ _ => f s) hq).trans (Scheme.Hom.comp_apply _ _ _))
    have := (familyVariety ρ (R ⊗[k] JetAlgebra k H (2 * M)) M).property.1
    have := (familyVariety ρ (R ⊗[k] JetAlgebra k H (2 * M)) M).property.2.2
    have := (ambientPair ρ (M + N) M).property.1
    have := (graphPairs ρ M (M + N)).property.1
    have : IsClosedImmersion (toSchemeHom γ) := hγ
    obtain ⟨e'⟩ := nonempty_pull_externalProduct_iso_chart I ρ hS₁ D.jetPointHom V hsub hA hLA _ hA₀
      hrange hover hB _ (by exact preimage_pairBase ρ u) γ hγ'
    -- invariance in the second factor
    have hid : IsInvariantAlong (𝟙 (ρ.latticeAmbient (M + N) k))
        (𝟙 (ρ.latticeAmbient (M + N) k)) A :=
      isInvariantAlong_of_nonempty_iso _ _ (isQuasicoherent hA) ⟨Iso.refl _⟩
    have := ρ.smooth_latticeAmbient_jets M
    have hN₀ : IsHolonomicDModule (((externalProduct _ _).obj A).obj B) :=
      isHolonomicDModule_externalProduct (ambientPair ρ (M + N) M).property.1 hA hB
    obtain ⟨g⟩ := nonempty_transferPullback_jetPoint_iso ρ D u hq (isQuasicoherent hN₀)
      (exists_jetSliceMatrix_mul_eq_one M R) (isInvariantAlong_externalProduct _ _ _ _
        (isQuasicoherent hA) (isQuasicoherent hB) (isQuasicoherent hN₀) hid hinv)
    let h : familyVariety ρ (R ⊗[k] JetAlgebra k H (2 * M)) M ⟶ familyVariety ρ R M :=
      ObjectProperty.homMk
      (familyMap ρ M (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] JetAlgebra k H (2 * M))
        (fun j => jetSliceMatrix ρ M j R) (exists_jetSliceMatrix_mul_eq_one M R))
    let j : familyVariety ρ R M ⟶ ambientPair ρ (M + N) M :=
      ObjectProperty.homMk (pairInclusion ρ u)
    let q : familyVariety ρ (R ⊗[k] JetAlgebra k H (2 * M)) M ⟶
        ⟨affineJetScheme k H (2 * M), smoothSeparated_baseOver (JetAlgebra k H (2 * M))⟩ :=
      ObjectProperty.homMk (Over.homMk (tensorParameter ρ M R (JetAlgebra k H (2 * M)))
        ((isPullback_familyMap_tensor ρ M R (JetAlgebra k H (2 * M)) _
          (exists_jetSliceMatrix_mul_eq_one M R)).w.symm.trans (Over.w h.hom)))
    refine ⟨pairBase ρ u, x', hx', Or.inr ⟨_, _, γ, ι, h, q, j, hι, hj, hd, hcomm,
      (isPullback_familyMap_tensor ρ M R (JetAlgebra k H (2 * M)) _ _).flip, ?_, fun z hzι => ?_⟩⟩
    · exact nonempty_directImage_transferPullback_congr (T₁ := familySource ρ R M)
        (S₁ := familySource ρ (R ⊗[k] JetAlgebra k H (2 * M)) M)
        (X₁ := ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient M k) rfl rfl rfl
        (Z := graphPairs ρ M (M + N)) (U' := toSchemeHom (X := graphPairs ρ M (M + N))
          (Y := ambientPair ρ (M + N) (M + N)) (pairVarietyHom ρ M (M + N)) ⁻¹ᵁ pairBase ρ u)
        (by exact rfl) (γ := γ) (γ' := γ) HEq.rfl (h := h)
            (h₁ := familyMap ρ M (Algebra.TensorProduct.includeLeft :
            R →ₐ[k] R ⊗[k] JetAlgebra k H (2 * M))
          (fun j => jetSliceMatrix ρ M j R) (exists_jetSliceMatrix_mul_eq_one M R)) HEq.rfl (j := j)
        (j₁ := pairInclusion ρ u) HEq.rfl (N₁ := ((externalProduct _ _).obj A).obj B) HEq.rfl
        (p₁ := prod.lift (familyParameter ρ (R ⊗[k] JetAlgebra k H (2 * M)) M ≫ D.jetPointHom)
          (ρ.ambientProjection M (R ⊗[k] JetAlgebra k H (2 * M))) ≫
            prod.map (graphLattice ρ M (M + N)) (𝟙 _)) HEq.rfl e' g
    · exact hz z (hx' ▸ hzι ▸ by rw [Category.assoc, hι'])
  · -- the first lattice is off the points of level `N`
    let W₀ : (ρ.latticeAmbient (M + N) k).left.Opens := ⟨Cᶜ, isClosed_closure.isOpen_compl⟩
    let W : (latticePairs ρ (M + N)).obj.left.Opens :=
      (prod.fst : ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k ⟶ _).left ⁻¹ᵁ W₀
    obtain ⟨x', hx'⟩ := exists_lift_openInclusion (X := latticePairs ρ (M + N)) (U := W) x hx
    refine ⟨W, x', hx', Or.inl ?_⟩
    refine isZeroOn_externalProduct (T := Set.univ) (graphLocus ρ M (M + N)).isClosed isClosed_univ
      (fun V hV O hO => isZeroOn_of_isZero_restrictModules
        (isZero_restrictModules_graphLift ρ M (M + N) A) O
          fun p hp => Set.disjoint_left.1 hV (hO hp))
      (fun V hV O hO => ?_) _ ?_
    · have : O = ⊥ := le_bot_iff.1 fun p hp => (Set.disjoint_left.1 hV (hO hp) trivial).elim
      subst this
      exact ⟨fun _ _ => dSections_ext_nhds fun _ hp => hp.elim⟩
    · refine Set.disjoint_left.2 fun p hp hpE => ?_
      refine (show (graphPair ρ M (M + N)).left p ∈ W from hp) ?_
      have e : (prod.fst : ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k ⟶ _).left
          ((graphPair ρ M (M + N)).left p) = (graphLattice ρ M (M + N)).left
            ((prod.fst : graphAmbient ρ M (M + N) ⨯ ρ.latticeAmbient M k ⟶ _).left p) :=
        congrArg (fun f : _ ⟶ ρ.latticeAmbient (M + N) k => f.left p) (prod.lift_fst
          (prod.fst ≫ graphLattice ρ M (M + N)) (graphAct ρ M (M + N)))
      rw [e]
      exact graphLattice_mem_closure ρ M N ((coe_graphLocus ρ M N).subset hpE.1)

end LanglandsSatake

end
