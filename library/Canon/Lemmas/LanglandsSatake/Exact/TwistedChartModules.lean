import Canon.Lemmas.LanglandsSatake.Exact.CostalkSupport
import Canon.Lemmas.LanglandsSatake.Exact.InvariantChart
import Canon.Lemmas.LanglandsSatake.Exact.LiftLocalGraph
import Canon.Lemmas.LanglandsSatake.Exact.ProductModule
import Canon.Lemmas.LanglandsSatake.Convolution.LiftLocalZero
import Canon.Lemmas.LanglandsSatake.Exact.SectionGeometry
import Canon.Lemmas.LanglandsSatake.Graph.JetSliceChart
import Canon.Lemmas.LanglandsSatake.Exact.SupportPush
import Canon.Lemmas.LanglandsSatake.Exact.SupportedClosed

/-!
# The modules on the charts of a twisted exterior product

The lift `L A` times a module `B` vanishes off the pairs over the locus of graphs.  So over the
pairs of a chart of that locus it is the direct image of its extraordinary inverse image.  On a
slice of jets the inverse image of a module on pairs of lattices, invariant in the second factor,
by lattice and projection is that by the shear of the jets.

## Main results

* `LanglandsSatake.nonempty_shriekPullback_graphLift_iso`: the lift on a chart of the locus.
* `LanglandsSatake.nonempty_pull_pairModule_iso_directImage`: the lift times a module there.
* `LanglandsSatake.nonempty_transferPullback_jetPoint_iso`: an invariant module on a slice of jets.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry ClassicalLanglands
  LanglandsStatement
  ClassicalLanglands.ProperComparison DerivedCategory Opposite
open scoped TensorProduct

namespace LanglandsSatake

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {Z S₀ : SmoothVariety k}

include I in
/-- **A module on an open carried by a closed subvariety.** If over `V` a holonomic module vanishes
off the image of `γ` and its extraordinary inverse image to the subvariety is `L`, it is `γ_* L`
there. -/
theorem nonempty_pull_iso_directImage_of_support (V : Z.obj.left.Opens)
    (γ : S₀ ⟶ restrictOpen Z V) [IsClosedImmersion (toSchemeHom γ)]
    {E : SheafOfModules.{u} (differentialOperatorSheaf Z.obj)} (hE : IsHolonomicDModule E)
    (U : Z.obj.left.Opens)
    (hU : ∀ p : (restrictOpen Z V).obj.left, V.ι p ∈ U ∨ p ∈ Set.range (toSchemeHom γ))
    (hzero : IsZeroOn E U) {L : DerivedCategory (SheafOfModules.{u}
      (differentialOperatorSheaf S₀.obj))}
    (f : (shriekPullback (γ ≫ openInclusion Z V).hom).obj ((singleFunctor _ 0).obj E) ≅ L) :
    Nonempty ((shriekPullback (openInclusion Z V).hom).obj ((singleFunctor _ 0).obj E) ≅
      (directImage γ.hom).obj L) := by
  have := Z.property.1
  let O := I.operations
  let M : Hol.{w} Z := ⟨_, holonomicComplexes_single Z.obj hE⟩
  let j := openInclusion Z V
  have hM : O.vanishesOn Z U M := (vanishesOn_single_iff I U M hE.1.1 (Iso.refl _)).2 hzero
  obtain ⟨e⟩ := nonempty_push_pull_iso_of_vanishesOn P I γ (toSchemeHom j ⁻¹ᵁ U) hU
    (O.vanishesOn_pull j hM)
  obtain ⟨c⟩ := P.nonempty_holPullComp γ j
  exact ⟨(holonomicComplexes _).ι.mapIso (e.symm ≪≫ (P.holPush γ).mapIso (c.app M)) ≪≫
    (directImage γ.hom).mapIso f⟩

omit [IsAlgClosed k] in
include I in
/-- A complex that is over `V` a direct image from a closed subvariety has that complex as
extraordinary inverse image to the subvariety. -/
theorem nonempty_shriekPullback_comp_iso (V : Z.obj.left.Opens)
    (κ : S₀ ⟶ restrictOpen Z V) [IsClosedImmersion (toSchemeHom κ)]
    {M : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Z.obj))}
    (hM : holonomicComplexes Z.obj M)
    {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf S₀.obj))}
    (hN : holonomicComplexes S₀.obj N)
    (e : (shriekPullback (openInclusion Z V).hom).obj M ≅ (directImage κ.hom).obj N) :
    Nonempty ((shriekPullback (κ ≫ openInclusion Z V).hom).obj M ≅ N) := by
  obtain ⟨adj, _⟩ := I.closedAdj κ ‹_›
  obtain ⟨c⟩ := P.nonempty_holPullComp κ (openInclusion Z V)
  let f : (P.holPull (openInclusion Z V)).obj ⟨M, hM⟩ ≅ (P.holPush κ).obj ⟨N, hN⟩ :=
    (holonomicComplexes _).fullyFaithfulι.preimageIso e
  exact ⟨(holonomicComplexes _).ι.mapIso
    ((c.app ⟨M, hM⟩).symm ≪≫ (P.holPull κ).mapIso f ≪≫ (asIso adj.unit).symm.app ⟨N, hN⟩)⟩

section Lift

variable {H : Type u} [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H) (a b : ℕ)

variable {a b} (W : (ρ.latticeAmbient b k).left.Opens)
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
  (hA : haveI := (smoothSeparated_latticeAmbient ρ b).1; IsHolonomicDModule A)
  (hW : IsZeroOn A W) {T : SmoothVariety k} (V : (graphAmbient ρ a b).left.Opens)
  (κ : T ⟶ restrictOpen ⟨graphAmbient ρ a b, smoothSeparated_graphAmbient ρ a b⟩ V)
  [IsClosedImmersion (toSchemeHom κ)]
  [SmoothOfRelativeDimension (jetsDimension k H (2 * a))
    ((κ ≫ openInclusion ⟨graphAmbient ρ a b, smoothSeparated_graphAmbient ρ a b⟩ V).hom ≫
      graphLattice ρ a b).left]
  (hrange : ∀ p : (restrictOpen ⟨graphAmbient ρ a b,
      smoothSeparated_graphAmbient ρ a b⟩ V).obj.left,
    V.ι p ∈ graphLocus ρ a b → p ∈ Set.range (toSchemeHom κ))
  (hover : ∀ x, (κ ≫ openInclusion
      ⟨graphAmbient ρ a b, smoothSeparated_graphAmbient ρ a b⟩
      V).hom.left x ∉ graphLocus ρ a b →
    ((κ ≫ openInclusion ⟨graphAmbient ρ a b, smoothSeparated_graphAmbient ρ a b⟩ V).hom ≫
      graphLattice ρ a b).left x ∈ W)

include P I hA hW hrange hover in
/-- **The lift on a chart of the locus**: its extraordinary inverse image to the chart is the
inverse image of the module. -/
theorem nonempty_shriekPullback_graphLift_iso
    (hLA : haveI := smooth_graphAmbient ρ a b; IsHolonomicDModule ((graphLift ρ a b).obj A)) :
    Nonempty ((shriekPullback (κ ≫ openInclusion
        ⟨graphAmbient ρ a b, smoothSeparated_graphAmbient ρ a b⟩ V).hom).obj
        ((singleFunctor _ 0).obj ((graphLift ρ a b).obj A)) ≅
      (singleFunctor _ 0).obj ((transferBimodule ((κ ≫ openInclusion
          ⟨graphAmbient ρ a b, smoothSeparated_graphAmbient ρ a b⟩ V).hom ≫
          graphLattice ρ a b)).sheafTensorOnSheaves.obj A)) := by
  have := T.property.1
  have := (smoothSeparated_latticeAmbient ρ b).1
  let p := (κ ≫ openInclusion
    ⟨graphAmbient ρ a b, smoothSeparated_graphAmbient ρ a b⟩ V).hom ≫ graphLattice ρ a b
  have : Smooth p.left := SmoothOfRelativeDimension.smooth (jetsDimension k H (2 * a)) _
  have hM := holonomicComplexes_single (graphAmbient ρ a b) hLA
  have hN := holonomicComplexes_single T.obj (isHolonomicDModule_transferPullback p hA)
  obtain ⟨e⟩ := nonempty_pull_graphLift_iso ρ a b (smoothSeparated_graphAmbient ρ a b)
    (smoothSeparated_latticeAmbient ρ b) W hA hW V κ hrange hover
  exact nonempty_shriekPullback_comp_iso I
    (Z := ⟨graphAmbient ρ a b, smoothSeparated_graphAmbient ρ a b⟩) V κ hM hN e

end Lift

section Pairs

variable {H : Type u} [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H) {a b : ℕ}
  {S : Type u} [CommRing S] [Algebra k S] [Algebra.Smooth k S]
  (x : parameterSpace (k := k) S ⟶ graphAmbient ρ a b) (V : (graphAmbient ρ a b).left.Opens)
  (hx : Set.range x.left ⊆ V) (W : (graphPairs ρ a b).obj.left.Opens)
  (hW : W = (prod.fst : graphAmbient ρ a b ⨯ ρ.latticeAmbient a k ⟶ _).left ⁻¹ᵁ V)
  (γ : familyVariety ρ S a ⟶ restrictOpen (graphPairs ρ a b) W)
  (hγ : γ ≫ openInclusion (graphPairs ρ a b) _ =
    ObjectProperty.homMk (prod.lift (familyParameter ρ S a ≫ x) (ρ.ambientProjection a S)))

omit [CharZero k] [IsAlgClosed k] [∀ X : Over (Spec (CommRingCat.of k)),
  HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
include hx hW hγ in
/-- The pairs of a point and a lattice are the preimage of the points. -/
theorem mem_range_pairPoint {p : W.toScheme}
    (hp : (prod.fst : graphAmbient ρ a b ⨯ ρ.latticeAmbient a k ⟶ _).left
      (Scheme.Opens.ι _ p) ∈ Set.range x.left) :
    p ∈ Set.range (toSchemeHom γ) := by
  subst hW
  let x' := IsOpenImmersion.lift V.ι x.left (by simpa using hx)
  have hx' : x' ≫ V.ι = x.left := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨g, hg, hpb⟩ := exists_isPullback_pairPoint ρ a x V x' hx'
  have hgγ : g = toSchemeHom γ :=
    (cancel_mono (Scheme.Opens.ι _)).1 (hg.trans (congrArg toSchemeHom hγ).symm)
  obtain ⟨s, hs⟩ := hp
  have hs' : x' s =
      ((prod.fst : graphAmbient ρ a b ⨯ ρ.latticeAmbient a k ⟶ _).left ∣_ V) p := by
    refine V.ι.isOpenEmbedding.injective ?_
    show (x' ≫ V.ι) s =
      (((prod.fst : graphAmbient ρ a b ⨯ ρ.latticeAmbient a k ⟶ _).left ∣_ V) ≫ V.ι) p
    rw [hx', morphismRestrict_ι]
    exact hs
  have hr : p ∈ Set.range (pullback.fst
      ((prod.fst : graphAmbient ρ a b ⨯ ρ.latticeAmbient a k ⟶ _).left ∣_ V) x') := by
    rw [Scheme.Pullback.range_fst]
    exact ⟨s, hs'⟩
  obtain ⟨q, rfl⟩ := hr
  refine ⟨hpb.isoPullback.inv q, ?_⟩
  have h : g (hpb.isoPullback.inv q) = pullback.fst _ x' q := by
    rw [← Scheme.Hom.comp_apply, hpb.isoPullback_inv_fst]
  exact (congrArg (fun φ : (familySource ρ S a).left ⟶ _ => φ (hpb.isoPullback.inv q))
    hgγ.symm).trans h

variable [IsClosedImmersion (toSchemeHom γ)]
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
  {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}

include I hx hW hγ in
/-- **The lift times a module on a chart of the locus.** If the chart holds the locus of graphs in
`V` and the extraordinary inverse image of `L A ⊠ B` to the pairs over it is `L'`, then over `V`
that module is the direct image of `L'`. -/
theorem nonempty_pull_pairModule_iso_directImage
    (hLA : haveI := smooth_graphAmbient ρ a b; IsHolonomicDModule ((graphLift ρ a b).obj A))
    (hB : haveI := (smoothSeparated_latticeAmbient ρ a).1; IsHolonomicDModule B)
    (hrange : ∀ y ∈ V, y ∈ graphLocus ρ a b → y ∈ Set.range x.left)
    {L : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf (familySource ρ S a)))}
    (f : haveI := (graphPairs ρ a b).property.1
      haveI := (familyVariety ρ S a).property.1
      haveI := (familyVariety ρ S a).property.2.2
      (shriekPullback (γ ≫ openInclusion (graphPairs ρ a b) _).hom).obj
      ((singleFunctor _ 0).obj ((bidifferentialBimodule _).sheafTensorOnSheaves.obj
        (externalModuleOfPair (transferPullback prod.fst ((graphLift ρ a b).obj A))
          (transferPullback prod.snd B)))) ≅ L) :
    haveI := (graphPairs ρ a b).property.1
    haveI := (familyVariety ρ S a).property.1
    haveI := (familyVariety ρ S a).property.2.2
    Nonempty ((shriekPullback (openInclusion (graphPairs ρ a b) W).hom).obj
      ((singleFunctor _ 0).obj ((bidifferentialBimodule _).sheafTensorOnSheaves.obj
        (externalModuleOfPair (transferPullback prod.fst ((graphLift ρ a b).obj A))
          (transferPullback prod.snd B)))) ≅ (directImage γ.hom).obj L) := by
  have := smooth_graphAmbient ρ a b
  have := (smoothSeparated_latticeAmbient ρ a).1
  have := (graphPairs ρ a b).property.1
  have h₁ : Smooth (prod.fst : graphAmbient ρ a b ⨯ ρ.latticeAmbient a k ⟶ _).left := by
    rw [← Over.prodLeftIsoPullback_hom_fst]; infer_instance
  have h₂ : Smooth (prod.snd : graphAmbient ρ a b ⨯ ρ.latticeAmbient a k ⟶ _).left := by
    rw [← Over.prodLeftIsoPullback_hom_snd]; infer_instance
  refine nonempty_pull_iso_directImage_of_support (Z := graphPairs ρ a b) I _ γ
    (isHolonomicDModule_pairModule _ _ hLA hB)
    ((prod.fst : graphAmbient ρ a b ⨯ ρ.latticeAmbient a k ⟶ _).left ⁻¹ᵁ
      (graphLocus ρ a b).compl) (fun p => ?_) ?_ f
  · refine (em _).symm.imp id fun hp => mem_range_pairPoint ρ x V hx W hW γ hγ ?_
    exact hrange _ (show W.ι p ∈ _ from hW.le p.2) hp
  · refine isZeroOn_tensor _ _ fun z hz => .inl ?_
    exact subsingleton_stalk_transferPullback _ _
      (subsingleton_stalk_of_isZeroOn _
      (isZeroOn_of_isZero_restrictModules (isZero_restrictModules_graphLift ρ a b A)) hz)

end Pairs

section Chart

omit [IsAlgClosed k] [CharZero k] [∀ X : Over (Spec (CommRingCat.of k)),
  HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- The structure map of a product of algebras is the first inclusion. -/
theorem algebraMap_tensor_eq {R K : Type u} [CommRing R] [Algebra k R] [CommRing K] [Algebra k K] :
    algebraMap R (R ⊗[k] K) =
      (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] K).toRingHom :=
  rfl

omit [IsAlgClosed k] [CharZero k] [∀ X : Over (Spec (CommRingCat.of k)),
  HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- The shear by the jets is the map of the family of their matrices. -/
theorem familyMap_jetSliceMatrix {H : Type u} [CommRing H] [HopfAlgebra k H]
    (ρ : MatrixRealisation k H) (a : ℕ) {R : Type u} [CommRing R] [Algebra k R]
    (hC : ∀ j, ∃ T, jetSliceMatrix ρ a j R * T = 1)
    (hC' : ∀ j, ∃ T, (ρ.jetMatrix j a).map (Algebra.TensorProduct.includeRight :
      JetAlgebra k H (2 * a) →ₐ[k] R ⊗[k] JetAlgebra k H (2 * a)).toRingHom * T = 1) :
    familyMap ρ a (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] JetAlgebra k H (2 * a))
        (fun j => (ρ.jetMatrix j a).map (Algebra.TensorProduct.includeRight :
          JetAlgebra k H (2 * a) →ₐ[k] R ⊗[k] JetAlgebra k H (2 * a)).toRingHom) hC' =
      familyMap ρ a
        (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] JetAlgebra k H (2 * a))
        (fun j => jetSliceMatrix ρ a j R) hC := rfl

variable {H : Type u} [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H) {a b : ℕ}
  {R : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R]
  [Algebra.Smooth k (JetAlgebra k H (2 * a))]
  (D : SliceData ρ a b R) (u : parameterSpace (k := k) R ⟶ ρ.latticeAmbient b k)
  (hq' : D.jetPointHom.left ≫ (graphLattice ρ a b).left =
    Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[k] JetAlgebra k H (2 * a)))) ≫ u.left)
  {E₀ : SheafOfModules.{u} (differentialOperatorSheaf
    (ρ.latticeAmbient b k ⨯ ρ.latticeAmbient a k))}

omit [IsAlgClosed k] [∀ X : Over (Spec (CommRingCat.of k)),
  HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
include hq' in
/-- On the slice of jets the inverse image of an invariant module by lattice and projection is that
by the shear of its restriction to the pairs over the open. -/
theorem nonempty_transferPullback_jetPoint_iso (hE₀ : isQuasicoherentDModule _ E₀)
    (hC : ∀ j, ∃ T, jetSliceMatrix ρ a j R * T = 1)
    (hinv : IsInvariantAlong (prod.map (𝟙 (ρ.latticeAmbient b k)) (ρ.ambientAction a))
      (prod.map (𝟙 (ρ.latticeAmbient b k)) (ρ.ambientProjection a (JetAlgebra k H (2 * a)))) E₀) :
    Nonempty ((transferBimodule (prod.lift
          (familyParameter ρ (R ⊗[k] JetAlgebra k H (2 * a)) a ≫ D.jetPointHom)
          (ρ.ambientProjection a (R ⊗[k] JetAlgebra k H (2 * a))) ≫
            prod.map (graphLattice ρ a b) (𝟙 _))).sheafTensorOnSheaves.obj E₀ ≅
      (transferBimodule (familyMap ρ a
          (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] JetAlgebra k H (2 * a))
          (fun j => jetSliceMatrix ρ a j R) hC)).sheafTensorOnSheaves.obj
          ((transferBimodule (pairInclusion ρ u)).sheafTensorOnSheaves.obj E₀)) := by
  have hC' : ∀ j, ∃ T, (ρ.jetMatrix j a).map (Algebra.TensorProduct.includeRight :
      JetAlgebra k H (2 * a) →ₐ[k] R ⊗[k] JetAlgebra k H (2 * a)).toRingHom * T = 1 := hC
  have hinv' : IsInvariantAlong (prod.map (𝟙 (ρ.latticeAmbient b k)) (ρ.familyAction a
      (fun j => ρ.jetMatrix j a) fun j => ρ.jetMatrix_rightInverse j a))
      (prod.map (𝟙 (ρ.latticeAmbient b k)) (ρ.ambientProjection a (JetAlgebra k H (2 * a)))) E₀ :=
    hinv
  obtain ⟨e⟩ := nonempty_transferPullback_unmoved_iso ρ u (fun j => ρ.jetMatrix j a)
    (fun j => ρ.jetMatrix_rightInverse j a) hC' hE₀ hinv'
  let e' := e ≪≫ (transferPullbackCongr (familyMap_jetSliceMatrix ρ a hC hC')).app
    ((transferBimodule (pairInclusion ρ u)).sheafTensorOnSheaves.obj E₀)
  have hq : D.jetPointHom.left ≫ (graphLattice ρ a b).left = Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] JetAlgebra k H (2 * a)).toRingHom) ≫
        u.left := by
    rw [← algebraMap_tensor_eq]
    exact hq'
  have heq := lift_point_map_graphLattice ρ u D.jetPointHom hq
  exact ⟨(transferPullbackCongr heq).app E₀ ≪≫ e'⟩

end Chart

omit [IsAlgClosed k] [CharZero k] [∀ X : Over (Spec (CommRingCat.of k)),
  HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- Over `U × Amb b` lie the pairs of a graph over `U` and a lattice. -/
theorem preimage_pairBase {H : Type u} [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
    {a b : ℕ} {R : Type u} [CommRing R] [Algebra k R]
    (u : parameterSpace (k := k) R ⟶ ρ.latticeAmbient b k) [IsOpenImmersion u.left] :
    toSchemeHom (pairVarietyHom ρ a b) ⁻¹ᵁ pairBase ρ u =
      (prod.fst : graphAmbient ρ a b ⨯ ρ.latticeAmbient a k ⟶ _).left ⁻¹ᵁ
        ((graphLattice ρ a b).left ⁻¹ᵁ u.left.opensRange) :=
  Opens.ext (Set.ext fun p => iff_of_eq (congrArg
    (fun g : _ ⟶ ρ.latticeAmbient b k => g.left p ∈ u.left.opensRange) (prod.lift_fst
      (prod.fst ≫ graphLattice ρ a b) (graphAct ρ a b))))

end LanglandsSatake
