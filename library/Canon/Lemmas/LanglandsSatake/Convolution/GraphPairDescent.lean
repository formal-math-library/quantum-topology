import Canon.Lemmas.LanglandsSatake.Convolution.GraphShear
import Canon.Lemmas.LanglandsSatake.Convolution.GraphShearInvariance
import Canon.Lemmas.LanglandsSatake.Convolution.LiftRetraction
import Canon.Lemmas.LanglandsSatake.Convolution.LiftUnique
import Canon.Lemmas.LanglandsSatake.Convolution.TorsorProduct
import Canon.Lemmas.LanglandsSatake.SmoothProduct

/-!
# Descent of modules on pairs of a graph and a lattice

The locus of loop graphs is a torsor under the jets of the group over the lattices of the loops. The
map `(Γ, V) ↦ (Γ Λ₀, Γ ∘ V)` from pairs of a graph and a lattice to pairs of lattices is the shear
by the graphs followed by this torsor times the lattices. So a module on the first pairs that is
supported on the locus and invariant under the jets is the inverse image, with support on the locus,
of the lowest cohomology of its direct image. A module on pairs of lattices that is supported on the
closure of the image of the locus is determined by its inverse image with support on the locus.

## Main results

* `LanglandsSatake.exists_productChart_graphLocus`: the locus of loop graphs is locally a product of
  the lattices of the loops and the jets.
* `LanglandsSatake.nonempty_supportedSections_graphPair_lowest_iso`: the descent.
* `LanglandsSatake.nonempty_iso_of_sectionsLift_graphPair_iso`: a module is determined by its lift.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry DerivedCategory
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement
open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)

namespace LanglandsSatake

attribute [local instance] zariskiTopologyPoints smooth_graphAmbient smooth_prod

/-- The pairs of a graph and a lattice are quasi-compact. -/
theorem quasiCompact_torsorProduct {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    (ρ : MatrixRealisation k H) (a b : ℕ) :
    QuasiCompact (graphAmbient ρ a b ⨯ ρ.latticeAmbient a k).hom :=
  (graphPairs ρ a b).property.2.2

attribute [local instance] quasiCompact_torsorProduct

section Shear

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {a b : ℕ} (hZ : smoothSeparated k (graphAmbient ρ a b))

/-- **The shear by the graphs** `(Γ, V) ↦ (Γ, Γ ∘ V)`, as a map of varieties. -/
def graphShear : prodVariety ⟨_, hZ⟩ (ambientVariety ρ a) ⟶
    prodVariety ⟨_, hZ⟩ (ambientVariety ρ b) :=
  ObjectProperty.homMk (prod.lift prod.fst (graphAct ρ a b))

/-- The shear keeps the graph. -/
theorem graphShear_fst : graphShear ρ hZ ≫ prodVarietyFst _ _ = prodVarietyFst _ _ :=
  ObjectProperty.hom_ext _ (prod.lift_fst _ _)

/-- The shear followed by the torsor is the map to pairs of lattices. -/
theorem graphShear_map_latticeHom {N : ℕ} (hZ : smoothSeparated k (graphAmbient ρ a (a + N)))
    (hB : smoothSeparated k (ρ.latticeAmbient (a + N) k)) :
    (graphShear ρ hZ ≫ prodVarietyMap (latticeHom ρ hZ hB) (ambientVariety ρ (a + N))).hom =
      graphPair ρ a (a + N) :=
  (prod.lift_map _ _ _ _).trans (congrArg _ (Category.comp_id _))

/-- Moving the graph by a jet before the shear is moving the lattice by it. -/
theorem map_rightJetAction_graphShear [Algebra.Smooth k (JetAlgebra k H (2 * a))] :
    prodVarietyMap (A := prodVariety ⟨_, hZ⟩ (jetVariety k H a)) (B := ⟨_, hZ⟩)
        (ObjectProperty.homMk (rightJetAction ρ a b)) (ambientVariety ρ a) ≫
          graphShear ρ hZ ≫ prodVarietySnd _ _ =
      (jetShear ρ (prodVarietySnd ⟨_, hZ⟩ (jetVariety k H a))).hom ≫
        prodVarietyMap (prodVarietyFst _ _) (ambientVariety ρ a) ≫
          graphShear ρ hZ ≫ prodVarietySnd _ _ := by
  have h : graphShear ρ hZ ≫ prodVarietySnd _ _ = ObjectProperty.homMk (graphAct ρ a b) :=
    ObjectProperty.hom_ext _ (prod.lift_snd _ _)
  rw [h]
  exact ObjectProperty.hom_ext _ (map_rightJetAction_graphAct ρ a b)

end Shear

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H) (P₀ : HopfAlgebra.BorelTorus k H X)
  (ρ : MatrixRealisation k H) (a N : ℕ)

include hG P₀ in
/-- **The locus of loop graphs is locally a product** of the lattices of the loops and the jets. -/
theorem exists_productChart_graphLocus (hZ : smoothSeparated k (graphAmbient ρ a (a + N)))
    (hB : smoothSeparated k (ρ.latticeAmbient (a + N) k)) {b : (ρ.latticeAmbient (a + N) k).left}
    (hb : b ∈ closure (ρ.loopClosedPoint (a + N) '' {g | ρ.IsBounded N g})) :
    ∃ U : (ρ.latticeAmbient (a + N) k).left.Opens, b ∈ U ∧
      HasProductChart (latticeHom ρ hZ hB) (graphLocus ρ a (a + N))
        ⟨(closure (ρ.loopClosedPoint (a + N) '' {g | ρ.IsBounded N g}))ᶜ,
          isClosed_closure.isOpen_compl⟩ (JetAlgebra k H (2 * a)) U := by
  have hcharts := fun g : {g : LoopGroup k H k // ρ.IsBounded N g} =>
    exists_productChart hG P₀ ρ (M := a) g.2
  choose U hgU hU using hcharts
  obtain ⟨g, hg⟩ := Opens.mem_iSup.1 (closure_boundedPoints_subset hG P₀ ρ (S := ⨆ g, U g)
    (fun g hg => Opens.mem_iSup.2 ⟨⟨g, hg⟩, hgU ⟨g, hg⟩⟩) hb)
  obtain ⟨Y, i, p, r, hi, hpq, hpb, hrange, hover⟩ := hU g (U g) le_rfl
  refine ⟨U g, hg, _, Y, i, p, r, rfl, hi, ObjectProperty.hom_ext _ hpq, hpb,
    fun y hy => hrange y ((coe_graphLocus ρ a N).subset hy), fun x => ?_⟩
  by_cases hx : (i ≫ openInclusion (graphVariety ρ a (a + N))
      ((graphLattice ρ a (a + N)).left ⁻¹ᵁ U g)).hom.left x ∈ loopGraphLocus ρ a N
  · exact Or.inr ((coe_graphLocus ρ a N).ge hx)
  · exact Or.inl (hover x hx)

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- The graphs of the locus lie over the closure of the lattices of the bounded loops. -/
theorem latticeHom_notMem (hZ : smoothSeparated k (graphAmbient ρ a (a + N)))
    (hB : smoothSeparated k (ρ.latticeAmbient (a + N) k)) (p : (graphAmbient ρ a (a + N)).left)
    (hp : p ∈ graphLocus ρ a (a + N)) : toSchemeHom (latticeHom ρ hZ hB) p ∉
      (⟨(closure (ρ.loopClosedPoint (a + N) '' {g | ρ.IsBounded N g}))ᶜ,
        isClosed_closure.isOpen_compl⟩ : (ρ.latticeAmbient (a + N) k).left.Opens) :=
  fun h => h (graphLattice_mem_closure_of_mem_loopGraphLocus ρ a N
    ((coe_graphLocus ρ a N).subset hp))

include hG P₀ in
/-- **The locus of loop graphs is a torsor of the jets** over the lattices. -/
theorem exists_graphTorsor [Algebra.Smooth k (JetAlgebra k H (2 * a))]
    (hZ : smoothSeparated k (graphAmbient ρ a (a + N)))
    (hB : smoothSeparated k (ρ.latticeAmbient (a + N) k)) :
    ∃ γ : prodVariety ⟨_, hZ⟩ (jetVariety k H a) ⟶
        pullbackVariety (latticeHom ρ hZ hB) (latticeHom ρ hZ hB),
      γ ≫ pullbackSnd _ _ = prodVarietyFst _ _ ∧
      γ ≫ pullbackFst _ _ = ObjectProperty.homMk (rightJetAction ρ a (a + N)) ∧
      IsClosedImmersion (toSchemeHom γ) ∧
      ∀ p, toSchemeHom (pullbackSnd (latticeHom ρ hZ hB) (latticeHom ρ hZ hB)) p ∈
          graphLocus ρ a (a + N) →
        toSchemeHom (pullbackFst (latticeHom ρ hZ hB) (latticeHom ρ hZ hB)) p ∈
          graphLocus ρ a (a + N) → p ∈ Set.range (toSchemeHom γ) := by
  obtain ⟨γ, hf, hg, hγ, hcover⟩ := exists_jetTorsor hG P₀ ρ hZ hB
    (prodVariety ⟨_, hZ⟩ (jetVariety k H a)).property (prodVarietyFst ⟨_, hZ⟩ (jetVariety k H a))
    (ObjectProperty.homMk (rightJetAction ρ a (a + N))) rfl rfl
  exact ⟨γ, hf, hg, hγ, fun p h h' =>
    hcover p ((coe_graphLocus ρ a N).subset h) ((coe_graphLocus ρ a N).subset h')⟩

variable [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)

include hG P₀ I in
/-- **Descent of a module on pairs of a graph and a lattice.** Let `T` be a module that is supported
on the locus of loop graphs, has one inverse image along `(Γ, j, V) ↦ (Γ j, V)` and along
`(Γ, j, V) ↦ (Γ, j V)`, and has its direct image along `π : (Γ, V) ↦ (Γ Λ₀, Γ ∘ V)` in degrees at
least `-d`, for `d` the dimension of the jets. Then `T` is, in degree `-d`, the inverse image with
support on the locus of the lowest cohomology of its direct image. -/
theorem nonempty_supportedSections_graphPair_lowest_iso
    [Algebra.Smooth k (JetAlgebra k H (2 * a))]
    (hZ : smoothSeparated k (graphAmbient ρ a (a + N)))
    (hB : smoothSeparated k (ρ.latticeAmbient (a + N) k))
    (π : prodVariety ⟨_, hZ⟩ (ambientVariety ρ a) ⟶ prodVariety ⟨_, hB⟩ (ambientVariety ρ (a + N)))
    (hπ : π.hom = graphPair ρ a (a + N))
    {T : SheafOfModules.{u} (differentialOperatorSheaf
      (prodVariety ⟨_, hZ⟩ (ambientVariety ρ a)).obj)} (hT : IsHolonomicDModule T)
    (hT₀ : IsZeroOn T (toSchemeHom (prodVarietyFst ⟨_, hZ⟩ (ambientVariety ρ a)) ⁻¹ᵁ
      (graphLocus ρ a (a + N)).compl))
    (hinv : IsInvariantAlong (prod.map (rightJetAction ρ a (a + N)) (𝟙 (ρ.latticeAmbient a k)))
      (shearHom (prod.snd : graphAmbient ρ a (a + N) ⨯ affineJetScheme k H (2 * a) ⟶ _)
          (fun j => ρ.jetMatrix j a) (fun j => ρ.jetMatrix_rightInverse j a) ≫
        prod.map prod.fst (𝟙 _)) T)
    (hlow : ((directImage π.hom).obj ((singleFunctor _ 0).obj T)).IsGE
      (-(jetsDimension k H (2 * a) : ℤ))) :
    Nonempty ((derivedSupportedSections
        ((graphLocus ρ a (a + N)).preimage
          (toSchemeHom (prodVarietyFst ⟨_, hZ⟩ (ambientVariety ρ a))).continuous)
          (differentialOperatorSheaf (prodVariety ⟨_, hZ⟩ (ambientVariety ρ a)).obj)).obj
        ((shriekPullback π.hom).obj ((singleFunctor _ 0).obj ((homologyFunctor
          (SheafOfModules.{u} (differentialOperatorSheaf
            (prodVariety ⟨_, hB⟩ (ambientVariety ρ (a + N))).obj))
              (-(jetsDimension k H (2 * a) : ℤ))).obj
            ((directImage π.hom).obj ((singleFunctor _ 0).obj T))))) ≅
      (singleFunctor _ (-(jetsDimension k H (2 * a) : ℤ))).obj T) := by
  let J := jetVariety k H a
  let d := jetsDimension k H (2 * a)
  have hd : SmoothOfRelativeDimension d J.obj.hom := smoothOfRelativeDimension_jets hG (2 * a)
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have := JetAlgebra.isDomain_of_smooth k H (2 * a)
  let f : prodVariety ⟨_, hZ⟩ J ⟶ ⟨_, hZ⟩ := prodVarietyFst _ _
  let g : prodVariety ⟨_, hZ⟩ J ⟶ ⟨_, hZ⟩ := ObjectProperty.homMk (rightJetAction ρ a (a + N))
  let θ := jetShear ρ (prodVarietySnd ⟨_, hZ⟩ J)
  obtain ⟨γ, hγf, hγg, hγ, hcover⟩ := exists_graphTorsor hG P₀ ρ a N hZ hB
  have : IsClosedImmersion (toSchemeHom (graphShear ρ hZ)) :=
    isClosedImmersion_graphShear ρ a (a + N)
  have hdJ : SmoothOfRelativeDimension d (affineJetScheme k H (2 * a)).hom := hd
  have := smoothOfRelativeDimension_isStableUnderBaseChange.{u} (n := d)
  have h₁ : SmoothOfRelativeDimension d (toSchemeHom (prodVarietyMap g (ambientVariety ρ a))) :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension d)
      (isPullback_prodVarietyFst _ _ _ g) (smoothOfRelativeDimension_rightJetAction ρ a (a + N) d)
  have h₂ : SmoothOfRelativeDimension d
      (toSchemeHom (θ.hom ≫ prodVarietyMap f (ambientVariety ρ a))) := by
    have : SmoothOfRelativeDimension d (toSchemeHom (prodVarietyMap f (ambientVariety ρ a))) :=
      MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension d)
        (isPullback_prodVarietyFst _ _ _ f) (smoothOfRelativeDimension_prod_fst a d _)
    have : IsIso (toSchemeHom θ.hom) :=
      (((ObjectProperty.ι _) ⋙ Over.forget _).mapIso θ).isIso_hom
    have h : SmoothOfRelativeDimension (0 + d)
      (toSchemeHom θ.hom ≫ toSchemeHom (prodVarietyMap f (ambientVariety ρ a))) := inferInstance
    rwa [zero_add] at h
  have hi := nonempty_holPull_iso_of_isInvariantAlong (P := P)
    (M := ⟨_, holonomicComplexes_single _ hT⟩) (Iso.refl _) hT
    (prodVarietyMap g (ambientVariety ρ a)) (θ.hom ≫ prodVarietyMap f (ambientVariety ρ a)) d hinv
  exact nonempty_supportedSections_pull_lowest_push_shear_iso (Z := ⟨_, hZ⟩) (B := ⟨_, hB⟩)
    (K := JetAlgebra k H (2 * a)) I (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * a)) hd
    (graphLocus ρ a (a + N)) _
    (isPullback_pullbackVariety (latticeHom ρ hZ hB) (latticeHom ρ hZ hB)) hγf hγg hcover
    (hasSmoothLifts_of_productCharts hd (fun b hb =>
      exists_productChart_graphLocus hG P₀ ρ a N hZ hB (not_not.1 hb))
        (latticeHom_notMem ρ a N hZ hB)) (latticeHom_notMem ρ a N hZ hB)
    (graphShear_fst ρ hZ) (ObjectProperty.hom_ext _ ((graphShear_map_latticeHom ρ hZ hB).trans
      hπ.symm)) θ (ObjectProperty.hom_ext _ (shearHom_jet_fst _))
    (map_rightJetAction_graphShear ρ hZ) hT hT₀ hi hlow

include hG P₀ I in
/-- **A module on pairs of lattices is determined by its lift** to the pairs of a graph and a
lattice, if it is supported on the closure of the image of the locus of loop graphs. -/
theorem nonempty_iso_of_sectionsLift_graphPair_iso [Algebra.Smooth k (JetAlgebra k H (2 * a))]
    (hZ : smoothSeparated k (graphAmbient ρ a (a + N)))
    (hB : smoothSeparated k (ρ.latticeAmbient (a + N) k))
    (π : prodVariety ⟨_, hZ⟩ (ambientVariety ρ a) ⟶ prodVariety ⟨_, hB⟩ (ambientVariety ρ (a + N)))
    (hπ : π.hom = graphPair ρ a (a + N))
    {C C' : SheafOfModules.{u} (differentialOperatorSheaf
      (prodVariety ⟨_, hB⟩ (ambientVariety ρ (a + N))).obj)} (hC : IsHolonomicDModule C)
    (hC' : IsHolonomicDModule C')
    {O : (prodVariety ⟨_, hB⟩ (ambientVariety ρ (a + N))).obj.left.Opens}
    (hO : (O : Set (prodVariety ⟨_, hB⟩ (ambientVariety ρ (a + N))).obj.left) =
      (closure (toSchemeHom π '' {p | toSchemeHom (prodVarietyFst ⟨_, hZ⟩ (ambientVariety ρ a)) p ∈
        graphLocus ρ a (a + N)}))ᶜ)
    (hC₀ : IsZeroOn C O) (hC₀' : IsZeroOn C' O)
    (e : Nonempty ((sectionsLift ((graphLocus ρ a (a + N)).preimage
        (toSchemeHom (prodVarietyFst ⟨_, hZ⟩ (ambientVariety ρ a))).continuous)
          (jetsDimension k H (2 * a)) π).obj C ≅
      (sectionsLift ((graphLocus ρ a (a + N)).preimage
        (toSchemeHom (prodVarietyFst ⟨_, hZ⟩ (ambientVariety ρ a))).continuous)
          (jetsDimension k H (2 * a)) π).obj C')) :
    Nonempty (C ≅ C') := by
  have hd : SmoothOfRelativeDimension (jetsDimension k H (2 * a)) (jetVariety k H a).obj.hom :=
    smoothOfRelativeDimension_jets hG (2 * a)
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have := JetAlgebra.isDomain_of_smooth k H (2 * a)
  obtain ⟨γ, hγf, hγg, -, hcover⟩ := exists_graphTorsor hG P₀ ρ a N hZ hB
  have : IsClosedImmersion (toSchemeHom (graphShear ρ hZ)) :=
    isClosedImmersion_graphShear ρ a (a + N)
  exact nonempty_iso_of_sectionsLift_shear_iso (Z := ⟨_, hZ⟩) (B := ⟨_, hB⟩)
    (K := JetAlgebra k H (2 * a)) I (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * a)) hd
    (graphLocus ρ a (a + N)) _
    (isPullback_pullbackVariety (latticeHom ρ hZ hB) (latticeHom ρ hZ hB)) hγf hγg hcover
    (fun b hb => exists_productChart_graphLocus hG P₀ ρ a N hZ hB (not_not.1 hb))
    (latticeHom_notMem ρ a N hZ hB)
    (graphShear_fst ρ hZ) (ObjectProperty.hom_ext _ ((graphShear_map_latticeHom ρ hZ hB).trans
      hπ.symm)) (ObjectProperty.hom_ext _ (shearHom_jet_fst _))
    (map_rightJetAction_graphShear ρ hZ) hC hC' hO hC₀ hC₀' e

end LanglandsSatake
end
