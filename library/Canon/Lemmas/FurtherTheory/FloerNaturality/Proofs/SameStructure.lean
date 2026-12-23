/-
Two records of one embedded diagram with one complex structure reach one another.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.TransverseTransport
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Nonempty
import Canon.Lemmas.FloerAnalysis.CONT.DataChange
import Canon.Lemmas.FloerAnalysis.CONT.Transport.NearlySymmetric
import Canon.Lemmas.FloerAnalysis.Naturality.GenusZeroPaths
import Canon.Lemmas.FloerAnalysis.Naturality.Reachable

/-!
# Changes of the data at one complex structure

Two records of one embedded diagram whose surfaces are biholomorphic over it may differ in their
marked points, open sets, metrics and in the order and parametrisation of the circles.  A path
close to the complex structure that is nearly symmetric for the unions of the marked points and
open sets and transverse is generic for the first record, and its image is generic for the second.
So edges lead from every vertex on the first record to every vertex on the second: a continuation,
the tautological map of the identity and a continuation.

## Main results

* `FurtherTheory.FloerNaturality.exists_generic_both`: a path generic for two choices of data.
* `FurtherTheory.FloerNaturality.exists_intertwinesPaths`: generic paths of the two records that
  are the images of one another.
* `FurtherTheory.FloerNaturality.isReachable_of_isImageDiagram`: the vertices reach one another.
-/

open scoped Manifold ContDiff Topology
open Set Filter FloerAnalysis HeegaardFloer ModuliTransport

noncomputable section

namespace FurtherTheory.FloerNaturality

/-- Near a path of almost complex structures inside an open set of structures every such path is
inside it. -/
theorem eventually_forall_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] {J₀ : EndomorphismPath 𝓘(ℝ, E) X}
    (hJ₀ : IsAlmostComplexPath 𝓘(ℝ, E) J₀) {W : Set (EndomorphismField 𝓘(ℝ, E) X)}
    (hW : IsOpen W) (h0 : ∀ r ∈ Icc (0 : ℝ) 1, J₀ r ∈ W) :
    ∀ᶠ J : EndomorphismPath 𝓘(ℝ, E) X in 𝓝 J₀, IsAlmostComplexPath 𝓘(ℝ, E) J →
      ∀ r ∈ Icc (0 : ℝ) 1, J r ∈ W := by
  have h : ∀ᶠ J : {J : EndomorphismPath 𝓘(ℝ, E) X | IsAlmostComplexPath 𝓘(ℝ, E) J} in
      𝓝 ⟨J₀, hJ₀⟩, ∀ r ∈ Icc (0 : ℝ) 1, J.1 r ∈ W :=
    (AnalyticBridge.isOpen_setOf_forall_mem (fun _ h => h) hW).mem_nhds
      (show _ ∈ {J : {J : EndomorphismPath 𝓘(ℝ, E) X | IsAlmostComplexPath 𝓘(ℝ, E) J} |
        ∀ r ∈ Icc (0 : ℝ) 1, J.1 r ∈ W} from h0)
  exact eventually_nhdsWithin_iff.1 ((eventually_nhds_subtype_iff _ ⟨J₀, hJ₀⟩
    fun J : EndomorphismPath 𝓘(ℝ, E) X => ∀ r ∈ Icc (0 : ℝ) 1, J r ∈ W).1 h)

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)

/-- **A path generic for two choices of data.** -/
theorem exists_generic_both (hd : 0 < D.genus + 1 - 1) {S' : Type*} [TopologicalSpace S']
    [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] (σ : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S')
    {a' b' : Fin (D.genus + 1 - 1) → Set S'} {B' : Set S'}
    {V' : Set (SymmetricProductSpace S' (D.genus + 1 - 1))}
    {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S' => TangentSpace 𝓘(ℝ, ℂ) p}
    {z' : S'} {π ρ : Equiv.Perm (Fin (D.genus + 1 - 1))}
    (ha : ∀ k, a' k = σ '' range (D.lower (π k))) (hb : ∀ k, b' k = σ '' range (D.upper (ρ k)))
    (hne : ∃ F, IsNearlySymmetric a' b' B' V' g' F)
    (hcl : Disjoint (closure V') (torus a' ∪ torus b'))
    {U' : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace S' (D.genus + 1 - 1)))}
    (hU' : GenericPaths.IsNeighbourhood SymmetricProductSpace.mk a' b' z'
      {F | IsNearlySymmetric a' b' B' V' g' F} U') :
    ∃ J ∈ GenericPaths D, ∃ J' : EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
        (SymmetricProductSpace S' (D.genus + 1 - 1)),
      Intertwines (realDiffeomorph (Transport.symMap (d := D.genus + 1 - 1) σ)) J J' ∧
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V' g' J' ∧
        (∀ r ∈ Icc (0 : ℝ) 1, J' r ∈ U') ∧
        GenericPaths.IsTransverse SymmetricProductSpace.mk a' b' J' := by
  obtain ⟨U, hU⟩ := FloerTheory.GenericPaths.exists_isNeighbourhoodFor D
  obtain ⟨W, hW, rfl⟩ := hU.1
  obtain ⟨W', hW', rfl⟩ := hU'.1
  have hcD : CompactSpace D.Surface := (AnalyticBridge.pointed D hd).isOfType.compactSpace
  have hcS : CompactSpace S' := σ.toHomeomorph.compactSpace
  -- the second choice of data on the first surface
  obtain ⟨g₂, hg₂⟩ := Transport.exists_isImageMetric σ.symm g'
  have ha' := Transport.eq_symm_image (a := range ∘ D.lower) ha
  have hb' := Transport.eq_symm_image (a := range ∘ D.upper) hb
  obtain ⟨F₂, ⟨hB₂fin, hB₂off, hV₂o, hV₂d, hV₂B, hV₂T, -⟩, -⟩ :=
    Transport.exists_isNearlySymmetric_symMap ha' hb' rfl rfl hg₂ hne
  obtain ⟨F', hF'⟩ := hne
  obtain ⟨F₁, ⟨hBfin, hBoff, hVo, hVd, hVB, hVT, hg⟩, -⟩ := id D.exists_isNearlySymmetric
  set Φ := realDiffeomorph (Transport.symMap (d := D.genus + 1 - 1) σ) with hΦ
  set V₂ := Transport.symMap (d := D.genus + 1 - 1) σ.symm '' V' with hV₂
  have hcl₂ : Disjoint (closure V₂) (torus (range ∘ D.lower) ∪ torus (range ∘ D.upper)) := by
    rw [show closure V₂ = Transport.symMap σ.symm '' closure V' from
      ((Transport.symMap (d := D.genus + 1 - 1) σ.symm).toHomeomorph.image_closure _).symm,
      Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ (hxT | hxT)
    · exact Set.disjoint_left.1 hcl hx (Or.inl ((Transport.symMap σ).apply_symm_apply x ▸
        Transport.mapsTo_symMap (σ := σ) (a := range ∘ D.lower) ha hxT))
    · exact Set.disjoint_left.1 hcl hx (Or.inr ((Transport.symMap σ).apply_symm_apply x ▸
        Transport.mapsTo_symMap (σ := σ) (a := range ∘ D.upper) hb hxT))
  let A : AnalyticData (AnalyticBridge.pointed D hd) :=
    { marked := D.marked ∪ σ.symm '' B'
      nearDiagonal := D.nearDiagonal ∪ V₂
      metric := D.metric
      isData := by
        refine ⟨hBfin.union hB₂fin, disjoint_union_left.2 ⟨hBoff, hB₂off⟩, hVo.union hV₂o,
          hVd.trans subset_union_left, ?_, disjoint_union_left.2 ⟨hVT, hV₂T⟩, hg⟩
        rintro _ ⟨p, ⟨k, hk | hk⟩, rfl⟩
        · exact Or.inl (hVB ⟨p, ⟨k, hk⟩, rfl⟩)
        · exact Or.inr (hV₂B ⟨p, ⟨k, hk⟩, rfl⟩)
      meetsEveryRegion := fun x hx => by
        obtain ⟨z, hz, hz'⟩ := D.meetsEveryRegion x hx
        exact ⟨z, Or.inl hz, hz'⟩
      disjoint_closure := by
        rw [closure_union]
        exact disjoint_union_left.2 ⟨D.disjoint_closure, hcl₂⟩
      w_mem := fun _ => Or.inl D.basepoint_mem_marked }
  -- near the complex structure
  have hC : IsAlmostComplexPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (complexStructurePath D.SymProduct) :=
    (ComplexStructurePath.isNearlySymmetricPathFor_smul_I hVd D.metric).1
  have h1 : ∀ᶠ J : EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct in
      𝓝 (show EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct from
        complexStructurePath D.SymProduct),
      IsAlmostComplexPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J → ∀ r ∈ Icc (0 : ℝ) 1, J r ∈ W :=
    eventually_forall_mem hC hW fun _ _ => hU.2.1.2
  have h2 : ∀ᶠ J : EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct in
      𝓝 (show EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct from
        complexStructurePath D.SymProduct),
      IsAlmostComplexPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J →
        (∀ r ∈ Icc (0 : ℝ) 1, pullbackPath Φ.symm J r ∈ W') ∧
        ((∀ r ∈ Icc (0 : ℝ) 1, ∀ x ∈ V₂, ∀ v : Fin (D.genus + 1 - 1) → ℂ,
            J r x v = Complex.I • v) →
          IsNearlySymmetricPathFor SymmetricProductSpace.mk V' g' (pullbackPath Φ.symm J)) := by
    have hC' := ComplexStructurePath.isNearlySymmetricPathFor_smul_I hF'.1.2.2.2.1 g'
    have hpush : pullbackPath Φ.symm (complexStructurePath D.SymProduct) =
        complexStructurePath (SymmetricProductSpace S' (D.genus + 1 - 1)) :=
      (eq_pullbackPath (intertwines_smul_I (Transport.symMap (d := D.genus + 1 - 1) σ)).symm).symm
    have ht := tendsto_pullbackPath Φ.symm hC
    rw [hpush] at ht
    have e1 := eventually_forall_mem hC'.1 hW' fun _ _ => hU'.2.1.2
    have e2 := eventually_nhdsWithin_iff.1 (FloerAnalysis.eventually_isNearlySymmetricPathFor
      (g := g') hF'.1.2.2.1 hF'.1.2.2.2.1 hC')
    refine eventually_nhdsWithin_iff.1 ((eventually_mem_nhdsWithin.and
      (ht.eventually (e1.and e2))).mono fun J hJ => ?_)
    have hint : Intertwines Φ J (pullbackPath Φ.symm J) :=
      (intertwines_pullbackPath Φ.symm J).symm
    have hac := isAlmostComplexPath_of_intertwines hint hJ.1
    refine ⟨hJ.2.1 hac, fun hV => hJ.2.2 (mem_smoothPaths_iff.2 ⟨hac, fun r hr y hy v => ?_⟩)⟩
    obtain ⟨x, rfl⟩ := Φ.surjective y
    obtain ⟨w, rfl⟩ := ModuliTransport.mfderiv_surjective Φ x v
    have hx : x ∈ V₂ := ⟨Φ x, hy, (Transport.symMap σ).symm_apply_apply x⟩
    refine (hint r x w).symm.trans ?_
    rw [hV r hr x hx w]
    exact intertwines_smul_I (Transport.symMap (d := D.genus + 1 - 1) σ) r x w
  have himage : ∀ (a : Fin (D.genus + 1 - 1) → Set D.Surface)
      (c : Fin (D.genus + 1 - 1) → Set S') (τ : Equiv.Perm (Fin (D.genus + 1 - 1))),
      (∀ k, c k = σ '' a (τ k)) → Φ.toHomeomorph '' torus a = torus c := fun a c τ h =>
    (Transport.mapsTo_symMap h).image_subset.antisymm fun y hy =>
      ⟨_, Transport.mapsTo_symMap_symm h hy, Φ.apply_symm_apply y⟩
  obtain ⟨J, ⟨hJ1, hJ2⟩, hJ, hJT⟩ := A.exists_generic_near_complexStructure
    (FloerTheory.GenericPaths.holdsForGenericPath_isTransverse A) (h1.and h2)
  obtain ⟨hJW', hJ'⟩ := hJ2 hJ.1
  specialize hJ' fun r hr x hx => hJ.2.1 r hr x (Or.inr hx)
  have hint : Intertwines Φ J (pullbackPath Φ.symm J) := (intertwines_pullbackPath Φ.symm J).symm
  have hJD : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J :=
    (AnalyticBridge.data D hd).isPath_of_subset subset_union_left hJ
  refine ⟨J, ⟨hJD, ⟨_, hU, fun r hr => ⟨?_, hJ1 hJ.1 r hr⟩⟩, hJT⟩, _, hint, hJ',
    fun r hr => ⟨?_, hJW' r hr⟩, isTransverse_of_intertwines hint hJ.1 ?_ ?_ hJT⟩
  · exact ((HoldsForGenericPath.nearlySymmetricPaths_eq_setOf D.exists_isNearlySymmetric).ge
      hJD).2 r hr
  · exact ((HoldsForGenericPath.nearlySymmetricPaths_eq_setOf ⟨F', hF'⟩).ge hJ').2 r hr
  · exact himage _ _ π ha
  · exact himage _ _ ρ hb

/-- The same with a number of circles that is only equal to that of the diagram. -/
theorem exists_generic_carries (hd : 0 < D.genus + 1 - 1) {S' : Type*} [TopologicalSpace S']
    [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d' : ℕ} (e : d' = D.genus + 1 - 1)
    {h : D.Surface ≃ₜ S'} (h1 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (h2 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h.symm) {a' b' : Fin d' → Set S'} {B' : Set S'}
    {V' : Set (SymmetricProductSpace S' d')}
    {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S' => TangentSpace 𝓘(ℝ, ℂ) p}
    {z' : S'} (π ρ : Fin d' ≃ Fin (D.genus + 1 - 1)) (ha : ∀ k, a' k = h '' range (D.lower (π k)))
    (hb : ∀ k, b' k = h '' range (D.upper (ρ k)))
    (hne : ∃ F, IsNearlySymmetric a' b' B' V' g' F)
    (hcl : Disjoint (closure V') (torus a' ∪ torus b'))
    {U' : Set (EndomorphismField 𝓘(ℝ, Fin d' → ℂ) (SymmetricProductSpace S' d'))}
    (hU' : GenericPaths.IsNeighbourhood SymmetricProductSpace.mk a' b' z'
      {F | IsNearlySymmetric a' b' B' V' g' F} U') :
    ∃ J ∈ GenericPaths D, ∃ J' : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) (SymmetricProductSpace S' d'),
      IntertwinesPaths h J J' ∧ IsNearlySymmetricPathFor SymmetricProductSpace.mk V' g' J' ∧
        (∀ r ∈ Icc (0 : ℝ) 1, J' r ∈ U') ∧
        GenericPaths.IsTransverse SymmetricProductSpace.mk a' b' J' := by
  subst e
  let σ : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S' := ⟨h.toEquiv, (Transport.contMDiff_omega h1).of_le le_top,
    (Transport.contMDiff_omega h2).of_le le_top⟩
  obtain ⟨J, hJ, J', hint, hns, hU, ht⟩ := exists_generic_both D hd σ ha hb hne hcl hU'
  exact ⟨J, hJ, J', ⟨realDiffeomorph (Transport.symMap (d := D.genus + 1 - 1) σ),
    fun x => (Conjugation.carries_iff_eq h x _).2 rfl, fun r _ => hint r⟩, hns, hU, ht⟩

/-- **Generic paths that are the images of one another.**  Two records of one embedded diagram
whose surfaces are biholomorphic over it have generic paths that correspond. -/
theorem exists_intertwinesPaths {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation}
    {h : D.Surface ≃ₜ D'.Surface}
    (hI : IsImageDiagram (BasedDiffeomorphism.id X).toDiffeomorph D D' h)
    (h1 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (h2 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h.symm) :
    ∃ J ∈ GenericPaths D, ∃ J' ∈ GenericPaths D', IntertwinesPaths h J J' := by
  have hinj := D'.isDiagram.complexStructure.isEmbedding.injective
  have himage : ∀ {c : Circle → D.Surface} {c' : Circle → D'.Surface},
      range (D'.inclusion ∘ c') = (BasedDiffeomorphism.id X).toDiffeomorph ''
        range (D.inclusion ∘ c) → range c' = h '' range c := fun {c c'} e => by
    refine hinj.image_injective ?_
    rw [← range_comp, e, ← range_comp, ← range_comp, ← range_comp]
    exact congrArg (fun u : D.Surface → X.carrier => range (u ∘ c)) hI.2.2.2.1.symm
  have hd' : ∀ {γ : Fin (D.genus + 1 - 1) → Circle → D.Surface},
      (Pairwise fun i j => Disjoint (range (D.inclusion ∘ γ i)) (range (D.inclusion ∘ γ j))) →
      Pairwise fun i j => Disjoint
        ((BasedDiffeomorphism.id X).toDiffeomorph '' range (D.inclusion ∘ γ i))
        ((BasedDiffeomorphism.id X).toDiffeomorph '' range (D.inclusion ∘ γ j)) :=
    fun hγ i j hij => disjoint_image_of_injective (EquivLike.injective _) (hγ hij)
  obtain ⟨π, hπ⟩ := IsConjugateDiagram.exists_equiv_of_range_eq
    (hd' D.isDiagram.isPointed.lower_disjoint) D'.isDiagram.isPointed.lower_disjoint
    (fun _ => (range_nonempty _).image _) (fun _ => range_nonempty _) hI.2.2.2.2.1.symm
  obtain ⟨ρ, hρ⟩ := IsConjugateDiagram.exists_equiv_of_range_eq
    (hd' D.isDiagram.isPointed.upper_disjoint) D'.isDiagram.isPointed.upper_disjoint
    (fun _ => (range_nonempty _).image _) (fun _ => range_nonempty _) hI.2.2.2.2.2.1.symm
  rcases Nat.eq_zero_or_pos D.genus with h0 | h0
  · obtain ⟨J, hJ⟩ := GenericPaths.nonempty_of_genus_eq_zero D h0
    obtain ⟨J', hJ'⟩ := GenericPaths.nonempty_of_genus_eq_zero D' (hI.1.trans h0)
    obtain ⟨F, hF⟩ := exists_diffeomorph_carries_of_mdifferentiable (n := D.genus + 1 - 1)
      (n' := D'.genus + 1 - 1) h1 h2 (by rw [hI.1])
    exact ⟨J, hJ, J', hJ', F, hF, fun r _ x v => funext fun k =>
      (Fin.cast (by rw [hI.1, h0]) k : Fin 0).elim0⟩
  · obtain ⟨U', hU'⟩ := FloerTheory.GenericPaths.exists_isNeighbourhoodFor D'
    obtain ⟨J, hJ, J', hJJ, hns, hU, ht⟩ := exists_generic_carries D (by omega)
      (d' := D'.genus + 1 - 1) (by rw [hI.1]) h1 h2 π ρ (fun k => himage (hπ k))
      (fun k => himage (hρ k)) D'.exists_isNearlySymmetric D'.disjoint_closure hU'
    exact ⟨J, hJ, J', ⟨hns, ⟨U', hU', hU⟩, ht⟩, hJJ⟩

/-- **A change of the data at one complex structure.**  Vertices on records of one embedded diagram
with biholomorphic surfaces reach one another. -/
theorem isReachable_of_isImageDiagram {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}
    {n n' : FloerVertex X f s} {h : n.diagram.Surface ≃ₜ n'.diagram.Surface}
    (hI : IsImageDiagram (BasedDiffeomorphism.id X).toDiffeomorph n.diagram n'.diagram h)
    (h1 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (h2 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h.symm) :
    n.IsReachable n' := by
  obtain ⟨J, hJ, J', hJ', hJJ⟩ := exists_intertwinesPaths hI h1 h2
  have e1 : n.IsReachable { n with path := J, mem_generic := hJ } :=
    FloerVertex.isReachable_of_diagram_eq rfl
  have e2 : FloerVertex.IsReachable { n' with path := J', mem_generic := hJ' } n' :=
    FloerVertex.isReachable_of_diagram_eq rfl
  exact e1.trans (.trans (.of_move (.tautological _ { n' with path := J', mem_generic := hJ' }
    (BasedDiffeomorphism.id X) (BasedDiffeomorphism.isIsotopicToId_id X) ⟨h, hI, h1, h2, hJJ⟩)) e2)

end FurtherTheory.FloerNaturality

end
