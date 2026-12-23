/-
Signed hat counts of a decomposed capping as those of the capping of the diagram.
-/
import Canon.Lemmas.FloerApplications.Signs.RatioSign
import Canon.Lemmas.FloerApplications.Signs.Triangle.Matching
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Count.Proofs.Characters
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Count.Proofs.MatchedPolygons

/-!
# Equal signed counts on the two cappings

Near the complex structure a capping over a nice picture counts between two generators over the
outside of the region the signs of the domains of index one.  A system of the capping of the
diagram differs from one with the pushed signs by signs of generators and additive signs of
functions on the regions.  Read at the pushed sum of the domain of a class these twist the other
system, which then has at matched polygons the signs of the given system.

## Main results

* `FarFloer.Sutured.eventually_signedCount_eq_sum_extend`: the counts over a picture.
* `FarFloer.Sutured.exists_system_counts`: a system with the counts of the given one.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Cells FloerAnalysis.Orientation
  Sutured SymmetricProductSpace
open _root_.Sutured.BalancedDiagram _root_.Sutured.BalancedDiagram.NicePicture
open FarFloer.Based (AnalyticData Systems cappedDiagram IsHatClass)

noncomputable section

namespace FarFloer.Sutured

section OverPicture

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {C₀ : SurfaceCut D.Surface}
  {N : NicePicture D C₀} {M' : Type} [TopologicalSpace M']
  [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
  {o' : Manifold.Orientation (𝓡∂ 3) M'} {γ' : SuturedManifold o'} {E : BalancedDiagram γ'}
  [Nonempty E.Surface] {L : N.LiftedPair E.Surface} {K : Set E.Surface} (C : E.Capping K)
  {hd : E.size = D.size} (hl : ∀ k, range (E.lower k) = L.pair.circles false (Fin.cast hd k))
  (hu : ∀ k, range (E.upper k) = L.pair.circles true (Fin.cast hd k))
  {x y : E.Generator} {x₀ y₀ : SymmetricProductSpace E.Surface D.size}
  (hpx : points x₀ = points x.1) (hpy : points y₀ = points y.1)
  (hK : IsCompact K)
  (hKout : ∀ p ∉ K, p ∉ Manifold3.circleSet E.lower ∪ Manifold3.circleSet E.upper →
    p ∈ E.outerRegions)
  (hreal : RealisesDomains E K) (hE : E.IsAdmissible)
  (hout : ∀ p, p ∈ points x₀ ∨ p ∈ points y₀ →
    L.proj p ∉ closure (N.inclusion '' C₀.region))
  (hedge : ∀ b, C₀.freeEdge b ⊆ frontier C₀.region)
  (hsep : (∀ z ∈ (L.sheet false).source ∩ (L.sheet true).source, ∀ p ∈ interior C₀.region,
    L.proj z ≠ N.inclusion p) ∨ Function.Injective L.proj)
  (hfree : ∀ b i t, N.coarse.curve b i t ∉ N.inclusion '' C₀.freeEdge b)

include hl hu hpx hpy hK hKout hreal hE hout hedge hsep hfree in
/-- **The counts over a picture.**  Near the complex structure every system counts between the two
ends the signs of the domains of index one. -/
theorem eventually_signedCount_eq_sum_extend {h : 0 < E.size}
    (A : AnalyticData (cappedDiagram C h)) :
    ∀ᶠ (J : EndomorphismPath 𝓘(ℝ, Fin E.size → ℂ) (SymmetricProductSpace C.Closed E.size)) in
      𝓝[{J | A.IsPath J}]
        complexStructurePath (d := E.size) (SymmetricProductSpace C.Closed E.size),
      ∀ os : Systems A, os.signedCount J (C.generatorEquiv x) (C.generatorEquiv y)
          (IsHatClass (cappedDiagram C h) (C.generatorEquiv x) (C.generatorEquiv y)) =
        ∑ᶠ f ∈ L.indexOneDomains x₀ y₀,
          polygonSign A os (C.generatorEquiv x) (C.generatorEquiv y) (C.extend f) := by
  have hx := mem_tori_of_points_eq hl hu hpx
  have hy := mem_tori_of_points_eq hl hu hpy
  have hfin : (L.indexOneDomains x₀ y₀).Finite :=
    ((L.bijOn_indexOneDomains hx hy hout hedge hsep hfree).finite_iff_finite).2
      (finite_indexOneDomains ⟨L.map_mem_torus hx.1, L.map_mem_torus hx.2⟩
        ⟨L.map_mem_torus hy.1, L.map_mem_torus hy.2⟩)
  have hev := eventually_signedCount_eq_polygonSigns A (x := C.generatorEquiv x)
    (y := C.generatorEquiv y) (hfin.image C.extend) ?_ ?_ ?_
  · filter_upwards [hev] with J hJ os
    rw [hJ os, finsum_mem_image fun f hf g hg hfg =>
      eq_of_extend_eq C hl hu hpx hpy hreal hf hg fun q _ => congrFun hfg q]
  · rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ heq
    rw [eq_of_extend_eq C hl hu hpx hpy hreal hf hg heq]
  · rintro _ ⟨f, hf, rfl⟩
    exact ⟨exists_isHatClass_extend C hl hu hpx hpy hK h hreal hout hf,
      isPolygonDomain_extend_of_mem C hl hu hpx hpy hK hreal hout hedge hsep hfree h hf,
      hasNoFlatDomainsBelow_cappedDiagram C hl hu hKout hK h hE _⟩
  · intro φ hφ F hF hpos
    obtain ⟨f, hf, heq⟩ := exists_mem_indexOneDomains_of_isHatClass C hl hu hpx hpy hKout hK h
      hout hedge hsep hfree hφ hF hpos
    exact ⟨_, mem_image_of_mem _ hf, heq⟩

end OverPicture

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
  {o' : Manifold.Orientation (𝓡∂ 3) M'}
  {γ : SuturedManifold o} {γ' : SuturedManifold o'} {S : DecomposingSurface γ}
  {D : BalancedDiagram γ} [Nonempty D.Surface] {C : SurfaceCut D.Surface}
  {D' : BalancedDiagram γ'} [Nonempty D'.Surface]
  (e : D'.Surface ≃ₜ C.Decomposed) (N : D.NicePicture C)
  (he : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (C.proj ∘ e)) {hd : D'.size = D.size}
  (hel : ∀ k, e '' range (D'.lower k) = C.lowerLift (range ∘ D.lower) (Fin.cast hd k))
  (heu : ∀ k, e '' range (D'.upper k) = C.upperLift (range ∘ D.upper) (Fin.cast hd k))
  (ha : D.IsAdaptedTo C S)
  {K : Set D.Surface} (Cap : D.Capping K) {K' : Set D'.Surface} (Cap' : D'.Capping K')
  (hK : IsCompact K)
  (hKout : ∀ p ∉ K, p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper →
    p ∈ D.outerRegions)
  (hreal : RealisesDomains D K) (hD : D.IsAdmissible) (hK' : IsCompact K')
  (hKout' : ∀ p ∉ K', p ∉ Manifold3.circleSet D'.lower ∪ Manifold3.circleSet D'.upper →
    p ∈ D'.outerRegions)
  (hreal' : RealisesDomains D' K') (hD' : D'.IsAdmissible)
  (Φ : D'.Generator ≃ ↥(outerGenerators S D))
  (hΦ : ∀ a, points (Φ a).1.1 = (points a.1).map fun p => C.proj (e p))
  {h : 0 < D.size} {h' : 0 < D'.size}
  {A : AnalyticData (cappedDiagram Cap h)} (A' : AnalyticData (cappedDiagram Cap' h'))
  (oC : Systems A)

include e N he hel heu ha hK hKout hK' hKout' hΦ in
/-- A system of the decomposed capping whose signs are the pushed ones twisted by the additive
signs of the given system. -/
theorem exists_twisted_system (os' : Systems A')
    (G : (cappedDiagram Cap h).Generator → (Cap.Closed → ℤ) → ℤˣ)
    (k : (cappedDiagram Cap h).Generator → ℤˣ) (hG : ∀ x f g, G x (f + g) = G x f * G x g)
    (hGeq : ∀ x f g, EqOn f g (offCurves (range ∘ Cap.lower) (range ∘ Cap.upper)) → G x f = G x g)
    (hrel : ∀ x y f, (Based.Cells.cellPair (cappedDiagram Cap h)).IsRegionConstant f →
      (Based.Cells.cellPair (cappedDiagram Cap h)).HasDefect x.1 y.1 f → G x = G y) :
    ∃ oC' : Systems A', ∀ (a b : D'.Generator)
      (φ : WhitneyClass (torus (range ∘ Cap'.lower)) (torus (range ∘ Cap'.upper))
        (Cap'.generatorEquiv a).1 (Cap'.generatorEquiv b).1) (F : Cap'.Closed → ℤ),
      IsDomain (range ∘ Cap'.lower) (range ∘ Cap'.upper) φ F →
      HasSignRatio (x := Cap'.generatorEquiv a) (y := Cap'.generatorEquiv b) os' oC' φ
        (k (Cap.generatorEquiv (Φ a).1) * k (Cap.generatorEquiv (Φ b).1) *
          G (Cap.generatorEquiv (Φ a).1) (pushedDomain e Cap Cap' F)) := by
  classical
  let gen : (cappedDiagram Cap' h').Generator → (cappedDiagram Cap h).Generator :=
    fun x => Cap.generatorEquiv (Φ (Cap'.generatorEquiv.symm x)).1
  have hgen : ∀ a, gen (Cap'.generatorEquiv a) = Cap.generatorEquiv (Φ a).1 := fun a => by
    simp only [gen, Equiv.symm_apply_apply]
  have hcongr : ∀ (z : (cappedDiagram Cap h).Generator) {F F' : Cap'.Closed → ℤ} (c : ℤ),
      (∀ q ∈ offCurves (range ∘ Cap'.lower) (range ∘ Cap'.upper), F q = F' q + c) →
      G z (pushedDomain e Cap Cap' F) = G z (pushedDomain e Cap Cap' F') := fun z {F F'} c hc =>
    hGeq z _ _ (pushedDomain_congr e Cap Cap' hel heu ha c hc)
  let dom : ∀ ⦃x y : (cappedDiagram Cap' h').Generator⦄,
      WhitneyClass (torus (range ∘ Cap'.lower)) (torus (range ∘ Cap'.upper)) x.1 y.1 →
        Cap'.Closed → ℤ := fun x y φ => (exists_isDomain φ).choose
  have hdom : ∀ ⦃x y : (cappedDiagram Cap' h').Generator⦄
      (φ : WhitneyClass (torus (range ∘ Cap'.lower)) (torus (range ∘ Cap'.upper)) x.1 y.1),
      IsDomain (range ∘ Cap'.lower) (range ∘ Cap'.upper) φ (dom φ) := fun x y φ =>
    (exists_isDomain φ).choose_spec
  let κ : ∀ ⦃x y : (cappedDiagram Cap' h').Generator⦄,
      WhitneyClass (torus (range ∘ Cap'.lower)) (torus (range ∘ Cap'.upper)) x.1 y.1 → ℤˣ :=
    fun x y φ => k (gen x) * k (gen y) * G (gen x) (pushedDomain e Cap Cap' (dom φ))
  have hmul : ∀ ⦃x y z : (cappedDiagram Cap' h').Generator⦄
      (φ : WhitneyClass (torus (range ∘ Cap'.lower)) (torus (range ∘ Cap'.upper)) x.1 y.1)
      (φ' : WhitneyClass (torus (range ∘ Cap'.lower)) (torus (range ∘ Cap'.upper)) y.1 z.1),
      κ (x := x) (y := z) (juxtapose φ φ') = κ φ * κ φ' := fun x y z φ φ' => by
    simp only [κ]
    have heqG : G (gen y) = G (gen x) := by
      obtain ⟨a, rfl⟩ := Cap'.generatorEquiv.surjective x
      obtain ⟨b, rfl⟩ := Cap'.generatorEquiv.surjective y
      obtain ⟨hf, hdef⟩ := hasDefect_pushedDomain e Cap Cap' hel heu ha he N hK hKout hK' hKout'
        (h := h) (hΦ a) (hΦ b) (hdom φ)
      rw [hgen, hgen]
      exact (hrel _ _ _ hf hdef).symm
    rw [hcongr _ 0 (F' := dom φ + dom φ') fun q hq => by
        rw [(hdom (juxtapose φ φ')).eqOn (isDomain_juxtapose x.2 y.2 z.2 (hdom φ) (hdom φ')) hq,
          add_zero], pushedDomain_add, hG, heqG]
    calc k (gen x) * k (gen z) * (G (gen x) (pushedDomain e Cap Cap' (dom φ)) *
          G (gen x) (pushedDomain e Cap Cap' (dom φ')))
        = k (gen x) * (k (gen y) * k (gen y)) * k (gen z) *
          (G (gen x) (pushedDomain e Cap Cap' (dom φ)) *
          G (gen x) (pushedDomain e Cap Cap' (dom φ'))) := by rw [Int.units_mul_self, mul_one]
      _ = _ := by ac_rfl
  have hdomc : ∀ ⦃x y : (cappedDiagram Cap' h').Generator⦄
      (φ φ' : WhitneyClass (torus (range ∘ Cap'.lower)) (torus (range ∘ Cap'.upper)) x.1 y.1)
      (F F' : Cap'.Closed → ℤ) (c : ℤ),
      IsDomain (range ∘ Cap'.lower) (range ∘ Cap'.upper) φ F →
      IsDomain (range ∘ Cap'.lower) (range ∘ Cap'.upper) φ' F' →
      (∀ q ∈ offCurves (range ∘ Cap'.lower) (range ∘ Cap'.upper), F' q = F q + c) →
      κ φ' = κ φ := fun x y φ φ' F F' c hF hF' hc => by
    simp only [κ]
    exact congrArg (k (gen x) * k (gen y) * ·) (hcongr _ c fun q hq => by
      rw [(hdom φ').eqOn hF' hq, hc q hq, (hdom φ).eqOn hF hq])
  obtain ⟨oC', hoC'⟩ := Signs.exists_orientation_of_character
    (a := Cap'.lower) (b := Cap'.upper) (cappedDiagram Cap' h').isCurveFamily_lower
    (cappedDiagram Cap' h').isCurveFamily_upper (cappedDiagram Cap' h').crosses os'
    (κ := κ)
    hmul hdomc
  refine ⟨oC', fun a b φ F hF => ?_⟩
  have hr := hoC' (x := Cap'.generatorEquiv a) (y := Cap'.generatorEquiv b) φ
  simp only [κ] at hr
  rw [hgen, hgen, hcongr _ 0 (F' := F) fun q hq => by rw [(hdom φ).eqOn hF hq, add_zero]] at hr
  exact hr

include e N he hel heu ha hK hKout hreal hD hK' hKout' hreal' hD' hΦ in
/-- **Equal counts.**  Some system of the decomposed capping counts near the complex structure
between any two generators what the given system counts between their images. -/
theorem exists_system_counts :
    ∃ oC' : Systems A',
      ∀ᶠ (J' : EndomorphismPath 𝓘(ℝ, Fin D'.size → ℂ)
          (SymmetricProductSpace Cap'.Closed D'.size)) in 𝓝[{J | A'.IsPath J}]
        complexStructurePath (d := D'.size) (SymmetricProductSpace Cap'.Closed D'.size),
      ∀ᶠ (J : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ)
          (SymmetricProductSpace Cap.Closed D.size)) in 𝓝[{J | A.IsPath J}]
        complexStructurePath (d := D.size) (SymmetricProductSpace Cap.Closed D.size),
      ∀ a b : D'.Generator,
        oC'.signedCount J' (Cap'.generatorEquiv a) (Cap'.generatorEquiv b)
            (IsHatClass (cappedDiagram Cap' h') (Cap'.generatorEquiv a) (Cap'.generatorEquiv b)) =
          oC.signedCount J (Cap.generatorEquiv (Φ a).1) (Cap.generatorEquiv (Φ b).1)
            (IsHatClass (cappedDiagram Cap h) (Cap.generatorEquiv (Φ a).1)
              (Cap.generatorEquiv (Φ b).1)) := by
  classical
  obtain ⟨os', os, hpush⟩ := exists_cappedSystems e Cap Cap' he hel heu ha A A'
  obtain ⟨G, k, hG, hGeq, -, hrel, hk⟩ := exists_diskSign_characters os oC
  obtain ⟨oC', hoC'⟩ := exists_twisted_system e N he hel heu ha Cap Cap' hK hKout hK' hKout' Φ hΦ
    A' os' G k hG hGeq hrel
  refine ⟨oC', ?_⟩
  have hε := isLocalDiffeomorph_proj_comp e he
  set L' := N.decomposedPair e hε ha.disjoint_lower ha.disjoint_upper
  obtain ⟨hedge, hfree⟩ := freeEdge_facts N ha
  obtain ⟨hl', hu'⟩ := range_eq_decomposedPair e N hε ha hel heu
  obtain ⟨Ψ₀, hΨ₀, -⟩ := FloerAnalysis.exists_equiv_indexOneDomains (S := D'.Surface) hd hl' hu'
  have : Finite D'.Generator :=
    have := (cappedDiagram Cap' h').finite_generator
    Finite.of_equiv _ Cap'.generatorEquiv.symm
  have hα : ∀ a, ∀ p ∈ points (Φ a).1.1, p ∉ C.region := fun a =>
    (mem_outerGenerators_iff_forall ha _).1 (Φ a).2
  have hout' : ∀ a b p, p ∈ points (Ψ₀ a).1 ∨ p ∈ points (Ψ₀ b).1 →
      L'.proj p ∉ closure (N.inclusion '' C.region) := fun a b =>
    proj_notMem_closure_of_outer e N (hα a) (hα b) (hΨ₀ a) (hΨ₀ b) (hΦ a) (hΦ b)
  have hout : ∀ a b p, p ∈ points (Φ a).1.1 ∨ p ∈ points (Φ b).1.1 →
      N.surfacePair.proj p ∉ closure (N.inclusion '' C.region) := fun a b p hp hc =>
    hp.elim (fun hp => hα a p hp (N.mem_bounded_iff.1 hc))
      fun hp => hα b p hp (N.mem_bounded_iff.1 hc)
  have hev' := eventually_all.2 fun ab : D'.Generator × D'.Generator =>
    eventually_signedCount_eq_sum_extend Cap' hl' hu' (hΨ₀ ab.1) (hΨ₀ ab.2) hK' hKout' hreal' hD'
      (hout' ab.1 ab.2) hedge
      (Or.inl (N.sep_decomposedPair e hε ha.disjoint_lower ha.disjoint_upper)) hfree A'
  have hev := eventually_all.2 fun ab : D'.Generator × D'.Generator =>
    eventually_signedCount_eq_sum_extend (E := D) (L := N.surfacePair) (hd := rfl) Cap
      (fun _ => rfl) (fun _ => rfl) (x := (Φ ab.1).1) (y := (Φ ab.2).1) rfl rfl hK hKout hreal hD
      (hout ab.1 ab.2) hedge (Or.inr N.injective_surfacePair) hfree A
  filter_upwards [hev'] with J' hJ'
  filter_upwards [hev] with J hJ
  intro a b
  obtain ⟨Ψ, hΨ, hΨf⟩ := exists_bijOn_indexOneDomains e N hε ha (hα a) (hα b) (hΨ₀ a) (hΨ₀ b)
    (hΦ a) (hΦ b) (Ψ₀ a).2 (Ψ₀ b).2
  rw [hJ' (a, b) oC', hJ (a, b) oC]
  refine finsum_mem_eq_of_bijOn Ψ hΨ fun f hf => ?_
  -- the systems and the additive signs at the two discs
  obtain ⟨φ₁, hhat', hdom'⟩ :=
    exists_isHatClass_extend Cap' hl' hu' (hΨ₀ a) (hΨ₀ b) hK' h' hreal' (hout' a b) hf
  have hpoly' := isPolygonDomain_extend_of_mem Cap' hl' hu' (hΨ₀ a) (hΨ₀ b) hK' hreal' (hout' a b)
    hedge (Or.inl (N.sep_decomposedPair e hε ha.disjoint_lower ha.disjoint_upper)) hfree h' hf
  obtain ⟨φ₂, hhat, hdom⟩ := exists_isHatClass_extend (E := D) (L := N.surfacePair) (hd := rfl)
    Cap (fun _ => rfl) (fun _ => rfl) (x := (Φ a).1) (y := (Φ b).1) rfl rfl hK h hreal (hout a b)
    (hΨ.mapsTo hf)
  have hpoly := isPolygonDomain_extend_of_mem (E := D) (L := N.surfacePair) (hd := rfl) Cap
    (fun _ => rfl) (fun _ => rfl) (x := (Φ a).1) (y := (Φ b).1) rfl rfl hK hreal (hout a b) hedge
    (Or.inr N.injective_surfacePair) hfree h (hΨ.mapsTo hf)
  obtain ⟨ψ', u', hψ', hu'm, -⟩ := exists_class_of_isPolygonDomain A' hpoly'
  obtain ⟨ψ, u, hψ, hu, -⟩ := exists_class_of_isPolygonDomain A hpoly
  have hμ' := (hhat'.1 1).2 rfl
  have hμ := (hhat.1 1).2 rfl
  have hhatψ : IsHatClass (cappedDiagram Cap h) _ _ ψ :=
    Based.isHatClass_of_isDomain hdom hμ
      (fun _ => Cap.extend_of_notMem _ (by simpa using Cap.base_notMem)) hψ
  rw [(polygonSign_eq A' oC' hdom' hμ' hpoly' hψ' hu'm).1,
    (polygonSign_eq A oC hdom hμ hpoly hψ hu).1,
    hk _ A.isPath_complexStructurePath _ _ ψ _ hψ hhatψ _ ⟨u, hu, rfl⟩,
    Signs.diskSign_eq_mul_of_hasSignRatio (hoC' a b ψ' _ hψ'),
    ← (polygonSign_eq A' os' hdom' hμ' hpoly' hψ' hu'm).1,
    ← (polygonSign_eq A os hdom hμ hpoly hψ hu).1,
    polygonSign_pushed e N hε ha (hα a) (hα b) (hΨ₀ a) (hΨ₀ b) (hΦ a) (hΦ b) hel heu Cap Cap' hK
      hreal hK' hreal' hpush hf (hΨ.mapsTo hf) (hΨf f hf)]
  -- the pushed sum is the matched domain
  obtain ⟨hfK', -⟩ := exists_disc_of_isCountedDomain hl' hu' (hΨ₀ a) (hΨ₀ b) hreal' hf.2
  have hf0 : ∀ p ∉ Cap'.map.source, f p = 0 := fun p hp => by
    by_cases hpo : p ∈ L'.pair.off
    · exact hfK' p hpo fun hpK => hp (Cap'.subset_source hpK)
    · rw [hf.1, indicator_of_notMem hpo]
  rw [pushedDomain_extend e Cap Cap' hf0, hGeq _ _ (Cap.extend (Ψ f)) fun q hq => ?_]
  simp only [BalancedDiagram.Capping.extend]
  by_cases hqt : q ∈ Cap.map.target
  · rw [indicator_of_mem hqt, indicator_of_mem hqt]
    obtain ⟨hlo, hup, -⟩ := union_eq_circleSet (E := D) (L := N.surfacePair) (hd := rfl)
      (fun _ => rfl) fun _ => rfl
    obtain ⟨Q, hQ, -, -, hoffQ⟩ := exists_cappedPair_cast (E := D) (L := N.surfacePair) (hd := rfl)
      Cap (fun _ => rfl) fun _ => rfl
    exact (hΨf f hf _ (N.surfacePair.pair.mem_off_iff.2 fun c hc => Q.mem_off_iff.1 (hoffQ ▸ hq) c
      ((curveUnion_lower_eq Cap hlo hup hQ).1 c ▸ ⟨_, hc, Cap.map.right_inv hqt⟩))).symm
  · rw [indicator_of_notMem hqt, indicator_of_notMem hqt]

end FarFloer.Sutured

end
