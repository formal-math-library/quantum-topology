/-
Matched polygons of the cappings of a diagram and of its decomposed diagram.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Count.Proofs.CappedPolygons
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Count.Proofs.PushedDomain
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Count.Proofs.PolygonCounts
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Count.Proofs.PolygonDisc
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Count.PushedDisc

/-!
# Matched polygons

Over a nice picture the domains of index one between two generators of the decomposed diagram and
between their images correspond by summing over the fibres of the projection.  On cappings both
are polygons, and the disc of the first lies in a compact part of the piece where the projection is
one to one and is pushed to a disc of the second.  So systems with one sign at such pairs of discs
give matched polygons one sign.

## Main results

* `FarFloer.Sutured.exists_bijOn_indexOneDomains`: the correspondence.
* `FarFloer.Sutured.polygonSign_pushed`: one sign.
-/

open scoped Manifold ContDiff Topology
open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Cells FloerAnalysis.Orientation Sutured
  SymmetricProductSpace
open _root_.Sutured.BalancedDiagram
open FarFloer.Based (AnalyticData Systems cappedDiagram IsHatClass)

noncomputable section

namespace FarFloer.Sutured

/-- Discs are pushed also when the curves are numbered by an equal number of indices. -/
theorem exists_pushed_disc_cast {S' S : Type} [TopologicalSpace S'] [ChartedSpace ℂ S']
    [RiemannSurface S'] [Nonempty S'] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d' d : ℕ} (hd : d' = d) {e : OpenPartialHomeomorph S' S}
    {a' b' : Fin d' → Set S'} {a b : Fin d → Set S} {x' y' : SymmetricProductSpace S' d'}
    {x y : SymmetricProductSpace S d}
    (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source)
    (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target)
    (ha : ∀ k, ∀ p ∈ a' k, p ∈ e.source → e p ∈ a (Fin.cast hd k))
    (hb : ∀ k, ∀ p ∈ b' k, p ∈ e.source → e p ∈ b (Fin.cast hd k))
    (hx : points x = (points x').map e) (hy : points y = (points y').map e)
    {φ' : WhitneyClass (torus a') (torus b') x' y'}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' d')}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d' → ℂ) (complexStructurePath (d := d') _) (torus a')
      (torus b') x' y' φ')
    (hus : ∀ z, ∀ p ∈ points (u z), p ∈ e.source) {F' : S' → ℤ} (hF' : IsDomain a' b' φ' F') :
    ∃ (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
      (φ : WhitneyClass (torus a) (torus b) x y),
      v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) _) (torus a) (torus b) x y φ ∧
      (∀ z, points (v z) = (points (u z)).map e) ∧
      ∀ F, IsDomain a b φ F → EqOn F (e.target.indicator (F' ∘ e.symm)) (offCurves a b) := by
  subst hd
  exact exists_pushed_disc he hes ha hb hx hy hu hus hF'

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
  {o' : Manifold.Orientation (𝓡∂ 3) M'}
  {γ : SuturedManifold o} {γ' : SuturedManifold o'} {S : DecomposingSurface γ}
  {D : BalancedDiagram γ} [Nonempty D.Surface] {C : SurfaceCut D.Surface}
  {D' : BalancedDiagram γ'} [Nonempty D'.Surface]
  (e : D'.Surface ≃ₜ C.Decomposed) (N : D.NicePicture C)
  (hε : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω (C.proj ∘ e)) (ha : D.IsAdaptedTo C S)

/-- The pair of the decomposed diagram over the picture. -/
abbrev decPair : N.LiftedPair D'.Surface :=
  N.decomposedPair e hε ha.disjoint_lower ha.disjoint_upper

include ha in
omit [Nonempty D.Surface] in
/-- The free edges are on the boundary of the region and the circles avoid them. -/
theorem freeEdge_facts :
    (∀ b, C.freeEdge b ⊆ frontier C.region) ∧
      ∀ b i t, N.coarse.curve b i t ∉ N.inclusion '' C.freeEdge b := by
  refine ⟨fun b => ha.frontier_eq ▸ C.freeEdge_subset b, ?_⟩
  rintro b i t ⟨p, hp, hpt⟩
  cases b
  · rw [N.coarse_false] at hpt
    exact disjoint_left.1 (ha.disjoint_lower i) ⟨t, (N.injective hpt).symm⟩ hp
  · rw [N.coarse_true] at hpt
    exact disjoint_left.1 (ha.disjoint_upper i) ⟨t, (N.injective hpt).symm⟩ hp

variable {α β : D.Generator} {a b : D'.Generator} {a₀ b₀ : SymmetricProductSpace D'.Surface D.size}
  (hα : ∀ p ∈ points α.1, p ∉ C.region) (hβ : ∀ p ∈ points β.1, p ∉ C.region)
  (hpa : points a₀ = points a.1) (hpb : points b₀ = points b.1)
  (hαa : points α.1 = (points a.1).map fun p => C.proj (e p))
  (hβb : points β.1 = (points b.1).map fun p => C.proj (e p))

include hα hβ hpa hpb hαa hβb in
omit [Nonempty D.Surface] [Nonempty D'.Surface] in
/-- The ends lie over the outside of the region. -/
theorem proj_notMem_closure_of_outer :
    ∀ p, p ∈ points a₀ ∨ p ∈ points b₀ →
      N.inclusion (C.proj (e p)) ∉ closure (N.inclusion '' C.region) := by
  intro p hp h
  have hr := N.mem_bounded_iff.1 h
  rcases hp with hp | hp
  · exact hα _ (hαa ▸ Multiset.mem_map_of_mem _ (hpa ▸ hp)) hr
  · exact hβ _ (hβb ▸ Multiset.mem_map_of_mem _ (hpb ▸ hp)) hr

include hα hβ hpa hpb hαa hβb in
/-- **The correspondence** of the domains of index one, by sums over the fibres. -/
theorem exists_bijOn_indexOneDomains
    (ha₀ : a₀ ∈ torus ((decPair e N hε ha).pair.circles false) ∩
      torus ((decPair e N hε ha).pair.circles true))
    (hb₀ : b₀ ∈ torus ((decPair e N hε ha).pair.circles false) ∩
      torus ((decPair e N hε ha).pair.circles true)) :
    ∃ Ψ : (D'.Surface → ℤ) → (D.Surface → ℤ),
      BijOn Ψ ((decPair e N hε ha).indexOneDomains a₀ b₀)
        (N.surfacePair.indexOneDomains α.1 β.1) ∧
      ∀ f ∈ (decPair e N hε ha).indexOneDomains a₀ b₀, ∀ p ∈ N.surfacePair.pair.off,
        Ψ f p = FloerAnalysis.Sheet.fibreSum (fun q => C.proj (e q)) f p := by
  classical
  obtain ⟨hedge, hfree⟩ := freeEdge_facts N ha
  have hout' := proj_notMem_closure_of_outer e N hα hβ hpa hpb hαa hβb
  have hout : ∀ p, p ∈ points α.1 ∨ p ∈ points β.1 →
      N.inclusion p ∉ closure (N.inclusion '' C.region) := fun p hp h =>
    hp.elim (fun hp => hα p hp (N.mem_bounded_iff.1 h)) fun hp => hβ p hp (N.mem_bounded_iff.1 h)
  have h' := (decPair e N hε ha).bijOn_indexOneDomains ha₀ hb₀ hout' hedge
    (Or.inl (N.sep_decomposedPair e hε ha.disjoint_lower ha.disjoint_upper)) hfree
  have h := N.surfacePair.bijOn_indexOneDomains α.2 β.2 hout hedge
    (Or.inr N.injective_surfacePair) hfree
  have hends : ∀ (η : D.Generator) (c₀ : SymmetricProductSpace D'.Surface D.size),
      points η.1 = (points c₀).map (fun p => C.proj (e p)) →
      SymmetricProductSpace.map (decPair e N hε ha).proj c₀ =
        SymmetricProductSpace.map N.surfacePair.proj η.1 := fun η c₀ hη =>
    SymmetricProductSpace.ext (by
      rw [points_map, points_map, hη, Multiset.map_map]; rfl)
  rw [hends α a₀ (hpa ▸ hαa), hends β b₀ (hpb ▸ hβb)] at h'
  refine ⟨Function.invFunOn _ _ ∘ _, h.symm h.invOn_invFunOn.symm |>.comp h',
    fun f hf p hp => ?_⟩
  have hq : N.inclusion p ∈ N.coarse.off := N.coarse.mem_off_iff.2 fun c hc => by
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hc
    rw [← N.surfacePair.curve_eq] at ht
    exact N.surfacePair.pair.mem_off_iff.1 hp c (mem_iUnion.2 ⟨i, t, N.injective ht⟩)
  have := congrFun (h.invOn_invFunOn.2 (h'.mapsTo hf)) (N.inclusion p)
  simp only [indicator_of_mem hq] at this
  rw [FloerAnalysis.Sheet.fibreSum_of_unique (show N.surfacePair.proj ⁻¹' {N.inclusion p} = {p} from
    Set.ext fun v => ⟨fun hv => N.injective hv, fun hv => hv ▸ rfl⟩)] at this
  refine this.trans ?_
  show FloerAnalysis.Sheet.fibreSum (N.inclusion ∘ C.proj ∘ e) f (N.inclusion p) = _
  unfold FloerAnalysis.Sheet.fibreSum
  rw [show (N.inclusion ∘ C.proj ∘ e) ⁻¹' {N.inclusion p} = (fun q => C.proj (e q)) ⁻¹' {p} from
    Set.ext fun v => ⟨fun hv => N.injective hv, fun hv => congrArg N.inclusion hv⟩]

variable {hd : D'.size = D.size}
  (hel : ∀ k, e '' range (D'.lower k) = C.lowerLift (range ∘ D.lower) (Fin.cast hd k))
  (heu : ∀ k, e '' range (D'.upper k) = C.upperLift (range ∘ D.upper) (Fin.cast hd k))

include hel heu in
omit [Nonempty D.Surface] [Nonempty D'.Surface] in
/-- The circles of the decomposed diagram are those of its pair over the picture. -/
theorem range_eq_decomposedPair :
    (∀ k, range (D'.lower k) = (decPair e N hε ha).pair.circles false (Fin.cast hd k)) ∧
      ∀ k, range (D'.upper k) = (decPair e N hε ha).pair.circles true (Fin.cast hd k) :=
  ⟨fun k => e.injective.image_injective ((hel k).trans
      (N.circles_decomposedPair e hε ha.disjoint_lower ha.disjoint_upper _).1.symm),
    fun k => e.injective.image_injective ((heu k).trans
      (N.circles_decomposedPair e hε ha.disjoint_lower ha.disjoint_upper _).2.symm)⟩

variable {K : Set D.Surface} (Cap : D.Capping K) {K' : Set D'.Surface} (Cap' : D'.Capping K')
  (hK : IsCompact K) (hreal : RealisesDomains D K) (hK' : IsCompact K')
  (hreal' : RealisesDomains D' K')

include e N hε ha hα hβ hpa hpb hαa hβb hel heu hK hreal hK' hreal' in
/-- **One sign.**  Systems with one sign at pushed discs give a polygon of the decomposed diagram
and the matched one of the diagram one sign. -/
theorem polygonSign_pushed {h : 0 < D.size} {h' : 0 < D'.size}
    {A : AnalyticData (cappedDiagram Cap h)} {A' : AnalyticData (cappedDiagram Cap' h')}
    {os : Systems A} {os' : Systems A'}
    (hpush : ∀ (x' y' : (cappedDiagram Cap' h').Generator) (x y : (cappedDiagram Cap h).Generator),
        points x.1 = (points x'.1).map (pieceMap e Cap Cap') →
        points y.1 = (points y'.1).map (pieceMap e Cap Cap') →
      ∀ (φ' : WhitneyClass (torus (range ∘ Cap'.lower)) (torus (range ∘ Cap'.upper)) x'.1 y'.1)
        (φ : WhitneyClass (torus (range ∘ Cap.lower)) (torus (range ∘ Cap.upper)) x.1 y.1)
        (u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace Cap'.Closed D'.size))
        (L : Set Cap'.Closed),
        IsCompact L → L ⊆ pieceSet e Cap Cap' → InjOn (pieceMap e Cap Cap') L →
        (∀ z, ∀ p ∈ points (u' z), p ∈ L) →
      ∀ v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace Cap.Closed D.size),
        (∀ z, points (v z) = (points (u' z)).map (pieceMap e Cap Cap')) →
        v ∈ moduliSpace 𝓘(ℝ, Fin D.size → ℂ)
          (complexStructurePath (d := D.size) (SymmetricProductSpace Cap.Closed D.size))
          (torus (range ∘ Cap.lower)) (torus (range ∘ Cap.upper)) x.1 y.1 φ →
      ∀ ε, os'.HasDiskSign (x := x') (y := y')
          (complexStructurePath (d := D'.size) (SymmetricProductSpace Cap'.Closed D'.size)) φ'
          {w | IsTranslate u' w} ε →
        os.HasDiskSign (x := x) (y := y)
          (complexStructurePath (d := D.size) (SymmetricProductSpace Cap.Closed D.size)) φ
          {w | IsTranslate v w} ε)
    {f : D'.Surface → ℤ} (hf : f ∈ (decPair e N hε ha).indexOneDomains a₀ b₀)
    {g : D.Surface → ℤ} (hg : g ∈ N.surfacePair.indexOneDomains α.1 β.1)
    (hgf : ∀ p ∈ N.surfacePair.pair.off,
      g p = FloerAnalysis.Sheet.fibreSum (fun q => C.proj (e q)) f p) :
    polygonSign A os (Cap.generatorEquiv α) (Cap.generatorEquiv β) (Cap.extend g) =
      polygonSign A' os' (Cap'.generatorEquiv a) (Cap'.generatorEquiv b) (Cap'.extend f) := by
  classical
  have : T2Space D'.Surface := D'.t2Space_surface
  have : T2Space D.Surface := D.t2Space_surface
  obtain ⟨hedge, hfree⟩ := freeEdge_facts N ha
  obtain ⟨hl', hu'⟩ := range_eq_decomposedPair e N hε ha hel heu
  obtain ⟨hlo', hup', hoff'⟩ := union_eq_circleSet hl' hu'
  obtain ⟨hlo, hup, -⟩ := union_eq_circleSet (E := D) (L := N.surfacePair) (hd := rfl)
    (fun _ => rfl) fun _ => rfl
  have hout' := proj_notMem_closure_of_outer e N hα hβ hpa hpb hαa hβb
  have hout : ∀ p, p ∈ points α.1 ∨ p ∈ points β.1 →
      N.inclusion p ∉ closure (N.inclusion '' C.region) := fun p hp h =>
    hp.elim (fun hp => hα p hp (N.mem_bounded_iff.1 h)) fun hp => hβ p hp (N.mem_bounded_iff.1 h)
  have hsep' : (∀ z ∈ ((decPair e N hε ha).sheet false).source ∩
      ((decPair e N hε ha).sheet true).source,
      ∀ p ∈ interior C.region, (decPair e N hε ha).proj z ≠ N.inclusion p) ∨
      Function.Injective (decPair e N hε ha).proj :=
    Or.inl (N.sep_decomposedPair e hε ha.disjoint_lower ha.disjoint_upper)
  have ha₀ := mem_tori_of_points_eq hl' hu' hpa
  have hb₀ := mem_tori_of_points_eq hl' hu' hpb
  -- a compact part of the piece with the domain and the ends
  obtain ⟨Kf, hKf, hendsKf, hsuppKf, hinjKf⟩ :=
    exists_compact_injOn ha₀ hb₀ hout' hedge hsep' hfree hf.2
  set Tc' := K' ∪ (Manifold3.circleSet D'.lower ∪ Manifold3.circleSet D'.upper)
  set Tc := K ∪ (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper)
  have hTc' : IsCompact Tc' := hK'.union
    ((D'.isCompact_iUnion_range D'.isCurveFamily_lower).union
      (D'.isCompact_iUnion_range D'.isCurveFamily_upper))
  have hTc : IsCompact Tc := hK.union
    ((D.isCompact_iUnion_range D.isCurveFamily_lower).union
      (D.isCompact_iUnion_range D.isCurveFamily_upper))
  have hTs' : Tc' ⊆ Cap'.map.source := union_subset Cap'.subset_source
    (union_subset (iUnion_subset Cap'.lower_mem_source) (iUnion_subset Cap'.upper_mem_source))
  have hTs : Tc ⊆ Cap.map.source := union_subset Cap.subset_source
    (union_subset (iUnion_subset Cap.lower_mem_source) (iUnion_subset Cap.upper_mem_source))
  set π₀ : D'.Surface → D.Surface := fun q => C.proj (e q)
  set L₀ := Kf ∩ Tc' ∩ π₀ ⁻¹' Tc
  have hL₀ : IsCompact L₀ := (hKf.inter hTc').inter_right
    (hTc.isClosed.preimage hε.isLocalHomeomorph.continuous)
  obtain ⟨hfK', -⟩ := exists_disc_of_isCountedDomain hl' hu' hpa hpb hreal' hf.2
  obtain ⟨hgK, -⟩ := exists_disc_of_isCountedDomain (E := D) (L := N.surfacePair) (hd := rfl)
    (fun _ => rfl) (fun _ => rfl) (x₀ := α.1) (y₀ := β.1) rfl rfl hreal hg.2
  have hsupp : ∀ z, f z ≠ 0 → z ∈ L₀ := fun z hne => by
    have hz : z ∈ (decPair e N hε ha).pair.off := by
      by_contra hz
      exact hne (by rw [hf.1, indicator_of_notMem hz])
    refine ⟨⟨hsuppKf z hz hne, Or.inl (by_contra fun hzK => hne (hfK' z hz hzK))⟩, ?_⟩
    by_cases hπz : π₀ z ∈ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper
    · exact Or.inr hπz
    refine Or.inl (by_contra fun hzK => ?_)
    have hπo : π₀ z ∈ N.surfacePair.pair.off := by
      rw [← hlo, ← hup] at hπz
      exact hπz
    have h0 := (hgf _ hπo).symm.trans (hgK _ hπo hzK)
    rw [FloerAnalysis.Sheet.fibreSum_eq_sum (finite_fibre_proj e (π₀ z))] at h0
    exact hne ((Finset.sum_eq_zero_iff_of_nonneg fun w hw => hf.2.nonneg w
      (FloerAnalysis.Sheet.mem_off_of_mem_off (decPair e N hε ha).curve_eq (by
        rw [Finite.mem_toFinset] at hw
        show N.inclusion (π₀ w) ∈ N.coarse.off
        rw [show π₀ w = π₀ z from hw]
        exact N.coarse.mem_off_iff.2 fun c hc => by
          obtain ⟨i, t, ht⟩ := mem_iUnion.1 hc
          rw [← N.surfacePair.curve_eq] at ht
          exact N.surfacePair.pair.mem_off_iff.1 hπo c (mem_iUnion.2 ⟨i, t, N.injective ht⟩)))).1
      h0 z ((Finite.mem_toFinset _).2 rfl))
  have hendsL₀ : ∀ p ∈ points a.1, p ∈ L₀ := fun p hp => by
    obtain ⟨P, hP, hPa⟩ := a.2.1
    obtain ⟨k, hk⟩ := mem_points_mk.1 (hPa.symm ▸ hp)
    have hpk : p ∈ range (D'.lower k) := hk ▸ hP k
    exact ⟨⟨hendsKf p (Or.inl (hpa ▸ hp)), Or.inr (Or.inl (mem_iUnion.2 ⟨k, hpk⟩))⟩,
      Or.inr (Or.inl (mem_iUnion.2 ⟨_, proj_image_lower e hel k ⟨p, hpk, rfl⟩⟩))⟩
  set Lc := Cap'.map '' L₀
  have hLc : IsCompact Lc :=
    hL₀.image_of_continuousOn (Cap'.map.continuousOn.mono fun q hq => hTs' hq.1.2)
  have hLsub : Lc ⊆ pieceSet e Cap Cap' := by
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨Cap'.map.map_source (hTs' hq.1.2), ?_⟩
    show C.proj (e (Cap'.map.symm (Cap'.map q))) ∈ Cap.map.source
    rw [Cap'.map.left_inv (hTs' hq.1.2)]
    exact hTs hq.2
  have hLinj : InjOn (pieceMap e Cap Cap') Lc := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ heq
    rw [pieceMap_map e Cap Cap' (hTs' hp.1.2), pieceMap_map e Cap Cap' (hTs' hq.1.2)] at heq
    exact congrArg Cap'.map (hinjKf hp.1.1 hq.1.1
      (congrArg N.inclusion (Cap.map.injOn (hTs hp.2) (hTs hq.2) heq)))
  -- the disc of the polygon
  obtain ⟨φ₁, hhat', hdom'⟩ := exists_isHatClass_extend Cap' hl' hu' hpa hpb hK' h' hreal' hout' hf
  have hpoly' := isPolygonDomain_extend_of_mem Cap' hl' hu' hpa hpb hK' hreal' hout' hedge hsep'
    hfree h' hf
  obtain ⟨ψ', u', hψ', hu'm, hpts'⟩ := exists_polygonDisc_points (P := cappedDiagram Cap' h')
    (x := Cap'.generatorEquiv a) (y := Cap'.generatorEquiv b) hpoly'
  have hu'L : ∀ z, ∀ p ∈ points (u' z), p ∈ Lc := fun z p hp => by
    rcases hpts' z p hp with hcl | hmem
    · refine closure_minimal ?_ hLc.isClosed hcl
      rintro q ⟨-, hne⟩
      change Cap'.extend f q ≠ 0 at hne
      have hqt : q ∈ Cap'.map.target := by
        by_contra hqt
        exact hne (Cap'.extend_of_notMem f hqt)
      rw [← Cap'.map.right_inv hqt, Cap'.extend_map f (Cap'.map.map_target hqt)] at hne
      exact ⟨_, hsupp _ hne, Cap'.map.right_inv hqt⟩
    · rw [points_generatorEquiv Cap' (x := a) (x₀ := a₀) hpa, hpa] at hmem
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hmem
      exact ⟨q, hendsL₀ q hq, rfl⟩
  -- the pushed disc
  obtain ⟨E, hLE, hEsub, hEcoe, hE, hEs⟩ := exists_piece (isOpen_pieceSet e Cap Cap'
    (hε.contMDiff.mdifferentiable (by simp)))
    (isLocalDiffeomorphOn_pieceMap e Cap Cap' (hε.contMDiff.mdifferentiable (by simp))) hLc hLsub
    hLinj
  have hends : ∀ {η : D.Generator} {c : D'.Generator}
      {c₀ : SymmetricProductSpace D'.Surface D.size},
      points c₀ = points c.1 → points η.1 = (points c.1).map π₀ →
      points (Cap.generatorEquiv η).1 =
        (points (Cap'.generatorEquiv c).1).map (pieceMap e Cap Cap') := fun {η c c₀} hc hη => by
    rw [points_generatorEquiv Cap (x := η) (x₀ := η.1) rfl, points_generatorEquiv Cap' (x := c) hc,
      hη, hc, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun p hp => ?_
    exact (pieceMap_map e Cap Cap' (Cap'.torus_facts.1.2.2.1 c.2.1 p hp)).symm
  obtain ⟨v, φ, hv, hvpts, hvdom⟩ := exists_pushed_disc_cast hd
    (a := range ∘ Cap.lower) (b := range ∘ Cap.upper)
    (x := (Cap.generatorEquiv α).1) (y := (Cap.generatorEquiv β).1) hE hEs
    (fun k p hp _ => (pieceMap_lower e Cap Cap' hel ha k).2.subset
      ⟨p, hp, (congrFun hEcoe p).symm⟩)
    (fun k p hp _ => (pieceMap_upper e Cap Cap' heu ha k).2.subset
      ⟨p, hp, (congrFun hEcoe p).symm⟩)
    (by rw [hEcoe]; exact hends hpa hαa) (by rw [hEcoe]; exact hends hpb hβb) hu'm
    (fun z p hp => hLE (hu'L z p hp)) hψ'
  obtain ⟨F, hF⟩ := exists_isDomain φ
  have hdom : IsDomain (range ∘ Cap.lower) (range ∘ Cap.upper) φ (Cap.extend g) := by
    refine hF.congr fun q hq => ?_
    rw [hvdom F hF hq]
    obtain ⟨Q, hQ, -, -, hoffQ⟩ := exists_cappedPair_cast (E := D) (L := N.surfacePair) (hd := rfl)
      Cap (fun _ => rfl) fun _ => rfl
    have hPo : ∀ p ∈ Cap.map.source, Cap.map p = q → p ∈ N.surfacePair.pair.off := fun p _ hpq =>
      N.surfacePair.pair.mem_off_iff.2 fun c hc => Q.mem_off_iff.1 (hoffQ ▸ hq) c
        ((curveUnion_lower_eq Cap hlo hup hQ).1 c ▸ ⟨p, hc, hpq⟩)
    -- a point of the support over the point
    have hover : ∀ w, f w ≠ 0 → Cap.map (π₀ w) = q → Cap'.map w ∈ E.source ∧ E (Cap'.map w) = q :=
      fun w hw hwq => ⟨hLE ⟨w, hsupp w hw, rfl⟩, by
        rw [hEcoe, pieceMap_map e Cap Cap' (hTs' (hsupp w hw).1.2)]; exact hwq⟩
    by_cases hqE : q ∈ E.target
    · set p := E.symm q
      have hps : p ∈ E.source := E.map_target hqE
      obtain ⟨hpt, hπs⟩ := hEsub hps
      set z := Cap'.map.symm p
      have hzs : z ∈ Cap'.map.source := Cap'.map.map_target hpt
      have hzq : Cap.map (π₀ z) = q := by
        rw [← E.right_inv hqE, hEcoe]; rfl
      have hfp : Cap'.extend f p = f z := by
        rw [← Cap'.map.right_inv hpt, Cap'.extend_map f hzs]
      have hgq : Cap.extend g q = g (π₀ z) := (congrArg (Cap.extend g) hzq).symm.trans
        (Cap.extend_map g hπs)
      rw [indicator_of_mem hqE, Function.comp_apply, hfp, hgq, hgf _ (hPo _ hπs hzq)]
      refine Eq.symm ((finsum_mem_inter_support_eq' _ _ {z} fun w hw => ?_).trans
        finsum_mem_singleton)
      refine ⟨fun hwz => ?_, fun hwz => (mem_singleton_iff.1 hwz).symm ▸ rfl⟩
      obtain ⟨hws, hwq⟩ := hover w hw (by rw [show π₀ w = π₀ z from hwz]; exact hzq)
      have : Cap'.map w = p := E.injOn hws hps (hwq.trans (E.right_inv hqE).symm)
      exact mem_singleton_iff.2 (Cap'.map.injOn (hTs' (hsupp w hw).1.2) hzs
        (this.trans (Cap'.map.right_inv hpt).symm))
    · rw [indicator_of_notMem hqE]
      by_cases hqt : q ∈ Cap.map.target
      · rw [← Cap.map.right_inv hqt, Cap.extend_map g (Cap.map.map_target hqt),
          hgf _ (hPo _ (Cap.map.map_target hqt) (Cap.map.right_inv hqt))]
        refine (FloerAnalysis.Sheet.fibreSum_eq_zero fun w hw => by_contra fun hne => hqE ?_).symm
        obtain ⟨hws, hwq⟩ := hover w hne (by rw [hw]; exact Cap.map.right_inv hqt)
        exact hwq ▸ E.map_source hws
      · rw [Cap.extend_of_notMem g hqt]
  -- the signs
  obtain ⟨φ₂, hhat, hdom₂⟩ := exists_isHatClass_extend (E := D) (L := N.surfacePair) (hd := rfl)
    Cap (fun _ => rfl) (fun _ => rfl) (x := α) (y := β) rfl rfl hK h hreal hout hg
  have hpoly := isPolygonDomain_extend_of_mem (E := D) (L := N.surfacePair) (hd := rfl)
    Cap (fun _ => rfl) (fun _ => rfl) (x := α) (y := β) rfl rfl hK hreal hout hedge
    (Or.inr N.injective_surfacePair) hfree h hg
  obtain ⟨h1', hunit⟩ := polygonSign_eq A' os' hdom' ((hhat'.1 1).2 rfl) hpoly' hψ' hu'm
  obtain ⟨h1, -⟩ := polygonSign_eq A os hdom₂ ((hhat.1 1).2 rfl) hpoly hdom hv
  rw [h1] 
  rw [h1'] at hunit ⊢
  by_cases hex : ∃ ε, os'.HasDiskSign (x := Cap'.generatorEquiv a) (y := Cap'.generatorEquiv b)
      (complexStructurePath (d := D'.size) (SymmetricProductSpace Cap'.Closed D'.size)) ψ'
      {w | IsTranslate u' w} ε
  · obtain ⟨ε, hε'⟩ := hex
    exact (diskSign_eq os (hpush (Cap'.generatorEquiv a) (Cap'.generatorEquiv b)
      (Cap.generatorEquiv α) (Cap.generatorEquiv β) (hends hpa hαa) (hends hpb hβb) ψ' φ u' Lc hLc
      hLsub hLinj hu'L v (fun z => by rw [hvpts z, hEcoe]) hv ε hε')).trans
      (diskSign_eq os' hε').symm
  · exact absurd (show os'.diskSign (x := Cap'.generatorEquiv a) (y := Cap'.generatorEquiv b)
      (complexStructurePath (d := D'.size) (SymmetricProductSpace Cap'.Closed D'.size)) ψ'
      {w | IsTranslate u' w} = 0 by
        push Not at hex; simp [CoherentOrientation.diskSign, hex]) hunit.ne_zero

end FarFloer.Sutured

end
