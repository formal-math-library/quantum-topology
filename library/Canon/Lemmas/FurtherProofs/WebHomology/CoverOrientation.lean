/-
The orientation of the manifold over the orbifold of a web.
-/
import Canon.Lemmas.Manifold.ComplementCurves
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.OfForm
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.DenseOrientation
import Canon.Lemmas.FurtherProofs.WebHomology.Bifold

/-!
# Orientations of the orbifolds of a web

Let `p : N → M` be a map of manifolds of the same dimension.  Near each point of `N` let `p` be, in
coordinates, a map which is a local diffeomorphism on a connected set, and let this set contain the
points of a dense set `R`.  Then an orientation of `M` gives one of `N`.  In the orbifold of a web
such a set is the complement of the axes, which do not separate space.

## Main result

* `FurtherProofs.WebHomology.IsBifold.exists_preservesAt`: the orientation.
-/

open scoped Manifold ContDiff Topology
open Set Function Module Filter Manifold

noncomputable section

namespace FurtherProofs.WebHomology

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I 1 N]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M] [IsManifold J 1 M] {p : N → M}

/-- In the coordinates `k` near `x` the map `p` is `g`, which is a local diffeomorphism on the
connected set `A`, and `A` contains the points of `R`. -/
private structure IsFolded (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E H') (p : N → M)
    (R : Set N) (x : N) (k : N → E) (g : E → M) (A : Set E) : Prop where
  coordinates : IsLocalDiffeomorphAt I 𝓘(ℝ, E) ∞ k x
  eventuallyEq : p =ᶠ[𝓝 x] g ∘ k
  isPreconnected : IsPreconnected A
  isLocalDiffeomorphAt : ∀ v ∈ A, IsLocalDiffeomorphAt 𝓘(ℝ, E) J ∞ g v
  eventually_mem : ∀ᶠ y in 𝓝 x, y ∈ R → k y ∈ A

/-- **The orientation of a branched cover** whose branch locus does not separate. -/
private theorem exists_preservesAt_of_isFolded (o : Manifold.Orientation J M) {R : Set N}
    (hR : Dense R) (h : ∀ x, ∃ k g A, IsFolded I J p R x k g A) :
    ∃ o' : Manifold.Orientation I N, ∀ y ∈ R, o'.PreservesAt o p y := by
  let σ (z : M) : _root_.Orientation ℝ E (Fin (finrank ℝ E)) := o.toFun z
  let D (y : N) : E →L[ℝ] E := mfderiv I J p y
  -- the chain rule
  have hD {x y : N} {k : N → E} {g : E → M} {A : Set E} (hk : IsFolded I J p R x k g A)
      (hp : p =ᶠ[𝓝 y] g ∘ k) (hy : MDifferentiableAt I 𝓘(ℝ, E) k y) (hA : k y ∈ A) :
      D y = (mfderiv 𝓘(ℝ, E) J g (k y) : E →L[ℝ] E).comp (mvfderiv I k y : E →L[ℝ] E) :=
    hp.mfderiv_eq.trans (mfderiv_comp y
      ((hk.isLocalDiffeomorphAt _ hA).mdifferentiableAt (by simp)) hy)
  have h1 (y : N) : ∃ w, y ∈ R → CarriesOrientation w (σ (p y)) (D y) := by
    by_cases hy : y ∈ R
    · obtain ⟨k, g, A, hk⟩ := h y
      have hA := hk.eventually_mem.self_of_nhds hy
      refine (exists_carriesOrientation_to (σ (p y)) ?_).imp fun w hw _ => hw
      rw [hD hk hk.eventuallyEq (hk.coordinates.mdifferentiableAt (by simp)) hA]
      exact ((hk.isLocalDiffeomorphAt _ hA).mfderivToContinuousLinearEquiv (by simp)).bijective.comp
        (hk.coordinates.mfderivToContinuousLinearEquiv (by simp)).bijective
    · exact ⟨σ (p y), fun h => absurd h hy⟩
  choose θ hθ using h1
  suffices h2 : ∀ x, ∃ w, ∀ᶠ y in 𝓝 x, y ∈ R →
      CarriesOrientation w (θ y) (tangentCoordChange I x y y) by
    obtain ⟨o', ho'⟩ := Orientation.exists_of_dense hR h2
    refine ⟨o', fun y hy => ?_⟩
    rw [Orientation.preservesAt_iff_carriesOrientation, ho' y hy]
    exact hθ y hy
  intro x
  obtain ⟨k, g, A, hk⟩ := h x
  obtain rfl | ⟨v₀, hv₀⟩ := A.eq_empty_or_nonempty
  · exact ⟨σ (p x), hk.eventually_mem.mono fun y hy hyR => absurd (hy hyR) (notMem_empty _)⟩
  have hk' : ContMDiffAt I 𝓘(ℝ, E) 1 k x := hk.coordinates.contMDiffAt.of_le (by simp)
  let K (y : N) : E →L[ℝ] E := mvfderiv I k y
  let G (v : E) : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) J g v
  obtain ⟨τ, hτ⟩ := exists_carriesOrientation_to (L := G v₀) (σ (g v₀))
    ((hk.isLocalDiffeomorphAt _ hv₀).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hτ' {v : E} (hv : v ∈ A) : CarriesOrientation τ (σ (g v)) (G v) :=
    Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
      (o := Orientation.ofModel 𝓘(ℝ, E) τ) (by simp) hk.isPreconnected hk.isLocalDiffeomorphAt hv₀
      hτ hv
  obtain ⟨w, hw⟩ := exists_carriesOrientation_to (L := K x) τ
    (hk.coordinates.mfderivToContinuousLinearEquiv (by simp)).bijective
  have h3 : ∀ᶠ y in 𝓝 x, CarriesOrientation w τ ((K y).comp (tangentCoordChange I x y y)) := by
    have h4 : ContinuousAt (fun y => (K y).comp (tangentCoordChange I x y y)) x :=
      continuousAt_mvfderiv_comp_tangentCoordChange hk'
    have h5 : (K x).comp (tangentCoordChange I x x x) = K x := ContinuousLinearMap.ext fun v =>
      congrArg (K x) (tangentCoordChange_self (mem_extChartAt_source x))
    rw [ContinuousAt, h5] at h4
    exact h4.eventually hw.eventually
  refine ⟨w, ?_⟩
  filter_upwards [h3, hk.eventually_mem, hk.eventuallyEq.eventually_nhds,
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hk'] with y h4 h5 h6 h7 hy
  refine carriesOrientation_of_comp (carriesOrientation_of_comp (hτ' (h5 hy)) ?_) h4
  have h8 := hθ y hy
  rw [hD hk h6 (h7.mdifferentiableAt one_ne_zero) (h5 hy), h6.self_of_nhds] at h8
  exact h8

end

open GaugeAnalysis.WebAtlas Orbifold.OrbifoldSpace TightWeb
open InstantonWeb (IsFree)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace Space N]

/-- Lines do not separate open convex sets. -/
theorem isPreconnected_sdiff_axes {B G : Set Space} (hB : Convex ℝ B) (hBo : IsOpen B)
    (hG : ∀ v ∈ G, ∃ k : Fin 3, v = v k • EuclideanSpace.single k 1) : IsPreconnected (B \ G) :=
  hB.isPreconnected_sdiff_of_curves hBo (by simp) (c := fun k : Fin 3 => fun t : ℝ =>
    t • (EuclideanSpace.single k 1 : Space)) (D := fun _ => univ) (fun _ => isOpen_univ)
    (fun k => (contDiff_id.smul contDiff_const).contDiffOn) fun v hv => by
      obtain ⟨k, hk⟩ := hG v hv.1
      exact mem_iUnion.2 ⟨k, v k, mem_univ _, hk.symm⟩

variable [Orbifold.OrbifoldSpace (𝓡 3) N] {K V : Set N} {y : Cover (𝓡 3) N}

/-- In the coordinates `f` the projection is `g`. -/
private theorem isFolded_of_coordinates {f : Space → Cover (𝓡 3) N} {g : Space → N} {A : Set Space}
    (hf : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f 0) (hfg : ∀ᶠ v in 𝓝 0, proj (f v) = g v)
    (hA : IsPreconnected A) (hg : ∀ v ∈ A, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g v)
    (hR : ∀ᶠ v in 𝓝 0, f v ∈ regular → v ∈ A) :
    IsFolded (𝓡 3) (𝓡 3) (proj : Cover (𝓡 3) N → N) regular (f 0) hf.localInverse g A := by
  have h0 : hf.localInverse (f 0) = 0 := hf.localInverse_eventuallyEq_left.self_of_nhds
  have h1 : Tendsto hf.localInverse (𝓝 (f 0)) (𝓝 0) := by
    have h2 := hf.localInverse_contMDiffAt.continuousAt.tendsto
    rwa [h0] at h2
  refine ⟨hf.localInverse_isLocalDiffeomorphAt, ?_, hA, hg, ?_⟩
  · filter_upwards [h1.eventually hfg, hf.localInverse_eventuallyEq_right] with z hz hz'
    exact (congrArg proj hz').symm.trans hz
  · filter_upwards [h1.eventually hR, hf.localInverse_eventuallyEq_right] with z hz hz' hzR
    exact hz (by rwa [show f (hf.localInverse z) = z from hz'])

/-- The squaring map is a local diffeomorphism off the axis. -/
private theorem isLocalDiffeomorphAt_sq {v : Space} (hv : IsFree ({1, 2} : Finset (Fin 3)) v) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ sq v :=
  isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (.of_forall fun _ => contDiff_sq.contMDiff _) (by
      rw [mfderiv_eq_fderiv]
      exact (isDiffeoAt_sq hv).bij)

/-- The squaring map is not injective near the axis. -/
private theorem exists_sq_eq {v : Space} (hv : ¬ IsFree ({1, 2} : Finset (Fin 3)) v) {U : Set Space}
    (hU : U ∈ 𝓝 v) : ∃ a ∈ U, ∃ b ∈ U, sq a = sq b ∧ a ≠ b := by
  have h1 : (split v).2 = 0 := not_not.1 (isFree_pair.not.1 hv)
  have h2 (c : ℂ) : Tendsto (fun t : ℝ => split.symm ((split v).1, t • c)) (𝓝[≠] 0) (𝓝 v) := by
    have h3 : ContinuousAt (fun t : ℝ => split.symm ((split v).1, t • c)) 0 := by fun_prop
    have h4 : split.symm ((split v).1, (0 : ℝ) • c) = v := by
      rw [zero_smul, ← h1]
      exact split.symm_apply_apply v
    rw [ContinuousAt, h4] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨ht, ht'⟩, ht0⟩ :=
    (((h2 1).eventually hU).and ((h2 (-1)).eventually hU) |>.and self_mem_nhdsWithin).exists
  refine ⟨_, ht, _, ht', ?_, fun h3 => ?_⟩
  · simp [GaugeAnalysis.WebAtlas.sq]
  · have h4 := congrArg Prod.snd (split.symm.injective h3)
    simp [self_eq_neg] at h4
    exact ht0 h4

namespace IsBifold

variable (h : IsBifold K V)
include h

/-- Vertices. -/
private theorem exists_isFolded_of_mem_vertices (hy : proj y ∈ V) :
    ∃ k g A, IsFolded (𝓡 3) (𝓡 3) (proj : Cover (𝓡 3) N → N) regular y k g A := by
  obtain ⟨f, b, rfl, hf, hb, hfb⟩ := h.exists_vertex hy
  have h1 (v : Space) : b (vertexMap v) ∈ K ↔ ¬ IsFree (Finset.univ : Finset (Fin 3)) v := by
    rw [← vertexMap_mem_tripod_iff, ← hb.preimage_web]
    rfl
  refine ⟨_, b ∘ vertexMap, _, isFolded_of_coordinates hf hfb
    (isPreconnected_sdiff_axes convex_univ isOpen_univ
      (G := {v | ¬ IsFree (Finset.univ : Finset (Fin 3)) v}) fun v => exists_axis_of_not_isFree)
    (fun v hv => (isLocalDiffeomorphAt_vertexMap (not_not.1 hv.2)).comp (𝓡 3) N
      (hb.isLocalDiffeomorphOn ⟨_, fun h0 => ?_⟩)) ?_⟩
  · exact hv.2 ((vertexMap_mem_tripod_iff v).1
      (mem_tripod_iff_exists.2 ⟨0, 0, le_rfl, (mem_singleton_iff.1 h0).trans (zero_smul ℝ _).symm⟩))
  · filter_upwards [hfb] with v hv hvR
    exact ⟨mem_univ v, fun h2 => (h.mem_regular_iff _).1 hvR (hv ▸ (h1 v).2 h2)⟩

/-- Edges. -/
private theorem exists_isFolded_of_mem_edges (hy : proj y ∈ K \ V) :
    ∃ k g A, IsFolded (𝓡 3) (𝓡 3) (proj : Cover (𝓡 3) N → N) regular y k g A := by
  obtain ⟨f, b, rfl, hf, ⟨Φ, h0, hΦ⟩, hfb⟩ := h.exists_edge hy
  have hsq0 : sq (0 : Space) = 0 := by simp [GaugeAnalysis.WebAtlas.sq]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (Φ.open_source.preimage contDiff_sq.continuous) 0
    (by rwa [mem_preimage, hsq0])
  refine ⟨_, b ∘ sq, _, isFolded_of_coordinates hf hfb
    (isPreconnected_sdiff_axes (convex_ball (0 : Space) r) Metric.isOpen_ball
      (G := {v | ¬ IsFree ({1, 2} : Finset (Fin 3)) v}) fun v hv => ⟨0, ?_⟩)
    (fun v hv => (isLocalDiffeomorphAt_sq (not_not.1 hv.2)).comp (𝓡 3) N
      ⟨Φ, hball hv.1, hΦ⟩) ?_⟩
  · have h1 : (split v).2 = 0 := not_not.1 (isFree_pair.not.1 hv)
    refine split.injective (Prod.ext ?_ ?_)
    · simp [split_apply]
    · rw [h1]
      simp [split_apply, Complex.ext_iff]
  · obtain ⟨Ψ, h0Ψ, hΨ⟩ := hf
    filter_upwards [hfb.eventually_nhds, Metric.ball_mem_nhds _ hr, Ψ.open_source.mem_nhds h0Ψ]
      with v hv hvr hvΨ hvR
    refine ⟨hvr, fun h2 => ?_⟩
    obtain ⟨U, hU, hinj⟩ := (IsLocalDiffeomorphAt.comp (𝓡 3) N ⟨Ψ, hvΨ, hΨ⟩
      (h.isLocalDiffeomorphAt ((h.mem_regular_iff _).1 hvR))).exists_injOn
    obtain ⟨a, ⟨ha, ha'⟩, c, ⟨hc, hc'⟩, hac, hne⟩ := exists_sq_eq h2 (inter_mem hU hv)
    exact hne (hinj ha hc (ha'.trans ((congrArg b hac).trans hc'.symm)))

variable [IsManifold (𝓡 3) ∞ N]

/-- Regular points. -/
private theorem exists_isFolded_of_notMem (hy : proj y ∉ K) :
    ∃ k g A, IsFolded (𝓡 3) (𝓡 3) (proj : Cover (𝓡 3) N → N) regular y k g A := by
  let φ := chartAt Space (proj y)
  let Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) N Space ∞ :=
    ⟨φ.toPartialEquiv, φ.open_source, φ.open_target, contMDiffOn_chart, contMDiffOn_chart_symm⟩
  have h1 : proj y ∈ φ.source := mem_chart_source Space (proj y)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 φ.open_target _ (φ.map_source h1)
  have hc : ContinuousAt (proj : Cover (𝓡 3) N → N) y := continuous_proj.continuousAt
  refine ⟨φ ∘ proj, φ.symm, Metric.ball (φ (proj y)) r,
    (h.isLocalDiffeomorphAt hy).comp (𝓡 3) Space (Φ.isLocalDiffeomorphAt _ _ _ h1), ?_,
    (convex_ball _ _).isPreconnected, fun v hv => Φ.symm.isLocalDiffeomorphAt _ _ _ (hball hv), ?_⟩
  · filter_upwards [hc.eventually (φ.open_source.mem_nhds h1)] with z hz using (φ.left_inv hz).symm
  · filter_upwards [((φ.continuousAt h1).comp hc).eventually (Metric.ball_mem_nhds _ hr)]
      with z hz _ using hz

/-- **The manifold over the orbifold of a web is oriented** by an orientation of the manifold with
the web. -/
theorem exists_preservesAt (o : Manifold.Orientation (𝓡 3) N) :
    ∃ o' : Manifold.Orientation (𝓡 3) (Cover (𝓡 3) N), ∀ y ∈ regular, o'.PreservesAt o proj y :=
  exists_preservesAt_of_isFolded o dense_regular fun y => by
    by_cases h1 : proj y ∈ K
    · by_cases h2 : proj y ∈ V
      · exact h.exists_isFolded_of_mem_vertices h2
      · exact h.exists_isFolded_of_mem_edges ⟨h1, h2⟩
    · exact h.exists_isFolded_of_notMem h1

end IsBifold

end FurtherProofs.WebHomology
