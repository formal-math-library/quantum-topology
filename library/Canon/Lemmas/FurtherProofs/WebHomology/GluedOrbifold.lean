/-
The orbifold of a web after the spheres round two vertices are glued.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.GivenLift
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Positive
import Canon.Lemmas.FurtherProofs.Orbifold.Union.Image
import Canon.Lemmas.FurtherProofs.TightWeb.GluingExists
import Canon.Lemmas.FurtherProofs.TightWeb.Side
import Canon.Lemmas.FurtherProofs.WebHomology.BifoldMetric
import Canon.Lemmas.FurtherProofs.WebHomology.ConeLift

/-!
# Orbifolds of glued webs

The balls round two vertices of a web are removed and the spheres round them glued.  The orbifold of
the web gives one of the new web.

## Main results

* `FurtherProofs.WebHomology.IsBifold.of_forall`,
  `FurtherProofs.WebHomology.IsBifold.of_isLocalDiffeomorphAt`: the orbifold of a web is
  recognised near each point.
* `FurtherProofs.WebHomology.IsBifold.exists_of_isGluing`: the glued orbifold.
-/

open scoped Manifold ContDiff
open Set Filter Metric Topology

noncomputable section

namespace FurtherProofs.WebHomology

open Orbifold.OrbifoldSpace TightWeb

universe u

variable {N : Type u} {N' : Type*} [TopologicalSpace N] [ChartedSpace Space N]
  [Orbifold.OrbifoldSpace (𝓡 3) N] [TopologicalSpace N'] [ChartedSpace Space N'] {K V : Set N}
  {K' V' : Set N'}

/-- Space is carried into a small ball along its rays, and nothing is moved near the origin. -/
private theorem exists_squeeze {δ : ℝ} (hδ : 0 < δ) : ∃ ψ : Space → Space, IsOpenEmbedding ψ ∧
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ ∧ (∀ x, ψ x ∈ ball 0 δ) ∧ ψ =ᶠ[𝓝 0] id ∧
      ∀ x, ψ x ∈ tripod ↔ x ∈ tripod := by
  obtain ⟨ψ, σ, hψ, hσ, hb, h1, h2, h3, h4⟩ :=
    Manifold.exists_radialSqueeze (E := Space) (half_pos hδ).le (half_lt_self hδ)
  let e : OpenPartialHomeomorph Space Space :=
    { toFun := ψ
      invFun := σ
      source := univ
      target := ball 0 δ
      map_source' := fun x _ => mem_ball_zero_iff.2 (hb x)
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun x _ => h1 x
      right_inv' := fun y hy => h2 y (mem_ball_zero_iff.1 hy)
      open_source := isOpen_univ
      open_target := isOpen_ball
      continuousOn_toFun := hψ.continuous.continuousOn
      continuousOn_invFun := hσ.continuousOn }
  refine ⟨ψ, e.isOpenEmbedding rfl, fun x => Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn e
    hψ.contMDiff.contMDiffOn hσ.contMDiffOn (mem_univ x), fun x => mem_ball_zero_iff.2 (hb x), ?_,
    fun x => ?_⟩
  · filter_upwards [ball_mem_nhds (0 : Space) (half_pos hδ)] with x hx
    exact h3 x (mem_ball_zero_iff.1 hx).le
  · obtain ⟨r, hr, h⟩ := h4 x
    rw [h, smul_mem_tripod hr]

/-- **Orbifolds of webs are recognised near each point**, by local diffeomorphisms of orbifolds of
webs which are also local diffeomorphisms of the manifolds and carry the webs to each other. -/
theorem IsBifold.of_forall [Orbifold.OrbifoldSpace (𝓡 3) N']
    (hq : ∀ y : N', ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace Space N)
      (_ : Orbifold.OrbifoldSpace (𝓡 3) N) (K V : Set N) (q : N → N') (x : N), IsBifold K V ∧
        q x = y ∧ IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) q x ∧
          _root_.IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ q x ∧
            ∀ᶠ z in 𝓝 x, (q z ∈ K' ↔ z ∈ K) ∧ (q z ∈ V' ↔ z ∈ V)) : IsBifold K' V' := by
  have hq' (y : Cover (𝓡 3) N') : ∃ (N : Type u) (_ : TopologicalSpace N)
      (_ : ChartedSpace Space N) (_ : Orbifold.OrbifoldSpace (𝓡 3) N) (K V : Set N) (q : N → N')
      (u : Cover (𝓡 3) N) (g : OpenPartialHomeomorph (Cover (𝓡 3) N) (Cover (𝓡 3) N')),
        IsBifold K V ∧ q (proj u) = proj y ∧
        u ∈ g.source ∧ g u = y ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ g g.source ∧
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ g.symm g.target ∧
        (∀ z ∈ g.source, proj (g z) = q (proj z) ∧ (g z ∈ regular ↔ z ∈ regular)) ∧
        _root_.IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ q (proj u) ∧
        ∀ᶠ z in 𝓝 (proj u), (q z ∈ K' ↔ z ∈ K) ∧ (q z ∈ V' ↔ z ∈ V) := by
    obtain ⟨N, _, _, _, K, V, q, x, h, hx, h1, h2, h3⟩ := hq (proj y)
    rw [← proj_lift (I := 𝓡 3) x] at hx h1 h2 h3
    obtain ⟨g, hg⟩ := h1.exists_lift hx.symm
    exact ⟨N, _, _, _, K, V, q, _, g, h, hx, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2, h2, h3⟩
  refine ⟨fun y => ?_, fun {y} hy => ?_, fun {y} hy => ?_, fun {y} hy => ?_⟩
  all_goals
    obtain ⟨N, _, _, _, K, V, q, u, g, h, hqu, hug, rfl, hg, hg', hgq, hq, hqK⟩ := hq' y
    have hgu := Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn g hg hg' hug
  · rw [(hgq u hug).2, h.mem_regular_iff, ← hqu, hqK.self_of_nhds.1]
  · rw [← hqu, hqK.self_of_nhds.1] at hy
    refine Manifold.isLocalDiffeomorphAt_of_comp_right hgu
      (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (f := q ∘ proj)
        (.comp _ _ (h.isLocalDiffeomorphAt hy) hq) ?_)
    filter_upwards [g.open_source.mem_nhds hug] with z hz using (hgq z hz).1.symm
  · rw [← hqu, Set.mem_sdiff, hqK.self_of_nhds.1, hqK.self_of_nhds.2] at hy
    obtain ⟨f, b, rfl, hf, hb, hfb⟩ := h.exists_edge hy
    have hb0 : b 0 = proj (f 0) := by
      have h1 : GaugeAnalysis.WebAtlas.sq 0 = 0 := by simp [GaugeAnalysis.WebAtlas.sq]
      rw [hfb.self_of_nhds, h1]
    refine ⟨g ∘ f, q ∘ b, rfl, .comp _ _ hf hgu, .comp _ _ hb (hb0 ▸ hq), ?_⟩
    filter_upwards [hfb, hf.contMDiffAt.continuousAt.eventually_mem (g.open_source.mem_nhds hug)]
      with v hv hv'
    exact (hgq _ hv').1.trans (congrArg q hv)
  · rw [← hqu, hqK.self_of_nhds.2] at hy
    obtain ⟨f, b, rfl, hf, hb, hfb⟩ := h.exists_vertex hy
    have h0 : vertexMap 0 = 0 := norm_eq_zero.1 (by simp [norm_vertexMap])
    have hb0 : b 0 = proj (f 0) := by rw [hfb.self_of_nhds, h0]
    rw [← hb0] at hq hqK
    obtain ⟨Φ, hΦ, hqΦ⟩ := id hq
    obtain ⟨δ, hδ, h1⟩ := Metric.mem_nhds_iff.1 (hb.isOpenEmbedding.continuous.continuousAt
      (inter_mem (Φ.open_source.mem_nhds hΦ) hqK))
    obtain ⟨ψ, hψ, hψd, hψb, hψ0, hψt⟩ := exists_squeeze hδ
    have hb' := hb.comp hψ hψd hψ0.self_of_nhds hψt
    have h2 (x : Space) : b (ψ x) ∈ Φ.source := (h1 (hψb x)).1
    refine ⟨g ∘ f, q ∘ b ∘ ψ, rfl, .comp _ _ hf hgu, ⟨?_, fun x => .comp _ _
      (hb'.isLocalDiffeomorphOn x) ⟨Φ, h2 x, hqΦ⟩, ?_, ?_⟩, ?_⟩
    · have h3 : q ∘ b ∘ ψ = (hb'.isOpenEmbedding.toOpenPartialHomeomorph (b ∘ ψ)).trans
          Φ.toOpenPartialHomeomorph := funext fun x => hqΦ (h2 x)
      rw [h3]
      exact OpenPartialHomeomorph.isOpenEmbedding _ (eq_univ_of_forall fun x => ⟨mem_univ x, h2 x⟩)
    · rw [← hb'.preimage_web]
      exact Set.ext fun x => (h1 (hψb x)).2.1
    · rw [← hb'.preimage_vertices]
      exact Set.ext fun x => (h1 (hψb x)).2.2
    · have h3 : Tendsto vertexMap (𝓝 0) (𝓝 0) := by
        have h3 := isProperMap_vertexMap.continuous.tendsto 0
        rwa [h0] at h3
      filter_upwards [hfb, hf.contMDiffAt.continuousAt.eventually_mem (g.open_source.mem_nhds hug),
        h3.eventually hψ0] with v hv hv' hv0
      exact (hgq _ hv').1.trans (congrArg q (hv.trans (congrArg b hv0.symm)))

/-- Orbifolds of webs are recognised near each point, by local diffeomorphisms of one orbifold. -/
theorem IsBifold.of_isLocalDiffeomorphAt [Orbifold.OrbifoldSpace (𝓡 3) N'] (h : IsBifold K V)
    (hq : ∀ y : N', ∃ (q : N → N') (x : N), q x = y ∧ IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) q x ∧
      _root_.IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ q x ∧
        ∀ᶠ z in 𝓝 x, (q z ∈ K' ↔ z ∈ K) ∧ (q z ∈ V' ↔ z ∈ V)) : IsBifold K' V' :=
  .of_forall fun y => ⟨N, _, _, _, K, V, (hq y).choose, (hq y).choose_spec.choose, h,
    (hq y).choose_spec.choose_spec⟩

/-- The identification of the shells is a local diffeomorphism. -/
private theorem isLocalDiffeomorphAt_turn (A : Space ≃ₗᵢ[ℝ] Space) {x : Space} (hx : x ≠ 0) :
    _root_.IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (turn A) x := by
  have h (A : Space ≃ₗᵢ[ℝ] Space) (x : Space) (hx : x ∈ ({0}ᶜ : Set Space)) :
      turn A x ∈ ({0}ᶜ : Set Space) := fun h0 => by
    have h1 := norm_turn A x
    rw [mem_singleton_iff.1 h0, norm_zero, zero_eq_inv] at h1
    exact hx (norm_eq_zero.1 h1.symm)
  exact ⟨{ toFun := turn A
           invFun := turn A.symm
           source := {0}ᶜ
           target := {0}ᶜ
           map_source' := h A
           map_target' := h A.symm
           left_inv' := fun _ hx => turn_symm_turn A hx
           right_inv' := fun _ hx => turn_turn_symm A hx
           open_source := isOpen_compl_singleton
           open_target := isOpen_compl_singleton
           contMDiffOn_toFun := fun _ hx => (contDiffAt_turn A hx).contMDiffAt.contMDiffWithinAt
           contMDiffOn_invFun := fun _ hx =>
             (contDiffAt_turn A.symm hx).contMDiffAt.contMDiffWithinAt }, hx, fun _ _ => rfl⟩

/-- The identification of the shells lifts along the corner map. -/
private theorem vertexMap_turn {A B : Space ≃ₗᵢ[ℝ] Space}
    (h : ∀ x, vertexMap (B x) = A (vertexMap x)) (x : Space) :
    vertexMap (turn B x) = turn A (vertexMap x) := by
  rw [turn, vertexMap_smul (by positivity), h, turn, norm_vertexMap, inv_pow]

section

variable {b : Bool → Space → N} {A : Space ≃ₗᵢ[ℝ] Space} {q : N → N'}

/-- The identification of the shells lifts to the orbifold. -/
private theorem exists_lift_shell (hq : IsGluing K V K' V' b A q)
    {f : Bool → Space → Cover (𝓡 3) N} (hf : ∀ s, IsConeLift (b s) (f s)) {z : Space}
    (hz : ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2) : ∃ (u : Cover (𝓡 3) N) (g : Cover (𝓡 3) N → Cover (𝓡 3) N),
      proj u = b false z ∧ proj (g u) = b true (turn A z) ∧
      _root_.IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g u ∧ ∀ᶠ c in 𝓝 u, q (proj (g c)) = q (proj c) := by
  obtain ⟨B, hB⟩ := exists_vertexMap_comp_eq hq.image_tripod
  obtain ⟨v, rfl⟩ := surjective_vertexMap z
  have hv : v ≠ 0 := fun h => by
    rw [norm_vertexMap, h, norm_zero] at hz
    norm_num at hz
  have h1 := (hf false).isLocalDiffeomorph v
  have h2 : h1.localInverse (f false v) = v := h1.localInverse_eventuallyEq_left.self_of_nhds
  have h3 : _root_.IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h1.localInverse (f false v) :=
    h1.localInverse_isLocalDiffeomorphAt
  have h4 : Tendsto h1.localInverse (𝓝 (f false v)) (𝓝 v) := by
    have h5 := h3.contMDiffAt.continuousAt.tendsto
    rwa [h2] at h5
  refine ⟨f false v, f true ∘ turn B ∘ h1.localInverse, (hf false).proj_apply v, ?_,
    h3.comp _ _ (.comp _ _ (h2.symm ▸ isLocalDiffeomorphAt_turn B hv)
      ((hf true).isLocalDiffeomorph _)), ?_⟩
  · rw [Function.comp_apply, Function.comp_apply, h2, (hf true).proj_apply, vertexMap_turn hB]
  · filter_upwards [h4.eventually (isProperMap_vertexMap.continuous.norm.continuousAt.eventually_mem
      (isOpen_Ioo.mem_nhds hz)), h1.localInverse_eventuallyEq_right] with c hc hc'
    have h5 : f false (h1.localInverse c) = c := hc'
    rw [Function.comp_apply, Function.comp_apply, (hf true).proj_apply, vertexMap_turn hB,
      hq.map_turn hc, ← (hf false).proj_apply, h5]

/-- The orbifold looks the same near two points with the same value. -/
private theorem exists_lift_of_eq (hq : IsGluing K V K' V' b A q)
    {f : Bool → Space → Cover (𝓡 3) N} (hf : ∀ s, IsConeLift (b s) (f s)) {x y : N}
    (hx : x ∈ outside b) (hy : y ∈ outside b) (hxy : q x = q y) :
    ∃ (u : Cover (𝓡 3) N) (g : Cover (𝓡 3) N → Cover (𝓡 3) N), proj u = x ∧ proj (g u) = y ∧
      _root_.IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g u ∧ ∀ᶠ c in 𝓝 u, q (proj (g c)) = q (proj c) := by
  obtain rfl | h := (hq.eq_iff x hx y hy).1 hxy
  · exact ⟨lift x, id, proj_lift x, proj_lift x,
      (Diffeomorph.refl (𝓡 3) _ ∞).isLocalDiffeomorph _, .of_forall fun _ => rfl⟩
  · obtain ⟨s, z, hz, rfl, rfl⟩ := matched_iff.1 h
    cases s
    · exact exists_lift_shell hq hf hz
    · exact exists_lift_shell hq.symm (f := fun s => f !s) (fun s => hf _) hz

variable [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 3) ∞ N']

/-- Points with the same value are carried to each other by maps which keep the values, lift to the
orbifold and keep its orientation. -/
private theorem exists_isPositive (h : IsBifold K V) (hq : IsGluing K V K' V' b A q)
    {f : Bool → Space → Cover (𝓡 3) N} (hf : ∀ s, IsConeLift (b s) (f s))
    {o : Manifold.Orientation (𝓡 3) N} {o' : Manifold.Orientation (𝓡 3) N'}
    (ho : ∀ x ∈ outside b, o.PreservesAt o' q x) {T : Orbifold.MetricFrame (𝓡 3) N 3}
    (hT : T.IsOver o) (hO : IsOpen (outside b)) {x y : N} (hx : x ∈ outside b)
    (hy : y ∈ outside b) (hxy : q x = q y) :
    ∃ j : OpenPartialHomeomorph N N, x ∈ j.source ∧ j x = y ∧ q ∘ j =ᶠ[𝓝 x] q ∧
      T.IsPositive T j := by
  obtain ⟨Φ, hΦ, hqΦ⟩ := hq.isLocalDiffeomorphOn ⟨x, hx⟩
  obtain ⟨Ψ, hΨ, hqΨ⟩ := hq.isLocalDiffeomorphOn ⟨y, hy⟩
  let j := (Φ.toOpenPartialHomeomorph.restrOpen _ hO).trans
    (Ψ.toOpenPartialHomeomorph.restrOpen _ hO).symm
  have h1 : Φ x = Ψ y := (hqΦ hΦ).symm.trans (hxy.trans (hqΨ hΨ))
  have h2 : Ψ.symm (Φ x) = y := by
    rw [h1]
    exact Ψ.left_inv hΨ
  have hj : ∀ z ∈ j.source, z ∈ outside b ∧ j z ∈ outside b ∧ q (j z) = q z := by
    rintro z ⟨⟨hz, hzO⟩, hz1, hz2⟩
    refine ⟨hzO, hz2, ?_⟩
    exact (hqΨ (Ψ.map_target hz1)).trans ((Ψ.right_inv hz1).trans (hqΦ hz).symm)
  have hxj : x ∈ j.source := by
    refine ⟨⟨hΦ, hx⟩, ?_, ?_⟩
    · exact (h1 ▸ Ψ.map_source hΨ : Φ x ∈ Ψ.target)
    · exact (h2.symm ▸ hy : Ψ.symm (Φ x) ∈ outside b)
  have hjs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ j j.source :=
    (Ψ.contMDiffOn_invFun.mono inter_subset_left).comp' (Φ.contMDiffOn_toFun.mono inter_subset_left)
  have hjd : ∀ z ∈ j.source, MDifferentiableAt (𝓡 3) (𝓡 3) j z := fun z hz =>
    (hjs.contMDiffAt (j.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
  have hqj {z : N} (hz : z ∈ j.source) : q ∘ j =ᶠ[𝓝 z] q := by
    filter_upwards [j.open_source.mem_nhds hz] with w hw using (hj w hw).2.2
  have hd : ∀ c ∈ (regular : Set (Cover (𝓡 3) N)), MDifferentiableAt (𝓡 3) (𝓡 3) proj c :=
    fun c hc => (h.isLocalDiffeomorphAt ((h.mem_regular_iff c).1 hc)).mdifferentiableAt (by simp)
  refine ⟨j, hxj, h2, hqj hxj, hT.isPositive_of_isLift hT hd hd
    (fun z _ hz => ⟨hjd _ hz, ?_⟩) fun z hz => ?_⟩
  · exact (ho _ (hj _ hz).2.1).of_comp_left ((ho _ (hj _ hz).1).congr_of_eventuallyEq (hqj hz).symm)
      ((hq.isLocalDiffeomorphOn ⟨_, (hj _ hz).2.1⟩).mdifferentiableAt (by simp)) (hjd _ hz)
  · obtain ⟨u, g, rfl, hgu, hg, hqg⟩ :=
      exists_lift_of_eq hq hf (hj z hz).1 (hj z hz).2.1 (hj z hz).2.2.symm
    refine exists_isLift_proj hz hg ?_
    obtain ⟨U, hU, hqU⟩ := (hq.isLocalDiffeomorphOn ⟨_, (hj _ hz).2.1⟩).exists_injOn
    have h3 : Tendsto (fun c => proj (g c)) (𝓝 u) (𝓝 (j (proj u))) :=
      hgu ▸ continuous_proj.continuousAt.comp hg.contMDiffAt.continuousAt
    have h4 : Tendsto (fun c => j (proj c)) (𝓝 u) (𝓝 (j (proj u))) :=
      (j.continuousAt hz).comp continuous_proj.continuousAt
    filter_upwards [hqg, h3 hU, h4 hU,
      continuous_proj.continuousAt.eventually_mem (j.open_source.mem_nhds hz)] with c h5 h6 h7 h8
    have h9 : proj (g c) = j (proj c) := hqU h6 h7 (h5.trans (hj _ h8).2.2.symm)
    refine ⟨h9, ?_⟩
    rw [h.mem_regular_iff, h.mem_regular_iff, h9, ← hq.mem_web _ (hj _ h8).1,
      ← hq.mem_web _ (hj _ h8).2.1, (hj _ h8).2.2]

end

/-- **The orbifold of a glued web.** -/
theorem IsBifold.exists_of_isGluing [T2Space N] [IsManifold (𝓡 3) ∞ N] [T2Space N']
    [CompactSpace N'] [IsManifold (𝓡 3) ∞ N'] (h : IsBifold K V)
    {b : Bool → Space → N} {A : Space ≃ₗᵢ[ℝ] Space} {q : N → N'} (hq : IsGluing K V K' V' b A q)
    {f : Bool → Space → Cover (𝓡 3) N} (hf : ∀ s, IsConeLift (b s) (f s))
    {o : Manifold.Orientation (𝓡 3) N} {o' : Manifold.Orientation (𝓡 3) N'}
    (ho : ∀ x ∈ outside b, o.PreservesAt o' q x) :
    ∃ _ : Orbifold.OrbifoldSpace (𝓡 3) N', IsBifold K' V' ∧
      ∀ x ∈ outside b, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) q x := by
  have hO : IsOpen (outside b) := (isClosed_iUnion_of_finite fun s =>
    ((isCompact_closedBall _ _).image
      (hq.isConeChart s).isOpenEmbedding.continuous).isClosed).isOpen_compl
  obtain ⟨T, hT⟩ := h.exists_isOver o
  obtain ⟨τ, -, -, hτs, hτ, hτ'⟩ := hq.exists_shellChart
  have h1 : (1 : ℝ) ∈ Ioo (1 / 2 : ℝ) 2 := by norm_num
  have h2 : (3 / 2 : ℝ) ∈ Ioo (1 / 2 : ℝ) 2 := by norm_num
  obtain ⟨Q, -, -, -, hQt, hQO, hQ⟩ := hq.exists_complementMap h1
  obtain ⟨Q', -, -, -, hQt', hQO', hQ'⟩ := hq.exists_complementMap h2
  rw [← Q.image_source_eq_target, funext hQ] at hQt
  rw [← Q'.image_source_eq_target, funext hQ'] at hQt'
  have key {r r' : ℝ} (hr : r ∈ Ioo (1 / 2 : ℝ) 2) (hr' : r' ∈ Ioo (1 / 2 : ℝ) 2) (hrr : r ≠ r')
      {z : Space} (hz : ‖z‖ = r) : q (b false z) ∈ (q '' (b false '' sphere 0 r'))ᶜ := fun h3 =>
    hrr (hz.symm.trans ((hτ' r' hr' z (hτs.ge (hz.symm ▸ hr : ‖z‖ ∈ _))).1 ((hτ z).symm ▸ h3)))
  obtain ⟨O₀, hO₀⟩ := T.exists_image (O := outside b) Q.open_source Q'.open_source
    (by
      obtain ⟨z, hz⟩ := exists_norm_eq Space (c := 3 / 2) (by norm_num)
      exact Nonempty.of_image ⟨_, hQt.ge (key h2 h1 (by norm_num) hz)⟩)
    (by
      obtain ⟨z, hz⟩ := exists_norm_eq Space (c := 1) (by norm_num)
      exact Nonempty.of_image ⟨_, hQt'.ge (key h1 h2 (by norm_num) hz)⟩)
    hQO hQO' (funext hQ ▸ Q.injOn) (funext hQ' ▸ Q'.injOn)
    (eq_univ_of_forall fun y => by
      rw [hQt, hQt']
      by_cases hy : y ∈ q '' (b false '' sphere 0 1)
      · obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hy
        exact .inr (key h1 h2 (by norm_num) (mem_sphere_zero_iff_norm.1 hz))
      · exact .inl hy)
    (fun x hx => by
      obtain ⟨Φ, hΦ, hqΦ⟩ := hq.isLocalDiffeomorphOn ⟨x, hx⟩
      exact ⟨Φ.toOpenPartialHomeomorph, hΦ,
        (hqΦ.eventuallyEq_of_mem (Φ.open_source.mem_nhds hΦ)).symm⟩)
    fun x hx y hy e => exists_isPositive h hq hf ho hT hO hx hy e
  refine ⟨O₀, h.of_isLocalDiffeomorphAt fun y => ?_, hO₀⟩
  obtain ⟨x, hx, rfl⟩ := hq.image_outside.ge (mem_univ y)
  exact ⟨q, x, rfl, hO₀ x hx, hq.isLocalDiffeomorphOn ⟨x, hx⟩, by
    filter_upwards [hO.mem_nhds hx] with z hz using ⟨hq.mem_web z hz, hq.mem_vertices z hz⟩⟩

end FurtherProofs.WebHomology
