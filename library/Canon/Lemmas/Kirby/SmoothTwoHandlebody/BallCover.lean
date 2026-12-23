/-
Manifolds covered by a ball and by parts of several other balls.
-/
import Canon.Lemmas.Kirby.ZeroTrace.Seam
import Canon.Lemmas.Manifold.BallGermExtension

/-!
# Manifolds covered by a ball and by parts of other balls

Let a 4-manifold be covered by the smooth image of the closed ball under an injective map `g` and
by the disjoint images under `h i` of a compact part `L` of other balls, where the `h i` are, near
`L`, local diffeomorphisms of manifolds with boundary.  This is so for the ball with 2-handles
attached, with their corners rounded smoothly.

Two such manifolds in which the same points are identified are diffeomorphic.  Near the images of
`L` the diffeomorphism is `h' i ∘ (h i)⁻¹`.  Read in the ball, this map is the germ of a
diffeomorphism which fixes the common points; it extends to a diffeomorphism of the ball.

## Main definitions

* `Kirby.IsBallCover g h L`: such a cover.
* `Kirby.ballTransition`: the germ.

## Main results

* `Kirby.exists_leftInverse`: a local diffeomorphism of the ball has a smooth inverse.
* `Kirby.exists_diffeomorph_of_ballCover`: the diffeomorphism.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology

namespace Kirby

variable {n : ℕ} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]

/-- A map of the closed ball that is smooth with bijective differential near a point, up to the
sphere, is undone there by a smooth map defined near the image of the point. -/
theorem exists_leftInverse [IsManifold (𝓡∂ 4) ∞ W] {f : EuclideanSpace ℝ (Fin 4) → W}
    {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hf : ∀ᶠ y in 𝓝[closedBall 0 1] p, IsLocalDiffeomorphWithinAt (𝓡∂ 4) f (closedBall 0 1) y) :
    ∃ s : W → EuclideanSpace ℝ (Fin 4), ContMDiffAt (𝓡∂ 4) (𝓡 4) ∞ s (f p) ∧
      ∀ᶠ y in 𝓝[closedBall 0 1] p, s (f y) = y := by
  obtain ⟨ρ, v, hρ, hv, hs⟩ : ∃ (ρ : EuclideanSpace ℝ (Fin 4) → ℝ) (v : EuclideanSpace ℝ (Fin 4)),
      ContDiff ℝ ∞ ρ ∧ fderiv ℝ ρ p v ≠ 0 ∧
        ∀ᶠ y in 𝓝 p, y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ↔ 0 ≤ ρ y := by
    rcases eq_or_ne p 0 with rfl | h0
    · let π : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj 0
      refine ⟨fun y => 1 + π y, EuclideanSpace.single 0 1, contDiff_const.add π.contDiff, ?_, ?_⟩
      · rw [(π.hasFDerivAt.const_add 1).fderiv]
        simp [π]
      · have h1 : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin 4)), -1 < π y :=
          π.continuous.continuousAt.eventually (Ioi_mem_nhds (by simp))
        filter_upwards [closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 4)) one_pos, h1]
          with y hy hy1 using iff_of_true hy (by linarith)
    · exact ⟨_, p, contDiff_const.sub (contDiff_norm_sq ℝ),
        by rw [TraceGluing.fderiv_one_sub_norm_sq]; simpa using h0,
        TraceGluing.eventually_ball_iff p⟩
  obtain ⟨Γ, hpΓ, -, hΓ', hΓf⟩ := exists_chart_extension hρ hv hs hp
    (uniqueDiffOn_convex (convex_closedBall _ _) (by simp [interior_closedBall]) p hp)
    ((eventually_nhdsWithin_iff.1 hf).mono fun y hy hyB => (hy hyB).1)
    (hf.self_of_nhdsWithin hp)
  set κ := extChartAt (𝓡∂ 4) (f p)
  refine ⟨Γ.symm ∘ κ, ?_, ?_⟩
  · have h1 : κ (f p) = Γ p := ((hΓf p hpΓ).2 hp).2.symm
    have h2 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ Γ.symm (κ (f p)) := by
      rw [h1]
      exact (hΓ'.contDiffAt (Γ.open_target.mem_nhds (Γ.map_source hpΓ))).contMDiffAt
    exact h2.comp (f p) contMDiffAt_extChartAt
  · filter_upwards [nhdsWithin_le_nhds (Γ.open_source.mem_nhds hpΓ), self_mem_nhdsWithin]
      with y hy hyB
    show Γ.symm (κ (f y)) = y
    rw [← ((hΓf y hy).2 hyB).2, Γ.left_inv hy]

/-- The manifold `W` is covered by the smooth image of the closed ball under `g` and by the disjoint
images under the maps `h i` of a part `L` of the closed ball, near which the `h i` are local
diffeomorphisms of manifolds with boundary. -/
structure IsBallCover (g : EuclideanSpace ℝ (Fin 4) → W)
    (h : Fin n → EuclideanSpace ℝ (Fin 4) → W) (L : Set (EuclideanSpace ℝ (Fin 4))) : Prop where
  /-- The map of the ball is smooth with bijective differential. -/
  ball_diffeo : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
    IsLocalDiffeomorphWithinAt (𝓡∂ 4) g (closedBall 0 1) p
  /-- The map of the ball is injective. -/
  injOn_ball : InjOn g (closedBall 0 1)
  /-- The other maps are smooth with bijective differential near `L`, and onto neighbourhoods. -/
  near_diffeo : ∀ i, ∀ l ∈ L, ∀ᶠ p in 𝓝[closedBall 0 1] l,
    IsLocalDiffeomorphWithinAt (𝓡∂ 4) (h i) (closedBall 0 1) p ∧
      Filter.map (h i) (𝓝[closedBall 0 1] p) = 𝓝 (h i p)
  /-- The other maps are injective on `L`, with disjoint images. -/
  eq_of_near : ∀ i j, ∀ l ∈ L, ∀ l' ∈ L, h i l = h j l' → i = j ∧ l = l'
  /-- The images cover the manifold. -/
  cover : ∀ x, x ∈ g '' closedBall 0 1 ∨ ∃ i, x ∈ h i '' L

namespace IsBallCover

variable {g : EuclideanSpace ℝ (Fin 4) → W} {h : Fin n → EuclideanSpace ℝ (Fin 4) → W}
  {L : Set (EuclideanSpace ℝ (Fin 4))}

/-- The map of the ball is continuous. -/
theorem continuousOn_ball (H : IsBallCover g h L) : ContinuousOn g (closedBall 0 1) :=
  fun p hp => (H.ball_diffeo p hp).1.continuousWithinAt

/-- The images of `L` form a closed set. -/
theorem isClosed_near [T2Space W] (H : IsBallCover g h L) (hL : IsCompact L)
    (hLB : L ⊆ closedBall 0 1) : IsClosed (⋃ i, h i '' L) :=
  (isCompact_iUnion fun i => hL.image_of_continuousOn fun l hl =>
    (((H.near_diffeo i l hl).self_of_nhdsWithin (hLB hl)).1.1.continuousWithinAt).mono hLB).isClosed

/-- The other maps are injective on a neighbourhood of `L` in the closed ball. -/
theorem exists_nhds [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] (H : IsBallCover g h L)
    (hL : IsCompact L) (hLB : L ⊆ closedBall 0 1) :
    ∃ N, IsOpen N ∧ L ⊆ N ∧ (∀ i j, ∀ y ∈ N ∩ closedBall 0 1, ∀ y' ∈ N ∩ closedBall 0 1,
        h i y = h j y' → i = j ∧ y = y') ∧
      ∀ i, ∀ p ∈ N ∩ closedBall 0 1, IsLocalDiffeomorphWithinAt (𝓡∂ 4) (h i) (closedBall 0 1) p ∧
        Filter.map (h i) (𝓝[closedBall 0 1] p) = 𝓝 (h i p) := by
  have hval : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Tendsto Subtype.val (𝓝 x) (𝓝[closedBall 0 1] (x : EuclideanSpace ℝ (Fin 4))) := fun x =>
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ continuous_subtype_val.continuousAt
      (.of_forall fun y => y.2)
  obtain ⟨T, hT, hTi⟩ := InjOn.exists_mem_nhdsSet
    (f := fun x : Fin n × closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 => h x.1 x.2)
    (s := univ ×ˢ (Subtype.val ⁻¹' L))
    (fun x hx y hy e => by
      obtain ⟨h1, h2⟩ := H.eq_of_near _ _ _ hx.2 _ hy.2 e
      exact Prod.ext h1 (Subtype.ext h2))
    (isCompact_univ.prod (isClosed_closedBall.isClosedEmbedding_subtypeVal.isCompact_preimage hL))
    (fun x hx => continuousAt_prod_of_discrete_left.2
      (((H.near_diffeo x.1 x.2 hx.2).self_of_nhdsWithin x.2.2).1.1.continuousWithinAt.tendsto.comp
        (hval x.2)))
    fun ⟨i, x⟩ hx => by
      obtain ⟨s, -, hs⟩ := exists_leftInverse x.2 ((H.near_diffeo i x hx.2).mono fun p hp => hp.1)
      refine ⟨_, prod_mem_nhds (mem_nhds_discrete.2 (mem_singleton i)) ((hval x).eventually hs), ?_⟩
      rintro ⟨_, a⟩ ⟨rfl, ha⟩ ⟨_, b⟩ ⟨rfl, hb⟩ e
      exact Prod.ext rfl (Subtype.ext ((show s (h _ a) = a from ha).symm.trans
        ((congrArg s e).trans hb)))
  have hP : ∀ l ∈ L, ∀ᶠ p in 𝓝 l, ∀ (hp : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (i : Fin n), (i, (⟨p, hp⟩ : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∈ T ∧
      IsLocalDiffeomorphWithinAt (𝓡∂ 4) (h i) (closedBall 0 1) p ∧
        Filter.map (h i) (𝓝[closedBall 0 1] p) = 𝓝 (h i p) := fun l hl => by
    have h1 : ∀ i, ∀ᶠ p in 𝓝 l, ∀ hp : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (i, (⟨p, hp⟩ : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∈ T := fun i => by
      have h2 : ∀ᶠ z : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 in 𝓝 ⟨l, hLB hl⟩, (i, z) ∈ T :=
        (Continuous.prodMk_right i).continuousAt.eventually
          (mem_nhdsSet_iff_forall.1 hT (i, ⟨l, hLB hl⟩) ⟨mem_univ _, hl⟩)
      rw [nhds_subtype_eq_comap, eventually_comap] at h2
      filter_upwards [h2] with p hp hpB using hp _ rfl
    filter_upwards [eventually_all.2 h1, eventually_all.2 fun i =>
      eventually_nhdsWithin_iff.1 (H.near_diffeo i l hl)] with p h1 h2 hp i using ⟨h1 i hp, h2 i hp⟩
  refine ⟨_, isOpen_interior, fun l hl => mem_interior_iff_mem_nhds.2 (hP l hl),
    fun i j y hy y' hy' e => ?_, fun i p hp => (interior_subset hp.1 hp.2 i).2⟩
  have h1 := hTi (interior_subset hy.1 hy.2 i).1 (interior_subset hy'.1 hy'.2 j).1 e
  exact ⟨congrArg Prod.fst h1, congrArg (fun z => (z.2 : EuclideanSpace ℝ (Fin 4))) h1⟩

/-- The points of the ball which `g` sends near a given point lie near the points which it sends
to that point. -/
theorem eventually_forall_apply_eq [T2Space W] (H : IsBallCover g h L) {w : W}
    {P : EuclideanSpace ℝ (Fin 4) → Prop}
    (hP : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, g x = w →
      ∀ᶠ z in 𝓝[closedBall 0 1] x, P z) :
    ∀ᶠ v in 𝓝 w, ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, g z = v → P z := by
  set Q := interior {z | z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 → P z}
  have hQ : IsClosed (g '' (closedBall 0 1 \ Q)) := (((isCompact_closedBall 0 1).diff
    isOpen_interior).image_of_continuousOn (H.continuousOn_ball.mono sdiff_subset)).isClosed
  filter_upwards [hQ.isOpen_compl.mem_nhds (show w ∈ (g '' (closedBall 0 1 \ Q))ᶜ by
    rintro ⟨x, ⟨hx, hxQ⟩, e⟩
    exact hxQ (mem_interior_iff_mem_nhds.2 (eventually_nhdsWithin_iff.1 (hP x hx e))))]
    with v hv z hz e
  by_contra hPz
  exact hv ⟨z, ⟨hz, fun h => hPz (interior_subset h hz)⟩, e⟩

end IsBallCover

section Transition

variable {W' : Type} [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace 4) W']
  {g : EuclideanSpace ℝ (Fin 4) → W} {h : Fin n → EuclideanSpace ℝ (Fin 4) → W}
  {g' : EuclideanSpace ℝ (Fin 4) → W'} {h' : Fin n → EuclideanSpace ℝ (Fin 4) → W'}
  {L N : Set (EuclideanSpace ℝ (Fin 4))}

open Classical in
/-- The self-map of the ball, near the points which it shares with the copies of `L`, given by two
covers of the same kind: the point `x` with `g x = h i y` goes to the point `x'` with
`g' x' = h' i y`. -/
noncomputable def ballTransition (g : EuclideanSpace ℝ (Fin 4) → W)
    (h : Fin n → EuclideanSpace ℝ (Fin 4) → W) (g' : EuclideanSpace ℝ (Fin 4) → W')
    (h' : Fin n → EuclideanSpace ℝ (Fin 4) → W') (N : Set (EuclideanSpace ℝ (Fin 4)))
    (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  if e : ∃ q : Fin n × EuclideanSpace ℝ (Fin 4), q.2 ∈ N ∩ closedBall 0 1 ∧ g x = h q.1 q.2 then
    invFunOn g' (closedBall 0 1) (h' e.choose.1 e.choose.2)
  else x

omit [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] in
/-- The defining property of the transition. -/
theorem ballTransition_spec (H' : IsBallCover g' h' L) (hLB : L ⊆ closedBall 0 1) (hLN : L ⊆ N)
    (hN : ∀ i j, ∀ y ∈ N ∩ closedBall 0 1, ∀ y' ∈ N ∩ closedBall 0 1,
      h i y = h j y' → i = j ∧ y = y')
    (hN' : ∀ i j, ∀ y ∈ N ∩ closedBall 0 1, ∀ y' ∈ N ∩ closedBall 0 1,
      h' i y = h' j y' → i = j ∧ y = y')
    (hgh : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, ∀ i, ∀ l ∈ L,
      g p = h i l → g' p = h' i l)
    {x y : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {i : Fin n} (hy : y ∈ N ∩ closedBall 0 1) (e : g x = h i y) :
    ballTransition g h g' h' N x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ∧
      g' (ballTransition g h g' h' N x) = h' i y := by
  have h0 : ∃ q : Fin n × EuclideanSpace ℝ (Fin 4), q.2 ∈ N ∩ closedBall 0 1 ∧ g x = h q.1 q.2 :=
    ⟨(i, y), hy, e⟩
  obtain ⟨h1, h1'⟩ := hN _ _ _ h0.choose_spec.1 _ hy (h0.choose_spec.2.symm.trans e)
  have h2 : h' i y ∈ g' '' closedBall 0 1 := by
    by_cases hyL : y ∈ L
    · exact ⟨x, hx, hgh x hx i y hyL e⟩
    · refine (H'.cover (h' i y)).resolve_right ?_
      rintro ⟨j, l, hl, e'⟩
      exact hyL ((hN' _ _ _ ⟨hLN hl, hLB hl⟩ _ hy e').2 ▸ hl)
  rw [ballTransition, dif_pos h0, h1, h1']
  exact ⟨invFunOn_mem h2, invFunOn_eq h2⟩

/-- The transition is smooth up to the sphere. -/
theorem contDiffWithinAt_ballTransition [IsManifold (𝓡∂ 4) ∞ W] [IsManifold (𝓡∂ 4) ∞ W']
    [T2Space W'] (H : IsBallCover g h L) (H' : IsBallCover g' h' L)
    (hLB : L ⊆ closedBall 0 1) (hLN : L ⊆ N) (hNo : IsOpen N)
    (hN : ∀ i j, ∀ y ∈ N ∩ closedBall 0 1, ∀ y' ∈ N ∩ closedBall 0 1,
      h i y = h j y' → i = j ∧ y = y')
    (hN' : ∀ i j, ∀ y ∈ N ∩ closedBall 0 1, ∀ y' ∈ N ∩ closedBall 0 1,
      h' i y = h' j y' → i = j ∧ y = y')
    (hNd : ∀ i, ∀ p ∈ N ∩ closedBall 0 1,
      IsLocalDiffeomorphWithinAt (𝓡∂ 4) (h i) (closedBall 0 1) p ∧
        Filter.map (h i) (𝓝[closedBall 0 1] p) = 𝓝 (h i p))
    (hNd' : ∀ i, ∀ p ∈ N ∩ closedBall 0 1,
      IsLocalDiffeomorphWithinAt (𝓡∂ 4) (h' i) (closedBall 0 1) p)
    (hgh : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, ∀ i, ∀ l ∈ L,
      g p = h i l → g' p = h' i l)
    {x y : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {i : Fin n} (hy : y ∈ N ∩ closedBall 0 1) (e : g x = h i y) :
    ContDiffWithinAt ℝ ∞ (ballTransition g h g' h' N) (closedBall 0 1) x := by
  set F := ballTransition g h g' h' N with hF
  obtain ⟨hFx, hFe⟩ := ballTransition_spec H' hLB hLN hN hN' hgh hx hy e
  have hNB : N ∩ closedBall 0 1 ∈ 𝓝[closedBall 0 1] y :=
    inter_mem (nhdsWithin_le_nhds (hNo.mem_nhds hy.1)) self_mem_nhdsWithin
  obtain ⟨s, hs, hsh⟩ := exists_leftInverse hy.2 (by
    filter_upwards [hNB] with p hp using (hNd i p hp).1)
  obtain ⟨s', hs', hsg⟩ := exists_leftInverse hFx (f := g')
    (by filter_upwards [self_mem_nhdsWithin] with p hp using H'.ball_diffeo p hp)
  -- the points `y` depend smoothly on `x`
  have hsx : ∀ᶠ z in 𝓝[closedBall 0 1] x, s (g z) ∈ N ∩ closedBall 0 1 ∧ g z = h i (s (g z)) := by
    have h1 : ∀ᶠ w in 𝓝 (h i y), s w ∈ N ∩ closedBall 0 1 ∧ w = h i (s w) := by
      rw [← (hNd i y hy).2, eventually_map]
      filter_upwards [hsh, hNB] with z hz hzN
      rw [hz]
      exact ⟨hzN, rfl⟩
    exact (H.continuousOn_ball x hx).eventually (by rwa [e])
  have hsx0 : s (g x) = y := by
    rw [e]
    exact hsh.self_of_nhdsWithin hy.2
  have h1 : ContMDiffWithinAt (𝓡 4) (𝓡 4) ∞ (s ∘ g) (closedBall 0 1) x := by
    rw [← e] at hs
    exact hs.comp_contMDiffWithinAt x (H.ball_diffeo x hx).1
  have h2 : ContMDiffWithinAt (𝓡 4) (𝓡∂ 4) ∞ (h' i ∘ s ∘ g) (closedBall 0 1) x := by
    have h3 : ContMDiffWithinAt (𝓡 4) (𝓡∂ 4) ∞ (h' i) (closedBall 0 1) ((s ∘ g) x) := by
      rw [Function.comp_apply, hsx0]
      exact (hNd' i y hy).1
    refine (h3.comp' x h1).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin ?_)
    filter_upwards [hsx] with z hz using hz.1.2
  have hx' : (h' i ∘ s ∘ g) x = g' (F x) := by
    rw [hFe, Function.comp_apply, Function.comp_apply, hsx0]
  have h4 : ContMDiffWithinAt (𝓡 4) (𝓡 4) ∞ (s' ∘ h' i ∘ s ∘ g) (closedBall 0 1) x := by
    rw [← hx'] at hs'
    exact hs'.comp_contMDiffWithinAt x h2
  have h5 : ∀ᶠ z in 𝓝[closedBall 0 1] x, F z = (s' ∘ h' i ∘ s ∘ g) z := by
    have h6 := H'.eventually_forall_apply_eq (w := g' (F x)) (P := fun z => s' (g' z) = z)
      fun z hz hze => by rwa [H'.injOn_ball hz hFx hze]
    rw [← hx'] at h6
    filter_upwards [h2.continuousWithinAt.eventually h6, hsx, self_mem_nhdsWithin]
      with z hz hzN hzB
    obtain ⟨h7, h8⟩ := ballTransition_spec H' hLB hLN hN hN' hgh hzB hzN.1 hzN.2
    exact (hz _ h7 h8).symm.trans (congrArg s' h8)
  exact contMDiffWithinAt_iff_contDiffWithinAt.1
    (h4.congr_of_eventuallyEq h5 (h5.self_of_nhdsWithin hx))

/-- A map between two manifolds covered in the same way is smooth when on the ball it is a smooth
self-map of the ball, and near the copies of `L` the identity. -/
theorem contMDiff_of_ballCover [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] (H : IsBallCover g h L)
    (H' : IsBallCover g' h' L) (hL : IsCompact L) (hLB : L ⊆ closedBall 0 1) (hLN : L ⊆ N)
    (hNo : IsOpen N)
    (hN : ∀ i j, ∀ y ∈ N ∩ closedBall 0 1, ∀ y' ∈ N ∩ closedBall 0 1,
      h i y = h j y' → i = j ∧ y = y')
    {θ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} (hθ : ContDiff ℝ ∞ θ)
    (hθB : MapsTo θ (closedBall 0 1) (closedBall 0 1)) {Ψ : W → W'}
    (hΨg : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, Ψ (g p) = g' (θ p))
    (hΨh : ∀ i, ∀ l ∈ L, Ψ (h i l) = h' i l)
    (hcomp : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, ∀ i, ∀ l ∈ L, g p = h i l →
      ∀ᶠ x in 𝓝[closedBall 0 1] p, ∀ y ∈ N ∩ closedBall 0 1, g x = h i y → g' (θ x) = h' i y) :
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ Ψ := by
  intro w
  by_cases hw : ∃ i, w ∈ h i '' L
  · obtain ⟨i, l, hl, rfl⟩ := hw
    have hlB := hLB hl
    obtain ⟨s, hs, hsh⟩ := exists_leftInverse hlB ((H.near_diffeo i l hl).mono fun p hp => hp.1)
    have hsl : s (h i l) = l := hsh.self_of_nhdsWithin hlB
    have h1 : ∀ᶠ v in 𝓝 (h i l), s v ∈ N ∩ closedBall 0 1 ∧ v = h i (s v) := by
      rw [← ((H.near_diffeo i l hl).self_of_nhdsWithin hlB).2, eventually_map]
      filter_upwards [hsh, nhdsWithin_le_nhds (hNo.mem_nhds (hLN hl)), self_mem_nhdsWithin]
        with z hz hzN hzB
      rw [hz]
      exact ⟨⟨hzN, hzB⟩, rfl⟩
    have h2 : Ψ =ᶠ[𝓝 (h i l)] h' i ∘ s := by
      filter_upwards [h1, H.eventually_forall_apply_eq fun x hx e => hcomp x hx i l hl e]
        with v hv hv'
      rcases H.cover v with ⟨z, hz, rfl⟩ | ⟨j, l', hl', rfl⟩
      · rw [hΨg z hz]
        exact hv' z hz rfl _ hv.1 hv.2
      · obtain ⟨h3, h4⟩ := hN _ _ _ ⟨hLN hl', hLB hl'⟩ _ hv.1 hv.2
        rw [hΨh j l' hl', Function.comp_apply, ← h4, h3]
    have h3 : ContMDiffWithinAt (𝓡 4) (𝓡∂ 4) ∞ (h' i) (closedBall 0 1) (s (h i l)) := by
      rw [hsl]
      exact ((H'.near_diffeo i l hl).self_of_nhdsWithin hlB).1.1
    refine ContMDiffAt.congr_of_eventuallyEq ?_ h2
    rw [← contMDiffWithinAt_univ]
    refine (h3.comp' (h i l) (hs.contMDiffWithinAt (s := univ))).mono_of_mem_nhdsWithin ?_
    rw [univ_inter, nhdsWithin_univ]
    filter_upwards [h1] with v hv using hv.1.2
  · obtain ⟨x, hx, rfl⟩ := (H.cover w).resolve_right hw
    obtain ⟨s, hs, hsg⟩ := exists_leftInverse hx (f := g)
      (by filter_upwards [self_mem_nhdsWithin] with p hp using H.ball_diffeo p hp)
    have hsx : s (g x) = x := hsg.self_of_nhdsWithin hx
    have h1 : ∀ᶠ v in 𝓝 (g x), s v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ∧ v = g (s v) := by
      filter_upwards [(H.isClosed_near hL hLB).isOpen_compl.mem_nhds fun hm => hw (mem_iUnion.1 hm),
        H.eventually_forall_apply_eq (w := g x) (P := fun z => s (g z) = z)
          fun z hz e => by rwa [H.injOn_ball hz hx e]] with v hv hv'
      obtain ⟨z, hz, rfl⟩ := (H.cover v).resolve_right fun hm => hv (mem_iUnion.2 hm)
      rw [hv' z hz rfl]
      exact ⟨hz, rfl⟩
    have h2 : Ψ =ᶠ[𝓝 (g x)] g' ∘ θ ∘ s := by
      filter_upwards [h1] with v hv
      conv_lhs => rw [hv.2, hΨg _ hv.1]
      rfl
    have h3 : ContMDiffWithinAt (𝓡 4) (𝓡∂ 4) ∞ g' (closedBall 0 1) ((θ ∘ s) (g x)) := by
      rw [Function.comp_apply, hsx]
      exact (H'.ball_diffeo _ (hθB hx)).1
    refine ContMDiffAt.congr_of_eventuallyEq ?_ h2
    rw [← contMDiffWithinAt_univ]
    refine (h3.comp' (g x) ((hθ.contMDiff.contMDiffAt.comp (g x) hs).contMDiffWithinAt
      (s := univ))).mono_of_mem_nhdsWithin ?_
    rw [univ_inter, nhdsWithin_univ]
    filter_upwards [h1] with v hv using hθB hv.1

omit [ChartedSpace (EuclideanHalfSpace 4) W'] [TopologicalSpace W'] in
/-- Maps of the ball and of the copies of `L` which agree where the images meet give a map of the
manifold. -/
theorem IsBallCover.exists_map (H : IsBallCover g h L)
    {a : EuclideanSpace ℝ (Fin 4) → W'} {b : Fin n → EuclideanSpace ℝ (Fin 4) → W'}
    (hab : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, ∀ i, ∀ l ∈ L, g p = h i l →
      a p = b i l) :
    ∃ Ψ : W → W', (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, Ψ (g p) = a p) ∧
      ∀ i, ∀ l ∈ L, Ψ (h i l) = b i l := by
  have key : ∀ w, ∃ v, (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, g p = w → a p = v) ∧
      ∀ i, ∀ l ∈ L, h i l = w → b i l = v := fun w => by
    by_cases hw : ∃ i, w ∈ h i '' L
    · obtain ⟨i, l, hl, rfl⟩ := hw
      refine ⟨b i l, fun p hp e => hab p hp i l hl e, fun j l' hl' e => ?_⟩
      obtain ⟨rfl, rfl⟩ := H.eq_of_near _ _ _ hl' _ hl e
      rfl
    · obtain ⟨p, hp, rfl⟩ := (H.cover w).resolve_right hw
      exact ⟨a p, fun p' hp' e => by rw [H.injOn_ball hp' hp e],
        fun i l hl e => absurd ⟨i, l, hl, e⟩ hw⟩
  choose Ψ hΨ using key
  exact ⟨Ψ, fun p hp => ((hΨ _).1 p hp rfl).symm, fun i l hl => ((hΨ _).2 i l hl rfl).symm⟩

/-- **The covers differ by a diffeomorphism.**  Two manifolds covered in the same way by a ball and
by parts of other balls are diffeomorphic, by a map that on the ball is a diffeomorphism of the
ball isotopic to the identity. -/
theorem exists_diffeomorph_of_ballCover [IsManifold (𝓡∂ 4) ∞ W] [IsManifold (𝓡∂ 4) ∞ W']
    [T2Space W] [T2Space W'] (H : IsBallCover g h L) (H' : IsBallCover g' h' L)
    (hL : IsCompact L) (hLB : L ⊆ closedBall 0 1)
    (hgh : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, ∀ i, ∀ l ∈ L,
      g p = h i l ↔ g' p = h' i l)
    {C : Set (EuclideanSpace ℝ (Fin 4))}
    (hC : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, p ∈ C ↔ ∃ i, g p ∈ h i '' L)
    (hCB : C ⊆ closedBall 0 1)
    (hreg : C ⊆ closure {x | ‖x‖ = 1 ∧ ∀ᶠ z in 𝓝 x, ‖z‖ = 1 → z ∈ C})
    {c : EuclideanSpace ℝ (Fin 4)} (hc : ‖c‖ = 1) (hcC : c ∉ C) :
    ∃ (Ψ : W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W') (Θ : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)),
      Manifold.IsSupportedFamily {c}ᶜ Θ ∧
        (∀ t x, SignType.sign (1 - ‖Θ t x‖) = SignType.sign (1 - ‖x‖)) ∧
        ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, Ψ (g p) = g' (Θ 1 p) := by
  -- one neighbourhood for both
  obtain ⟨N₁, hN₁, hLN₁, hi₁, hd₁⟩ := H.exists_nhds hL hLB
  obtain ⟨N₂, hN₂, hLN₂, hi₂, hd₂⟩ := H'.exists_nhds hL hLB
  set N := N₁ ∩ N₂
  have hNo : IsOpen N := hN₁.inter hN₂
  have hLN : L ⊆ N := subset_inter hLN₁ hLN₂
  have hN : ∀ i j, ∀ y ∈ N ∩ closedBall 0 1, ∀ y' ∈ N ∩ closedBall 0 1,
      h i y = h j y' → i = j ∧ y = y' := fun i j y hy y' hy' =>
    hi₁ i j y ⟨hy.1.1, hy.2⟩ y' ⟨hy'.1.1, hy'.2⟩
  have hN' : ∀ i j, ∀ y ∈ N ∩ closedBall 0 1, ∀ y' ∈ N ∩ closedBall 0 1,
      h' i y = h' j y' → i = j ∧ y = y' := fun i j y hy y' hy' =>
    hi₂ i j y ⟨hy.1.2, hy.2⟩ y' ⟨hy'.1.2, hy'.2⟩
  replace hd₁ : ∀ i, ∀ p ∈ N ∩ closedBall 0 1, _ := fun i p hp => hd₁ i p ⟨hp.1.1, hp.2⟩
  replace hd₂ : ∀ i, ∀ p ∈ N ∩ closedBall 0 1, _ := fun i p hp => hd₂ i p ⟨hp.1.2, hp.2⟩
  set F := ballTransition g h g' h' N
  set F' := ballTransition g' h' g h N
  have hFs : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, ∀ i, ∀ y ∈ N ∩ closedBall 0 1,
      g x = h i y → F x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ∧ g' (F x) = h' i y :=
    fun x hx i y hy e =>
      ballTransition_spec H' hLB hLN hN hN' (fun p hp i l hl => (hgh p hp i l hl).1) hx hy e
  have hFs' : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, ∀ i, ∀ y ∈ N ∩ closedBall 0 1,
      g' x = h' i y → F' x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ∧ g (F' x) = h i y :=
    fun x hx i y hy e =>
      ballTransition_spec H hLB hLN hN' hN (fun p hp i l hl => (hgh p hp i l hl).2) hx hy e
  have hFd : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, ∀ i, ∀ y ∈ N ∩ closedBall 0 1,
      g x = h i y → ContDiffWithinAt ℝ ∞ F (closedBall 0 1) x := fun x hx i y hy e =>
    contDiffWithinAt_ballTransition H H' hLB hLN hNo hN hN' hd₁ (fun i p hp => (hd₂ i p hp).1)
      (fun p hp i l hl => (hgh p hp i l hl).1) hx hy e
  have hFd' : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, ∀ i, ∀ y ∈ N ∩ closedBall 0 1,
      g' x = h' i y → ContDiffWithinAt ℝ ∞ F' (closedBall 0 1) x := fun x hx i y hy e =>
    contDiffWithinAt_ballTransition H' H hLB hLN hNo hN' hN hd₂ (fun i p hp => (hd₁ i p hp).1)
      (fun p hp i l hl => (hgh p hp i l hl).2) hx hy e
  have hF'F : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, ∀ i, ∀ y ∈ N ∩ closedBall 0 1,
      g x = h i y → F' (F x) = x := fun x hx i y hy e => by
    obtain ⟨h1, h2⟩ := hFs x hx i y hy e
    obtain ⟨h3, h4⟩ := hFs' _ h1 i y hy h2
    exact H.injOn_ball h3 hx (h4.trans e.symm)
  -- the points of the ball near `C`
  set U := interior {x | x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 →
    ∃ i, ∃ y ∈ N ∩ closedBall 0 1, g x = h i y}
  have hUs : ∀ x ∈ U, x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 →
    ∃ i, ∃ y ∈ N ∩ closedBall 0 1, g x = h i y := fun x hx => interior_subset hx
  have hmemU : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, ∀ i, ∀ y ∈ N ∩ closedBall 0 1,
      g x = h i y → x ∈ U := fun x hx i y hy e => by
    refine mem_interior_iff_mem_nhds.2 (eventually_nhdsWithin_iff.1 ?_)
    have h1 : ∀ᶠ w in 𝓝 (h i y), ∃ i, ∃ y ∈ N ∩ closedBall 0 1, w = h i y := by
      rw [← (hd₁ i y hy).2, eventually_map]
      filter_upwards [nhdsWithin_le_nhds (hNo.mem_nhds hy.1), self_mem_nhdsWithin] with z hz hzB
        using ⟨i, z, ⟨hz, hzB⟩, rfl⟩
    exact (H.continuousOn_ball x hx).eventually (by rwa [e])
  have hCs : ∀ p ∈ C, ∃ i, ∃ l ∈ L, g p = h i l := fun p hp => by
    obtain ⟨i, l, hl, e⟩ := (hC p (hCB hp)).1 hp
    exact ⟨i, l, hl, e.symm⟩
  have hCU : C ⊆ U := fun p hp => by
    obtain ⟨i, l, hl, e⟩ := hCs p hp
    exact hmemU p (hCB hp) i l ⟨hLN hl, hLB hl⟩ e
  have hFC : ∀ p ∈ C, F p = p := fun p hp => by
    obtain ⟨i, l, hl, e⟩ := hCs p hp
    obtain ⟨h1, h2⟩ := hFs p (hCB hp) i l ⟨hLN hl, hLB hl⟩ e
    exact H'.injOn_ball h1 (hCB hp) (h2.trans ((hgh p (hCB hp) i l hl).1 e).symm)
  have hCc : IsCompact C := by
    have h1 : C = closedBall 0 1 ∩ g ⁻¹' (⋃ i, h i '' L) := by
      ext p
      exact ⟨fun hp => ⟨hCB hp, mem_iUnion.2 ((hC p (hCB hp)).1 hp)⟩,
        fun hp => (hC p hp.1).2 (mem_iUnion.1 hp.2)⟩
    rw [h1]
    exact (isCompact_closedBall 0 1).of_isClosed_subset
      (H.continuousOn_ball.preimage_isClosed_of_isClosed isClosed_closedBall
        (H.isClosed_near hL hLB)) inter_subset_left
  -- the differentials of the transition and of its inverse
  have hud : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      UniqueDiffWithinAt ℝ (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) x :=
    uniqueDiffOn_convex (convex_closedBall _ _) (by simp [interior_closedBall])
  have hder : ∀ x ∈ U, x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      ∃ A A' : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4),
        HasFDerivWithinAt F A (closedBall 0 1) x ∧ HasFDerivWithinAt F' A' (closedBall 0 1) (F x) ∧
          ∀ v, A' (A v) = v := by
    intro x hxU hx
    obtain ⟨i, y, hy, e⟩ := hUs x hxU hx
    obtain ⟨h1, h2⟩ := hFs x hx i y hy e
    have h3 := ((hFd x hx i y hy e).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have h4 := ((hFd' _ h1 i y hy h2).differentiableWithinAt (by simp)).hasFDerivWithinAt
    refine ⟨_, _, h3, h4, fun v => ?_⟩
    have h5 := h4.comp x (h3.mono inter_subset_left) (s := closedBall 0 1 ∩ U) fun z hz => by
      obtain ⟨i, y, hy, e⟩ := hUs z hz.2 hz.1
      exact (hFs z hz.1 i y hy e).1
    have h6 : HasFDerivWithinAt (F' ∘ F) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)))
        (closedBall 0 1 ∩ U) x := (hasFDerivWithinAt_id x _).congr (fun z hz => by
      obtain ⟨i, y, hy, e⟩ := hUs z hz.2 hz.1
      exact hF'F z hz.1 i y hy e) (hF'F x hx i y hy e)
    exact congrArg (fun A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) => A v)
      (((hud x hx).inter (isOpen_interior.mem_nhds hxU)).eq h5 h6)
  -- the sphere is kept: at a point of the open ball the norm of the inverse has no maximum
  have hsphere : ∀ x ∈ U, ‖x‖ = 1 → ‖F x‖ = 1 := by
    intro x hxU hx1
    have hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := mem_closedBall_zero_iff.2 hx1.le
    obtain ⟨i, y, hy, e⟩ := hUs x hxU hx
    obtain ⟨h1, h2⟩ := hFs x hx i y hy e
    refine le_antisymm (mem_closedBall_zero_iff.1 h1) (not_lt.1 fun hlt => ?_)
    obtain ⟨A, A', -, hA', hinv⟩ := hder x hxU hx
    have hB : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ∈ 𝓝 (F x) :=
      mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hlt)) ball_subset_closedBall
    have h3 := (hA'.hasFDerivAt hB).norm_sq
    have h4 : IsLocalMax (fun z => ‖F' z‖ ^ 2) (F x) := by
      have h5 : ∀ᶠ w in 𝓝 (h' i y), ∃ y ∈ N ∩ closedBall 0 1, w = h' i y := by
        rw [← (hd₂ i y hy).2, eventually_map]
        filter_upwards [nhdsWithin_le_nhds (hNo.mem_nhds hy.1), self_mem_nhdsWithin] with z hz hzB
          using ⟨z, ⟨hz, hzB⟩, rfl⟩
      filter_upwards [((H'.continuousOn_ball _ h1).continuousAt hB).eventually (by rwa [h2]), hB]
        with z ⟨y', hy', e'⟩ hzB
      rw [hF'F x hx i y hy e, hx1]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (mem_closedBall_zero_iff.1 (hFs' z hzB i y' hy' e').1) 2
    have h5 := congrArg (fun B : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ => B (A x))
      (h4.hasFDerivAt_eq_zero h3)
    simp [hF'F x hx i y hy e, hinv, hx1] at h5
  -- the diffeomorphism of the ball
  obtain ⟨Θ, hΘ, hΘs, hΘF⟩ := Manifold.exists_supportedFamily_ballGerm hCc isOpen_interior hCU hc
    hcC (F := F) (fun x hx => by
      obtain ⟨i, y, hy, e⟩ := hUs x hx.1 hx.2
      exact (hFd x hx.2 i y hy e).mono inter_subset_right) hsphere
    (fun x hx hx1 => by
      obtain ⟨i, y, hy, e⟩ := hUs x hx (mem_closedBall_zero_iff.2 hx1)
      exact mem_closedBall_zero_iff.1 (hFs x (mem_closedBall_zero_iff.2 hx1) i y hy e).1)
    (hreg.trans (closure_mono fun x hx => ⟨hx.1, hx.2.mono fun z hz hz1 => hFC z (hz hz1)⟩))
    fun x hx => by
      obtain ⟨A, A', hA, -, hinv⟩ := hder x (hCU hx) (hCB hx)
      rw [hA.fderivWithin (hud x (hCB hx))]
      exact LeftInverse.injective hinv
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  have hΘB : ∀ x, Θ 1 x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ↔
      x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun x => by
    rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, ← sub_nonneg, ← sign_nonneg_iff, hΘs,
      sign_nonneg_iff, sub_nonneg]
  have hΘB' : MapsTo (Θ' 1) (closedBall 0 1) (closedBall 0 1) := fun x hx => by
    rwa [← hΘB, (hinv 1 x).2]
  have hΘC : ∀ p ∈ C, Θ 1 p = p := fun p hp => by
    rw [hΘF.self_of_nhdsSet p hp (mem_closedBall_zero_iff.1 (hCB hp)), hFC p hp]
  rw [eventually_nhdsSet_iff_forall] at hΘF
  -- the glued maps
  have hΘ'C : ∀ p ∈ C, Θ' 1 p = p := fun p hp => by
    have h1 := (hinv 1 p).1
    rwa [hΘC p hp] at h1
  have hmemC : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, ∀ i, ∀ l ∈ L, g p = h i l →
      p ∈ C := fun p hp i l hl e => (hC p hp).2 ⟨i, l, hl, e.symm⟩
  obtain ⟨Ψ, hΨg, hΨh⟩ := H.exists_map (a := g' ∘ Θ 1) (b := h') fun p hp i l hl e => by
    rw [Function.comp_apply, hΘC p (hmemC p hp i l hl e), (hgh p hp i l hl).1 e]
  obtain ⟨Ψ', hΨg', hΨh'⟩ := H'.exists_map (a := g ∘ Θ' 1) (b := h) fun p hp i l hl e => by
    have e' := (hgh p hp i l hl).2 e
    rw [Function.comp_apply, hΘ'C p (hmemC p hp i l hl e'), e']
  refine ⟨⟨⟨Ψ, Ψ', fun w => ?_, fun w => ?_⟩, ?_, ?_⟩, Θ, hΘ, hΘs, hΨg⟩
  · rcases H.cover w with ⟨p, hp, rfl⟩ | ⟨i, l, hl, rfl⟩
    · rw [hΨg p hp, Function.comp_apply, hΨg' _ ((hΘB p).2 hp), Function.comp_apply, (hinv 1 p).1]
    · rw [hΨh i l hl, hΨh' i l hl]
  · rcases H'.cover w with ⟨p, hp, rfl⟩ | ⟨i, l, hl, rfl⟩
    · rw [hΨg' p hp, Function.comp_apply, hΨg _ (hΘB' hp), Function.comp_apply, (hinv 1 p).2]
    · rw [hΨh' i l hl, hΨh i l hl]
  · refine contMDiff_of_ballCover H H' hL hLB hLN hNo hN (hΘ.contDiff 1)
      (fun p hp => (hΘB p).2 hp) hΨg hΨh fun p hp i l hl e => ?_
    filter_upwards [nhdsWithin_le_nhds (hΘF p (hmemC p hp i l hl e)), self_mem_nhdsWithin]
      with x hx hxB y hy e'
    rw [hx (mem_closedBall_zero_iff.1 hxB)]
    exact (hFs x hxB i y hy e').2
  · refine contMDiff_of_ballCover H' H hL hLB hLN hNo hN' (hΘ'.contDiff 1) hΘB' hΨg' hΨh'
      fun p hp i l hl e => ?_
    have hpC := hmemC p hp i l hl ((hgh p hp i l hl).2 e)
    have h1 : Tendsto (Θ' 1) (𝓝 p) (𝓝 p) := by
      have := (hΘ'.contDiff 1).continuous.tendsto p
      rwa [hΘ'C p hpC] at this
    filter_upwards [nhdsWithin_le_nhds (h1.eventually (hΘF p hpC)),
      nhdsWithin_le_nhds (h1.eventually (isOpen_interior.mem_nhds (hCU hpC))), self_mem_nhdsWithin]
      with x hx hxU hxB y hy e'
    obtain ⟨j, y₁, hy₁, e₁⟩ := hUs _ hxU (hΘB' hxB)
    have h2 := (hFs _ (hΘB' hxB) j y₁ hy₁ e₁).2
    rw [← hx (mem_closedBall_zero_iff.1 (hΘB' hxB)), (hinv 1 x).2, e'] at h2
    obtain ⟨h3, h4⟩ := hN' _ _ _ hy _ hy₁ h2
    show g (Θ' 1 x) = h i y
    rw [e₁, h3, h4]

end Transition

end Kirby
