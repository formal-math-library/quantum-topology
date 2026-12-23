/-
Balls of the completion about the points over the singular set.
-/
import Canon.Lemmas.Hyperbolic.Branched.AxisSheet
import Canon.Lemmas.Hyperbolic.Branched.Completion
import Mathlib.Topology.ExtendFrom

/-!
# The completion over a cone axis

If the loop about the axis has infinite order, a point of the completion over the centre of an
unrolled cone chart is the centre of a ball isometric to a ball of the cone of infinite angle about
an axis point.

## Main results

* `Hyperbolic.Branched.exists_isAxisBall`, `Hyperbolic.Branched.IsAxisBall.isHypBall`.
-/

open Set Metric Filter Topology
open UniformSpace (Completion)
open scoped ENNReal

noncomputable section

/-- A hyperbolically convex ball carried isometrically onto a ball gives one. -/
theorem HypConvex.IsHypBall.of_image_ball {X Z : Type*} [MetricSpace X] [MetricSpace Z] {x : X}
    {r : ℝ} (hB : HypConvex.IsHypBall x r) {f : X → Z}
    (hf : ∀ a ∈ ball x r, ∀ b ∈ ball x r, dist (f a) (f b) = dist a b)
    (himg : f '' ball x r = ball (f x) r) : HypConvex.IsHypBall (f x) r where
  pos := hB.pos
  segment := by
    rw [← himg]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    obtain ⟨c, hc, hcb⟩ := hB.segment p hp q hq
    exact ⟨f ∘ c, ⟨congrArg f hc.zero, congrArg f hc.one, fun s hs t ht => by
      rw [Function.comp_apply, Function.comp_apply, hf _ (hcb hs) _ (hcb ht), hf p hp q hq]
      exact hc.dist_eq s hs t ht⟩, fun t ht => mem_image_of_mem f (hcb ht)⟩
  below {c p q z} hc hcb hz := by
    have : Nonempty X := ⟨x⟩
    choose! g hg hfg using fun (w : Z) (hw : w ∈ f '' ball x r) => hw
    rw [← himg] at hcb hz
    have hd : ∀ a ∈ f '' ball x r, ∀ b ∈ f '' ball x r, dist (g a) (g b) = dist a b :=
      fun a ha b hb => by rw [← hf _ (hg a ha) _ (hg b hb), hfg a ha, hfg b hb]
    have h0 : c 0 ∈ f '' ball x r := hcb (left_mem_Icc.2 zero_le_one)
    have h1 : c 1 ∈ f '' ball x r := hcb (right_mem_Icc.2 zero_le_one)
    have hdpq : dist p q = dist (g (c 0)) (g (c 1)) := by rw [hd _ h0 _ h1, hc.zero, hc.one]
    have hseg : HypConvex.IsSegment (g ∘ c) (g (c 0)) (g (c 1)) :=
      ⟨rfl, rfl, fun s hs t ht => by
        rw [Function.comp_apply, Function.comp_apply, hd _ (hcb hs) _ (hcb ht), ← hdpq]
        exact hc.dist_eq s hs t ht⟩
    intro t ht
    have := hB.below hseg (fun u hu => hg _ (hcb hu)) (hg z hz) t ht
    simp only [Function.comp_apply, hd _ hz _ (hcb ht), hd _ hz _ h0, hd _ hz _ h1, ← hdpq] at this
    exact this

namespace Hyperbolic.Branched

open InfiniteCone LiftedSpace

variable {E Y : Type*} [TopologicalSpace E] [MetricSpace Y] [CompleteSpace Y] {Sing : Set Y}
  {y : Y} {C : AxisChart Y Sing y} {π : E → Y} {h : IsLiftCover π}

/-- `Φ` carries the ball of radius `radius / 8` about `axisPt 0` isometrically onto the ball about
`x`, over the fold, and off the axis it is the sheet `s`. -/
structure IsAxisBall (C : AxisChart Y Sing y) (x : Completion (LiftedSpace h))
    (Φ : InfiniteCone → Completion (LiftedSpace h)) (s : InfiniteCone → E) : Prop where
  isAxisSheet : IsAxisSheet C π s
  map_center : Φ (axisPt 0) = x
  dist_eq : ∀ p ∈ ball (axisPt 0) (C.radius / 8), ∀ q ∈ ball (axisPt 0) (C.radius / 8),
    dist (Φ p) (Φ q) = dist p q
  image_eq : Φ '' ball (axisPt 0) (C.radius / 8) = ball x (C.radius / 8)
  proj_eq : ∀ p ∈ ball (axisPt 0) (C.radius / 8), proj (Φ p) = C.fold p
  eq_coe : ∀ p ∈ punctured (C.radius / 8), Φ p = ((↑) : LiftedSpace h → _) (s p)

/-- The punctured ball is dense in the ball. -/
theorem mem_closure_punctured {ρ : ℝ} {p : InfiniteCone} (hp : p ∈ ball (axisPt 0) ρ) :
    p ∈ closure (punctured ρ) := by
  rcases eq_or_lt_of_le p.rad_nonneg with h0 | h0
  · refine Metric.mem_closure_iff.2 fun ε hε => ?_
    set η := min (ε / 2) ((ρ - dist p (axisPt 0)) / 2)
    have hη : 0 < η := lt_min (half_pos hε) (half_pos (sub_pos.2 hp))
    have hd : dist (ofPolar η 0 p.height hη.le) p = η := by
      conv_lhs => arg 2; rw [eq_axisPt h0.symm]
      rw [← Real.arcosh_cosh (dist_nonneg (x := ofPolar η 0 p.height hη.le)), cosh_dist_axisPt]
      simp [ofPolar, Real.arcosh_cosh hη.le]
    refine ⟨ofPolar η 0 p.height hη.le, ⟨?_, hη⟩, ?_⟩
    · rw [mem_ball]
      linarith [dist_triangle (ofPolar η 0 p.height hη.le) p (axisPt 0),
        min_le_right (ε / 2) ((ρ - dist p (axisPt 0)) / 2), mem_ball.1 hp]
    · rw [dist_comm, hd]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
  · exact subset_closure ⟨hp, h0⟩

/-- The inner part of a sheet extends isometrically over the axis. -/
theorem IsAxisSheet.exists_extension (hrange : range π = Singᶜ) (hfree : MeridianFree C π)
    {s : InfiniteCone → E} (hs : IsAxisSheet C π s) :
    ∃ Φ : InfiniteCone → Completion (LiftedSpace h),
      (∀ p ∈ ball (axisPt 0) (C.radius / 4), ∀ q ∈ ball (axisPt 0) (C.radius / 4),
        dist (Φ p) (Φ q) = dist p q) ∧
      (∀ p ∈ punctured (C.radius / 4), Φ p = ((↑) : LiftedSpace h → _) (s p)) ∧
      ∀ p ∈ ball (axisPt 0) (C.radius / 4), proj (Φ p) = C.fold p := by
  have hR := C.radius_pos
  set A := punctured (C.radius / 4)
  have hmono : A ⊆ punctured C.radius := fun p hp =>
    ⟨ball_subset_ball (by linarith) hp.1, hp.2⟩
  set f : InfiniteCone → Completion (LiftedSpace h) := fun p => ((↑) : LiftedSpace h → _) (s p)
  have hcoe : ∀ a b : LiftedSpace h, dist (a : Completion (LiftedSpace h)) b =
      (liftEDist π a b).toReal := fun a b => by
    rw [Completion.dist_eq, dist_edist, LiftedSpace.edist_eq]
  have hfd : ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) = dist p q := fun p hp q hq => by
    rw [dist_edist p q, ← hs.liftEDist_eq h hrange hfree hp hq]
    exact hcoe (s p) (s q)
  have hB : ball (axisPt 0) (C.radius / 4) ⊆ closure A := fun p hp => mem_closure_punctured hp
  have hlim : ∀ p ∈ ball (axisPt 0) (C.radius / 4), ∃ z, Tendsto f (𝓝[A] p) (𝓝 z) := fun p hp => by
    have : NeBot (𝓝[A] p) := mem_closure_iff_nhdsWithin_neBot.1 (hB hp)
    refine CompleteSpace.complete (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
    refine ⟨f '' (A ∩ ball p (ε / 2)), image_mem_map (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p (half_pos hε)))), ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [hfd a ha.1 b hb.1]
    linarith [dist_triangle_right a b p, mem_ball.1 ha.2, mem_ball.1 hb.2]
  set Φ := extendFrom A f
  have hΦlim : ∀ p ∈ ball (axisPt 0) (C.radius / 4), Tendsto f (𝓝[A] p) (𝓝 (Φ p)) :=
    fun p hp => tendsto_extendFrom (hlim p hp)
  have hΦd : ∀ p ∈ ball (axisPt 0) (C.radius / 4), ∀ q ∈ ball (axisPt 0) (C.radius / 4),
      dist (Φ p) (Φ q) = dist p q := fun p hp q hq => by
    have : NeBot (𝓝[A] p) := mem_closure_iff_nhdsWithin_neBot.1 (hB hp)
    have : NeBot (𝓝[A] q) := mem_closure_iff_nhdsWithin_neBot.1 (hB hq)
    refine tendsto_nhds_unique (((hΦlim p hp).comp tendsto_fst).dist
      ((hΦlim q hq).comp (tendsto_snd (f := 𝓝[A] p)))) ?_
    refine (((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).comp tendsto_fst).dist
      ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).comp tendsto_snd)).congr' ?_
    filter_upwards [prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with v hv
    exact (hfd v.1 hv.1 v.2 hv.2).symm
  have hΦA : ∀ p ∈ A, Φ p = f p := fun p hp => by
    refine extendFrom_eq (subset_closure hp) ?_
    rw [tendsto_iff_dist_tendsto_zero]
    refine (tendsto_iff_dist_tendsto_zero.1
      (tendsto_nhdsWithin_of_tendsto_nhds (s := A) (tendsto_id (x := 𝓝 p)))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact (hfd a ha p hp).symm
  have hpf : ∀ a ∈ A, proj (f a) = C.fold a := fun a ha =>
    (proj_coe (h := h) (s a)).trans (hs.proj_eq a (hmono ha))
  have hproj : ∀ p ∈ ball (axisPt 0) (C.radius / 4), proj (Φ p) = C.fold p := fun p hp => by
    rcases eq_or_lt_of_le p.rad_nonneg with h0 | h0
    · have : NeBot (𝓝[A] p) := mem_closure_iff_nhdsWithin_neBot.1 (hB hp)
      refine tendsto_nhds_unique
        ((lipschitz_proj_completion.continuous.tendsto _).comp (hΦlim p hp)) ?_
      rw [tendsto_iff_dist_tendsto_zero]
      refine (tendsto_iff_dist_tendsto_zero.1
        (tendsto_nhdsWithin_of_tendsto_nhds (s := A) (tendsto_id (x := 𝓝 p)))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with a ha
      rw [Function.comp_apply, hpf a ha, C.dist_fold (hmono ha).1
        (ball_subset_ball (by linarith) hp) (Or.inr (Or.inl h0.symm)), id_eq]
    · rw [hΦA p ⟨hp, h0⟩, hpf p ⟨hp, h0⟩]
  exact ⟨Φ, hΦd, hΦA, hproj⟩

/-- Points of the completion over the centre have infinite-cone balls. -/
theorem exists_isAxisBall (hrange : range π = Singᶜ) (hfree : MeridianFree C π)
    {x : Completion (LiftedSpace h)} (hx : proj x = y) :
    ∃ Φ s, IsAxisBall C x Φ s := by
  have hR := C.radius_pos
  obtain ⟨e₀, he₀⟩ := Metric.denseRange_iff.1 Completion.denseRange_coe x (C.radius / 16)
    (by positivity)
  have hpe₀ : dist (π e₀) y < C.radius / 16 := by
    have := dist_proj_le (e₀ : Completion (LiftedSpace h)) x
    rw [proj_coe, hx, dist_comm _ x] at this
    exact this.trans_lt he₀
  obtain ⟨v₀, hv₀, hv₀e⟩ : π e₀ ∈ C.fold '' punctured C.radius := by
    rw [C.image_fold_punctured]
    exact ⟨hpe₀.trans (by linarith), hrange ▸ mem_range_self (f := π) e₀⟩
  have hv₀' : v₀ ∈ punctured (C.radius / 4) :=
    ⟨mem_ball.2 (by rw [← C.dist_fold_center hv₀.1, hv₀e]; linarith), hv₀.2⟩
  obtain ⟨s, hs, hs₀⟩ := exists_isAxisSheet h hrange hv₀ hv₀e.symm
  set A := punctured (C.radius / 4)
  have hmono : A ⊆ punctured C.radius := fun p hp =>
    ⟨ball_subset_ball (by linarith) hp.1, hp.2⟩
  obtain ⟨Φ, hΦd, hΦA, hproj⟩ := hs.exists_extension (h := h) hrange hfree
  have hcoe : ∀ a b : LiftedSpace h, dist (a : Completion (LiftedSpace h)) b =
      (liftEDist π a b).toReal := fun a b => by
    rw [Completion.dist_eq, dist_edist, LiftedSpace.edist_eq]
  have hnear : ∀ e : E,
      dist (((↑) : LiftedSpace h → Completion (LiftedSpace h)) e) x < C.radius / 8 →
        ∃ v ∈ A, s v = e := fun e he => by
    have hd : liftEDist π e₀ e < ENNReal.ofReal (C.radius / 2) := by
      refine (ENNReal.lt_ofReal_iff_toReal_lt (liftEDist_lt_top h _ _).ne).2
        (lt_of_eq_of_lt (hcoe e₀ e).symm ?_)
      linarith [dist_triangle (e₀ : Completion (LiftedSpace h)) x
          (((↑) : LiftedSpace h → Completion (LiftedSpace h)) e),
        dist_comm (((↑) : LiftedSpace h → Completion (LiftedSpace h)) e) x,
        dist_comm (e₀ : Completion (LiftedSpace h)) x]
    rw [← hs₀] at hd
    obtain ⟨c, hc⟩ := iInf_lt_iff.1 (show ⨅ c : Path (s v₀) e,
      eVariationOn (fun t => π (c t)) univ < ENNReal.ofReal (C.radius / 2) from hd)
    obtain ⟨v, hv, hve⟩ := hs.mem_image_of_path h hrange hv₀' c hc 1
    rw [c.target] at hve
    refine ⟨v, ⟨mem_ball.2 ?_, hv.2⟩, hve⟩
    have := dist_proj_le (((↑) : LiftedSpace h → Completion (LiftedSpace h)) e) x
    rw [show proj (((↑) : LiftedSpace h → Completion (LiftedSpace h)) e) = π e from
      proj_coe (h := h) e, hx] at this
    rw [← C.dist_fold_center hv.1, ← hs.proj_eq v hv, hve]
    exact lt_of_le_of_lt this (he.trans (by linarith))
  have hsurj : ∀ x', dist x' x < C.radius / 8 →
      ∃ p ∈ ball (axisPt 0) (C.radius / 4), Φ p = x' := fun x' hx' => by
    have hy' : proj x' ∈ ball y (C.radius / 8) := by
      rw [mem_ball]
      have := (dist_proj_le x' x).trans_lt hx'
      rwa [hx] at this
    obtain ⟨p, hp, hpx, -⟩ := C.exists_fold (ball_subset_ball (by linarith) hy') 0
    have hp4 : p ∈ ball (axisPt 0) (C.radius / 4) := by
      rw [mem_ball, ← C.dist_fold_center hp, hpx]
      linarith [mem_ball.1 hy']
    rcases eq_or_lt_of_le p.rad_nonneg with h0 | h0
    · refine ⟨p, hp4, eq_of_forall_dist_le fun δ hδ => ?_⟩
      obtain ⟨e, he⟩ := Metric.denseRange_iff.1 Completion.denseRange_coe x'
        (min (δ / 2) (C.radius / 8 - dist x' x)) (lt_min (half_pos hδ) (sub_pos.2 hx'))
      have he' : dist (e : Completion (LiftedSpace h)) x < C.radius / 8 := by
        linarith [dist_triangle (e : Completion (LiftedSpace h)) x' x, he.trans_le (min_le_right _ _),
          dist_comm (e : Completion (LiftedSpace h)) x']
      obtain ⟨v, hv, rfl⟩ := hnear e he'
      have h1 : dist p v ≤ δ / 2 := by
        rw [← C.dist_fold hp (hmono hv).1 (Or.inl h0.symm), hpx, ← hs.proj_eq v (hmono hv)]
        have := dist_proj_le x' (((↑) : LiftedSpace h → Completion (LiftedSpace h)) (s v))
        rw [show proj (((↑) : LiftedSpace h → Completion (LiftedSpace h)) (s v)) = π (s v) from
          proj_coe (h := h) (s v)] at this
        exact this.trans (he.trans_le (min_le_left _ _)).le
      rw [← hΦd p hp4 v hv.1, hΦA v hv] at h1
      linarith [dist_triangle (Φ p) (((↑) : LiftedSpace h → Completion (LiftedSpace h)) (s v)) x', he.trans_le (min_le_left _ _), dist_comm x' (((↑) : LiftedSpace h → Completion (LiftedSpace h)) (s v))]
    · have hrx : x' ∈ range ((↑) : LiftedSpace h → Completion (LiftedSpace h)) := by
        rw [range_coe, mem_preimage, hrange, ← hpx]
        exact fun hS => h0.ne' ((C.mem_sing_iff hp).1 hS)
      obtain ⟨e, rfl⟩ := hrx
      obtain ⟨v, hv, rfl⟩ := hnear e hx'
      exact ⟨v, hv.1, hΦA v hv⟩
  have ho : axisPt 0 ∈ ball (axisPt 0) (C.radius / 4) := mem_ball_self (by linarith)
  have hcenter : Φ (axisPt 0) = x := by
    obtain ⟨p, hp, hpx⟩ := hsurj x (by rw [dist_self]; linarith)
    have h1 := hproj p hp
    rw [hpx, hx] at h1
    have h2 := C.dist_fold_center (ball_subset_ball (by linarith) hp)
    rw [← h1, dist_self] at h2
    rw [← hpx, dist_eq_zero.1 h2.symm]
  have h84 : ball (axisPt 0) (C.radius / 8) ⊆ ball (axisPt 0) (C.radius / 4) :=
    ball_subset_ball (by linarith)
  refine ⟨Φ, s, hs, hcenter, fun p hp q hq => hΦd p (h84 hp) q (h84 hq), ?_,
    fun p hp => hproj p (h84 hp), fun p hp => hΦA p ⟨h84 hp.1, hp.2⟩⟩
  refine Subset.antisymm (image_subset_iff.2 fun p hp => ?_) fun x' hx' => ?_
  · rw [mem_preimage, mem_ball, ← hcenter, hΦd p (h84 hp) _ ho]
    exact hp
  · obtain ⟨p, hp, rfl⟩ := hsurj x' hx'
    refine ⟨p, ?_, rfl⟩
    rw [mem_ball, ← hΦd p hp _ ho, hcenter]
    exact hx'

namespace IsAxisBall

variable {x : Completion (LiftedSpace h)} {Φ : InfiniteCone → Completion (LiftedSpace h)}
  {s : InfiniteCone → E} (hb : IsAxisBall C x Φ s)
include hb

/-- The ball about a point over the axis is hyperbolically convex. -/
theorem isHypBall : HypConvex.IsHypBall x (C.radius / 8) :=
  hb.map_center ▸ (InfiniteCone.isHypBall (axisPt 0) (by linarith [C.radius_pos])).of_image_ball
    hb.dist_eq (hb.map_center.symm ▸ hb.image_eq)

/-- In the ball the points outside the covering space are those of the axis. -/
theorem mem_range_coe_iff (hrange : range π = Singᶜ) {p : InfiniteCone}
    (hp : p ∈ ball (axisPt 0) (C.radius / 8)) :
    Φ p ∈ range ((↑) : LiftedSpace h → Completion (LiftedSpace h)) ↔ 0 < p.rad := by
  rw [range_coe, mem_preimage, hb.proj_eq p hp, hrange, mem_compl_iff,
    C.mem_sing_iff (ball_subset_ball (by linarith [C.radius_pos]) hp)]
  exact ⟨fun hne => lt_of_le_of_ne p.rad_nonneg (Ne.symm hne), fun h => h.ne'⟩

end IsAxisBall

end Hyperbolic.Branched
