/-
The part of a branched developing map near an end.
-/
import Canon.Lemmas.Hyperbolic.Branched.Basic
import Canon.Lemmas.Geometry.Metric.HypConvex.Projection

/-!
# Points free of other singular points

A developing map is isometric on every segment whose interior misses the singular set.  So a point
nearer to an end than the other singular points has the distance from it and the displacement of
its meridian that hyperbolic space prescribes.

## Main results

* `Hyperbolic.Branched.IsDeveloping.isSegment_map`, `IsDeveloping.dist_map_of_ball`,
  `IsDeveloping.image_ball`.
* `Hyperbolic.Branched.IsEnd.infDist_map`, `IsEnd.dist_mer`, `IsEnd.sinh_dist_mer`,
  `IsEnd.sinh_dist_mer_le`.
-/

open Real Set Metric HypConvex
open scoped MatrixGroups

noncomputable section

namespace Hyperbolic.Branched

/-- A map onto a space of convex balls that is isometric near each point of a segment carries it
to a segment. -/
theorem isSegment_comp_of_local {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (hY : ∀ (y : Y) (r : ℝ), 0 < r → IsHypBall y r) {f : X → Y} {c : ℝ → X} {p q : X}
    (hc : IsSegment c p q)
    (hloc : ∀ t ∈ Icc (0 : ℝ) 1, ∃ ε > 0, ∀ a ∈ ball (c t) ε, ∀ b ∈ ball (c t) ε,
      dist (f a) (f b) = dist a b) :
    IsSegment (f ∘ c) (f p) (f q) ∧ dist (f p) (f q) = dist p q := by
  set L := dist p q with hL
  have hspeed : HasSpeedOn (f ∘ c) L 0 1 := fun t ht => by
    obtain ⟨ε, hε, hiso⟩ := hloc t ht
    have hL0 : 0 ≤ L := dist_nonneg
    refine ⟨ε / (L + 1), by positivity, fun s hs s' hs' h1 h2 => ?_⟩
    have hmem : ∀ u ∈ Icc (0 : ℝ) 1, |u - t| < ε / (L + 1) → c u ∈ ball (c t) ε :=
      fun u hu hut => by
        rw [mem_ball, hc.dist_eq u hu t ht, ← hL]
        rw [lt_div_iff₀ (by positivity)] at hut
        linarith [abs_nonneg (u - t)]
    rw [Function.comp_apply, Function.comp_apply, hiso _ (hmem s hs h1) _ (hmem s' hs' h2),
      hc.dist_eq s hs s' hs', ← hL, mul_comm]
  obtain ⟨σ, hσ⟩ := exists_segment_of_forall hY (f p) (f q)
  have hg : IsGeoOn (f ∘ c) 0 1 := ⟨L, dist_nonneg, hspeed⟩
  have hgσ := hσ.isGeoOn (a := 0) (b := 1) one_pos
  have heq : EqOn σ (f ∘ c) (Icc 0 1) := fun t ht => by
    have h := hg.dist_le_chord hgσ one_pos (fun s _ => ⟨f (c s), dist (f (c s)) (σ s) + 1,
      hY _ _ (by positivity), mem_ball_self (by positivity), by
        simp only [sub_zero, div_one, mem_ball]; rw [dist_comm]; linarith⟩) ht
    simp [hc.zero, hc.one, hσ.zero, hσ.one] at h
    exact h.symm
  have hseg : IsSegment (f ∘ c) (f p) (f q) := by
    refine ⟨congrArg f hc.zero, congrArg f hc.one, fun s hs t ht => ?_⟩
    rw [← heq hs, ← heq ht, hσ.dist_eq s hs t ht]
  refine ⟨hseg, ?_⟩
  obtain ⟨δ, hδ, hd⟩ := hspeed 0 (left_mem_Icc.2 zero_le_one)
  set s := min 1 (δ / 2) with hs
  have hs0 : 0 < s := lt_min one_pos (by positivity)
  have hsm : s ∈ Icc (0 : ℝ) 1 := ⟨hs0.le, min_le_left _ _⟩
  have h1 := hd 0 (left_mem_Icc.2 zero_le_one) s hsm (by simpa using hδ)
    (by rw [sub_zero, abs_of_pos hs0]; linarith [min_le_right (1 : ℝ) (δ / 2)])
  rw [hseg.dist_eq 0 (left_mem_Icc.2 zero_le_one) s hsm, zero_sub, abs_neg, abs_of_pos hs0] at h1
  exact mul_left_cancel₀ hs0.ne' (h1.trans (mul_comm _ _))

/-- All balls of hyperbolic space are hyperbolically convex. -/
theorem isHypBall_upperHalfSpace :
    ∀ (x : UpperHalfSpace) (r : ℝ), 0 < r → IsHypBall x r :=
  fun x _ hr => UpperHalfSpace.isHypBall x hr

variable {X : Type*} [MetricSpace X] {D : X → UpperHalfSpace} {Sing : Set X}

namespace IsDeveloping

variable (hD : IsDeveloping D Sing)
include hD

/-- The developing map does not increase distances. -/
theorem dist_le (p q : X) : dist (D p) (D q) ≤ dist p q := by
  simpa using hD.lipschitz.dist_le_mul p q

/-- The developing map carries a segment with smooth interior isometrically to a segment. -/
theorem isSegment_map {c : ℝ → X} {p q : X} (hc : IsSegment c p q)
    (hfree : ∀ t ∈ Ioo (0 : ℝ) 1, c t ∉ Sing) :
    IsSegment (D ∘ c) (D p) (D q) ∧ dist (D p) (D q) = dist p q := by
  have key : ∀ η ∈ Ioo (0 : ℝ) (1 / 2),
      dist (D (c η)) (D (c (1 - η))) = (1 - 2 * η) * dist p q := fun η hη => by
    have ha : η ∈ Icc (0 : ℝ) 1 := ⟨hη.1.le, by linarith [hη.2]⟩
    have hb : 1 - η ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hη.2], by linarith [hη.1]⟩
    have h := (isSegment_comp_of_local isHypBall_upperHalfSpace (f := D) (hc.part ha hb)
      fun t ht => by
        obtain ⟨ε, hε, -, hiso, -⟩ := hD.chart (c (η + t * (1 - η - η))) (hfree _
          ⟨by nlinarith [ht.1, hη.1, hη.2], by nlinarith [ht.2, hη.1, hη.2]⟩)
        exact ⟨ε, hε, hiso⟩).2
    rw [h, hc.dist_eq η ha _ hb, show η - (1 - η) = -(1 - 2 * η) by ring, abs_neg,
      abs_of_pos (by linarith [hη.2])]
  have hdist : dist (D p) (D q) = dist p q := by
    refine le_antisymm (hD.dist_le p q) (le_of_forall_pos_le_add fun ε hε => ?_)
    set L := dist p q with hL
    have hL0 : 0 ≤ L := dist_nonneg
    set η := min (1 / 3) (ε / (4 * L + 1)) with hη
    have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
    have hη3 : η ≤ 1 / 3 := min_le_left _ _
    have hηε : η * (4 * L + 1) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h := key η ⟨hη0, by linarith⟩
    have e1 := (hD.dist_le (c η) p).trans_eq (by rw [dist_comm, hc.dist_left ⟨hη0.le, by linarith⟩])
    have e2 := (hD.dist_le q (c (1 - η))).trans_eq
      (by rw [dist_comm, hc.dist_right ⟨by linarith, by linarith⟩, sub_sub_cancel])
    linarith [dist_triangle4 (D (c η)) (D p) (D q) (D (c (1 - η)))]
  refine ⟨⟨congrArg D hc.zero, congrArg D hc.one, fun s hs t ht => ?_⟩, hdist⟩
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, this t ht s hs (le_of_not_ge hst), abs_sub_comm]
  rw [hdist, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
  refine le_antisymm ((hD.dist_le _ _).trans_eq ?_) ?_
  · rw [hc.dist_eq s hs t ht, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
  · have e1 := (hD.dist_le p (c s)).trans_eq (hc.dist_left hs)
    have e2 := (hD.dist_le (c t) q).trans_eq (hc.dist_right ht)
    have e3 := dist_triangle4 (D p) (D (c s)) (D (c t)) (D q)
    simp only [Function.comp_apply]
    rw [hdist] at e3
    linarith

variable (hX : ∀ (x : X) (r : ℝ), 0 < r → IsHypBall x r) {x₀ : X} {ρ : ℝ}
  (hρ : ∀ y ∈ Sing, ρ ≤ dist x₀ y)
include hX hρ

/-- On a ball without singular points the developing map is isometric. -/
theorem dist_map_of_ball {p q : X} (hp : p ∈ ball x₀ ρ) (hq : q ∈ ball x₀ ρ) :
    dist (D p) (D q) = dist p q := by
  obtain ⟨c, hc⟩ := exists_segment_of_forall hX p q
  refine (hD.isSegment_map hc fun t ht hs => ?_).2
  have h := (below_of_forall hX hc x₀).dist_le_max hc (Ioo_subset_Icc_self ht)
  linarith [hρ _ hs, max_lt (mem_ball'.1 hp) (mem_ball'.1 hq)]

/-- A ball without singular points maps onto the ball of the same radius. -/
theorem image_ball [CompleteSpace X] (hρ0 : 0 < ρ) : D '' ball x₀ ρ = ball (D x₀) ρ := by
  refine Subset.antisymm (image_subset_iff.2 fun p hp => ?_) fun u hu => ?_
  · exact mem_ball.2 ((hD.dist_le p x₀).trans_lt hp)
  set L := dist (D x₀) u with hL
  have hLρ : L < ρ := mem_ball'.1 hu
  obtain ⟨σ, hσ⟩ := exists_segment_of_forall isHypBall_upperHalfSpace (D x₀) u
  have hsub : closedBall x₀ L ⊆ ball x₀ ρ := closedBall_subset_ball hLρ
  have hclosed : IsClosed (D '' closedBall x₀ L) := by
    have hiso : Isometry (fun z : closedBall x₀ L => D z) := Isometry.of_dist_eq fun z w =>
      hD.dist_map_of_ball hX hρ (hsub z.2) (hsub w.2)
    have : CompleteSpace (closedBall x₀ L) := isClosed_closedBall.completeSpace_coe
    rw [image_eq_range]
    exact hiso.isClosedEmbedding.isClosed_range
  have hT : Icc (0 : ℝ) 1 ⊆ σ ⁻¹' (D '' closedBall x₀ L) := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_
      ⟨x₀, mem_closedBall_self dist_nonneg, hσ.zero.symm⟩ ?_
    · rw [inter_comm]
      exact hσ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hclosed
    rintro t ⟨⟨y, hy, hyt⟩, ht⟩
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
    have hyS : y ∉ Sing := fun h => by linarith [hρ y h, mem_closedBall'.1 hy]
    obtain ⟨ε, hε, -, hiso, himg⟩ := hD.chart y hyS
    have hL0 : 0 ≤ L := dist_nonneg
    have hδ : t < min 1 (t + ε / (L + 1)) :=
      lt_min ht.2 (lt_add_of_pos_right t (div_pos hε (by linarith)))
    refine Filter.mem_of_superset (Ioo_mem_nhdsGT hδ) fun s hs => ?_
    have hs' : s ∈ Icc (0 : ℝ) 1 :=
      ⟨ht.1.trans hs.1.le, (hs.2.trans_le (min_le_left _ _)).le⟩
    have hst : dist (σ s) (D y) = (s - t) * L := by
      rw [hyt, hσ.dist_eq s hs' t ht', abs_of_pos (sub_pos.2 hs.1)]
    have hmem : σ s ∈ ball (D y) ε := by
      rw [mem_ball, hst]
      have h : s - t < ε / (L + 1) := by linarith [hs.2.trans_le (min_le_right _ _)]
      rw [lt_div_iff₀ (by linarith)] at h
      linarith [hs.1]
    rw [← himg] at hmem
    obtain ⟨z, hz, hzs⟩ := hmem
    refine ⟨z, mem_closedBall'.2 ?_, hzs⟩
    have hyt' : dist x₀ y = t * L := by
      rw [← hD.dist_map_of_ball hX hρ (mem_ball_self hρ0) (hsub hy), hyt, hσ.dist_left ht']
    have hyz : dist y z = (s - t) * L := by
      rw [← hiso y (mem_ball_self hε) z hz, hzs, dist_comm, hst]
    calc dist x₀ z ≤ dist x₀ y + dist y z := dist_triangle _ _ _
      _ = s * L := by rw [hyt', hyz]; ring
      _ ≤ L := mul_le_of_le_one_left hL0 hs'.2
  obtain ⟨z, hz, hzu⟩ := hT (right_mem_Icc.2 zero_le_one)
  exact ⟨z, hsub hz, hzu.trans hσ.one⟩

end IsDeveloping

/-- The profile at zero. -/
theorem EndData.profile_zero (E : EndData X) : E.profile 0 = E.outer - E.inner := by
  simp [EndData.profile]

namespace IsEnd

variable [CompleteSpace X] (hX : ∀ (x : X) (r : ℝ), 0 < r → IsHypBall x r)
  (hD : IsDeveloping D Sing) {E : EndData X} (hE : IsEnd D Sing E)
include hE

omit [CompleteSpace X] in
/-- The distance from the carrier is invariant under the meridian. -/
theorem infDist_mer (x : X) : infDist (E.mer x) E.carrier = infDist x E.carrier := by
  conv_lhs => rw [← hE.mer_image]
  exact infDist_image E.mer.isometry

include hX hD

omit [CompleteSpace X] hD in
/-- The image of an end in hyperbolic space is convex. -/
theorem convex_image {c : ℝ → UpperHalfSpace} {p q : UpperHalfSpace} (hc : IsSegment c p q)
    (hp : p ∈ D '' E.carrier) (hq : q ∈ D '' E.carrier) :
    MapsTo c (Icc 0 1) (D '' E.carrier) := by
  obtain ⟨a, ha, rfl⟩ := hp
  obtain ⟨b, hb, rfl⟩ := hq
  obtain ⟨e, he⟩ := exists_segment_of_forall hX a b
  have hm := hE.convex he ha hb
  have hs : IsSegment (D ∘ e) (D a) (D b) := by
    refine ⟨congrArg D he.zero, congrArg D he.one, fun s hs t ht => ?_⟩
    simp only [Function.comp_apply]
    rw [hE.isometric _ (hm hs) _ (hm ht), hE.isometric a ha b hb, he.dist_eq s hs t ht]
  intro t ht
  have h := dist_le_interp_of_forall isHypBall_upperHalfSpace hc hs ht
  rw [dist_self, dist_self, mul_zero, mul_zero, add_zero] at h
  exact ⟨e t, hm ht, (dist_le_zero.1 h).symm⟩

variable {x : X}
  (hfree : ∀ y ∈ Sing, y ∉ E.carrier → ∀ a ∈ E.carrier, infDist x E.carrier < dist a y)
include hfree

omit hD [CompleteSpace X] hX hE in
/-- A point no farther from the carrier than `x`, measured from a nearest point, is not an outer
singular point. -/
theorem mem_carrier_of_sing {a y : X} (ha : a ∈ E.carrier) (hy : y ∈ Sing)
    (hd : dist a y ≤ infDist x E.carrier) : y ∈ E.carrier :=
  by_contra fun h => (hfree y hy h a ha).not_ge hd

omit hD [CompleteSpace X] hX hE in
/-- The segment from a nearest point to a free point is smooth outside its first point. -/
theorem notMem_sing_of_foot {a : X} {c : ℝ → X} (ha : a ∈ E.carrier)
    (hfoot : dist x a = infDist x E.carrier) (hx : 0 < infDist x E.carrier)
    (hc : IsSegment c a x) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : c t ∉ Sing := fun hs => by
  have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
  have hax : dist a x = infDist x E.carrier := by rw [dist_comm, hfoot]
  have hK := mem_carrier_of_sing hfree ha hs
    (by rw [hc.dist_left ht', hax]; exact mul_le_of_le_one_left hx.le ht.2)
  have h := infDist_le_dist_of_mem (x := x) hK
  rw [dist_comm x (c t), hc.dist_right ht', hax] at h
  linarith [mul_pos ht.1 hx]

/-- **Free points**: their distance from the end is that of their images. -/
theorem infDist_map : infDist (D x) (D '' E.carrier) = infDist x E.carrier := by
  obtain ⟨a, ha, hfoot⟩ := exists_foot hX hE.convex hE.nonempty hE.isClosed x
  refine le_antisymm (((infDist_le_dist_of_mem (mem_image_of_mem D ha)).trans
    (hD.dist_le x a)).trans_eq hfoot) ?_
  rcases (infDist_nonneg (x := x) (s := E.carrier)).eq_or_lt with hr | hr
  · rw [← hr]; exact infDist_nonneg
  obtain ⟨c, hc⟩ := exists_segment_of_forall hX a x
  set r := infDist x E.carrier with hrdef
  have hax : dist a x = r := by rw [dist_comm, hfoot]
  have hseg := hD.isSegment_map hc fun t ht =>
    notMem_sing_of_foot hfree ha hfoot hr hc (Ioo_subset_Ioc_self ht)
  obtain ⟨ε, hε, hnear⟩ := hE.near a ha
  set s := min 1 (ε / (2 * r)) with hs
  have hs0 : 0 < s := lt_min one_pos (by positivity)
  have hsm : s ∈ Icc (0 : ℝ) 1 := ⟨hs0.le, min_le_left _ _⟩
  have hsε : s * r < ε := by
    have := (le_div_iff₀ (by positivity)).1 (min_le_right (1 : ℝ) (ε / (2 * r)))
    rw [← hs] at this
    linarith
  have hn := (hnear (c s) (by rw [mem_ball, dist_comm, hc.dist_left hsm, hax]; exact hsε)).1
  have hlow : s * r ≤ infDist (c s) E.carrier := by
    have h := infDist_le_infDist_add_dist (x := x) (y := c s) (s := E.carrier)
    rw [dist_comm x, hc.dist_right hsm, hax] at h
    linarith
  have hconv := infDist_le_interp isHypBall_upperHalfSpace (hE.convex_image hX)
    (hE.nonempty.image D) hseg.1 hsm
  rw [infDist_zero_of_mem (mem_image_of_mem D ha), mul_zero, zero_add, Function.comp_apply,
    ← hn] at hconv
  exact le_of_mul_le_mul_left (hlow.trans hconv) hs0

/-- **Free points**: the meridian moves them as its holonomy moves their images. -/
theorem dist_mer (hA : E.outer < 1 / 2) :
    dist x (E.mer x) = dist (D x) (E.hol • D x) := by
  obtain ⟨a, ha, hfoot⟩ := exists_foot hX hE.convex hE.nonempty hE.isClosed x
  have hle : ∀ z, dist (D z) (E.hol • D z) ≤ dist z (E.mer z) := fun z => by
    rw [← hE.equivariant]; exact hD.dist_le _ _
  rcases (infDist_nonneg (x := x) (s := E.carrier)).eq_or_lt with hr | hr
  · have hxa : x = a := dist_eq_zero.1 (hfoot.trans hr.symm)
    rw [← hE.equivariant, hE.isometric _ (hxa ▸ ha) _
      (hE.mer_image ▸ mem_image_of_mem _ (hxa ▸ ha))]
  set r := infDist x E.carrier with hrdef
  obtain ⟨c, hc⟩ := exists_segment_of_forall hX a x
  have hax : dist a x = r := by rw [dist_comm, hfoot]
  have hlin : ∀ t ∈ Icc (0 : ℝ) 1, infDist (c t) E.carrier = t * r := fun t ht => by
    refine le_antisymm ((infDist_le_dist_of_mem ha).trans_eq
      (by rw [dist_comm, hc.dist_left ht, hax])) ?_
    have h := infDist_le_infDist_add_dist (x := x) (y := c t) (s := E.carrier)
    rw [dist_comm x, hc.dist_right ht, hax] at h
    linarith
  -- the alternative along the segment from the foot
  have halt : ∀ t ∈ Ioc (0 : ℝ) 1, dist (c t) (E.mer (c t)) = dist (D (c t)) (E.hol • D (c t)) ∨
      ¬Disjoint E.carrier Sing ∧ 2 * (t * r) ≤ dist (c t) (E.mer (c t)) := fun t ht => by
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    obtain ⟨e, he⟩ := exists_segment_of_forall hX (c t) (E.mer (c t))
    by_cases hf : ∀ u ∈ Ioo (0 : ℝ) 1, e u ∉ Sing
    · left
      rw [← (hD.isSegment_map he hf).2, hE.equivariant]
    push Not at hf
    obtain ⟨u, hu, hus⟩ := hf
    have hu' : u ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hu
    have hur : infDist (e u) E.carrier ≤ t * r := by
      refine (infDist_le_interp hX hE.convex hE.nonempty he hu').trans_eq ?_
      rw [infDist_mer hE, hlin t ht']; ring
    obtain ⟨b, hb, hbfoot⟩ := exists_foot hX hE.convex hE.nonempty hE.isClosed (e u)
    have huK : e u ∈ E.carrier := mem_carrier_of_sing hfree hb hus
      (by rw [dist_comm, hbfoot]; exact hur.trans (mul_le_of_le_one_left hr.le ht.2))
    refine Or.inr ⟨fun h => h.notMem_of_mem_left huK hus, ?_⟩
    have h1 := infDist_le_dist_of_mem (x := c t) huK
    have h2 := infDist_le_dist_of_mem (x := E.mer (c t)) huK
    rw [hlin t ht', he.dist_left hu'] at h1
    rw [infDist_mer hE, hlin t ht', dist_comm, he.dist_right hu'] at h2
    linarith
  rcases hE.disjoint_or with hdisj | hBA
  · have h := halt 1 ⟨one_pos, le_rfl⟩
    rw [hc.one] at h
    exact h.resolve_right fun h => h.1 hdisj
  -- an axis: the two alternatives exclude each other
  obtain ⟨ε, hε, hnear⟩ := hE.near a ha
  set δ := min 1 (ε / (2 * r)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ * r < ε := by
    have := (le_div_iff₀ (by positivity)).1 (min_le_right (1 : ℝ) (ε / (2 * r)))
    rw [← hδ] at this
    linarith
  have hexcl : ∀ t ∈ Icc δ 1, dist (D (c t)) (E.hol • D (c t)) < 2 * (t * r) := fun t ht => by
    have ht' : t ∈ Ioc (0 : ℝ) 1 := ⟨hδ0.trans_le ht.1, ht.2⟩
    have htr : 0 < t * r := mul_pos ht'.1 hr
    have hfree' : ∀ y ∈ Sing, y ∉ E.carrier → ∀ a ∈ E.carrier,
        infDist (c t) E.carrier < dist a y := fun y hy hyK b hb => by
      rw [hlin t (Ioc_subset_Icc_self ht')]
      exact (mul_le_of_le_one_left hr.le ht.2).trans_lt (hfree y hy hyK b hb)
    have hi : infDist (D (c t)) (D '' E.carrier) = t * r :=
      (infDist_map hX hD hE hfree').trans (hlin t (Ioc_subset_Icc_self ht'))
    have hns : D (c t) ∉ D '' E.carrier := fun h => by
      rw [infDist_zero_of_mem h] at hi; linarith
    have hsinh := hE.displacement _ hns
    rw [hi, EndData.profile, hBA, ← mul_sub,
      show exp (t * r) - exp (-(t * r)) = 2 * sinh (t * r) by rw [sinh_eq]; ring] at hsinh
    have : sinh (dist (D (c t)) (E.hol • D (c t)) / 2) < sinh (t * r) := by
      rw [hsinh]; nlinarith [sinh_pos_iff.2 htr]
    linarith [sinh_lt_sinh.1 this]
  have hφ : ContinuousOn (fun t => dist (c t) (E.mer (c t)) - dist (D (c t)) (E.hol • D (c t)))
      (Icc δ 1) := by
    have hcc : ContinuousOn c (Icc δ 1) := hc.continuousOn.mono (Icc_subset_Icc_left hδ0.le)
    have hd := hD.lipschitz.continuous
    simp only [← hE.equivariant]
    exact ((continuous_id.dist E.mer.continuous).comp_continuousOn hcc).sub
      (((hd.dist (hd.comp E.mer.continuous))).comp_continuousOn hcc)
  have hψ : ContinuousOn (fun t => dist (c t) (E.mer (c t)) - 2 * (t * r)) (Icc δ 1) :=
    (((continuous_id.dist E.mer.continuous).comp_continuousOn
      (hc.continuousOn.mono (Icc_subset_Icc_left hδ0.le)))).sub
      (Continuous.continuousOn (by fun_prop))
  by_contra hne
  have hone : (1 : ℝ) ∈ Icc δ 1 := ⟨hδ1, le_rfl⟩
  obtain ⟨t, ht, hta, htb⟩ := isPreconnected_closed_iff.1 isPreconnected_Icc _ _
    (hφ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton (t := {0}))
    (hψ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici (t := Ici 0))
    (fun t ht => by
      rcases halt t ⟨hδ0.trans_le ht.1, ht.2⟩ with h | h
      · exact Or.inl ⟨ht, by simp [h]⟩
      · exact Or.inr ⟨ht, mem_Ici.2 (sub_nonneg.2 h.2)⟩)
    ⟨δ, ⟨le_rfl, hδ1⟩, ⟨le_rfl, hδ1⟩, sub_eq_zero.2 (hnear (c δ)
      (by rw [mem_ball, dist_comm, hc.dist_left ⟨hδ0.le, hδ1⟩, hax]; exact hδε)).2⟩
    ⟨1, hone, hone, mem_Ici.2 (sub_nonneg.2 (((halt 1 ⟨one_pos, le_rfl⟩).resolve_left
      (by rw [hc.one]; exact hne)).2))⟩
  have h0 : dist (c t) (E.mer (c t)) - dist (D (c t)) (E.hol • D (c t)) = 0 := hta.2
  have h1 : 0 ≤ dist (c t) (E.mer (c t)) - 2 * (t * r) := htb.2
  linarith [hexcl t ht]

/-- The displacement of a free point off the end follows the profile. -/
theorem sinh_dist_mer (hA : E.outer < 1 / 2) (hr : 0 < infDist x E.carrier) :
    sinh (dist x (E.mer x) / 2) = E.profile (infDist x E.carrier) := by
  rw [dist_mer hX hD hE hfree hA, ← infDist_map hX hD hE hfree]
  refine hE.displacement _ fun h => ?_
  rw [← infDist_map hX hD hE hfree, infDist_zero_of_mem h] at hr
  exact hr.false

/-- The displacement of a free point is at most the profile. -/
theorem sinh_dist_mer_le (hA : E.outer < 1 / 2) :
    sinh (dist x (E.mer x) / 2) ≤ E.profile (infDist x E.carrier) := by
  rcases (infDist_nonneg (x := x) (s := E.carrier)).eq_or_lt with hr | hr
  · rw [dist_mer hX hD hE hfree hA, ← hr, E.profile_zero]
    exact hE.displacement_mem _
      (mem_image_of_mem D ((hE.isClosed.mem_iff_infDist_zero hE.nonempty).2 hr.symm))
  · exact (sinh_dist_mer hX hD hE hfree hA hr).le

end IsEnd

end Hyperbolic.Branched
