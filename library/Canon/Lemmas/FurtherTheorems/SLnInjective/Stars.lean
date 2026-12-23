/-
Sets of oriented framed points that locally consist of framed arcs.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.Assembly
import Canon.Lemmas.Skein.SLnWebs.Parametrisation

/-!
# Sets of framed points that locally consist of framed arcs

Near each of its points a set of oriented framed points of a thickened surface may consist of
finitely many framed arcs that end at the point.  If its points form a compact set, then it is
covered by finitely many framed arcs whose inner points are open in it.

## Main definitions

* `FurtherTheorems.SLnInjective.AgreeNear`: two sets of framed points agree near a point.
* `FurtherTheorems.SLnInjective.Star`: a description of a set near a point by framed arcs.
* `FurtherTheorems.SLnInjective.Star.IsJoint`, `FurtherTheorems.SLnInjective.Star.IsVertex`: a star which
  is a strand through its centre, or an `n`-valent vertex.
* `FurtherTheorems.SLnInjective.IsInnerWebAt`: a set is near a point an `n`-web.

## Main results

* `FurtherTheorems.SLnInjective.exists_arcs`: the arcs.
-/

open Set Filter Skein
open scoped Topology Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SLnInjective

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

/-- The sets `A` and `B` of pairs of tangent vectors agree at the points near `p`. -/
def AgreeNear (A B : Set (TangentPair J N)) (p : N) : Prop :=
  ∀ᶠ q in 𝓝 p, ∀ x : TangentPair J N, x.1 = q → (x ∈ A ↔ x ∈ B)

variable [IsManifold J ∞ N]

/-- The framed curve `F` in a manifold is regular on the set `s` of times: its base curve is
smooth, its framing is continuous, and at each time linearly independent of the velocity.  In a
thickened surface this is `Skein.IsFramedCurve`. -/
def IsRegularCurve (F : ℝ → TangentBundle J N) (s : Set ℝ) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ) J ∞ (fun t => (F t).proj) s ∧ ContinuousOn F s ∧
    ∀ t ∈ s, LinearIndependent ℝ ![curveVelocity F s t, (F t).2]

/-- The part of a framed curve between the times `lo` and `hi`, with the times `[0, 1]`. -/
def subArc (F : ℝ → TangentBundle J N) (lo hi t : ℝ) : TangentBundle J N :=
  F (affineTime lo hi t)

/-- A description of the set `A` of framed points near the point `p`: it consists of the framed
arcs `arm k`, whose ends `side k` are at `p` and which are disjoint otherwise. -/
structure Star (A : Set (TangentPair J N)) (p : N) where
  /-- The number of arcs. -/
  num : ℕ
  /-- The end at which an arc meets the point. -/
  side : Fin num → Bool
  /-- The arcs. -/
  arm : Fin num → ℝ → TangentBundle J N
  /-- The arcs are regular. -/
  regular : ∀ k, IsRegularCurve (arm k) (Icc 0 1)
  /-- The arcs have an end at the point. -/
  proj_end : ∀ k, (arm k (endTime (side k))).proj = p
  /-- The arcs have the same framing there. -/
  arm_end : ∀ k k', arm k (endTime (side k)) = arm k' (endTime (side k'))
  /-- The arcs are embedded and disjoint otherwise. -/
  embedded : ∀ k k', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, (arm k t).proj = (arm k' t').proj →
    (k = k' ∧ t = t') ∨ (t = endTime (side k) ∧ t' = endTime (side k'))
  /-- They make up the set near the point. -/
  near : AgreeNear A (⋃ k, framedPoints (arm k) (Icc 0 1)) p

section SubArc

variable {F : ℝ → TangentBundle J N} {s : Set ℝ} {lo hi : ℝ}

/-- A part of a regular framed curve is regular. -/
theorem isRegularCurve_subArc (hF : IsRegularCurve F s) (h : lo < hi) (hsub : Icc lo hi ⊆ s) :
    IsRegularCurve (subArc F lo hi) (Icc 0 1) := by
  have hmaps : ∀ r ∈ Icc (0 : ℝ) 1, (hi - lo) * r - (-lo) ∈ s := fun r hr => hsub (by
    rw [← image_affineTime h]
    exact ⟨r, hr, by simp only [affineTime]; ring⟩)
  have key : ∀ t ∈ Icc (0 : ℝ) 1, _ := fun t ht =>
    regular_of_affine (F := subArc F lo hi) (G := F) (σ := Icc 0 1) (σ' := s) (t := t)
      (L := hi - lo) (d := -lo) hmaps
      (Eventually.of_forall fun r => congrArg F (by simp only [affineTime]; ring))
      (uniqueDiffOn_Icc_zero_one t ht) (hF.1 _ (hmaps t ht)) (hF.2.1 _ (hmaps t ht))
  refine ⟨fun t ht => (key t ht).1, fun t ht => (key t ht).2.1, fun t ht => ?_⟩
  have h1 := (key t ht).2.2
  have h2 := hF.2.2 _ (hmaps t ht)
  have h0 : (hi - lo) * t - -lo = affineTime lo hi t := by simp only [affineTime]; ring
  rw [h0] at h1 h2
  rw [LinearIndependent.pair_iff] at h2 ⊢
  intro a b hab
  have h4 := h2 (a * (hi - lo)) b
    ((congrArg (fun v : E => v + b • (show E from (F (affineTime lo hi t)).2))
      (mul_smul a (hi - lo) (show E from curveVelocity F s (affineTime lo hi t)))).trans
      ((congrArg (fun v : E => a • v + b • (show E from (F (affineTime lo hi t)).2))
        h1).symm.trans hab))
  exact ⟨(mul_eq_zero.1 h4.1).resolve_right (sub_pos.2 h).ne', h4.2⟩

/-- The framed points of a part of a regular framed curve are among those of the curve. -/
theorem mem_framedPoints_subArc (hF : IsRegularCurve F s) (h : lo < hi) (hsub : Icc lo hi ⊆ s)
    {x : TangentPair J N} :
    x ∈ framedPoints (subArc F lo hi) (Icc 0 1) ↔ ∃ t ∈ Icc lo hi, x ∈ framedPointsAt F s t := by
  have := framedPoints_comp_affine h hsub
    fun t ht => (hF.1 t (hsub ht)).mdifferentiableWithinAt (by simp)
  unfold subArc
  rw [this]
  exact Iff.rfl

omit [IsManifold J ∞ N] in
/-- The inner points of a part of a curve. -/
theorem image_subArc_Ioo (h : lo < hi) :
    (fun t => (subArc F lo hi t).proj) '' Ioo 0 1 = (fun t => (F t).proj) '' Ioo lo hi := by
  have h' : (0 : ℝ) < hi - lo := sub_pos.2 h
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨affineTime lo hi t, ⟨?_, ?_⟩, rfl⟩ <;> simp only [affineTime] <;> nlinarith [ht.1, ht.2]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨(t - lo) / (hi - lo), ⟨div_pos (sub_pos.2 ht.1) h',
      (div_lt_one h').2 (by linarith [ht.2])⟩, ?_⟩
    show (F (affineTime lo hi ((t - lo) / (hi - lo)))).proj = (F t).proj
    simp only [affineTime]
    congr 2
    field_simp
    ring

omit [IsManifold J ∞ N] in
/-- The points of a part of a curve. -/
theorem image_subArc_Icc (h : lo < hi) :
    (fun t => (subArc F lo hi t).proj) '' Icc 0 1 = (fun t => (F t).proj) '' Icc lo hi := by
  rw [← image_affineTime h, image_image]
  rfl

omit [IsManifold J ∞ N] in
/-- A part of an embedded curve is embedded. -/
theorem injOn_subArc (hF : InjOn (fun t => (F t).proj) s) (h : lo < hi) (hsub : Icc lo hi ⊆ s) :
    InjOn (fun t => (subArc F lo hi t).proj) (Icc 0 1) := by
  intro t ht t' ht' he
  have hm : ∀ r ∈ Icc (0 : ℝ) 1, affineTime lo hi r ∈ s := fun r hr =>
    hsub (image_affineTime h ▸ mem_image_of_mem _ hr)
  have := hF (hm t ht) (hm t' ht') he
  simp only [affineTime, add_right_inj] at this
  exact mul_right_cancel₀ (sub_pos.2 h).ne' this

end SubArc

variable {A : Set (TangentPair J N)} {p : N}

/-- The star is a strand through its centre: it has one arc that arrives there and one that leaves,
and they are together smooth. -/
structure Star.IsJoint (s : Star A p) : Prop where
  /-- One arc arrives, one leaves. -/
  bijective : Function.Bijective s.side
  /-- They are together smooth. -/
  smooth : ∀ i j, s.side i = true → s.side j = false →
    ContMDiffAt 𝓘(ℝ, ℝ) J ∞ (fun t => if t ≤ 0 then (s.arm i (1 + t)).proj else (s.arm j t).proj) 0

/-- The velocity of an arc of a star at the centre. -/
def Star.velocity (s : Star A p) (k : Fin s.num) : E :=
  curveVelocity (s.arm k) (Icc 0 1) (endTime (s.side k))

/-- The framing of a star at the centre, as given by one of its arcs. -/
def Star.framing (s : Star A p) (k : Fin s.num) : E :=
  (s.arm k (endTime (s.side k))).2

/-- The star is an `n`-valent vertex: its arcs all arrive or all leave, and no two of them have,
seen along the framing, the same direction. -/
structure Star.IsVertex (n : ℕ) (s : Star A p) : Prop where
  /-- There are `n` arcs. -/
  num_eq : s.num = n
  /-- All arrive or all leave. -/
  side_eq : ∀ k k', s.side k = s.side k'
  /-- They have different directions modulo the framing. -/
  direction : ∀ k k', k ≠ k' → ∀ a r : ℝ, 0 < a →
    s.velocity k ≠ a • s.velocity k' + r • s.framing k'

variable (A) in
/-- Near the point `p` the set `A` of framed points is an `n`-web in the interior, with a vertex at
`p` if this is a point of `V`, and a strand through `p` otherwise. -/
def IsInnerWebAt (n : ℕ) (V : Set N) (p : N) : Prop :=
  ∃ s : Star A p, (p ∉ V ∧ s.IsJoint) ∨ (p ∈ V ∧ s.IsVertex n)

end General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]

/-- The first time of the part of length `δ` of an arc at its end `b`. -/
def endLo (b : Bool) (δ : ℝ) : ℝ := if b then 1 - δ else 0

/-- The last time of the part of length `δ` of an arc at its end `b`. -/
def endHi (b : Bool) (δ : ℝ) : ℝ := if b then 1 else δ

theorem endLo_lt_endHi {b : Bool} {δ : ℝ} (h : 0 < δ) : endLo b δ < endHi b δ := by
  cases b <;> simp [endLo, endHi, h]

theorem Icc_endLo_endHi_subset {b : Bool} {δ : ℝ} (h : δ ≤ 1) :
    Icc (endLo b δ) (endHi b δ) ⊆ Icc (0 : ℝ) 1 := by
  cases b
  · exact Icc_subset_Icc_right h
  · exact Icc_subset_Icc_left (by simp [endLo, h])

theorem mem_Icc_endLo_endHi {b : Bool} {δ t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : |t - endTime b| ≤ δ) : t ∈ Icc (endLo b δ) (endHi b δ) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  cases b
  · simp only [endTime, sub_zero] at h1 h2
    exact ⟨ht.1, h2⟩
  · simp only [endTime] at h1 h2
    exact ⟨by simp only [endLo, if_true]; linarith, ht.2⟩

theorem abs_sub_endTime_le {b : Bool} {δ t : ℝ} (ht : t ∈ Icc (endLo b δ) (endHi b δ)) :
    |t - endTime b| ≤ δ := by
  cases b
  · simp only [endLo, endHi, endTime, Bool.false_eq_true, if_false, sub_zero] at ht ⊢
    rw [abs_of_nonneg ht.1]
    exact ht.2
  · simp only [endLo, endHi, endTime, if_true] at ht ⊢
    rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
    linarith [ht.1]

theorem ne_endTime_of_mem_Ioo {b : Bool} {δ t : ℝ} (ht : t ∈ Ioo (endLo b δ) (endHi b δ)) :
    t ≠ endTime b := by
  rintro rfl
  cases b
  · simp [endLo, endTime] at ht
  · simp [endHi, endTime] at ht

theorem endTime_mem_Icc (b : Bool) : endTime b ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp [endTime]

namespace Star

variable {A : Set (TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))} {p : S × ℝ} (s : Star A p)

/-- The arcs of a star in a thickened surface are regular framed curves. -/
theorem framed (k : Fin s.num) : IsFramedCurve (s.arm k) (Icc 0 1) :=
  s.regular k

/-- The arcs of a star are embedded. -/
theorem injOn (k : Fin s.num) : InjOn (fun t => (s.arm k t).proj) (Icc 0 1) := by
  intro t ht t' ht' he
  rcases s.embedded k k t ht t' ht' he with h | h
  · exact h.2
  · exact h.1.trans h.2.symm

/-- An arc of a star passes through the centre at its end only. -/
theorem eq_endTime (k : Fin s.num) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : (s.arm k t).proj = p) :
    t = endTime (s.side k) :=
  s.injOn k ht (endTime_mem_Icc _) (h.trans (s.proj_end k).symm)

/-- Near its centre a star has a neighbourhood and short arcs inside it. -/
theorem exists_nhds : ∃ U, IsOpen U ∧ p ∈ U ∧
    (∀ x : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ), x.1 ∈ U →
      (x ∈ A ↔ ∃ k, x ∈ framedPoints (s.arm k) (Icc 0 1))) ∧
    ∃ δ₀, 0 < δ₀ ∧ ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, |t - endTime (s.side k)| < δ₀ →
      (s.arm k t).proj ∈ U := by
  obtain ⟨U, hU, hUo, hp⟩ := eventually_nhds_iff.1 s.near
  refine ⟨U, hUo, hp, fun x hx => by rw [hU _ hx x rfl, mem_iUnion], ?_⟩
  have key : ∀ k, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, |t - endTime (s.side k)| < δ →
      (s.arm k t).proj ∈ U := by
    intro k
    have h1 := (s.framed k).1.continuousOn _ (endTime_mem_Icc (s.side k))
    have h2 : ∀ᶠ t in 𝓝[Icc 0 1] endTime (s.side k), (s.arm k t).proj ∈ U :=
      h1 (hUo.mem_nhds ((s.proj_end k).symm ▸ hp : (s.arm k (endTime (s.side k))).proj ∈ U))
    obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhdsWithin_iff.1 h2
    filter_upwards [Ioo_mem_nhdsGT hδ] with δ' hδ' t ht htd
    exact h3 ⟨by rw [Metric.mem_ball, Real.dist_eq]; exact htd.trans hδ'.2, ht⟩
  obtain ⟨δ, hδ, h0⟩ := ((eventually_all.2 key).and self_mem_nhdsWithin).exists
  exact ⟨δ, h0, hδ⟩

variable [T2Space S]

/-- The points of an arc of a star at a closed set of times form a closed set. -/
theorem isClosed_image (k : Fin s.num) {K : Set ℝ} (hK : _root_.IsClosed K)
    (hsub : K ⊆ Icc 0 1) : _root_.IsClosed ((fun t => (s.arm k t).proj) '' K) :=
  ((isCompact_Icc.of_isClosed_subset hK hsub).image_of_continuousOn
    ((s.framed k).1.continuousOn.mono hsub)).isClosed

/-- The points of the set near the centre of a star lie on short framed arcs, whose inner points
are open in it. -/
theorem exists_arcs : ∃ G : Fin s.num → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ),
    (∀ k, IsFramedCurve (G k) (Icc 0 1) ∧ InjOn (fun t => (G k t).proj) (Icc 0 1) ∧
      framedPoints (G k) (Icc 0 1) ⊆ A ∧
      (∀ x ∈ A, x.1 ∈ (fun t => (G k t).proj) '' Ioo 0 1 → x ∈ framedPoints (G k) (Icc 0 1)) ∧
      ∃ U, IsOpen U ∧ Sigma.fst '' A ∩ U = (fun t => (G k t).proj) '' Ioo 0 1) ∧
    ∃ U ∈ 𝓝 p, Sigma.fst '' A ∩ U ⊆ ⋃ k, (fun t => (G k t).proj) '' Icc 0 1 := by
  obtain ⟨U, hUo, hp, hU, δ₀, hδ₀, hδU⟩ := s.exists_nhds
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ < δ₀ :=
    ⟨min δ₀ 1 / 2, by positivity, by linarith [min_le_right δ₀ 1],
      by linarith [min_le_left δ₀ 1, lt_min hδ₀ one_pos]⟩
  have hsub : ∀ k, Icc (endLo (s.side k) δ) (endHi (s.side k) δ) ⊆ Icc (0 : ℝ) 1 := fun k =>
    Icc_endLo_endHi_subset hδ1
  have hlt : ∀ k, endLo (s.side k) δ < endHi (s.side k) δ := fun k => endLo_lt_endHi hδ
  refine ⟨fun k => subArc (s.arm k) (endLo (s.side k) δ) (endHi (s.side k) δ), fun k =>
    ⟨isRegularCurve_subArc (s.framed k) (hlt k) (hsub k), injOn_subArc (s.injOn k) (hlt k) (hsub k),
      fun x hx => ?_, fun x hx hxk => ?_, ?_⟩, ?_⟩
  · obtain ⟨t, ht, hx⟩ := (mem_framedPoints_subArc (s.framed k) (hlt k) (hsub k)).1 hx
    have h1 : x.1 = (s.arm k t).proj := by
      obtain ⟨a, b, c, -, -, rfl⟩ := hx
      rfl
    refine (hU x ?_).2 ⟨k, t, hsub k ht, hx⟩
    rw [h1]
    exact hδU k t (hsub k ht) ((abs_sub_endTime_le ht).trans_lt hδ2)
  · rw [image_subArc_Ioo (hlt k)] at hxk
    obtain ⟨t, ht, hxt⟩ := hxk
    have ht' := Ioo_subset_Icc_self ht
    have hxt' : (s.arm k t).proj = x.1 := hxt
    obtain ⟨k', t', ht1, a, b, c, ha, hb, he⟩ := (hU x (hxt' ▸ hδU k t (hsub k ht')
      ((abs_sub_endTime_le ht').trans_lt hδ2))).1 hx
    rcases s.embedded k k' t (hsub k ht') t' ht1 (hxt'.trans (congrArg Sigma.fst he))
      with ⟨rfl, rfl⟩ | h1
    · exact (mem_framedPoints_subArc (s.framed k) (hlt k) (hsub k)).2
        ⟨t, ht', a, b, c, ha, hb, he⟩
    · exact absurd h1.1 (ne_endTime_of_mem_Ioo ht)
  · set C : Set (S × ℝ) := (⋃ k' ∈ {k' | k' ≠ k}, (fun t => (s.arm k' t).proj) '' Icc 0 1) ∪
      (fun t => (s.arm k t).proj) '' (Icc 0 1 \ Ioo (endLo (s.side k) δ) (endHi (s.side k) δ))
    have hC : _root_.IsClosed C := by
      refine IsClosed.union ((toFinite _).isClosed_biUnion fun k' _ =>
        s.isClosed_image k' isClosed_Icc subset_rfl) (s.isClosed_image k ?_ sdiff_subset)
      exact isClosed_Icc.sdiff isOpen_Ioo
    refine ⟨U \ C, hUo.sdiff hC, ?_⟩
    rw [image_subArc_Ioo (hlt k)]
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hxU, hxC⟩
      obtain ⟨k', hk'⟩ := (hU x hxU).1 hx
      obtain ⟨t, ht, a, b, c, -, -, rfl⟩ := hk'
      obtain rfl : k' = k := by
        by_contra hne
        exact hxC (Or.inl (mem_biUnion hne ⟨t, ht, rfl⟩))
      refine ⟨t, ?_, rfl⟩
      by_contra hne
      exact hxC (Or.inr ⟨t, ⟨ht, hne⟩, rfl⟩)
    · rintro ⟨t, ht, rfl⟩
      have ht' := Ioo_subset_Icc_self ht
      have htU := hδU k t (hsub k ht') ((abs_sub_endTime_le ht').trans_lt hδ2)
      refine ⟨⟨_, (hU _ ?_).2 ⟨k, self_mem_framedPoints _ (hsub k ht')⟩, rfl⟩, htU, ?_⟩
      · exact htU
      · rintro (hc | ⟨t', ht1, he⟩)
        · obtain ⟨k', hne, t', ht1, he⟩ := mem_iUnion₂.1 hc
          rcases s.embedded k k' t (hsub k ht') t' ht1 he.symm with h1 | h1
          · exact hne h1.1.symm
          · exact ne_endTime_of_mem_Ioo ht h1.1
        · have := s.injOn k ht1.1 (hsub k ht') he
          exact ht1.2 (this ▸ ht)
  · set C : Set (S × ℝ) := ⋃ k, (fun t => (s.arm k t).proj) ''
      (Icc 0 1 \ {t | |t - endTime (s.side k)| < δ})
    have hC : _root_.IsClosed C := isClosed_iUnion_of_finite fun k => s.isClosed_image k
      (isClosed_Icc.sdiff (isOpen_lt (by fun_prop) continuous_const)) sdiff_subset
    have hpC : p ∉ C := by
      intro hc
      obtain ⟨k, t, ht, he⟩ := mem_iUnion.1 hc
      rw [s.eq_endTime k ht.1 he] at ht
      exact ht.2 (by simpa using hδ)
    refine ⟨U \ C, (hUo.sdiff hC).mem_nhds ⟨hp, hpC⟩, ?_⟩
    rintro _ ⟨⟨x, hx, rfl⟩, hxU, hxC⟩
    obtain ⟨k, t, ht, a, b, c, -, -, rfl⟩ := (hU x hxU).1 hx
    refine mem_iUnion.2 ⟨k, ?_⟩
    rw [image_subArc_Icc (hlt k)]
    refine ⟨t, mem_Icc_endLo_endHi ht (le_of_lt ?_), rfl⟩
    by_contra hne
    exact hxC (mem_iUnion.2 ⟨k, t, ⟨ht, hne⟩, rfl⟩)

end Star

/-- A set of framed points which has stars at all its points and a compact set of points is
covered by finitely many framed arcs whose inner points are open in it. -/
theorem exists_arcs [T2Space S] {A : Set (TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))}
    (hA : IsCompact (Sigma.fst '' A)) (st : ∀ p ∈ Sigma.fst '' A, Nonempty (Star A p)) :
    ∃ (m : ℕ) (G : Fin m → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)),
      (∀ i, IsFramedCurve (G i) (Icc 0 1) ∧ InjOn (fun t => (G i t).proj) (Icc 0 1) ∧
        framedPoints (G i) (Icc 0 1) ⊆ A ∧
        (∀ x ∈ A, x.1 ∈ (fun t => (G i t).proj) '' Ioo 0 1 → x ∈ framedPoints (G i) (Icc 0 1)) ∧
        ∃ U, IsOpen U ∧ Sigma.fst '' A ∩ U = (fun t => (G i t).proj) '' Ioo 0 1) ∧
      Sigma.fst '' A = ⋃ i, (fun t => (G i t).proj) '' Icc 0 1 := by
  let s := fun p : Sigma.fst '' A => (st p.1 p.2).some
  choose G hG U hU hUG using fun p : Sigma.fst '' A => (s p).exists_arcs
  obtain ⟨t, ht⟩ := hA.elim_nhds_subcover' (fun p hp => U ⟨p, hp⟩) fun p hp => hU ⟨p, hp⟩
  set ι := Σ p : t, Fin (s p.1).num
  set e : ι ≃ Fin (Nat.card ι) := Finite.equivFin ι
  let F : ι → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) := fun j => G j.1.1 j.2
  refine ⟨Nat.card ι, fun i => F (e.symm i), fun i => hG (e.symm i).1.1 (e.symm i).2,
    Subset.antisymm (fun x hx => ?_) (iUnion_subset fun i => ?_)⟩
  · obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (ht hx)
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hUG p ⟨hx, hxp⟩)
    refine mem_iUnion.2 ⟨e ⟨⟨p, hp⟩, k⟩, ?_⟩
    show x ∈ (fun t => (F (e.symm (e ⟨⟨p, hp⟩, k⟩)) t).proj) '' Icc 0 1
    rw [e.symm_apply_apply]
    exact hk
  · rintro _ ⟨r, hr, rfl⟩
    exact ⟨_, (hG (e.symm i).1.1 (e.symm i).2).2.2.1 (self_mem_framedPoints _ hr), rfl⟩

end FurtherTheorems.SLnInjective
