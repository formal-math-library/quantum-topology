/-
Homeomorphisms that carry the points of one drawn web onto those of another.
-/
import Canon.Lemmas.FoamCategories.Sl2.Webs.CarriedWebs
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Topology.Algebra.Affine
import Mathlib.Topology.UnitInterval

/-!
# Homeomorphisms between drawn webs

A homeomorphism that carries the points of one web onto those of another carries the web, with its
thicknesses and directions, as soon as it does so on a small part of every segment.

* `FoamCat.Sl2.ThickSegments.IsEmbedded`: segments that meet only in common ends.
* `FoamCat.Sl2.ThickSegments.IsStrandPoint`: points inside a strand.
* `FoamCat.Sl2.ThickSegments.Follows`: a path runs along a segment.
* `FoamCat.Sl2.isCarried_of_follows`: **carrying the points is enough.**
-/

open Set Filter Topology

namespace FoamCat.Sl2

/-- A function that does not change near any point of a connected set is constant on it. -/
theorem _root_.IsPreconnected.eq_of_eventually_eq {α β : Type*} [TopologicalSpace α] {s : Set α}
    (hs : IsPreconnected s) {f : α → β} (hf : ∀ x ∈ s, ∀ᶠ y in 𝓝[s] x, f y = f x) {x y : α}
    (hx : x ∈ s) (hy : y ∈ s) : f x = f y := by
  let _ : TopologicalSpace β := ⊥
  have : DiscreteTopology β := ⟨rfl⟩
  exact hs.constant (fun x hx => tendsto_nhds_of_eventually_eq (hf x hx)) hx hy

namespace ThickSegments

variable (S : ThickSegments)

/-- The points of a segment. -/
def carrier (e : S.Index) : Set (ℝ × ℝ) := segment ℝ (S.tail e) (S.head e)

/-- The points of all segments. -/
def support : Set (ℝ × ℝ) := ⋃ e, S.carrier e

/-- There are finitely many segments near every point, and two of them have at most a common end
point. -/
structure IsEmbedded : Prop where
  /-- There are finitely many segments near every point. -/
  locallyFinite : LocallyFinite S.carrier
  /-- A segment is not a point. -/
  tail_ne_head : ∀ e, S.tail e ≠ S.head e
  /-- Different segments meet only in common ends. -/
  meet : ∀ e f, e ≠ f → S.carrier e ∩ S.carrier f ⊆ {S.tail e, S.head e} ∩ {S.tail f, S.head f}

/-- At the point `z` one segment comes in and one goes out, and both have the same thickness, or
`z` is inside a segment. -/
structure IsStrandPoint (z : ℝ × ℝ) : Prop where
  /-- At most one segment goes out. -/
  out_eq : ∀ e f, ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, S.point e s = z →
    S.point f t = z → e = f
  /-- At most one segment comes in. -/
  in_eq : ∀ e f, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1, S.point e s = z →
    S.point f t = z → e = f
  /-- What comes in is as thick as what goes out. -/
  thickness_eq : ∀ e f, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, S.point e s = z →
    S.point f t = z → S.thickness e = S.thickness f

/-- On the interval from `a` to `b` the path runs along the segment `e`, forwards or backwards. -/
def Follows (γ : ℝ → ℝ × ℝ) (e : S.Index) (forwards : Bool) (a b : ℝ) : Prop :=
  ∃ τ : ℝ → ℝ, ContinuousOn τ (Icc a b) ∧ (∀ u ∈ Icc a b, τ u ∈ Icc (0 : ℝ) 1 ∧
    S.point e (τ u) = γ u) ∧
      bif forwards then StrictMonoOn τ (Icc a b) else StrictAntiOn τ (Icc a b)

variable {S} {γ : ℝ → ℝ × ℝ} {e f : S.Index} {σ σ' : Bool} {a b c d u : ℝ}

/-- The points of a segment are given by their ratios. -/
theorem mem_carrier {x : ℝ × ℝ} : x ∈ S.carrier e ↔ ∃ s ∈ Icc (0 : ℝ) 1, S.point e s = x := by
  rw [carrier, segment_eq_image_lineMap]
  rfl

/-- A segment is closed. -/
theorem isClosed_carrier (e : S.Index) : IsClosed (S.carrier e) := by
  rw [carrier, segment_eq_image_lineMap]
  exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed

/-- A path along a segment runs in its points. -/
theorem Follows.mem_carrier (h : S.Follows γ e σ a b) (hu : u ∈ Icc a b) : γ u ∈ S.carrier e :=
  let ⟨_, _, h, _⟩ := h
  ThickSegments.mem_carrier.2 ⟨_, h u hu⟩

/-- A part of a path along a segment. -/
theorem Follows.mono (h : S.Follows γ e σ a b) (hac : a ≤ c) (hdb : d ≤ b) :
    S.Follows γ e σ c d := by
  obtain ⟨τ, h₁, h₂, h₃⟩ := h
  have hs : Icc c d ⊆ Icc a b := Icc_subset_Icc hac hdb
  refine ⟨τ, h₁.mono hs, fun u hu => h₂ u (hs hu), ?_⟩
  cases σ
  exacts [StrictAntiOn.mono h₃ hs, StrictMonoOn.mono h₃ hs]

/-- A larger part of the plane. -/
theorem Runs.mono {k : ℕ} {U V : Set (ℝ × ℝ)} (hUV : U ⊆ V) {p q : ℝ × ℝ} (h : S.Runs k U p q) :
    S.Runs k V p q :=
  let ⟨e, s, t, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
  ⟨e, s, t, h₁, h₂, h₃, h₄, h₅, h₆, fun u hu => hUV (h₇ u hu)⟩

/-- A path along a segment leads from each of its points to the later ones. -/
theorem Follows.runs (h : S.Follows γ e true a b) (hab : a ≤ b) :
    S.Runs (S.thickness e) (γ '' Icc a b) (γ a) (γ b) := by
  obtain ⟨τ, h₁, h₂, h₃⟩ := h
  have ha := left_mem_Icc.2 hab
  have hb := right_mem_Icc.2 hab
  refine ⟨e, τ a, τ b, rfl, (h₂ a ha).1.1, (show StrictMonoOn τ _ from h₃).monotoneOn ha hb hab,
    (h₂ b hb).1.2, (h₂ a ha).2, (h₂ b hb).2, fun x hx => ?_⟩
  obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc hab h₁ hx
  exact ⟨u, hu, (h₂ u hu).2.symm⟩

namespace IsEmbedded

variable (hS : S.IsEmbedded)
include hS

/-- The ratio is a continuous function of the point. -/
theorem exists_ratio (e : S.Index) :
    ∃ r : ℝ × ℝ → ℝ, Continuous r ∧ ∀ s, r (S.point e s) = s := by
  by_cases h : (S.tail e).1 = (S.head e).1
  · have h' : (S.head e).2 - (S.tail e).2 ≠ 0 := fun h' =>
      hS.tail_ne_head e (Prod.ext h (sub_eq_zero.1 h').symm)
    refine ⟨fun x => (x.2 - (S.tail e).2) / ((S.head e).2 - (S.tail e).2), by fun_prop, fun s => ?_⟩
    rw [div_eq_iff h', point, AffineMap.snd_lineMap, AffineMap.lineMap_apply_ring']
    ring
  · have h' : (S.head e).1 - (S.tail e).1 ≠ 0 := fun h' => h (sub_eq_zero.1 h').symm
    refine ⟨fun x => (x.1 - (S.tail e).1) / ((S.head e).1 - (S.tail e).1), by fun_prop, fun s => ?_⟩
    rw [div_eq_iff h', point, AffineMap.fst_lineMap, AffineMap.lineMap_apply_ring']
    ring

/-- A point has one ratio. -/
theorem point_injective (e : S.Index) : Function.Injective (S.point e) :=
  let ⟨_, _, h⟩ := hS.exists_ratio e
  Function.LeftInverse.injective h

/-- Two segments with two common points are the same. -/
theorem eq_of_mem {x y : ℝ × ℝ} (hxy : x ≠ y) (hx : x ∈ S.carrier e) (hy : y ∈ S.carrier e)
    (hx' : x ∈ S.carrier f) (hy' : y ∈ S.carrier f) : e = f := by
  by_contra hef
  have hm : midpoint ℝ x y ∈ S.carrier e ∩ S.carrier f :=
    ⟨(convex_segment _ _).midpoint_mem hx hy, (convex_segment _ _).midpoint_mem hx' hy'⟩
  have h₁ := (hS.meet e f hef ⟨hx, hx'⟩).1
  have h₂ := (hS.meet e f hef ⟨hy, hy'⟩).1
  have h₃ := (hS.meet e f hef hm).1
  have h₄ : midpoint ℝ x y ≠ x := by simpa [midpoint_eq_left_iff] using hxy
  have h₅ : midpoint ℝ x y ≠ y := by simpa [midpoint_eq_right_iff] using hxy
  simp only [mem_insert_iff, mem_singleton_iff] at h₁ h₂ h₃
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp_all

/-- A path in a segment runs along it. -/
theorem exists_follows (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b)) (hi : InjOn γ (Icc a b))
    (he : ∀ u ∈ Icc a b, γ u ∈ S.carrier e) : ∃ σ, S.Follows γ e σ a b := by
  obtain ⟨r, hr, hre⟩ := hS.exists_ratio e
  have h (u : ℝ) (hu : u ∈ Icc a b) : r (γ u) ∈ Icc (0 : ℝ) 1 ∧ S.point e (r (γ u)) = γ u := by
    obtain ⟨s, hs, h⟩ := mem_carrier.1 (he u hu)
    rw [← h, hre]
    exact ⟨hs, rfl⟩
  have hc : ContinuousOn (fun u => r (γ u)) (Icc a b) := hr.comp_continuousOn hγ
  rcases hc.strictMonoOn_of_injOn_Icc' hab fun u hu v hv huv => hi hu hv (by
    rw [← (h u hu).2, ← (h v hv).2]; exact congrArg _ huv) with h' | h'
  exacts [⟨true, _, hc, h, h'⟩, ⟨false, _, hc, h, h'⟩]

/-- A path runs along one segment at a time. -/
theorem follows_unique (h : S.Follows γ e σ a b) (h' : S.Follows γ f σ' c d)
    (hlt : max a c < min b d) : e = f ∧ σ = σ' := by
  have h := h.mono (le_max_left a c) (min_le_left b d)
  have h' := h'.mono (le_max_right a c) (min_le_right b d)
  obtain ⟨τ, -, h₁, h₂⟩ := h
  obtain ⟨τ', -, h₁', h₂'⟩ := h'
  generalize max a c = a at *
  generalize min b d = b at *
  have ha : a ∈ Icc a b := left_mem_Icc.2 hlt.le
  have hb : b ∈ Icc a b := right_mem_Icc.2 hlt.le
  have hne : γ a ≠ γ b := fun hab => by
    have : τ a = τ b := hS.point_injective e ((h₁ a ha).2.trans (hab.trans (h₁ b hb).2.symm))
    cases σ
    exacts [((show StrictAntiOn τ _ from h₂) ha hb hlt).ne' this,
      ((show StrictMonoOn τ _ from h₂) ha hb hlt).ne this]
  obtain rfl : e = f := hS.eq_of_mem hne (ThickSegments.mem_carrier.2 ⟨_, h₁ a ha⟩)
    (ThickSegments.mem_carrier.2 ⟨_, h₁ b hb⟩) (ThickSegments.mem_carrier.2 ⟨_, h₁' a ha⟩)
    (ThickSegments.mem_carrier.2 ⟨_, h₁' b hb⟩)
  have hτ (u : ℝ) (hu : u ∈ Icc a b) : τ u = τ' u :=
    hS.point_injective e ((h₁ u hu).2.trans (h₁' u hu).2.symm)
  refine ⟨rfl, ?_⟩
  cases σ <;> cases σ' <;> first | rfl | skip
  · exact absurd (((show StrictAntiOn τ _ from h₂) ha hb hlt)) (by
      rw [hτ a ha, hτ b hb]; exact ((show StrictMonoOn τ' _ from h₂') ha hb hlt).not_gt)
  · exact absurd (((show StrictMonoOn τ _ from h₂) ha hb hlt)) (by
      rw [hτ a ha, hτ b hb]; exact ((show StrictAntiOn τ' _ from h₂') ha hb hlt).not_gt)

/-- A connected part of a path that avoids a point, in segments through the point, is in one of
them. -/
theorem exists_forall_mem_carrier {J : Set ℝ} (hJ : IsPreconnected J) (hne : J.Nonempty)
    (hγ : ContinuousOn γ J) {z : ℝ × ℝ}
    (h : ∀ u ∈ J, γ u ≠ z ∧ ∃ e, z ∈ S.carrier e ∧ γ u ∈ S.carrier e) :
    ∃ e, z ∈ S.carrier e ∧ ∀ u ∈ J, γ u ∈ S.carrier e := by
  obtain ⟨u₀, h₀⟩ := hne
  have hne : Nonempty S.Index := ⟨(h u₀ h₀).2.choose⟩
  choose! f hz hf using fun u hu => (h u hu).2
  refine ⟨f u₀, hz u₀ h₀, fun u hu => ?_⟩
  rw [hJ.eq_of_eventually_eq (f := f) (fun x hx => ?_) h₀ hu]
  · exact hf u hu
  filter_upwards [(hγ x hx).eventually (hS.locallyFinite.eventually_subset isClosed_carrier _),
    self_mem_nhdsWithin] with y hy hyJ
  exact hS.eq_of_mem (h x hx).1 (hy (hf y hyJ)) (hz y hyJ) (hf x hx) (hz x hx)

/-- A path in the picture meets only segments through a point shortly before and after it. -/
theorem eventually_mem_carrier {s : Set ℝ} {x : ℝ} (hx : ContinuousWithinAt γ s x)
    (hG : ∀ u ∈ s, γ u ∈ S.support) :
    ∀ᶠ u in 𝓝[s] x, ∃ e, γ x ∈ S.carrier e ∧ γ u ∈ S.carrier e := by
  filter_upwards [hx.eventually (hS.locallyFinite.eventually_subset isClosed_carrier _),
    self_mem_nhdsWithin] with u hu hus
  obtain ⟨e, he⟩ := mem_iUnion.1 (hG u hus)
  exact ⟨e, hu he, he⟩

/-- A path in the picture begins along a segment. -/
theorem exists_follows_right (hab : a < b) (hγ : ContinuousOn γ (Icc a b)) (hi : InjOn γ (Icc a b))
    (hG : ∀ u ∈ Icc a b, γ u ∈ S.support) : ∃ c ∈ Ioc a b, ∃ e σ, S.Follows γ e σ a c := by
  have ha := left_mem_Icc.2 hab.le
  have h := hS.eventually_mem_carrier (hγ a ha) hG
  rw [nhdsWithin_Icc_eq_nhdsGE hab] at h
  obtain ⟨c, hc, h⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 h
  have hs : Icc a (min c b) ⊆ Icc a b := Icc_subset_Icc_right (min_le_right c b)
  have hlt : a < min c b := lt_min hc hab
  obtain ⟨e, he, h'⟩ := hS.exists_forall_mem_carrier isPreconnected_Ioc (nonempty_Ioc.2 hlt)
    (hγ.mono (Ioc_subset_Icc_self.trans hs)) (z := γ a) fun u hu =>
      ⟨fun e => hu.1.ne' (hi (hs (Ioc_subset_Icc_self hu)) ha e),
        h ⟨hu.1.le, hu.2.trans (min_le_left c b)⟩⟩
  exact ⟨min c b, ⟨hlt, min_le_right c b⟩, e, hS.exists_follows hlt.le (hγ.mono hs) (hi.mono hs)
    fun u hu => hu.1.eq_or_lt.elim (fun h => h ▸ he) fun h => h' u ⟨h, hu.2⟩⟩

/-- A path in the picture ends along a segment. -/
theorem exists_follows_left (hab : a < b) (hγ : ContinuousOn γ (Icc a b)) (hi : InjOn γ (Icc a b))
    (hG : ∀ u ∈ Icc a b, γ u ∈ S.support) : ∃ c ∈ Ico a b, ∃ e σ, S.Follows γ e σ c b := by
  have hb := right_mem_Icc.2 hab.le
  have h := hS.eventually_mem_carrier (hγ b hb) hG
  rw [nhdsWithin_Icc_eq_nhdsLE hab] at h
  obtain ⟨c, hc, h⟩ := mem_nhdsLE_iff_exists_Icc_subset.1 h
  have hs : Icc (max a c) b ⊆ Icc a b := Icc_subset_Icc_left (le_max_left a c)
  have hlt : max a c < b := max_lt hab hc
  obtain ⟨e, he, h'⟩ := hS.exists_forall_mem_carrier isPreconnected_Ico (nonempty_Ico.2 hlt)
    (hγ.mono (Ico_subset_Icc_self.trans hs)) (z := γ b) fun u hu =>
      ⟨fun e => hu.2.ne (hi (hs (Ico_subset_Icc_self hu)) hb e),
        h ⟨(le_max_right a c).trans hu.1, hu.2.le⟩⟩
  exact ⟨max a c, ⟨le_max_left a c, hlt⟩, e, hS.exists_follows hlt.le (hγ.mono hs) (hi.mono hs)
    fun u hu => hu.2.eq_or_lt.elim (fun h => h ▸ he) fun h => h' u ⟨hu.1, h⟩⟩

/-- A path that goes through a point inside a strand keeps its direction and the thickness. -/
theorem follows_through (hγ : ContinuousOn γ (Icc a c)) (hi : InjOn γ (Icc a c)) (hab : a < b)
    (hbc : b < c) (hz : S.IsStrandPoint (γ b)) (h : S.Follows γ e σ a b)
    (h' : S.Follows γ f σ' b c) : S.thickness e = S.thickness f ∧ σ = σ' := by
  -- a path along one segment
  have key (hef : e = f) : σ = σ' := by
    subst hef
    obtain ⟨σ₀, h₀⟩ := hS.exists_follows (hab.trans hbc).le hγ hi fun u hu =>
      (le_total u b).elim (fun h₁ => h.mem_carrier ⟨hu.1, h₁⟩) fun h₁ => h'.mem_carrier ⟨h₁, hu.2⟩
    have h₁ := hS.follows_unique h h₀ (by simp [hab, hab.trans hbc])
    have h₂ := hS.follows_unique h' h₀ (by simp [hbc, hab.trans hbc])
    exact h₁.2.trans h₂.2.symm
  obtain ⟨τ, -, h₁, h₂⟩ := h
  obtain ⟨τ', -, h₁', h₂'⟩ := h'
  have ha := left_mem_Icc.2 hab.le
  have hb := right_mem_Icc.2 hab.le
  have hb' := left_mem_Icc.2 hbc.le
  have hc := right_mem_Icc.2 hbc.le
  obtain ⟨⟨h0, h1⟩, hp⟩ := h₁ b hb
  obtain ⟨⟨h0', h1'⟩, hp'⟩ := h₁' b hb'
  cases σ <;> cases σ'
  · have h₃ : τ b < 1 := ((show StrictAntiOn τ _ from h₂) ha hb hab).trans_le (h₁ a ha).1.2
    have h₄ : 0 < τ' b := (h₁' c hc).1.1.trans_lt ((show StrictAntiOn τ' _ from h₂') hb' hc hbc)
    exact ⟨(hz.thickness_eq f e _ ⟨h₄, h1'⟩ _ ⟨h0, h₃⟩ hp' hp).symm, rfl⟩
  · have h₃ : τ b < 1 := ((show StrictAntiOn τ _ from h₂) ha hb hab).trans_le (h₁ a ha).1.2
    have h₄ : τ' b < 1 := ((show StrictMonoOn τ' _ from h₂') hb' hc hbc).trans_le (h₁' c hc).1.2
    obtain rfl := hz.out_eq e f _ ⟨h0, h₃⟩ _ ⟨h0', h₄⟩ hp hp'
    exact ⟨rfl, key rfl⟩
  · have h₃ : 0 < τ b := (h₁ a ha).1.1.trans_lt ((show StrictMonoOn τ _ from h₂) ha hb hab)
    have h₄ : 0 < τ' b := (h₁' c hc).1.1.trans_lt ((show StrictAntiOn τ' _ from h₂') hb' hc hbc)
    obtain rfl := hz.in_eq e f _ ⟨h₃, h1⟩ _ ⟨h₄, h1'⟩ hp hp'
    exact ⟨rfl, key rfl⟩
  · have h₃ : 0 < τ b := (h₁ a ha).1.1.trans_lt ((show StrictMonoOn τ _ from h₂) ha hb hab)
    have h₄ : τ' b < 1 := ((show StrictMonoOn τ' _ from h₂') hb' hc hbc).trans_le (h₁' c hc).1.2
    exact ⟨hz.thickness_eq e f _ ⟨h₃, h1⟩ _ ⟨h0', h₄⟩ hp hp', rfl⟩

/-- A path that begins or ends inside a segment runs along it forwards if it is nowhere on the other
side of that end. -/
theorem exists_follows_forwards {x s₀ : ℝ} (hγ : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1))
    (hG : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ S.support) (h₀ : S.point f s₀ = γ x)
    (hf : ∀ g, γ x ∈ S.carrier g → g = f)
    (hx : x = 0 ∧ (∀ u ∈ Icc (0 : ℝ) 1, ∀ s, S.point f s = γ u → s₀ ≤ s) ∨
      x = 1 ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, S.point f s = γ u → s ≤ s₀) :
    ∃ a b, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ S.Follows γ f true a b := by
  rcases hx with ⟨rfl, hx⟩ | ⟨rfl, hx⟩
  · obtain ⟨c, hc, g, σ, hσ⟩ := hS.exists_follows_right one_pos hγ hi hG
    have h₁ := left_mem_Icc.2 hc.1.le
    have h₂ := right_mem_Icc.2 hc.1.le
    obtain rfl := hf g (hσ.mem_carrier h₁)
    refine ⟨0, c, le_rfl, hc.1, hc.2, ?_⟩
    cases σ
    · obtain ⟨τ, -, hτ, hσ⟩ := hσ
      have h₃ := (show StrictAntiOn τ _ from hσ) h₁ h₂ hc.1
      rw [hS.point_injective g ((hτ 0 h₁).2.trans h₀.symm)] at h₃
      exact absurd (hx c ⟨hc.1.le, hc.2⟩ _ (hτ c h₂).2) h₃.not_ge
    · exact hσ
  · obtain ⟨c, hc, g, σ, hσ⟩ := hS.exists_follows_left one_pos hγ hi hG
    have h₁ := left_mem_Icc.2 hc.2.le
    have h₂ := right_mem_Icc.2 hc.2.le
    obtain rfl := hf g (hσ.mem_carrier h₂)
    refine ⟨c, 1, hc.1, hc.2, le_rfl, ?_⟩
    cases σ
    · obtain ⟨τ, -, hτ, hσ⟩ := hσ
      have h₃ := (show StrictAntiOn τ _ from hσ) h₁ h₂ hc.2
      rw [hS.point_injective g ((hτ 1 h₂).2.trans h₀.symm)] at h₃
      exact absurd (hx c ⟨hc.1, hc.2.le⟩ _ (hτ c h₁).2) h₃.not_ge
    · exact hσ

/-- A path that runs forwards along segments of one thickness is led by them. -/
theorem leads {k : ℕ} (hγ : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1))
    (hG : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ S.support)
    (hk : ∀ f σ c d, 0 ≤ c → c < d → d ≤ 1 → S.Follows γ f σ c d → S.thickness f = k ∧ σ = true)
    {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) (h1 : t ≤ 1) :
    S.Leads k (γ '' Icc s t) (γ s) (γ t) := by
  have key {f : S.Index} {σ : Bool} {c d : ℝ} (h' : S.Follows γ f σ c d) (hc : 0 ≤ c) (hcd : c < d)
      (hd : d ≤ 1) {u v : ℝ} (hu : c ≤ u) (huv : u ≤ v) (hv : v ≤ d) :
      S.Runs k (γ '' Icc u v) (γ u) (γ v) := by
    obtain ⟨rfl, rfl⟩ := hk f σ c d hc hcd hd h'
    exact (h'.mono hu hv).runs huv
  -- near every point the path is led by segments before and after it
  have hl (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : ∃ l < x, ∀ u v, l ≤ u → u ≤ v → v ≤ x → 0 ≤ u →
      S.Runs k (γ '' Icc u v) (γ u) (γ v) := by
    rcases hx.1.eq_or_lt with rfl | h₀
    · obtain ⟨c, hc, f, σ, hf⟩ := hS.exists_follows_right one_pos hγ hi hG
      exact ⟨-1, by norm_num, fun u v _ huv hv h0 =>
        key hf le_rfl hc.1 hc.2 h0 huv (hv.trans hc.1.le)⟩
    · have hs : Icc 0 x ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hx.2
      obtain ⟨c, hc, f, σ, hf⟩ := hS.exists_follows_left h₀ (hγ.mono hs) (hi.mono hs)
        fun v hv => hG v (hs hv)
      exact ⟨c, hc.2, fun u v hu huv hv _ => key hf hc.1 hc.2 hx.2 hu huv hv⟩
  have hr (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : ∃ r > x, ∀ u v, x ≤ u → u ≤ v → v ≤ r → v ≤ 1 →
      S.Runs k (γ '' Icc u v) (γ u) (γ v) := by
    rcases hx.2.eq_or_lt with rfl | h₀
    · obtain ⟨c, hc, f, σ, hf⟩ := hS.exists_follows_left one_pos hγ hi hG
      exact ⟨2, by norm_num, fun u v hu huv _ h1 =>
        key hf hc.1 hc.2 le_rfl (hc.2.le.trans hu) huv h1⟩
    · have hs : Icc x 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hx.1
      obtain ⟨c, hc, f, σ, hf⟩ := hS.exists_follows_right h₀ (hγ.mono hs) (hi.mono hs)
        fun v hv => hG v (hs hv)
      exact ⟨c, hc.1, fun u v hu huv hv _ => key hf hx.1 hc.1 hc.2 hu huv hv⟩
  choose! l hl hl' using hl
  choose! r hr hr' using hr
  have hs {x : ℝ} (hx : x ∈ Icc s t) : x ∈ Icc (0 : ℝ) 1 := ⟨h0.trans hx.1, hx.2.trans h1⟩
  obtain ⟨q, hq, hq', ⟨m, hm⟩, hc⟩ := exists_monotone_Icc_subset_open_cover_Icc hst
    (c := fun x : Icc s t => Subtype.val ⁻¹' Ioo (l x) (r x))
    (fun x => isOpen_Ioo.preimage continuous_subtype_val)
    fun x _ => mem_iUnion.2 ⟨x, hl x (hs x.2), hr x (hs x.2)⟩
  have hq'' (n : ℕ) : S.Leads k (γ '' Icc s t) (γ s) (γ (q n)) := by
    have hrun {u v : ℝ} (hu : s ≤ u) (hv : v ≤ t)
        (h : S.Runs k (γ '' Icc u v) (γ u) (γ v)) :
        S.Leads k (γ '' Icc s t) (γ u) (γ v) :=
      .single (h.mono (image_mono (Icc_subset_Icc hu hv)))
    induction n with
    | zero =>
      rw [hq]
      exact hrun le_rfl hst (hr' s (hs ⟨le_rfl, hst⟩) s s le_rfl le_rfl
        (hr s (hs ⟨le_rfl, hst⟩)).le (hst.trans h1))
    | succ n ih =>
      refine ih.trans ?_
      obtain ⟨x, hx⟩ := hc n
      have hle : q n ≤ q (n + 1) := hq' n.le_succ
      have h₂ : (q n : ℝ) ∈ Ioo (l x) (r x) := hx (left_mem_Icc.2 hle)
      have h₃ : (q (n + 1) : ℝ) ∈ Ioo (l x) (r x) := hx (right_mem_Icc.2 hle)
      have h₄ (u v : ℝ) (hu : l x < u) (hu' : s ≤ u) (huv : u ≤ v) (hv : v ≤ x) :
          S.Leads k (γ '' Icc s t) (γ u) (γ v) :=
        hrun hu' (hv.trans x.2.2) (hl' x (hs x.2) u v hu.le huv hv (h0.trans hu'))
      have h₅ (u v : ℝ) (hu : x ≤ u) (huv : u ≤ v) (hv : v < r x) (hv' : v ≤ t) :
          S.Leads k (γ '' Icc s t) (γ u) (γ v) :=
        hrun (x.2.1.trans hu) hv' (hr' x (hs x.2) u v hu huv hv.le (hv'.trans h1))
      rcases le_total (q (n + 1) : ℝ) x with h | h
      · exact h₄ _ _ h₂.1 (q n).2.1 hle h
      rcases le_total (x : ℝ) (q n) with h' | h'
      · exact h₅ _ _ h' hle h₃.2 (q (n + 1)).2.2
      · exact (h₄ _ _ h₂.1 (q n).2.1 h' le_rfl).trans (h₅ _ _ le_rfl h h₃.2 (q (n + 1)).2.2)
  have := hq'' m
  rwa [hm m le_rfl] at this

section Path

variable (hγ : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1))
  (hG : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ S.support) (hs : ∀ u ∈ Ioo (0 : ℝ) 1, S.IsStrandPoint (γ u))
include hγ hi hG hs

/-- **A path inside a strand** runs everywhere in the same direction and along segments of the same
thickness. -/
theorem follows_eq (h : S.Follows γ e σ a b) (h' : S.Follows γ f σ' c d) (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) (hc : 0 ≤ c) (hcd : c < d) (hd : d ≤ 1) :
    S.thickness e = S.thickness f ∧ σ = σ' := by
  have hr (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : ∃ c ∈ Ioc u 1, ∃ e σ, S.Follows γ e σ u c := by
    have hs : Icc u 1 ⊆ Icc 0 1 := Icc_subset_Icc_left hu.1.le
    exact hS.exists_follows_right hu.2 (hγ.mono hs) (hi.mono hs) fun v hv => hG v (hs hv)
  have hne : Nonempty S.Index := ⟨e⟩
  choose! r hr g ρ hg using hr
  have key {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
      (S.thickness (g x), ρ x) = (S.thickness (g y), ρ y) := by
    refine isPreconnected_Ioo.eq_of_eventually_eq (f := fun u => (S.thickness (g u), ρ u))
      (fun x hx => ?_) hx hy
    have hs' : Icc 0 x ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hx.2.le
    obtain ⟨l, hl, f, σ, hf⟩ := hS.exists_follows_left hx.1 (hγ.mono hs') (hi.mono hs')
      fun v hv => hG v (hs' hv)
    have hs'' : Icc l (r x) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hl.1 (hr x hx).2
    have h₁ := hS.follows_through (hγ.mono hs'') (hi.mono hs'') hl.2 (hr x hx).1 (hs x hx) hf
      (hg x hx)
    have h₂ : ∀ᶠ y in 𝓝[Ioo 0 1] x, y ∈ Ioo l (r x) :=
      nhdsWithin_le_nhds (Ioo_mem_nhds hl.2 (hr x hx).1)
    filter_upwards [h₂, self_mem_nhdsWithin] with y hy hy'
    rcases le_or_gt x y with h | h
    · obtain ⟨h₃, h₄⟩ := hS.follows_unique (hg y hy') (hg x hx)
        (by simp [h, hy.2, (hr y hy').1])
      exact Prod.ext (congrArg S.thickness h₃) h₄
    · obtain ⟨h₃, h₄⟩ := hS.follows_unique (hg y hy') hf (by simp [h, hy.1.le, (hr y hy').1])
      exact Prod.ext ((congrArg S.thickness h₃).trans h₁.1) (h₄.trans h₁.2)
  have hmid {e : S.Index} {σ : Bool} {a b : ℝ} (h : S.Follows γ e σ a b) (ha : 0 ≤ a) (hab : a < b)
      (hb : b ≤ 1) : (a + b) / 2 ∈ Ioo (0 : ℝ) 1 ∧
        (S.thickness (g ((a + b) / 2)), ρ ((a + b) / 2)) = (S.thickness e, σ) := by
    have hm : (a + b) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have h₁ := (hr _ hm).1
    obtain ⟨h₃, h₄⟩ := hS.follows_unique (hg _ hm) h
      (max_lt (lt_min h₁ (by linarith)) (lt_min (by linarith) hab))
    exact ⟨hm, Prod.ext (congrArg S.thickness h₃) h₄⟩
  obtain ⟨h₁, h₂⟩ := hmid h ha hab hb
  obtain ⟨h₃, h₄⟩ := hmid h' hc hcd hd
  have := h₂.symm.trans ((key h₁ h₃).trans h₄)
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

end Path

/-- The points inside a segment are inside a strand. -/
theorem isStrandPoint {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : S.IsStrandPoint (S.point e s) := by
  have key (f : S.Index) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (h : S.point f t = S.point e s) :
      f = e := by
    by_contra hfe
    have h₁ := (hS.meet f e hfe ⟨ThickSegments.mem_carrier.2 ⟨t, ht, h⟩,
      ThickSegments.mem_carrier.2 ⟨s, Ioo_subset_Icc_self hs, rfl⟩⟩).2
    have h₂ : S.tail e = S.point e 0 := (AffineMap.lineMap_apply_zero _ _).symm
    have h₃ : S.head e = S.point e 1 := (AffineMap.lineMap_apply_one _ _).symm
    rw [mem_insert_iff, mem_singleton_iff, h₂, h₃, (hS.point_injective e).eq_iff,
      (hS.point_injective e).eq_iff] at h₁
    exact h₁.elim hs.1.ne' hs.2.ne
  exact ⟨fun f g t ht t' ht' h h' => (key f t (Ico_subset_Icc_self ht) h).trans
      (key g t' (Ico_subset_Icc_self ht') h').symm,
    fun f g t ht t' ht' h h' => (key f t (Ioc_subset_Icc_self ht) h).trans
      (key g t' (Ioc_subset_Icc_self ht') h').symm,
    fun f g t ht t' ht' h h' => congrArg _ ((key f t (Ioc_subset_Icc_self ht) h).trans
      (key g t' (Ico_subset_Icc_self ht') h').symm)⟩

end IsEmbedded

end ThickSegments

variable {S S' : ThickSegments} {φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}

open ThickSegments

/-- **A homeomorphism that carries the points of one web onto those of another** carries the web, if
the thickness and the direction are right wherever a part of a segment is carried into a segment. -/
theorem isCarried_of_follows (hS : S.IsEmbedded) (hS' : S'.IsEmbedded)
    (hφ : ∀ z, φ z ∈ S'.support ↔ z ∈ S.support)
    (h : ∀ e f σ a b, 0 ≤ a → a < b → b ≤ 1 → S'.Follows (fun s => φ (S.point e s)) f σ a b →
      S'.thickness f = S.thickness e ∧ σ = true) : IsCarried φ S S' := by
  have path {S S' : ThickSegments} {φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hS : S.IsEmbedded)
      (hφ : ∀ z, φ z ∈ S'.support ↔ z ∈ S.support) (e : S.Index) :
      ContinuousOn (fun s => φ (S.point e s)) (Icc 0 1) ∧
        InjOn (fun s => φ (S.point e s)) (Icc 0 1) ∧
        ∀ u ∈ Icc (0 : ℝ) 1, φ (S.point e u) ∈ S'.support :=
    ⟨(φ.continuous.comp AffineMap.lineMap_continuous).continuousOn,
      (φ.injective.comp (hS.point_injective e)).injOn,
      fun u hu => (hφ _).2 (mem_iUnion.2 ⟨e, mem_carrier.2 ⟨u, hu, rfl⟩⟩)⟩
  have key {S S' : ThickSegments} {φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hS : S.IsEmbedded)
      (hS' : S'.IsEmbedded) (hφ : ∀ z, φ z ∈ S'.support ↔ z ∈ S.support)
      (h : ∀ e f σ a b, 0 ≤ a → a < b → b ≤ 1 → S'.Follows (fun s => φ (S.point e s)) f σ a b →
        S'.thickness f = S.thickness e ∧ σ = true) {k : ℕ} {U : Set (ℝ × ℝ)} {p q : ℝ × ℝ}
      (hpq : S.Leads k U p q) : S'.Leads k (φ '' U) (φ p) (φ q) := by
    refine Relation.TransGen.lift' φ ?_ _ _ hpq
    rintro _ _ ⟨e, s, t, rfl, h0, hst, h1, rfl, rfl, hU⟩
    obtain ⟨h₁, h₂, h₃⟩ := path hS hφ e
    refine Relation.TransGen.mono (fun _ _ h => h.mono ?_) _ _ (hS'.leads h₁ h₂ h₃ (h e) h0 hst h1)
    rintro _ ⟨u, hu, rfl⟩
    exact mem_image_of_mem φ (hU u hu)
  refine fun k U p q => ⟨key hS hS' hφ h, fun hpq => ?_⟩
  have := key (φ := φ.symm) hS' hS (fun z => by rw [← hφ, φ.apply_symm_apply])
    (fun f e σ a b ha hab hb hf => ?_) hpq
  · simpa [image_image] using this
  -- a part of a segment of the first web is carried into the segment `f`
  obtain ⟨τ, hτ, hτ', hσ⟩ := hf
  obtain ⟨h₁, h₂, -⟩ := path hS hφ e
  have h0 := left_mem_Icc.2 hab.le
  have h1 := right_mem_Icc.2 hab.le
  have hne : τ a ≠ τ b := by
    cases σ
    exacts [((show StrictAntiOn τ _ from hσ) h0 h1 hab).ne',
      ((show StrictMonoOn τ _ from hσ) h0 h1 hab).ne]
  have hpt (u : ℝ) (hu : u ∈ Icc a b) : φ (S.point e (τ u)) = S'.point f u := by
    rw [(hτ' u hu).2, φ.apply_symm_apply]
  have hm := le_min (hτ' a h0).1.1 (hτ' b h1).1.1
  have hM := max_le (hτ' a h0).1.2 (hτ' b h1).1.2
  obtain ⟨σ', hσ'⟩ := hS'.exists_follows (e := f) min_le_max (h₁.mono (Icc_subset_Icc hm hM))
    (h₂.mono (Icc_subset_Icc hm hM)) fun v hv => by
      obtain ⟨u, hu, rfl⟩ := intermediate_value_uIcc (by rwa [uIcc_of_le hab.le]) hv
      rw [uIcc_of_le hab.le] at hu
      exact mem_carrier.2 ⟨u, ⟨ha.trans hu.1, hu.2.trans hb⟩, (hpt u hu).symm⟩
  obtain ⟨h₃, rfl⟩ := h e f σ' _ _ hm (min_lt_max.2 hne) hM hσ'
  refine ⟨h₃.symm, ?_⟩
  cases σ
  · exfalso
    obtain ⟨ρ, -, hρ, hρ'⟩ := hσ'
    have hρτ (u : ℝ) (hu : u ∈ Icc a b) (hu' : τ u ∈ Icc (min (τ a) (τ b)) (max (τ a) (τ b))) :
        ρ (τ u) = u := hS'.point_injective f ((hρ _ hu').2.trans (hpt u hu))
    have h₆ : τ b < τ a := (show StrictAntiOn τ _ from hσ) h0 h1 hab
    have h₇ : τ b ∈ Icc (min (τ a) (τ b)) (max (τ a) (τ b)) := by simp [h₆.le]
    have h₈ : τ a ∈ Icc (min (τ a) (τ b)) (max (τ a) (τ b)) := by simp [h₆.le]
    have := (show StrictMonoOn ρ _ from hρ') h₇ h₈ h₆
    rw [hρτ b h1 h₇, hρτ a h0 h₈] at this
    exact this.not_gt hab
  · rfl

end FoamCat.Sl2
