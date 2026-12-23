/-
Two quotients of one compact space that differ by the gluing of its top to its bottom.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Regluing

/-!
# Foldings

A compact space with a height between `-1` and `1` may be made into a closed space by gluing its
top to its bottom, and glued besides along points of one height.  Two such spaces that differ in the
gluing of the top to the bottom only are related by a bijection that is continuous off the common
image of the top and the bottom, so the second is the first, cut and glued again.

## Main definition

* `InstantonKnot.IsFolding e q`: the map `q` glues the top to the bottom, by the height `e`.

## Main results

* `InstantonKnot.IsFolding.exists_equiv`: the bijection.
* `InstantonKnot.IsFolding.exists_isReglued`: the second space is the first one reglued.
-/

open Set Topology Filter Function

namespace FurtherProofs.InstantonKnot

variable {S X Y Z : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {e : X → ℝ} {q : X → Y} {r : X → Z}

/-- The map `q` glues the top of the space to its bottom, and else only points of one height. -/
structure IsFolding (e : X → ℝ) (q : X → Y) : Prop where
  continuous : Continuous q
  surjective : Surjective q
  height : ∀ x x', q x = q x' → e x = e x' ∨ e x = 1 ∧ e x' = -1 ∨ e x = -1 ∧ e x' = 1
  top_eq_bottom : q '' {x | e x = 1} = q '' {x | e x = -1}

/-- What holds near the middle of a collar of a compact space holds on a band. -/
theorem exists_band [CompactSpace S] {P : S × ℝ → Prop} (h : ∀ p, ∀ᶠ w in 𝓝 (p, (0 : ℝ)), P w) :
    ∃ δ > 0, ∀ p, ∀ t, |t| < δ → P (p, t) := by
  have h1 := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun t p => P (p, t)) fun p _ => (continuous_swap.tendsto (0, p)).eventually (h p)
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  exact ⟨δ, hδ, fun p t ht => h2 (by simpa using ht) p trivial⟩

namespace IsFolding

/-- The space upside down. -/
theorem neg (hq : IsFolding e q) : IsFolding (fun x => -e x) q where
  continuous := hq.continuous
  surjective := hq.surjective
  height x x' h := by
    rcases hq.height x x' h with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact .inl (congrArg _ h)
    · exact .inr (.inr ⟨congrArg _ h, by simp [h']⟩)
    · exact .inr (.inl ⟨by simp [h], congrArg _ h'⟩)
  top_eq_bottom := by
    simpa only [neg_eq_iff_eq_neg, neg_neg] using hq.top_eq_bottom.symm

/-- The space may be replaced by a homeomorphic one. -/
theorem comp (hq : IsFolding e q) {W : Type*} [TopologicalSpace W] (σ : W ≃ₜ X) :
    IsFolding (e ∘ σ) (q ∘ σ) where
  continuous := hq.continuous.comp σ.continuous
  surjective := hq.surjective.comp σ.surjective
  height _ _ h := hq.height _ _ h
  top_eq_bottom := by
    have h (c : ℝ) : (q ∘ σ) '' {w | (e ∘ σ) w = c} = q '' {x | e x = c} := by
      rw [image_comp]
      exact congrArg _ (image_preimage_eq {x | e x = c} σ.surjective)
    rw [h, h, hq.top_eq_bottom]

/-- Every point comes from one that is not at the bottom. -/
theorem exists_ne (hq : IsFolding e q) (y : Y) : ∃ x, e x ≠ -1 ∧ q x = y := by
  obtain ⟨x, rfl⟩ := hq.surjective y
  by_cases h : e x = -1
  · obtain ⟨x', h', hx'⟩ := hq.top_eq_bottom.superset (mem_image_of_mem q h)
    exact ⟨x', by rw [show e x' = 1 from h']; norm_num, hx'⟩
  · exact ⟨x, h, rfl⟩

omit [TopologicalSpace Z] in
/-- Off the bottom, two foldings that agree at each height identify the same points. -/
theorem apply_eq (hq : IsFolding e q) (hqr : ∀ x x', e x = e x' → (q x = q x' ↔ r x = r x'))
    {x x' : X} (hx : e x ≠ -1) (hx' : e x' ≠ -1) (h : q x = q x') : r x = r x' := by
  refine (hqr x x' ?_).1 h
  rcases hq.height x x' h with h | h | h
  exacts [h, absurd h.2 hx', absurd h.1 hx]

/-- Two foldings of one space that agree at each height differ by a bijection. -/
theorem exists_equiv (hq : IsFolding e q) (hr : IsFolding e r)
    (hqr : ∀ x x', e x = e x' → (q x = q x' ↔ r x = r x')) :
    ∃ Ψ : Y ≃ Z, ∀ x, e x ≠ -1 → Ψ (q x) = r x := by
  choose s hs hqs using hq.exists_ne
  choose t ht hrt using hr.exists_ne
  have hF : ∀ x, e x ≠ -1 → r (s (q x)) = r x := fun x hx =>
    hq.apply_eq hqr (hs _) hx (hqs _)
  have hG : ∀ x, e x ≠ -1 → q (t (r x)) = q x := fun x hx =>
    hr.apply_eq (fun x x' h => (hqr x x' h).symm) (ht _) hx (hrt _)
  exact ⟨⟨fun y => r (s y), fun z => q (t z), fun y => (hG _ (hs y)).trans (hqs y),
    fun z => (hF _ (ht z)).trans (hrt z)⟩, hF⟩

/-- A point off the image of the top has no preimage at the top or at the bottom. -/
theorem ne_of_notMem (hq : IsFolding e q) {x : X} (h : q x ∉ q '' {x | e x = 1}) :
    e x ≠ 1 ∧ e x ≠ -1 :=
  ⟨fun hx => h (mem_image_of_mem q hx), fun hx => h (hq.top_eq_bottom ▸ mem_image_of_mem q hx)⟩

variable [CompactSpace X] [T2Space Y]

/-- The bijection is continuous off the image of the top. -/
theorem continuousAt (hq : IsFolding e q) (he : Continuous e) (hr : Continuous r) {Ψ : Y → Z}
    (hΨ : ∀ x, e x ≠ -1 → Ψ (q x) = r x) {y : Y} (hy : y ∉ q '' {x | e x = 1}) :
    ContinuousAt Ψ y := by
  refine tendsto_def.2 fun N hN => ?_
  have h := hq.continuous.isClosedMap.eventually_nhds_fiber (p := fun x => Ψ (q x) ∈ N) y ?_
  · filter_upwards [h] with w hw
    obtain ⟨x, rfl⟩ := hq.surjective w
    exact hw x rfl
  · rintro x rfl
    have hx := (hq.ne_of_notMem hy).2
    filter_upwards [he.continuousAt.eventually_ne hx,
      hr.continuousAt.preimage_mem_nhds (hΨ x hx ▸ hN)] with x' h1 h2
    rwa [hΨ x' h1]

/-- The bijection is continuous at the image of the top, from above. -/
theorem continuousOn (hq : IsFolding e q) (he : Continuous e) (hr : Continuous r) {Ψ : Y → Z}
    (hΨ : ∀ x, e x ≠ -1 → Ψ (q x) = r x) {W : Type*} [TopologicalSpace W] {u : W → Y}
    (hu : Continuous u) {s : Set W} (hs : ∀ w ∈ s, u w ∈ q '' {x | e x = 1} →
      ∀ᶠ w' in 𝓝[s] w, ∃ x, q x = u w' ∧ 0 < e x) : ContinuousOn (Ψ ∘ u) s := by
  intro w hw
  by_cases hy : u w ∈ q '' {x | e x = 1}
  swap
  · exact ((hq.continuousAt he hr hΨ hy).comp hu.continuousAt).continuousWithinAt
  refine tendsto_def.2 fun N hN => ?_
  have h := hq.continuous.isClosedMap.eventually_nhds_fiber
    (p := fun x => 0 < e x → Ψ (q x) ∈ N) (u w) ?_
  · filter_upwards [hs w hw hy, (hu.continuousAt.eventually h).filter_mono nhdsWithin_le_nhds]
      with w' h1 h2
    obtain ⟨x, hx, h0⟩ := h1
    have := h2 x hx h0
    rwa [hx] at this
  · intro x (hx : q x = u w)
    by_cases h0 : e x = -1
    · filter_upwards [he.continuousAt.eventually_lt_const (show e x < 0 by rw [h0]; norm_num)]
        with x' h1 h2 using absurd h1 h2.not_gt
    · filter_upwards [he.continuousAt.eventually_ne h0,
        hr.continuousAt.preimage_mem_nhds (show N ∈ 𝓝 (r x) by
          rw [← hΨ x h0, hx]; exact hN)] with x' h1 h2 _
      rwa [hΨ x' h1]

/-- The two sides of the image of the top.  If the collar reaches into the upper part at some small
negative times, it does so at all, and it reaches into the lower part at small positive times. -/
theorem eventually_sides [CompactSpace S] [ConnectedSpace S] (he : Continuous e)
    (hq : IsFolding e q) {u : S × ℝ → Y} (hu : IsOpenEmbedding u)
    (hu0 : range (fun p => u (p, 0)) = q '' {x | e x = 1})
    (h1 : ∀ δ > 0, ∃ p, ∃ t ∈ Ioo (-δ) 0, ∃ x, q x = u (p, t) ∧ 0 < e x)
    (h2 : ∃ x, e x = -1 ∧ x ∈ closure {x | -1 < e x}) :
    (∀ p, ∀ᶠ w in 𝓝 (p, (0 : ℝ)), w.2 < 0 → ∃ x, q x = u w ∧ 0 < e x) ∧
      ∀ p, ∀ᶠ w in 𝓝 (p, (0 : ℝ)), 0 < w.2 → ∃ x, q x = u w ∧ e x < 0 := by
  choose s hs hqs using hq.exists_ne
  -- the height of the points off the image of the top
  have hη : ∀ x, e x ≠ -1 → e (s (q x)) = e x := fun x hx => by
    rcases hq.height _ _ (hqs (q x)) with h | h | h
    exacts [h, absurd h.2 hx, absurd h.1 (hs _)]
  have hmid : ∀ p t, t ≠ 0 → u (p, t) ∉ q '' {x | e x = 1} := fun p t ht h => by
    obtain ⟨p', hp⟩ := hu0.superset h
    exact ht (Prod.mk.inj (hu.injective hp)).2.symm
  obtain ⟨δ, hδ, h0⟩ : ∃ δ > 0, ∀ p, ∀ t, |t| < δ → ∀ x, q x = u (p, t) → e x ≠ 0 := by
    refine exists_band (P := fun w => ∀ x, q x = u w → e x ≠ 0) fun p => ?_
    refine hu.continuous.continuousAt.eventually (hq.continuous.isClosedMap.eventually_nhds_fiber
      (p := fun x => e x ≠ 0) (u (p, 0)) fun x (hx : q x = u (p, 0)) => ?_)
    refine he.continuousAt.eventually_ne fun h => ?_
    obtain ⟨x', hx', hqx⟩ := hu0.subset (mem_range_self p)
    rcases hq.height _ _ (hx.trans hqx.symm) with h' | h' | h'
    · rw [h, show e x' = 1 from hx'] at h'
      norm_num at h'
    · rw [h] at h'
      norm_num at h'
    · rw [h] at h'
      norm_num at h'
  have hc : ∀ p t, t ≠ 0 → ContinuousAt (fun w => e (s (u w))) (p, t) := fun p t ht =>
    ContinuousAt.comp (g := fun y => e (s y)) (hq.continuousAt he he hη (hmid p t ht))
      hu.continuous.continuousAt
  have hsign : ∀ J : Set ℝ, IsPreconnected J → (∀ t ∈ J, |t| < δ ∧ t ≠ 0) →
      ∀ p₀, ∀ t₀ ∈ J, ∀ p, ∀ t ∈ J, 0 < e (s (u (p₀, t₀))) * e (s (u (p, t))) := by
    intro J hJ hJδ p₀ t₀ ht₀ p t ht
    have h3 : (0 : ℝ) ∉ (fun w => e (s (u w))) '' (univ ×ˢ J) := by
      rintro ⟨⟨p', t'⟩, ⟨-, ht'⟩, h⟩
      exact h0 p' t' (hJδ t' ht').1 _ (hqs _) h
    have h4 := ((isPreconnected_univ (α := S)).prod hJ).image (fun w => e (s (u w)))
      fun w hw => (hc w.1 w.2 (hJδ _ hw.2).2).continuousWithinAt
    have h5 : ∀ p, ∀ t ∈ J, e (s (u (p, t))) ∈ (fun w => e (s (u w))) '' (univ ×ˢ J) :=
      fun p t ht => ⟨(p, t), ⟨trivial, ht⟩, rfl⟩
    rcases lt_or_gt_of_ne (h0 p₀ t₀ (hJδ t₀ ht₀).1 _ (hqs _)) with h6 | h6 <;>
      rcases lt_or_gt_of_ne (h0 p t (hJδ t ht).1 _ (hqs _)) with h7 | h7
    · exact mul_pos_of_neg_of_neg h6 h7
    · exact absurd (h4.ordConnected.out (h5 p₀ t₀ ht₀) (h5 p t ht) ⟨h6.le, h7.le⟩) h3
    · exact absurd (h4.ordConnected.out (h5 p t ht) (h5 p₀ t₀ ht₀) ⟨h7.le, h6.le⟩) h3
    · exact mul_pos h6 h7
  -- below time zero is the upper part
  obtain ⟨p₁, t₁, ht₁, x₁, hx₁, he₁⟩ := h1 δ hδ
  have hlow : ∀ p, ∀ t ∈ Ioo (-δ) 0, 0 < e (s (u (p, t))) := fun p t ht => by
    have h3 := hsign _ isPreconnected_Ioo
      (fun t ht => ⟨abs_lt.2 ⟨ht.1, ht.2.trans hδ⟩, ht.2.ne⟩) p₁ t₁ ht₁ p t ht
    rw [← hx₁, hη x₁ (by linarith)] at h3
    exact (pos_iff_pos_of_mul_pos h3).1 he₁
  -- above time zero is the lower part
  obtain ⟨x₂, hx₂, hcl⟩ := h2
  obtain ⟨x₃, hx₃, hx₃'⟩ := mem_closure_iff_frequently.1 hcl |>.and_eventually
    ((he.continuousAt.eventually_lt_const (show e x₂ < 0 by rw [hx₂]; norm_num)).and
      (hq.continuous.continuousAt.eventually ((hu.isOpenMap _ (isOpen_lt continuous_snd.abs
        (continuous_const (y := δ)))).mem_nhds (show q x₂ ∈ u '' {w | |w.2| < δ} by
          obtain ⟨p, hp⟩ := hu0.superset (hq.top_eq_bottom.superset (mem_image_of_mem q hx₂))
          exact ⟨(p, 0), by simpa using hδ, hp⟩)))) |>.exists
  obtain ⟨⟨p₃, t₃⟩, ht₃, hw⟩ := hx₃'.2
  have hη₃ : e (s (u (p₃, t₃))) = e x₃ := by rw [hw, hη x₃ (ne_of_gt hx₃)]
  have ht₃' : t₃ ∈ Ioo 0 δ := by
    refine ⟨lt_of_not_ge fun h => ?_, (abs_lt.1 ht₃).2⟩
    rcases h.lt_or_eq with h | rfl
    · linarith [hlow p₃ t₃ ⟨(abs_lt.1 ht₃).1, h⟩, hx₃'.1]
    · have h3 : q x₃ ∈ q '' {x | e x = 1} := hu0 ▸ ⟨p₃, hw⟩
      obtain ⟨x, hx, hqx⟩ := h3
      have h4 : e x₃ > -1 := hx₃
      rcases hq.height _ _ hqx with h | h | h
      · linarith [hx₃'.1, show e x = 1 from hx]
      · linarith [h.2]
      · linarith [h.2, hx₃'.1]
  have hup : ∀ p, ∀ t ∈ Ioo 0 δ, e (s (u (p, t))) < 0 := fun p t ht => by
    have h3 := hsign _ isPreconnected_Ioo
      (fun t ht => ⟨abs_lt.2 ⟨by linarith [ht.1], ht.2⟩, ht.1.ne'⟩) p₃ t₃ ht₃' p t ht
    rw [hη₃] at h3
    exact (neg_iff_neg_of_mul_pos h3).1 hx₃'.1
  have hnear : ∀ p : S, ∀ᶠ w in 𝓝 (p, (0 : ℝ)), |w.2| < δ := fun p =>
    continuous_snd.abs.continuousAt.eventually_lt_const (by simpa using hδ)
  exact ⟨fun p => (hnear p).mono fun w hw h => ⟨s (u w), hqs _, hlow _ _ ⟨(abs_lt.1 hw).1, h⟩⟩,
    fun p => (hnear p).mono fun w hw h => ⟨s (u w), hqs _, hup _ _ ⟨h, (abs_lt.1 hw).2⟩⟩⟩

/-- **Two foldings of one space differ by a regluing.**  The collar of the image of the top reaches
into the upper part for negative times and into the lower part for positive times. -/
theorem exists_isReglued [CompactSpace S] [T2Space Z] (he : Continuous e) (hq : IsFolding e q)
    (hr : IsFolding e r) (hqr : ∀ x x', e x = e x' → (q x = q x' ↔ r x = r x')) {u : S × ℝ → Y}
    (hu : IsOpenEmbedding u) (hu0 : range (fun p => u (p, 0)) = q '' {x | e x = 1})
    (hneg : ∀ p, ∀ᶠ w in 𝓝 (p, (0 : ℝ)), w.2 < 0 → ∃ x, q x = u w ∧ 0 < e x)
    (hpos : ∀ p, ∀ᶠ w in 𝓝 (p, (0 : ℝ)), 0 < w.2 → ∃ x, q x = u w ∧ e x < 0) :
    ∃ (v : S × ℝ → Z) (φ : S ≃ₜ S) (Ψ : Y ≃ Z),
      IsReglued u v φ Ψ ∧ ∀ x, e x ≠ -1 → Ψ (q x) = r x := by
  obtain ⟨Ψ, hΨ⟩ := hq.exists_equiv hr hqr
  obtain ⟨Φ, hΦ⟩ := hq.neg.exists_equiv hr.neg fun x x' h => hqr x x' (neg_injective h)
  have hmid : ∀ p t, u (p, t) ∈ q '' {x | e x = 1} ↔ t = 0 := fun p t => by
    rw [← hu0]
    constructor
    · rintro ⟨p', hp⟩
      exact (congrArg Prod.snd (hu.injective hp)).symm
    · rintro rfl
      exact mem_range_self p
  have hΨΦ : ∀ y ∉ q '' {x | e x = 1}, Φ y = Ψ y := fun y hy => by
    obtain ⟨x, rfl⟩ := hq.surjective y
    obtain ⟨h1, h2⟩ := hq.ne_of_notMem hy
    rw [hΨ x h2, hΦ x fun h => h1 (neg_injective h)]
  -- the two sides
  have hc : ContinuousOn (Ψ ∘ u) {w | w.2 ≤ 0} := by
    refine hq.continuousOn he hr.continuous hΨ hu.continuous ?_
    rintro ⟨p, t⟩ - hm
    obtain rfl := (hmid p t).1 hm
    filter_upwards [(hneg p).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w h1 h2
    rcases (show w.2 ≤ 0 from h2).lt_or_eq with h | h
    · exact h1 h
    · obtain ⟨x, hx, hxw⟩ := (hmid w.1 w.2).2 h
      exact ⟨x, hxw, by rw [show e x = 1 from hx]; exact one_pos⟩
  have hc' : ContinuousOn (Φ ∘ u) {w | 0 ≤ w.2} := by
    refine hq.neg.continuousOn he.neg hr.continuous hΦ hu.continuous ?_
    have hA : q '' {x | -e x = 1} = q '' {x | e x = 1} := by
      rw [hq.top_eq_bottom]
      simp only [neg_eq_iff_eq_neg]
    rw [hA]
    rintro ⟨p, t⟩ - hm
    obtain rfl := (hmid p t).1 hm
    filter_upwards [(hpos p).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w h1 h2
    rcases (show 0 ≤ w.2 from h2).lt_or_eq with h | h
    · obtain ⟨x, hx, hx0⟩ := h1 h
      exact ⟨x, hx, neg_pos.2 hx0⟩
    · obtain ⟨x, hx, hxw⟩ := hA.superset ((hmid w.1 w.2).2 h.symm)
      exact ⟨x, hxw, by rw [show -e x = 1 from hx]; exact one_pos⟩
  -- the gluing of the two sides
  let a : S → Z := fun p => Ψ (u (p, 0))
  let b : S → Z := fun p => Φ (u (p, 0))
  have hi : Continuous fun p : S => (p, (0 : ℝ)) := by fun_prop
  have ha : IsEmbedding a := (Continuous.isClosedEmbedding
    (hc.comp_continuous hi fun p => le_refl (0 : ℝ)) fun p p' h => (Prod.mk.inj (hu.injective
      (Ψ.injective h))).1).isEmbedding
  have hb : IsEmbedding b := (Continuous.isClosedEmbedding
    (hc'.comp_continuous hi fun p => le_refl (0 : ℝ)) fun p p' h => (Prod.mk.inj (hu.injective
      (Φ.injective h))).1).isEmbedding
  have har : range a = r '' {x | e x = 1} := by
    have h : range a = Ψ '' (q '' {x | e x = 1}) := by rw [← hu0, ← range_comp]; rfl
    rw [h, image_image]
    exact image_congr fun x hx => hΨ x (by rw [show e x = 1 from hx]; norm_num)
  have hbr : range b = r '' {x | e x = 1} := by
    have h : range b = Φ '' (q '' {x | e x = -1}) := by
      rw [← hq.top_eq_bottom, ← hu0, ← range_comp]; rfl
    rw [h, image_image, hr.top_eq_bottom]
    exact image_congr fun x hx => hΦ x (by rw [show e x = -1 from hx]; norm_num)
  let φ : S ≃ₜ S := hb.toHomeomorph.trans
    ((Homeomorph.setCongr (hbr.trans har.symm)).trans ha.toHomeomorph.symm)
  have hφ : ∀ p, a (φ p) = b p := fun p => congrArg Subtype.val
    (ha.toHomeomorph.apply_symm_apply (Homeomorph.setCongr (hbr.trans har.symm)
      (hb.toHomeomorph p)))
  let v : S × ℝ → Z := fun w => if w.2 ≤ 0 then Ψ (u w) else Φ (u (φ.symm w.1, w.2))
  have hv0 : ∀ p, ∀ t ≤ 0, v (p, t) = Ψ (u (p, t)) := fun p t ht => if_pos ht
  have hv1 : ∀ p, ∀ t > 0, v (φ p, t) = Ψ (u (p, t)) := fun p t ht => by
    refine (if_neg ht.not_ge).trans ?_
    rw [φ.symm_apply_apply, hΨΦ _ fun h => ht.ne' ((hmid p t).1 h)]
  have hvc : Continuous v := by
    refine continuous_if_le continuous_snd continuous_const hc ?_ fun w hw => ?_
    · exact hc'.comp (φ.symm.continuous.comp continuous_fst |>.prodMk continuous_snd).continuousOn
        fun w hw => hw
    · obtain ⟨p, t⟩ := w
      obtain rfl : t = 0 := hw
      exact (hφ (φ.symm p) ▸ congrArg a (φ.apply_symm_apply p)).symm
  -- the second collar is open, as the space outside it is compact
  let σ : S × ℝ → S × ℝ := fun w => if w.2 ≤ 0 then w else (φ.symm w.1, w.2)
  have hσ : ∀ w, v w = Ψ (u (σ w)) := fun w => by
    by_cases h : w.2 ≤ 0
    · simp only [v, σ, if_pos h]
    · simp only [v, σ, if_neg h]
      exact hΨΦ _ fun h' => h ((hmid _ _).1 h').le
  have hσ2 : ∀ w, (σ w).2 = w.2 := fun w => by simp only [σ]; split_ifs <;> rfl
  have hvi : Injective v := fun w w' h => by
    rw [hσ, hσ] at h
    have h1 := hu.injective (Ψ.injective h)
    have h2 : w.2 = w'.2 := by rw [← hσ2 w, h1, hσ2]
    by_cases h3 : w.2 ≤ 0
    · simpa only [σ, if_pos h3, if_pos (h2 ▸ h3)] using h1
    · simp only [σ, if_neg h3, if_neg (h2 ▸ h3)] at h1
      exact Prod.ext (φ.symm.injective (Prod.mk.inj h1).1) h2
  have hσs : ∀ w, ∃ w', σ w' = w := fun w => by
    by_cases h : w.2 ≤ 0
    · exact ⟨w, if_pos h⟩
    · exact ⟨(φ w.1, w.2), (if_neg h).trans (Prod.ext (φ.symm_apply_apply _) rfl)⟩
  have : CompactSpace Y := hq.surjective.compactSpace hq.continuous
  have hband : ∀ ε > 0, IsOpen (v '' {w | |w.2| < ε}) := fun ε hε => by
    have h1 : v '' {w | |w.2| < ε} = (Ψ '' (u '' {w | |w.2| < ε})ᶜ)ᶜ := by
      rw [image_compl_eq Ψ.bijective, compl_compl, image_image]
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨σ w, by rwa [mem_ofPred_eq, hσ2], (hσ w).symm⟩
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨w', rfl⟩ := hσs w
        exact ⟨w', by rwa [mem_ofPred_eq, hσ2] at hw, hσ w'⟩
    have h2 : IsCompact (u '' {w : S × ℝ | |w.2| < ε})ᶜ :=
      (hu.isOpenMap _ (isOpen_lt continuous_snd.abs continuous_const)).isClosed_compl.isCompact
    rw [h1]
    refine (h2.image_of_continuousOn fun y hy => ContinuousAt.continuousWithinAt
      (hq.continuousAt he hr.continuous hΨ fun h => hy ?_)).isClosed.isOpen_compl
    obtain ⟨p, rfl⟩ := hu0.superset h
    exact ⟨(p, 0), by simpa using hε, rfl⟩
  have hvo : IsOpenMap v := fun W hW => isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨w, hw, rfl⟩
    have hε : 0 < |w.2| + 1 := by positivity
    have hK : IsCompact (univ ×ˢ Icc (-(|w.2| + 1)) (|w.2| + 1) \ W) :=
      (isCompact_univ.prod isCompact_Icc).diff hW
    refine mem_of_superset (((hband _ hε).inter (hK.image hvc).isClosed.isOpen_compl).mem_nhds
      ⟨⟨w, by simp, rfl⟩, ?_⟩) ?_
    · rintro ⟨w', hw', h⟩
      exact hw'.2 (hvi h ▸ hw)
    · rintro _ ⟨⟨w', hw', rfl⟩, h⟩
      exact ⟨w', by_contra fun h' => h ⟨w', ⟨⟨trivial, abs_le.1 (le_of_lt hw')⟩, h'⟩, rfl⟩, rfl⟩
  refine ⟨v, φ, Ψ, ⟨hu, .of_continuous_injective_isOpenMap hvc hvi hvo,
    fun p t ht => (hv0 p t ht).symm, fun p t ht => (hv1 p t ht).symm,
    fun y hy => hq.continuousAt he hr.continuous hΨ (hu0 ▸ hy),
    fun z hz => hr.continuousAt he hq.continuous (fun x hx => ?_) fun h => hz ?_⟩, hΨ⟩
  · rw [← hΨ x hx, Ψ.symm_apply_apply]
  · obtain ⟨p, rfl⟩ := har.superset h
    exact ⟨p, hv0 p 0 le_rfl⟩

end IsFolding

end FurtherProofs.InstantonKnot
