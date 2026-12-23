/-
Three-manifolds completed by several necks.
-/
import Canon.Lemmas.Manifold.ImplantFamily
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Several necks

A three-manifold with several one-handles is the manifold without the centres of the feet of the
handles, completed by one neck for each handle.  Handles can be attached one after another or all
at once.

## Main definitions

* `FurtherNotions.KnotFloer.IsNecks`: necks between pairs of balls.

## Main results

* `FurtherNotions.KnotFloer.IsNecks.comp`: necks over necks are necks.
* `FurtherNotions.KnotFloer.IsNecks.exists_split`: necks in a manifold with some of them.
-/

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

namespace FurtherNotions.KnotFloer

/-- Three-space. -/
abbrev V3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The two-sphere, in three-space. -/
abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace V3 M] [TopologicalSpace N]
  [ChartedSpace V3 N] {ι : Type*}

/-- The middle spheres of necks. -/
def middles (G : ι → ℝ × S2 → N) : Set N := ⋃ j, G j '' ({0} ×ˢ univ)

/-- The centres of pairs of balls. -/
def centres (b : ι → Bool → V3 → M) : Set M := range fun p : ι × Bool => b p.1 p.2 0

/-- The manifold `N` is `M` without the centres of pairs of balls, completed by necks: `G j` gives
the coordinates of a neck, a time and a direction, and `i` carries the points of positive and of
negative time to those of the balls `b j true` and `b j false` in polar coordinates. -/
structure IsNecks (i : N → M) (G : ι → ℝ × S2 → N) (b : ι → Bool → V3 → M) : Prop where
  isLocalDiffeomorphAt_neck : ∀ j (q : ℝ × S2), q.1 ∈ Ioo (-1 : ℝ) 1 →
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ (G j) q
  eq_of_neck_eq : ∀ j j' (q q' : ℝ × S2), q.1 ∈ Ioo (-1 : ℝ) 1 → q'.1 ∈ Ioo (-1 : ℝ) 1 →
    G j q = G j' q' → j = j' ∧ q = q'
  isLocalDiffeomorphAt_ball : ∀ j k, ∀ y ∈ ball (0 : V3) 1,
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (b j k) y
  eq_of_ball_eq : ∀ j j' k k', ∀ y ∈ ball (0 : V3) 1, ∀ y' ∈ ball (0 : V3) 1,
    b j k y = b j' k' y' → j = j' ∧ k = k' ∧ y = y'
  isLocalDiffeomorphAt : ∀ x ∉ middles G, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ i x
  injOn : InjOn i (middles G)ᶜ
  image : i '' (middles G)ᶜ = (centres b)ᶜ
  apply_neck : ∀ j, ∀ s ∈ Ioo (-1 : ℝ) 1, s ≠ 0 → ∀ v : S2,
    i (G j (s, v)) = b j (decide (0 < s)) (|s| • (v : V3))

omit [ChartedSpace V3 N] in
/-- The middle spheres are closed. -/
theorem isClosed_middles_of_continuousAt [Finite ι] [T2Space N] {G : ι → ℝ × S2 → N}
    (h : ∀ j v, ContinuousAt (G j) (0, v)) : IsClosed (middles G) := by
  refine isClosed_iUnion_of_finite fun j => IsCompact.isClosed ?_
  refine (isCompact_singleton.prod isCompact_univ).image_of_continuousOn ?_
  rintro ⟨t, v⟩ ⟨rfl, -⟩
  exact (h j v).continuousWithinAt

namespace IsNecks

variable {i : N → M} {G : ι → ℝ × S2 → N} {b : ι → Bool → V3 → M}

omit [TopologicalSpace N] [ChartedSpace V3 N] in
theorem mem_middles {j : ι} {v : S2} : G j (0, v) ∈ middles G :=
  mem_iUnion.2 ⟨j, (0, v), ⟨mem_singleton 0, mem_univ _⟩, rfl⟩

/-- The points of a neck at a time other than zero are off the middle spheres. -/
theorem notMem_middles (h : IsNecks i G b) {j : ι} {q : ℝ × S2} (hq : q.1 ∈ Ioo (-1 : ℝ) 1) :
    G j q ∈ middles G ↔ q.1 = 0 := by
  refine ⟨fun hm => ?_, fun h0 => ?_⟩
  · obtain ⟨j', ⟨t, w⟩, ⟨rfl, -⟩, e⟩ := mem_iUnion.1 hm
    exact (congrArg Prod.fst (h.eq_of_neck_eq j' j _ q (by simp) hq e).2).symm
  · obtain ⟨s, v⟩ := q
    obtain rfl : s = 0 := h0
    exact mem_middles

/-- The middle spheres are closed. -/
theorem isClosed_middles [Finite ι] [T2Space N] (h : IsNecks i G b) : IsClosed (middles G) :=
  isClosed_middles_of_continuousAt fun j v =>
    (h.isLocalDiffeomorphAt_neck j (0, v) (by simp)).contMDiffAt.continuousAt

/-- The points off the middle spheres are dense. -/
theorem dense_compl_middles (h : IsNecks i G b) : Dense (middles G)ᶜ := by
  intro y
  by_cases hy : y ∈ middles G
  swap
  · exact subset_closure hy
  obtain ⟨j, ⟨t, w⟩, ⟨rfl, -⟩, rfl⟩ := mem_iUnion.1 hy
  have hc : Tendsto (fun s : ℝ => G j (s, w)) (𝓝[>] 0) (𝓝 (G j (0, w))) :=
    ((h.isLocalDiffeomorphAt_neck j (0, w) (by simp)).contMDiffAt.continuousAt.comp_of_eq
      (f := fun s : ℝ => (s, w)) (by fun_prop) rfl).tendsto.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hc ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
  exact fun h' => hs.1.ne' ((h.notMem_middles (q := (s, w)) ⟨by linarith [hs.1], hs.2⟩).1 h')

/-- The points other than the centres correspond to those off the middle spheres. -/
theorem exists_inverse [Finite ι] [T2Space N] (h : IsNecks i G b) (hN : Nonempty N) :
    ∃ k : M → N, (∀ x ∉ centres b, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ k x ∧ k x ∉ middles G ∧
      i (k x) = x) ∧ ∀ y ∉ middles G, i y ∉ centres b ∧ k (i y) = y := by
  have hk : ∀ x ∉ centres b, x ∈ i '' (middles G)ᶜ := fun x hx => h.image ▸ hx
  refine ⟨invFunOn i (middles G)ᶜ, fun x hx => ⟨?_, invFunOn_mem (hk x hx), invFunOn_eq (hk x hx)⟩,
    fun y hy => ⟨(h.image ▸ mem_image_of_mem i hy : i y ∈ (centres b)ᶜ),
      h.injOn.leftInvOn_invFunOn hy⟩⟩
  obtain ⟨y, hy, rfl⟩ := hk x hx
  exact Manifold.isLocalDiffeomorphAt_invFunOn h.isClosed_middles.isOpen_compl h.injOn hy
    (h.isLocalDiffeomorphAt y hy)

/-- The points of the balls other than the centres are those of the necks. -/
theorem exists_neck_of_ball (h : IsNecks i G b) {j : ι} {k : Bool} {y : V3}
    (hy : y ∈ ball (0 : V3) 1) (h0 : y ≠ 0) :
    ∃ q : ℝ × S2, q.1 ∈ Ioo (-1 : ℝ) 1 ∧ q.1 ≠ 0 ∧ i (G j q) = b j k y := by
  have hn := norm_pos_iff.2 h0
  have hy' := mem_ball_zero_iff.1 hy
  let v : S2 := ⟨‖y‖⁻¹ • y, by simp [norm_smul, hn.ne']⟩
  have hv : ‖y‖ • (v : V3) = y := smul_inv_smul₀ hn.ne' y
  cases k
  · refine ⟨(-‖y‖, v), ⟨by simpa using hy', by simp; linarith⟩, by simpa using h0, ?_⟩
    rw [h.apply_neck j _ ⟨by simpa using hy', by linarith⟩ (by simpa using h0), abs_neg, abs_norm,
      hv, decide_eq_false (by linarith)]
  · refine ⟨(‖y‖, v), ⟨by simp; linarith, hy'⟩, by simpa using h0, ?_⟩
    rw [h.apply_neck j _ ⟨by linarith, hy'⟩ (by simpa using h0), abs_norm, hv, decide_eq_true hn]

omit [TopologicalSpace N] [ChartedSpace V3 N] in
/-- Smaller necks have the same middle spheres. -/
theorem middles_scale (G : ι → ℝ × S2 → N) (r : ℝ) :
    (middles fun j q => G j (r * q.1, q.2)) = middles G := by
  ext x
  simp only [middles, mem_iUnion, mem_image, mem_prod, mem_singleton_iff, mem_univ, and_true,
    Prod.exists, exists_and_left, exists_eq_left, mul_zero]

/-- Smaller balls do as well. -/
theorem scale (h : IsNecks i G b) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) {b' : ι → Bool → V3 → M}
    (hb' : ∀ j k, ∀ y ∈ ball (0 : V3) 1, b' j k y = b j k (r • y)) :
    IsNecks i (fun j q => G j (r * q.1, q.2)) b' := by
  have hr0 := hr.1
  have hball : ∀ {y : V3}, y ∈ ball (0 : V3) 1 → r • y ∈ ball (0 : V3) 1 := fun {y} hy => by
    rw [mem_ball_zero_iff] at hy ⊢
    rw [norm_smul, Real.norm_of_nonneg hr0.le]
    nlinarith [norm_nonneg y, hr.2]
  have hs : ∀ {s : ℝ}, s ∈ Ioo (-1 : ℝ) 1 → r * s ∈ Ioo (-1 : ℝ) 1 := fun {s} hs =>
    ⟨by nlinarith [hs.1, hr.2], by nlinarith [hs.2, hr.2]⟩
  let A : V3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ V3 :=
    (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (Units.mk0 r hr0.ne')).toDiffeomorph
  let D : (ℝ × S2) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯ (ℝ × S2) :=
    (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (Units.mk0 r hr0.ne')).toDiffeomorph.prodCongr
      (Diffeomorph.refl _ _ _)
  refine
    { isLocalDiffeomorphAt_neck := fun j q hq => (D.isLocalDiffeomorph q).comp _ _
        (h.isLocalDiffeomorphAt_neck j (D q) (hs hq))
      eq_of_neck_eq := fun j j' q q' hq hq' e => ?_
      isLocalDiffeomorphAt_ball := fun j k y hy => ?_
      eq_of_ball_eq := fun j j' k k' y hy y' hy' e => ?_
      isLocalDiffeomorphAt := by rw [middles_scale]; exact h.isLocalDiffeomorphAt
      injOn := by rw [middles_scale]; exact h.injOn
      image := ?_
      apply_neck := fun j s hs' hs0 v => ?_ }
  · obtain ⟨rfl, e'⟩ := h.eq_of_neck_eq j j' _ _ (hs hq) (hs hq') e
    exact ⟨rfl, D.injective e'⟩
  · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq ((A.isLocalDiffeomorph y).comp _ _
      (h.isLocalDiffeomorphAt_ball j k (A y) (hball hy))) ?_
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    exact (hb' j k z hz).symm
  · rw [hb' j k y hy, hb' j' k' y' hy'] at e
    obtain ⟨rfl, rfl, e'⟩ := h.eq_of_ball_eq j j' k k' _ (hball hy) _ (hball hy') e
    exact ⟨rfl, rfl, A.injective e'⟩
  · rw [middles_scale, h.image]
    simp only [centres, hb' _ _ _ (mem_ball_self one_pos), smul_zero]
  · rw [h.apply_neck j _ (hs hs') (mul_ne_zero hr0.ne' hs0), abs_mul, abs_of_pos hr0, hb' _ _ _ ?_,
      smul_smul]
    · simp [hr0]
    · rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one, norm_abs_eq_norm]
      exact abs_lt.2 hs'

variable {N₁ : Type*} [TopologicalSpace N₁] [ChartedSpace V3 N₁] {ι₁ ι₂ : Type*}

/-- The middle spheres of necks over necks are those of the latter and those over the former. -/
theorem notMem_middles_comp {G₁ : ι₁ → ℝ × S2 → N₁} {i₂ : N → N₁} {G₂ : ι₂ → ℝ × S2 → N}
    {b₂ : ι₂ → Bool → V3 → N₁}
    (hd : ∀ j k, ∀ y ∈ ball (0 : V3) 1, ∀ j' (q : ℝ × S2), q.1 ∈ Ioo (-1 : ℝ) 1 →
      b₂ j k y ≠ G₁ j' q) {k₂ : N₁ → N} (hk : ∀ x ∉ centres b₂,
        IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ k₂ x ∧ k₂ x ∉ middles G₂ ∧ i₂ (k₂ x) = x)
    (hk' : ∀ y ∉ middles G₂, i₂ y ∉ centres b₂ ∧ k₂ (i₂ y) = y) (y : N) :
    y ∉ middles (Sum.elim (fun j => k₂ ∘ G₁ j) G₂) ↔ y ∉ middles G₂ ∧ i₂ y ∉ middles G₁ := by
  have hm : middles (Sum.elim (fun j => k₂ ∘ G₁ j) G₂) = k₂ '' middles G₁ ∪ middles G₂ := by
    simp only [middles, iUnion_sum, Sum.elim_inl, Sum.elim_inr, image_comp, image_iUnion]
  rw [hm, mem_union, not_or]
  refine ⟨fun h => ⟨h.2, fun h' => h.1 ⟨_, h', (hk' y h.2).2⟩⟩, fun h => ⟨?_, h.1⟩⟩
  rintro ⟨x, hx, rfl⟩
  obtain ⟨j, ⟨t, w⟩, ⟨rfl, -⟩, rfl⟩ := mem_iUnion.1 hx
  refine h.2 ((hk _ ?_).2.2.symm ▸ hx)
  rintro ⟨p, hp⟩
  exact hd p.1 p.2 0 (mem_ball_self one_pos) j (0, w) (by simp) hp

/-- **Necks over necks are necks**, if the balls of the second ones are disjoint from the first
ones. -/
theorem comp {i₁ : N₁ → M} {G₁ : ι₁ → ℝ × S2 → N₁} {b₁ : ι₁ → Bool → V3 → M}
    (h₁ : IsNecks i₁ G₁ b₁) {i₂ : N → N₁} {G₂ : ι₂ → ℝ × S2 → N} {b₂ : ι₂ → Bool → V3 → N₁}
    (h₂ : IsNecks i₂ G₂ b₂) (hd : ∀ j k, ∀ y ∈ ball (0 : V3) 1, ∀ j' (q : ℝ × S2),
      q.1 ∈ Ioo (-1 : ℝ) 1 → b₂ j k y ≠ G₁ j' q) {k₂ : N₁ → N} (hk : ∀ x ∉ centres b₂,
        IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ k₂ x ∧ k₂ x ∉ middles G₂ ∧ i₂ (k₂ x) = x)
    (hk' : ∀ y ∉ middles G₂, i₂ y ∉ centres b₂ ∧ k₂ (i₂ y) = y) :
    IsNecks (i₁ ∘ i₂) (Sum.elim (fun j => k₂ ∘ G₁ j) G₂)
      (Sum.elim b₁ fun j k => i₁ ∘ b₂ j k) := by
  have h0 : (0 : V3) ∈ ball (0 : V3) 1 := mem_ball_self one_pos
  have hG : ∀ j (q : ℝ × S2), q.1 ∈ Ioo (-1 : ℝ) 1 → G₁ j q ∉ centres b₂ := by
    rintro j q hq ⟨p, hp⟩
    exact hd p.1 p.2 0 h0 j q hq hp
  have hb : ∀ j k, ∀ y ∈ ball (0 : V3) 1, b₂ j k y ∉ middles G₁ := by
    intro j k y hy hm
    obtain ⟨j', ⟨t, w⟩, ⟨rfl, -⟩, e⟩ := mem_iUnion.1 hm
    exact hd j k y hy j' (0, w) (by simp) e.symm
  have hm' := notMem_middles_comp hd hk hk'
  have hsep : ∀ j j' k k', ∀ y ∈ ball (0 : V3) 1, ∀ y' ∈ ball (0 : V3) 1,
      b₁ j k y ≠ i₁ (b₂ j' k' y') := by
    intro j j' k k' y hy y' hy' e
    by_cases hy0 : y = 0
    · have h : i₁ (b₂ j' k' y') ∈ (centres b₁)ᶜ := h₁.image ▸ mem_image_of_mem i₁ (hb j' k' y' hy')
      exact h ⟨(j, k), by rw [← e, hy0]⟩
    · obtain ⟨q, hq, hq0, hqy⟩ := h₁.exists_neck_of_ball (j := j) (k := k) hy hy0
      exact hd j' k' y' hy' j q hq (h₁.injOn (hb j' k' y' hy')
        (fun h => hq0 ((h₁.notMem_middles hq).1 h)) (hqy.trans e).symm)
  refine
    { isLocalDiffeomorphAt_neck := ?_
      eq_of_neck_eq := ?_
      isLocalDiffeomorphAt_ball := ?_
      eq_of_ball_eq := ?_
      isLocalDiffeomorphAt := fun x hx => ?_
      injOn := fun x hx y hy e => ?_
      image := ?_
      apply_neck := ?_ }
  · rintro (j | j) q hq
    · exact (h₁.isLocalDiffeomorphAt_neck j q hq).comp _ _ (hk _ (hG j q hq)).1
    · exact h₂.isLocalDiffeomorphAt_neck j q hq
  · have hne : ∀ j j' (q q' : ℝ × S2), q.1 ∈ Ioo (-1 : ℝ) 1 → q'.1 ∈ Ioo (-1 : ℝ) 1 →
        k₂ (G₁ j q) ≠ G₂ j' q' := by
      intro j j' q q' hq hq' e
      have h' := (hk _ (hG j q hq)).2
      have h0' : q'.1 ≠ 0 := fun h0 => h'.1 (e ▸ (h₂.notMem_middles hq').2 h0)
      have e' := congrArg i₂ e
      rw [h'.2, ← Prod.mk.eta (p := q'), h₂.apply_neck j' _ hq' h0'] at e'
      refine hd j' _ _ ?_ j q hq e'.symm
      rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one, norm_abs_eq_norm]
      exact abs_lt.2 hq'
    rintro (j | j) (j' | j') q q' hq hq' e
    · have e' := congrArg i₂ e
      simp only [Sum.elim_inl, comp_apply, (hk _ (hG j q hq)).2.2, (hk _ (hG j' q' hq')).2.2] at e'
      obtain ⟨rfl, rfl⟩ := h₁.eq_of_neck_eq j j' q q' hq hq' e'
      exact ⟨rfl, rfl⟩
    · exact (hne j j' q q' hq hq' e).elim
    · exact (hne j' j q' q hq' hq e.symm).elim
    · obtain ⟨rfl, rfl⟩ := h₂.eq_of_neck_eq j j' q q' hq hq' e
      exact ⟨rfl, rfl⟩
  · rintro (j | j) k y hy
    · exact h₁.isLocalDiffeomorphAt_ball j k y hy
    · exact (h₂.isLocalDiffeomorphAt_ball j k y hy).comp _ _
        (h₁.isLocalDiffeomorphAt _ (hb j k y hy))
  · rintro (j | j) (j' | j') k k' y hy y' hy' e
    · obtain ⟨rfl, h⟩ := h₁.eq_of_ball_eq j j' k k' y hy y' hy' e
      exact ⟨rfl, h⟩
    · exact (hsep j j' k k' y hy y' hy' e).elim
    · exact (hsep j' j k' k y' hy' y hy e.symm).elim
    · obtain ⟨rfl, h⟩ := h₂.eq_of_ball_eq j j' k k' y hy y' hy'
        (h₁.injOn (hb j k y hy) (hb j' k' y' hy') e)
      exact ⟨rfl, h⟩
  · obtain ⟨h, h'⟩ := (hm' x).1 hx
    exact (h₂.isLocalDiffeomorphAt x h).comp _ _ (h₁.isLocalDiffeomorphAt _ h')
  · obtain ⟨hx₁, hx₂⟩ := (hm' x).1 hx
    obtain ⟨hy₁, hy₂⟩ := (hm' y).1 hy
    exact h₂.injOn hx₁ hy₁ (h₁.injOn hx₂ hy₂ e)
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩ ⟨⟨j | j, k⟩, hj⟩
      · exact (h₁.image ▸ mem_image_of_mem i₁ ((hm' y).1 hy).2 : i₁ (i₂ y) ∈ (centres b₁)ᶜ)
          ⟨(j, k), hj⟩
      · exact (hk' y ((hm' y).1 hy).1).1
          ⟨(j, k), h₁.injOn (hb j k 0 h0) ((hm' y).1 hy).2 hj⟩
    · intro hx
      obtain ⟨z, hz, rfl⟩ : x ∈ i₁ '' (middles G₁)ᶜ :=
        h₁.image ▸ fun ⟨p, hp⟩ => hx ⟨(Sum.inl p.1, p.2), hp⟩
      have hz' : z ∉ centres b₂ := fun ⟨p, hp⟩ => hx ⟨(Sum.inr p.1, p.2), congrArg i₁ hp⟩
      exact ⟨k₂ z, (hm' _).2 ⟨(hk z hz').2.1, (hk z hz').2.2.symm ▸ hz⟩,
        congrArg i₁ (hk z hz').2.2⟩
  · rintro (j | j) s hs hs0 v
    · exact (congrArg i₁ (hk _ (hG j _ hs)).2.2).trans (h₁.apply_neck j s hs hs0 v)
    · exact congrArg i₁ (h₂.apply_neck j s hs hs0 v)

/-- **Necks in a manifold with some of them**: if `N` is `M` completed by necks and `N₁` is `M`
completed by some of these, then `N` is `N₁` completed by the others. -/
theorem exists_split [Finite ι₁] [T2Space N] {G : ι₁ ⊕ ι₂ → ℝ × S2 → N}
    {b : ι₁ ⊕ ι₂ → Bool → V3 → M} (h : IsNecks i G b) {i₁ : N₁ → M} {G₁ : ι₁ → ℝ × S2 → N₁}
    (h₁ : IsNecks i₁ G₁ fun j => b (.inl j)) {k₁ : M → N₁}
    (hk : ∀ x ∉ centres fun j => b (.inl j : ι₁ ⊕ ι₂), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ k₁ x ∧
      k₁ x ∉ middles G₁ ∧ i₁ (k₁ x) = x)
    (hk' : ∀ y ∉ middles G₁, i₁ y ∉ (centres fun j => b (.inl j : ι₁ ⊕ ι₂)) ∧ k₁ (i₁ y) = y) :
    ∃ i₂ : N → N₁, IsNecks i₂ (fun j => G (.inr j)) (fun j k => k₁ ∘ b (.inr j) k) ∧
      (∀ y ∉ middles G, i₂ y = k₁ (i y)) ∧
      ∀ j (q : ℝ × S2), q.1 ∈ Ioo (-1 : ℝ) 1 → i₂ (G (.inl j) q) = G₁ j q := by
  classical
  have h0 : (0 : V3) ∈ ball (0 : V3) 1 := mem_ball_self one_pos
  have hm : middles G = (middles fun j => G (.inl j)) ∪ middles fun j => G (.inr j) := by
    simp only [middles, iUnion_sum]
  have hmc : IsClosed (middles fun j => G (.inl j : ι₁ ⊕ ι₂)) :=
    isClosed_middles_of_continuousAt fun j v =>
      (h.isLocalDiffeomorphAt_neck _ (0, v) (by simp)).contMDiffAt.continuousAt
  let P : N → ι₁ × (ℝ × S2) → Prop := fun y p => p.2.1 ∈ Ioo (-1 : ℝ) 1 ∧ G (.inl p.1) p.2 = y
  let i₂ : N → N₁ := fun y => if hy : ∃ p, P y p then G₁ hy.choose.1 hy.choose.2 else k₁ (i y)
  have hn : ∀ j (q : ℝ × S2), q.1 ∈ Ioo (-1 : ℝ) 1 → i₂ (G (.inl j) q) = G₁ j q := by
    intro j q hq
    have hy : ∃ p, P (G (.inl j) q) p := ⟨(j, q), hq, rfl⟩
    obtain ⟨e₁, e₂⟩ := h.eq_of_neck_eq _ _ _ _ hy.choose_spec.1 hq hy.choose_spec.2
    rw [show i₂ (G (.inl j) q) = _ from dif_pos hy, e₂, Sum.inl_injective e₁]
  have ho : ∀ y ∉ middles fun j => G (.inl j : ι₁ ⊕ ι₂), i₂ y = k₁ (i y) := by
    intro y hy
    by_cases hp : ∃ p, P y p
    · obtain ⟨⟨j, s, v⟩, hs, rfl⟩ := hp
      have hs0 : s ≠ 0 := by
        rintro rfl
        exact hy mem_middles
      rw [hn j (s, v) hs, h.apply_neck _ s hs hs0 v, ← h₁.apply_neck j s hs hs0 v,
        (hk' _ fun h' => hs0 ((h₁.notMem_middles hs).1 h')).2]
    · exact dif_neg hp
  have hc : ∀ y ∉ middles G, i y ∉ centres fun j => b (.inl j : ι₁ ⊕ ι₂) := fun y hy ⟨p, hp⟩ =>
    (h.image ▸ mem_image_of_mem i hy : i y ∈ (centres b)ᶜ) ⟨(.inl p.1, p.2), hp⟩
  have hb : ∀ j k, ∀ y ∈ ball (0 : V3) 1,
      b (.inr j) k y ∉ centres fun j => b (.inl j : ι₁ ⊕ ι₂) := by
    rintro j k y hy ⟨p, hp⟩
    exact Sum.inl_ne_inr (h.eq_of_ball_eq _ _ _ _ 0 h0 y hy hp).1
  have hm' : ∀ y, y ∉ (middles fun j => G (.inl j : ι₁ ⊕ ι₂)) →
      y ∉ (middles fun j => G (.inr j : ι₁ ⊕ ι₂)) → y ∉ middles G := fun y hy hy' h' =>
    (hm.le h').elim hy hy'
  refine ⟨i₂,
    { isLocalDiffeomorphAt_neck := fun j => h.isLocalDiffeomorphAt_neck _
      eq_of_neck_eq := fun j j' q q' hq hq' e => ?_
      isLocalDiffeomorphAt_ball := fun j k y hy =>
        (h.isLocalDiffeomorphAt_ball _ k y hy).comp _ _ (hk _ (hb j k y hy)).1
      eq_of_ball_eq := fun j j' k k' y hy y' hy' e => ?_
      isLocalDiffeomorphAt := fun x hx => ?_
      injOn := fun x hx y hy e => ?_
      image := ?_
      apply_neck := fun j s hs hs0 v => ?_ }, fun y hy => ho y fun h' => hy (hm ▸ Or.inl h'), hn⟩
  · obtain ⟨e₁, e₂⟩ := h.eq_of_neck_eq _ _ q q' hq hq' e
    exact ⟨Sum.inr_injective e₁, e₂⟩
  · have e' := congrArg i₁ e
    rw [comp_apply, comp_apply, (hk _ (hb j k y hy)).2.2, (hk _ (hb j' k' y' hy')).2.2] at e'
    obtain ⟨e₁, e₂⟩ := h.eq_of_ball_eq _ _ k k' y hy y' hy' e'
    exact ⟨Sum.inr_injective e₁, e₂⟩
  · by_cases hx' : x ∈ middles fun j => G (.inl j : ι₁ ⊕ ι₂)
    · obtain ⟨j, ⟨t, w⟩, ⟨rfl, -⟩, rfl⟩ := mem_iUnion.1 hx'
      refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (j' := G₁ j)
        (h.isLocalDiffeomorphAt_neck _ (0, w) (by simp))
        (h₁.isLocalDiffeomorphAt_neck j (0, w) (by simp)) ?_
      filter_upwards [prod_mem_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos) univ_mem]
        with q hq
      exact hn j q hq.1
    · have hx'' := hm' x hx' hx
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((h.isLocalDiffeomorphAt x hx'').comp _ _ (hk _ (hc x hx'')).1) ?_
      filter_upwards [hmc.isOpen_compl.mem_nhds hx'] with z hz
      exact (ho z hz).symm
  · by_cases hx' : x ∈ middles fun j => G (.inl j : ι₁ ⊕ ι₂)
    · obtain ⟨j, ⟨t, w⟩, ⟨rfl, -⟩, rfl⟩ := mem_iUnion.1 hx'
      by_cases hy' : y ∈ middles fun j => G (.inl j : ι₁ ⊕ ι₂)
      · obtain ⟨j', ⟨t, w'⟩, ⟨rfl, -⟩, rfl⟩ := mem_iUnion.1 hy'
        rw [hn j (0, w) (by simp), hn j' (0, w') (by simp)] at e
        obtain ⟨rfl, e'⟩ := h₁.eq_of_neck_eq j j' (0, w) (0, w') (by simp) (by simp) e
        rw [e']
      · rw [hn j (0, w) (by simp), ho y hy'] at e
        exact ((hk _ (hc y (hm' y hy' hy))).2.1 (e ▸ mem_middles)).elim
    · by_cases hy' : y ∈ middles fun j => G (.inl j : ι₁ ⊕ ι₂)
      · obtain ⟨j', ⟨t, w'⟩, ⟨rfl, -⟩, rfl⟩ := mem_iUnion.1 hy'
        rw [hn j' (0, w') (by simp), ho x hx'] at e
        exact ((hk _ (hc x (hm' x hx' hx))).2.1 (e ▸ mem_middles)).elim
      · rw [ho x hx', ho y hy'] at e
        have e' := congrArg i₁ e
        rw [(hk _ (hc x (hm' x hx' hx))).2.2, (hk _ (hc y (hm' y hy' hy))).2.2] at e'
        exact h.injOn (hm' x hx' hx) (hm' y hy' hy) e'
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩ ⟨⟨j, k⟩, hj⟩
      replace hj : k₁ (b (.inr j) k 0) = i₂ y := hj
      by_cases hy' : y ∈ middles fun j => G (.inl j : ι₁ ⊕ ι₂)
      · obtain ⟨j', ⟨t, w'⟩, ⟨rfl, -⟩, rfl⟩ := mem_iUnion.1 hy'
        rw [hn j' (0, w') (by simp)] at hj
        exact (hk _ (hb j k 0 h0)).2.1 (hj ▸ mem_middles)
      · rw [ho y hy'] at hj
        have e' := congrArg i₁ hj
        rw [(hk _ (hc y (hm' y hy' hy))).2.2, (hk _ (hb j k 0 h0)).2.2] at e'
        exact (h.image ▸ mem_image_of_mem i (hm' y hy' hy) : i y ∈ (centres b)ᶜ)
          ⟨(.inr j, k), e'⟩
    · intro hx
      by_cases hx' : x ∈ middles G₁
      · obtain ⟨j, ⟨t, w⟩, ⟨rfl, -⟩, rfl⟩ := mem_iUnion.1 hx'
        refine ⟨G (.inl j) (0, w), fun h' => ?_, hn j (0, w) (by simp)⟩
        obtain ⟨j', ⟨t, w'⟩, ⟨rfl, -⟩, e⟩ := mem_iUnion.1 h'
        exact Sum.inr_ne_inl (h.eq_of_neck_eq _ _ (0, w') (0, w) (by simp) (by simp) e).1
      · obtain ⟨y, hy, hyx⟩ : i₁ x ∈ i '' (middles G)ᶜ := by
          rw [h.image]
          rintro ⟨⟨j | j, k⟩, hj⟩
          · exact (hk' x hx').1 ⟨(j, k), hj⟩
          · refine hx ⟨(j, k), ?_⟩
            rw [← (hk' x hx').2, ← hj]
            rfl
        refine ⟨y, fun h' => hy (hm.ge (Or.inr h')), ?_⟩
        rw [ho y fun h' => hy (hm.ge (Or.inl h')), hyx, (hk' x hx').2]
  · have hg : G (.inr j) (s, v) ∉ middles fun j => G (.inl j : ι₁ ⊕ ι₂) := fun h' =>
      hs0 ((h.notMem_middles hs).1 (hm.ge (Or.inl h')))
    rw [ho _ hg, h.apply_neck _ s hs hs0 v]
    rfl

end IsNecks

end FurtherNotions.KnotFloer
