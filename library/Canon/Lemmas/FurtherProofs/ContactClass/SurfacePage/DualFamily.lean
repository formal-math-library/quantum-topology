/-
Disjoint circles that cross loops on a surface once each, beside thin ribbons about the loops.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SurfacePage.ThinRibbon
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.CircleArcs

/-!
# Circles that cross loops once

Disjoint circles that do not disconnect a closed surface cross some loops at a point only once each,
at the middles of the loops.  Then the circles and the loops together do not disconnect the surface,
and a thin ribbon about the loops meets each of the circles in a short arc at most.

## Main definitions

* `FurtherProofs.ContactClass.IsDualFamily g T j m a`: the circles `a` cross the loops `g` once.

## Main results

* `FurtherProofs.ContactClass.IsDualFamily.isPreconnected_compl_union`: the complement.
* `FurtherProofs.ContactClass.IsDualFamily.eventually_inter_eq`: the arcs in a thin ribbon.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {κ ι : Type*}

/-- The disjoint circles `a i`, which do not disconnect the surface, cross the loops `g k` at their
middles only: there the circle `a (j k)` is the line of slope `m k` in the strip `T k`. -/
structure IsDualFamily (g : κ → ℝ → S) (T : κ → ℝ × ℝ → S) (j : κ → ι) (m : κ → ℝ)
    (a : ι → Circle → S) : Prop where
  isSmoothEmbedding : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i)
  disjoint : Pairwise fun i i' => Disjoint (range (a i)) (range (a i'))
  isPreconnected_compl : IsPreconnected (⋃ i, range (a i))ᶜ
  injective : Injective j
  mem_iff : ∀ i k, ∀ u ∈ Icc (0 : ℝ) 1, g k u ∈ range (a i) ↔ i = j k ∧ u = 1 / 2
  eventually_mem_iff : ∀ k, ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)),
    T k p ∈ range (a (j k)) ↔ p.2 = m k * (p.1 - 1 / 2)

variable {g : κ → ℝ → S} {w : S} {χ : ℂ → S} {r : κ × Bool → ℂ} {T : κ → ℝ × ℝ → S} {j : κ → ι}
  {m : κ → ℝ} {a : ι → Circle → S} {V : Set S} {ε ρ : ℝ} {f : S → ℝ}

namespace IsDualFamily

variable [Finite ι] (ha : IsDualFamily g T j m a)
include ha

/-- **Circles leave thin ribbons.** -/
theorem eventually_not_subset (hf : IsSurfaceRibbon (E := ℂ) T (⋃ k, g k '' Icc 0 1) V ε ρ f) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, ¬range (a i) ⊆ {x ∈ V | f x ≤ t} := by
  refine eventually_all.2 fun i => ?_
  obtain ⟨x, hx, hxΓ⟩ : ∃ x ∈ range (a i), x ∉ ⋃ k, g k '' Icc 0 1 := by
    by_contra! h1
    obtain ⟨k, u, hu, hk⟩ := mem_iUnion.1 (h1 _ (mem_range_self 1))
    obtain ⟨l, v, hv, hl⟩ := mem_iUnion.1 (h1 _ (mem_range_self (-1)))
    obtain ⟨h2, rfl⟩ := (ha.mem_iff i k u hu).1 (hk ▸ mem_range_self 1)
    obtain ⟨h3, rfl⟩ := (ha.mem_iff i l v hv).1 (hl ▸ mem_range_self (-1))
    obtain rfl := ha.injective (h2.symm.trans h3)
    have h4 := (ha.isSmoothEmbedding i).isEmbedding.injective (hk.symm.trans hl)
    have h5 := congrArg ((↑) : Circle → ℂ) h4
    norm_num at h5
  by_cases hxV : x ∈ V
  · filter_upwards [Ioo_mem_nhdsGT ((hf.nonneg x).lt_of_ne fun h1 =>
      hxΓ ((hf.eq_zero_iff x hxV).1 h1.symm))] with t ht h1
    exact (h1 hx).2.not_gt ht.2
  · exact Eventually.of_forall fun t h1 => hxV (h1 hx).1

variable [RiemannSurface S] (h : IsLoopSystem (E := ℂ) g w χ r T)
include h

/-- Near the middle of a loop there is only its circle. -/
theorem eventually_notMem (k : κ) : ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)),
    ∀ i, i ≠ j k → T k p ∉ range (a i) := by
  refine eventually_all.2 fun i => ?_
  by_cases hi : i = j k
  · exact Eventually.of_forall fun p h1 => absurd hi h1
  have hc : IsClosed (range (a i)) :=
    (isCompact_range (ha.isSmoothEmbedding i).contMDiff.continuous).isClosed
  have hk : T k (1 / 2, 0) ∉ range (a i) := fun h1 => hi (by
    rw [← h.apply_half] at h1
    exact ((ha.mem_iff i k (1 / 2) (by norm_num)).1 h1).1)
  filter_upwards [(h.isLocalDiffeomorphAt_strip k).contMDiffAt.continuousAt.eventually
    (hc.isOpen_compl.mem_nhds hk)] with p hp _ using hp

/-- The union of the circles crosses the loops at their middles only. -/
theorem isLoopCut : IsLoopCut g T m (⋃ i, range (a i)) := by
  refine ⟨isClosed_iUnion_of_finite fun i =>
    (isCompact_range (ha.isSmoothEmbedding i).contMDiff.continuous).isClosed, fun k u hu hk => ?_,
    fun k => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hk
    exact ((ha.mem_iff i k u hu).1 hi).2
  · filter_upwards [ha.eventually_mem_iff k, ha.eventually_notMem h k] with p h1 h2
    rw [← h1, mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ => by_contra fun h3 => h2 i (fun h4 => h3 (h4 ▸ hi)) hi, fun h3 => ⟨_, h3⟩⟩

/-- **The complement of the circles and the loops is connected.** -/
theorem isPreconnected_compl_union [CompactSpace S] [Finite κ] :
    IsPreconnected ((⋃ i, range (a i)) ∪ ⋃ k, g k '' Icc 0 1)ᶜ := by
  refine h.isPreconnected_compl (ha.isLoopCut h) ha.isPreconnected_compl
    (dense_compl_circles ha.isSmoothEmbedding ha.disjoint) fun k => ⟨a (j k),
    ha.isSmoothEmbedding _, fun l => ?_, subset_iUnion (fun i => range (a i)) _, ?_⟩
  · rw [ha.mem_iff _ l _ (by norm_num), and_iff_left rfl, ha.injective.eq_iff, eq_comm]
  · have h1 : (⋃ i, range (a i)) \ range (a (j k)) = ⋃ i : {i // i ≠ j k}, range (a i) := by
      ext x
      simp only [Set.mem_sdiff, mem_iUnion, Subtype.exists, exists_prop]
      exact ⟨fun ⟨⟨i, hi⟩, h2⟩ => ⟨i, fun h3 => h2 (h3 ▸ hi), hi⟩, fun ⟨i, hi, h2⟩ =>
        ⟨⟨i, h2⟩, fun h3 => disjoint_left.1 (ha.disjoint hi) h2 h3⟩⟩
    rw [h1]
    exact isClosed_iUnion_of_finite fun i =>
      (isCompact_range (ha.isSmoothEmbedding _).contMDiff.continuous).isClosed

/-- **The arcs of the circles in a thin ribbon.** -/
theorem eventually_inter_eq [Finite κ]
    (hf : IsSurfaceRibbon (E := ℂ) T (⋃ k, g k '' Icc 0 1) V ε ρ f) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (∀ k, range (a (j k)) ∩ {x ∈ V | f x ≤ t} =
      (fun s => T k (1 / 2 + s, m k * s)) '' Icc (-t) t) ∧
    ∀ i ∉ range j, Disjoint (range (a i)) {x ∈ V | f x ≤ t} := by
  obtain ⟨φ, r, hφ, hφT, hφB⟩ := h.exists_isCrossing hf hρ hε (ha.isLoopCut h)
  have key : ∀ k, ∀ᶠ s in 𝓝 (0 : ℝ), T k (1 / 2 + s, m k * s) ∈ range (a (j k)) ∧
      T k (1 / 2 + s, m k * s) ∈ V ∧ f (T k (1 / 2 + s, m k * s)) = |s| := fun k => by
    have h1 : Tendsto (fun s : ℝ => (1 / 2 + s, m k * s)) (𝓝 0) (𝓝 (1 / 2, 0)) :=
      (by fun_prop : Continuous fun s : ℝ => (1 / 2 + s, m k * s)).tendsto' _ _ (by simp)
    filter_upwards [h1.eventually (ha.eventually_mem_iff k), h1.eventually (prod_mem_nhds
      (Icc_mem_nhds (show 1 / 2 - ρ < 1 / 2 by linarith) (show 1 / 2 < 1 / 2 + ρ by linarith))
      (Icc_mem_nhds (neg_lt_zero.2 hρ) hρ))] with s h2 h3
    have h4 := hf.apply_square k _ h3
    exact ⟨h2.2 (by simp), h4.1, by simpa using h4.2⟩
  obtain ⟨δ, hδ, hδk⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 key)
  filter_upwards [hφB, Ioo_mem_nhdsGT hδ] with t h1 ht
  have hs : ∀ s ∈ Icc (-t) t, dist s 0 < δ := fun s hs => by
    rw [Real.dist_0_eq_abs]
    exact (abs_le.2 hs).trans_lt ht.2
  have h2 : ∀ i, ∀ x ∈ range (a i), x ∈ V → f x ≤ t → ∃ k, i = j k ∧
      x ∈ (fun s => T k (1 / 2 + s, m k * s)) '' Icc (-t) t := by
    intro i x hx hxV hxt
    obtain ⟨k, p, hp, rfl⟩ := h1 x ⟨hxV, mem_iUnion.2 ⟨i, hx⟩⟩ hxt
    have h3 := (hφ.mem_iff k p hp).1 (mem_iUnion.2 ⟨i, hx⟩)
    rw [(hφ.apply_square k p hp).2] at hxt
    have h4 : φ k p = T k (1 / 2 + (p.1 - 1 / 2), m k * (p.1 - 1 / 2)) := by
      rw [hφT k p hp, h3]
      congr 2 <;> ring
    have h5 : p.1 - 1 / 2 ∈ Icc (-t) t := abs_le.1 hxt
    refine ⟨k, ?_, _, h5, h4.symm⟩
    by_contra h6
    exact disjoint_left.1 (ha.disjoint h6) hx (h4 ▸ (hδk (hs _ h5) k).1)
  refine ⟨fun k => Subset.antisymm (fun x hx => ?_) ?_, fun i hi =>
    disjoint_left.2 fun x hx hxt => ?_⟩
  · obtain ⟨l, hl, hlx⟩ := h2 _ x hx.1 hx.2.1 hx.2.2
    rwa [ha.injective hl]
  · rintro _ ⟨s, hst, rfl⟩
    obtain ⟨h3, h4, h5⟩ := hδk (hs s hst) k
    exact ⟨h3, h4, h5.trans_le (abs_le.2 hst)⟩
  · obtain ⟨k, hk, -⟩ := h2 i x hx hxt.1 hxt.2
    exact hi ⟨k, hk.symm⟩

end IsDualFamily

end FurtherProofs.ContactClass
