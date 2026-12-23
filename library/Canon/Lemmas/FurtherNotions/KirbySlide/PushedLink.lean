/-
The framed link in which a strip has been pushed over a ring.
-/
import Canon.Lemmas.FurtherNotions.KirbySlide.Push

/-!
# The pushed link

The set that arises from a framed link when a strip is lifted over a ring is again a framed link,
and the bands of the old link are moved to bands of the new one.

## Main results

* `FurtherNotions.RelativeHandlebody.IsSite.injOn_move`: the motion is injective on parts of the link.
* `FurtherNotions.RelativeHandlebody.IsSite.image_move`: the set after the motion.
* `FurtherNotions.RelativeHandlebody.IsSite.exists_pushed_bands`: its bands.
-/

open Set Function Filter Metric Topology Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {e : ℂ → M}
  {U : Set ℂ} {R L : Set M}

namespace IsSite

variable (h : IsSite I e U R L)

include h

/-- The motion is injective on each part of the link where the lifted points stay in the domain of
the embedding and do not hit the ring. -/
theorem injOn_move {u : ℝ → ℝ} (hu : Monotone u) (hu₀ : ∀ y, 0 ≤ u y) (hu₁ : ∀ y, u y ≤ 1)
    {S : Set M} (hS : S ⊆ L) (hU : ∀ z ∈ block, e z ∈ S → push u z ∈ U)
    (hring : ∀ z ∈ block, e (push u z) ∈ S → push u z ∉ ring 0 1) : InjOn (move e (push u)) S := by
  have hi : InjOn e block := h.injOn.mono (block_subset_region.trans h.subset)
  have key : ∀ z ∈ block, e z ∈ S → ∀ y ∈ S, y ∉ e '' block → e (push u z) ≠ y := by
    rintro z hz hzS _ hy hyb rfl
    have h1 := (h.mem_of_apply_mem (hU z hz hzS) (push_mem_ball hz (hu₀ _) (hu₁ _))
      (hS hy)).resolve_left (hring z hz hy)
    exact hyb (mem_image_of_mem e ⟨hz.1, h1⟩)
  intro x hx y hy hxy
  by_cases hxb : x ∈ e '' block <;> by_cases hyb : y ∈ e '' block
  · obtain ⟨z, hz, rfl⟩ := hxb
    obtain ⟨w, hw, rfl⟩ := hyb
    rw [move_apply hi hz, move_apply hi hw] at hxy
    rw [injective_push hu (h.injOn (hU z hz hx) (hU w hw hy) hxy)]
  · obtain ⟨z, hz, rfl⟩ := hxb
    rw [move_apply hi hz, move_of_notMem hyb] at hxy
    exact absurd hxy (key z hz hx y hy hyb)
  · obtain ⟨w, hw, rfl⟩ := hyb
    rw [move_apply hi hw, move_of_notMem hxb] at hxy
    exact absurd hxy.symm (key w hw hy x hx hxb)
  · rwa [move_of_notMem hxb, move_of_notMem hyb] at hxy

/-- The lifted strip stays in the region of the site. -/
theorem push_one_mem {z : ℂ} (hz : z ∈ block) : push 1 z ∈ U :=
  h.subset ⟨ball_subset_closedBall (push_mem_ball hz zero_le_one le_rfl), fun h1 => by
    have h2 := two_lt_norm_push hz (u := 1) rfl
    rw [mem_ball_zero_iff] at h1
    linarith⟩

/-- The set that arises from the link when the strip is lifted. -/
theorem image_move : move e (push 1) '' L = R ∪ e '' ((closedBall 0 7 \ ball 0 1) ∩
    (ring 0 1 ∪ {z | |z.im + 4 - lift z.re| ≤ 1 / 2})) := by
  have hi : InjOn e block := h.injOn.mono (block_subset_region.trans h.subset)
  have hRb : ∀ x ∈ R, x ∉ e '' block := by
    rintro _ hx ⟨z, hz, rfl⟩
    exact disjoint_left.1 h.disjoint hx
      ⟨z, ⟨h.subset (block_subset_region hz), block_subset hz⟩, rfl⟩
  have hout : ∀ z ∈ closedBall (0 : ℂ) 7 \ ball 0 1, z ∉ block → e z ∉ e '' block := by
    rintro z hz hzb ⟨w, hw, hwz⟩
    exact hzb (h.injOn (h.subset (block_subset_region hw)) (h.subset hz) hwz ▸ hw)
  have hring : ∀ z ∈ ring 0 1, z ∉ block := fun z hz hzb =>
    disjoint_left.1 disjoint_ring_lane hz hzb.2
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    rw [h.eq] at hx
    rcases hx with hx | ⟨z, ⟨hz, hz' | hz'⟩, rfl⟩
    · rw [move_of_notMem (hRb x hx)]
      exact Or.inl hx
    · rw [move_of_notMem (hout z hz (hring z hz'))]
      exact Or.inr ⟨z, ⟨hz, Or.inl hz'⟩, rfl⟩
    · by_cases hb : |z.re| ≤ 5
      · have hzb : z ∈ block := ⟨hb, hz'⟩
        rw [move_apply hi hzb]
        have hp := push_mem_ball hzb (u := 1) zero_le_one le_rfl
        have hn := two_lt_norm_push hzb (u := 1) rfl
        refine Or.inr ⟨push 1 z, ⟨⟨ball_subset_closedBall hp, fun h1 => ?_⟩, Or.inr ?_⟩, rfl⟩
        · rw [mem_ball_zero_iff] at h1
          linarith
        · show |z.im + lift z.re * 1 + 4 - lift z.re| ≤ 1 / 2
          rw [show z.im + lift z.re * 1 + 4 - lift z.re = z.im + 4 by ring]
          exact hz'
      · rw [move_of_notMem (hout z hz fun hzb => hb hzb.1)]
        refine Or.inr ⟨z, ⟨hz, Or.inr ?_⟩, rfl⟩
        show |z.im + 4 - lift z.re| ≤ 1 / 2
        rw [lift_of_le_abs (by linarith), sub_zero]
        exact hz'
  · rintro _ (hx | ⟨z, ⟨hz, hz' | hz'⟩, rfl⟩)
    · exact ⟨_, h.eq ▸ Or.inl hx, move_of_notMem (hRb _ hx)⟩
    · exact ⟨e z, h.eq ▸ Or.inr ⟨z, ⟨hz, Or.inl hz'⟩, rfl⟩,
        move_of_notMem (hout z hz (hring z hz'))⟩
    · by_cases hb : |z.re| ≤ 5
      · have hwb : (⟨z.re, z.im - lift z.re⟩ : ℂ) ∈ block := ⟨hb, by
          show |z.im - lift z.re + 4| ≤ 1 / 2
          rw [show z.im - lift z.re + 4 = z.im + 4 - lift z.re by ring]
          exact hz'⟩
        refine ⟨e ⟨z.re, z.im - lift z.re⟩, h.eq ▸ Or.inr
          ⟨_, ⟨block_subset_region hwb, Or.inr hwb.2⟩, rfl⟩, ?_⟩
        rw [move_apply hi hwb]
        congr 1
        exact Complex.ext rfl (show z.im - lift z.re + lift z.re * 1 = z.im by ring)
      · have h1 : |z.im + 4 - lift z.re| ≤ 1 / 2 := hz'
        rw [lift_of_le_abs (by linarith), sub_zero] at h1
        exact ⟨e z, h.eq ▸ Or.inr ⟨z, ⟨hz, Or.inr h1⟩, rfl⟩,
          move_of_notMem (hout z hz fun hzb => hb hzb.1)⟩

/-- **The pushed link** has the moved bands. -/
theorem exists_pushed_bands [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M] {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (hL : L = bandSet b) :
    ∃ b' : Fin n → ℝ × ℝ → M, IsBandFamily I b' ∧
      (∀ k s t, |t| ≤ 1 → b' k (s, t) = move e (push 1) (b k (s, t))) ∧
      bandSet b' = R ∪ e '' ((closedBall 0 7 \ ball 0 1) ∩
        (ring 0 1 ∪ {z | |z.im + 4 - lift z.re| ≤ 1 / 2})) := by
  have hbL : ∀ k s t, |t| ≤ 1 → b k (s, t) ∈ L := fun k s t ht => hL ▸ ⟨k, s, t, ht, rfl⟩
  have hm : Monotone (1 : ℝ → ℝ) := monotone_const
  have hinj : InjOn (move e (push 1)) L := h.injOn_move hm (fun _ => zero_le_one) (fun _ => le_rfl)
    subset_rfl (fun z hz _ => h.push_one_mem hz) fun z hz _ h1 => by
      have h2 := two_lt_norm_push hz (u := 1) rfl
      have h3 := h1.1
      rw [mem_closedBall_zero_iff] at h3
      linarith
  have hloc : ∀ k s t, |t| ≤ 1 → ∃ O ∈ 𝓝 ((s, t) : ℝ × ℝ), ∃ G : ℝ × ℝ → M,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ G O ∧ (∀ q ∈ O, |q.2| ≤ 1 → move e (push 1) (b k q) = G q) ∧
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I G (s, t)) := fun k s t ht => by
    obtain ⟨O, hO, G, hG, hOG, hGd⟩ := h.exists_local_move (contDiff_push contDiff_const)
      (injective_fderiv_push contDiff_const hm) (fun z hz => push_of_le_abs hz) isOpen_univ
      (mem_univ (s, t)) (s := univ ×ˢ Icc (-1 : ℝ) 1) ⟨mem_univ _, abs_le.1 ht⟩
      (hb.1 k).contMDiffOn (hb.2.2.1 k s t ht)
      ((uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (by norm_num))) _ ⟨mem_univ _, abs_le.1 ht⟩)
      (fun q hq => hbL k q.1 q.2 (abs_le.2 hq.2)) fun z hz _ => h.push_one_mem hz
    exact ⟨O, hO, G, hG, fun q hq hq1 => hOG q ⟨hq, mem_univ _, abs_le.1 hq1⟩, hGd⟩
  obtain ⟨b', hb', hbb'⟩ := exists_isBandFamily_of_local_strip (I := I)
    (fun k q => move e (push 1) (b k q)) (fun k s t _ => by rw [hb.2.1])
    (fun k s t _ => BoundarylessManifold.isInteriorPoint) hloc
    fun k l s t s' t' ht ht' hst => hb.2.2.2.1 k l s t s' t' ht ht'
      (hinj (hbL k s t ht) (hbL l s' t' ht') hst)
  refine ⟨b', hb', hbb', ?_⟩
  rw [← h.image_move, hL]
  ext x
  constructor
  · rintro ⟨k, s, t, ht, rfl⟩
    exact ⟨b k (s, t), ⟨k, s, t, ht, rfl⟩, (hbb' k s t ht).symm⟩
  · rintro ⟨_, ⟨k, s, t, ht, rfl⟩, rfl⟩
    exact ⟨k, s, t, ht, hbb' k s t ht⟩

end IsSite

end FurtherNotions.RelativeHandlebody

end
