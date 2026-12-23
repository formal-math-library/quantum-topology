/-
Saddle connections of the flat structures of the proofs and of the official ones.
-/
import Canon.Lemmas.Links2.HalfTranslation.Segments
import Canon.Lemmas.Links2.Proofs.FlatCover.Cusps
import Canon.Lemmas.Links2.Proofs.FlatCover.Segments

/-!
# Saddle connections of flat covers

In the proofs a saddle connection is a horizontal segment on the universal covering that starts and
ends along edges of quarter discs. Officially it converges at both ends to special points of the
closed surface below.

## Main results

* `Published2.Links.FlatCover.noSaddle_iff`: there is no saddle connection.
-/

open Complex Filter Set Topology
open Published2.HalfTranslation Published2.Links.HalfTranslation
open scoped Real

namespace Published2.Links.FlatCover

variable {G X S Sbar : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [TopologicalSpace S]
  [TopologicalSpace Sbar] {D : Surface.FlatCover G X} {p : X → S} {ι : S → Sbar} {g n : ℕ}

/-- A horizontal segment that starts at a special point starts along the edge of a quarter. -/
theorem exists_quarter_of_tendsto [T2Space X] [T2Space Sbar] (hp : IsQuotientCoveringMap p G)
    (hι : IsOpenEmbedding ι) {γ : ℝ → X} {L : ℝ} (hL : 0 < L)
    (hγ : (toFlatStructure D).IsHorizontal (Ioo 0 L) γ) {y : Sbar}
    (hy : y ∈ specialPoints (ι ∘ p) (singular D))
    (hlim : Tendsto (fun t => ι (p (γ t))) (𝓝[>] 0) (𝓝 y)) :
    ∃ q k, ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t = D.quarter q k t := by
  have h1 : (toFlatStructure D).IsHorizontal (Ico 0 (L / 2)) fun t => γ (L / 2 - t) := by
    simpa [← sub_eq_neg_add] using isHorizontal_comp hγ (-1) (L / 2) (J := Ico 0 (L / 2))
      fun t ht => by simpa using ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rcases Surface.FlatCover.IsHSeg.extends_or_germ (half_pos hL) ((isHSeg_iff D).2 h1) with
    ⟨T, hT, g, hg, heq⟩ | ⟨q, k, h⟩
  · -- otherwise it would extend through a regular point
    exfalso
    have hmem : L / 2 ∈ Ico 0 T := ⟨(half_pos hL).le, hT⟩
    obtain ⟨e, he, _, _, hev⟩ := (isHSeg_iff D).1 hg _ hmem
    have hreg : ∀ q, D.point q ≠ some (g (L / 2)) := fun q hq =>
      D.notMem_source q _ hq e he (hev.self_of_nhdsWithin hmem).1
    have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), L / 2 - t ∈ Ico 0 (L / 2) := by
      filter_upwards [Ioo_mem_nhdsGT (half_pos hL)] with t ht using
        ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h2 : Tendsto (fun t => L / 2 - t) (𝓝[>] 0) (𝓝[Ico 0 T] (L / 2)) :=
      tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left
        nhdsWithin_le_nhds, hsmall.mono fun t ht => ⟨ht.1, ht.2.trans hT⟩⟩
    have h3 : Tendsto γ (𝓝[>] 0) (𝓝 (g (L / 2))) :=
      ((hg.continuousOn _ hmem).tendsto.comp h2).congr' (hsmall.mono fun t ht => by
        simpa using heq ht)
    obtain rfl := tendsto_nhds_unique hlim
      (((hι.continuous.comp hp.continuous).tendsto _).comp h3)
    rcases hy with ⟨x, ⟨q, hq⟩, hx⟩ | hy
    · obtain ⟨δ, rfl⟩ := hp.apply_eq_iff_mem_orbit.1 (hι.injective hx)
      exact Surface.FlatCover.point_ne_smul hreg δ q hq
    · exact hy ⟨_, rfl⟩
  · exact ⟨q, k, by simpa using h⟩

/-- The edge of a quarter starts at a special point. -/
theorem exists_tendsto_of_quarter [T2Space X] (hp : IsQuotientCoveringMap p G)
    (hS : Surface.IsPuncturedSurface ι g n) {γ : ℝ → X} {q : D.Special} {k : ℤ}
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t = D.quarter q k t) :
    ∃ y ∈ specialPoints (ι ∘ p) (singular D), Tendsto (fun t => ι (p (γ t))) (𝓝[>] 0) (𝓝 y) := by
  obtain ⟨hT, hι, hfin, -⟩ := hS
  have := hT.compactSpace
  have := hT.t2Space
  obtain ⟨y, hy, hlim⟩ : ∃ y ∈ specialPoints (ι ∘ p) (singular D),
      Tendsto (ι ∘ p ∘ polar D q) (comap re atBot) (𝓝 y) := by
    cases hq : D.point q with
    | some x =>
      exact ⟨ι (p x), Or.inl ⟨x, ⟨q, hq⟩, rfl⟩, ((hι.continuous.comp hp.continuous).tendsto x).comp
        ((map_polar hq).le.trans nhdsWithin_le_nhds)⟩
    | none =>
      obtain ⟨y, hy, hlim⟩ := exists_tendsto_puncture hι hfin (P := p ∘ polar D q)
        (R := Real.log D.radius) (hp.continuous.comp_continuousOn fun ζ hζ =>
          ContinuousAt.continuousWithinAt ((isPolar D q).map_nhds hζ).le)
        fun K hK => eventually_map_polar_notMem hp hq hK
      exact ⟨y, Or.inr fun ⟨x, hx⟩ => hy ⟨p x, hx⟩, hlim⟩
  have hlog : Tendsto (fun t : ℝ => (log t + k * (π / 2) * I : ℂ)) (𝓝[>] 0) (comap re atBot) := by
    rw [tendsto_comap_iff]
    refine Real.tendsto_log_nhdsGT_zero.congr fun t => ?_
    simp [log_re]
  refine ⟨y, hy, (hlim.comp hlog).congr' ?_⟩
  filter_upwards [h, Ioo_mem_nhdsGT D.radius_pos] with t ht ht0
  rw [ht, quarter_eq_polar q k (Surface.ofReal_mem_quarterDisc ht0)]
  rfl

/-- **Saddle connections agree**: for the universal covering `p` of a punctured surface with the
group `G`, no horizontal segment joins two special points in the sense of the proofs exactly when
there is no official saddle connection. -/
theorem noSaddle_iff [T2Space X] (hp : IsQuotientCoveringMap p G)
    (hS : Surface.IsPuncturedSurface ι g n) :
    D.NoSaddle ↔ ∀ a b γ, ¬ ((toFlatStructure D).IsHorizontal (Ioo a b) γ ∧
      (toFlatStructure D).IsSaddleConnection (ι ∘ p) a b γ) := by
  simp only [isSaddleConnection_iff, Function.comp_apply]
  have := hS.1.t2Space
  constructor
  · rintro h a b γ ⟨hab, hγ, ⟨y, hy, hlim⟩, y', hy', hlim'⟩
    have hL : 0 < b - a := sub_pos.2 hab
    have h1 : (toFlatStructure D).IsHorizontal (Ioo 0 (b - a)) fun t => γ (a + t) := by
      simpa [add_comm] using isHorizontal_comp hγ 1 a (J := Ioo 0 (b - a)) fun t ht => by
        simpa using ⟨ht.1, by linarith [ht.2]⟩
    have h2 : (toFlatStructure D).IsHorizontal (Ioo 0 (b - a)) fun t => γ (b - t) := by
      simpa [← sub_eq_neg_add] using isHorizontal_comp hγ (-1) b (J := Ioo 0 (b - a)) fun t ht => by
        simpa using ⟨by linarith [ht.2], ht.1⟩
    obtain ⟨q, k, hk⟩ := exists_quarter_of_tendsto hp hS.2.1 hL h1 hy hlim
    obtain ⟨q', k', hk'⟩ := exists_quarter_of_tendsto hp hS.2.1 hL h2 hy' hlim'
    refine h _ _ q q' k k' hL ((isHSeg_iff D).2 h1) hk (hk'.mono fun t ht => ?_)
    rw [← ht, ← add_sub_assoc, add_sub_cancel]
  · intro h γ a q q' k k' ha hγ hk hk'
    exact h 0 a γ ⟨ha, (isHSeg_iff D).1 hγ,
      by simpa [toFlatStructure] using exists_tendsto_of_quarter hp hS hk,
      exists_tendsto_of_quarter hp hS hk'⟩

end Published2.Links.FlatCover
