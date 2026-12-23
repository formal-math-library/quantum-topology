/-
Closed leaves and saddle connections of the flat models of the proofs.
-/
import Canon.Lemmas.Links2.HalfTranslation.Segments
import Canon.Lemmas.Links2.Proofs.FlatCover.Segments
import Canon.Lemmas.Links2.Proofs.FlatModel.Foliations
import Canon.Lemmas.Surface.FlatCover.ModelLeaves

/-!
# Leaves of flat models

The proofs state that the horizontal foliation of a flat model has no closed leaf, and no segment
from one special point to another. These are the official notions for the natural charts and the
special points of the model.

## Main results

* `Published2.Links.FlatModel.noClosedLeaf_iff`: there is no closed leaf.
* `Published2.Links.FlatModel.noSaddle_iff`: there is no saddle connection.
* `Published2.Links.FlatModel.flatSpecial_eq`: the special points of a pair of foliations.
-/

open Complex Filter Set Topology
open Published2.HalfTranslation
open scoped Real

namespace Published2.Links.FlatModel

open HalfTranslation FlatCover

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {M : Surface.FlatModel S}
  {ι : S → Sbar} {g n : ℕ}

/-- **Closed leaves agree**: no horizontal leaf of a flat model closes up in the sense of the proofs
exactly when there is no official closed leaf. -/
theorem noClosedLeaf_iff [T2Space S] :
    M.NoClosedLeaf ↔ ∀ γ : ℝ → S, ¬ (toFlatStructure M).IsClosedLeaf γ := by
  constructor
  · rintro h γ ⟨hγ, T, hT, hper⟩
    have := h γ (isNatural_re_iff.2 hγ) (hper 0)
    linarith
  · intro h γ hγ
    by_contra hinj
    obtain ⟨T, hT, hper⟩ := Surface.FlatModel.exists_period hγ hinj
    exact h γ ⟨isNatural_re_iff.1 hγ, T, hT, hper⟩

/-- A horizontal segment that starts at a special point starts along the edge of a quarter. -/
theorem exists_quarter_of_tendsto [T2Space S] [T2Space Sbar] (hι : IsOpenEmbedding ι) {γ : ℝ → S}
    {L : ℝ} (hL : 0 < L) (hγ : (toFlatStructure M).IsHorizontal (Ioo 0 L) γ) {y : Sbar}
    (hy : y ∈ specialPoints ι (singular M)) (hlim : Tendsto (fun t => ι (γ t)) (𝓝[>] 0) (𝓝 y)) :
    ∃ q k, ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t = M.quarter q k t := by
  have hγ' := isNatural_re_iff.2 hγ
  refine Surface.FlatModel.eventuallyEq_quarter hL hγ' fun r hr =>
    Surface.FlatModel.eventually_mem_starDisc hL hγ' ?_ hr
  rcases hy with ⟨x, ⟨q, hq⟩, rfl⟩ | hy
  · exact Or.inl ⟨q, x, hq, hι.isEmbedding.tendsto_nhds_iff.2 hlim⟩
  · refine Or.inr fun K hK => ?_
    filter_upwards [hlim ((hK.image hι.continuous).isClosed.isOpen_compl.mem_nhds
      fun ⟨x, _, hx⟩ => hy ⟨x, hx⟩)] with t ht hK' using ht ⟨_, hK', rfl⟩

/-- The edge of a quarter starts at a special point. -/
theorem exists_tendsto_of_quarter (hS : Surface.IsPuncturedSurface ι g n) {γ : ℝ → S}
    {q : M.Special} {k : ℤ} (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t = M.quarter q k t) :
    ∃ y ∈ specialPoints ι (singular M), Tendsto (fun t => ι (γ t)) (𝓝[>] 0) (𝓝 y) := by
  obtain ⟨hT, hι, hfin, -⟩ := hS
  have := hT.compactSpace
  have := hT.t2Space
  obtain ⟨y, hy, hlim⟩ : ∃ y ∈ specialPoints ι (singular M),
      Tendsto (ι ∘ polar M q) (comap re atBot) (𝓝 y) := by
    cases hq : M.point q with
    | some x =>
      exact ⟨ι x, Or.inl ⟨x, ⟨q, hq⟩, rfl⟩, (hι.continuous.tendsto x).comp
        ((map_polar hq).le.trans nhdsWithin_le_nhds)⟩
    | none =>
      obtain ⟨y, hy, hlim⟩ := exists_tendsto_puncture hι hfin (P := polar M q)
        (fun ζ hζ => ContinuousAt.continuousWithinAt ((isPolar q).map_nhds hζ).le)
        fun K hK => eventually_polar_notMem hq hK
      exact ⟨y, Or.inr hy, hlim⟩
  have hlog : Tendsto (fun t : ℝ => (Real.log t + (k * (π / 2) : ℝ) * I : ℂ)) (𝓝[>] 0)
      (comap re atBot) := by
    rw [tendsto_comap_iff]
    refine Real.tendsto_log_nhdsGT_zero.congr fun t => ?_
    simp
  refine ⟨y, hy, (hlim.comp hlog).congr' ?_⟩
  filter_upwards [h, self_mem_nhdsWithin] with t ht ht0
  rw [ht, Surface.FlatModel.quarter_ofReal q k ht0, star_eq_polar q ht0]
  rfl

/-- **Saddle connections agree**: no horizontal segment of a flat model of a punctured surface joins
two special points in the sense of the proofs exactly when there is no official saddle
connection. -/
theorem noSaddle_iff [T2Space S] (hS : Surface.IsPuncturedSurface ι g n) :
    M.NoSaddle ↔ ∀ a b γ, ¬ ((toFlatStructure M).IsHorizontal (Ioo a b) γ ∧
      (toFlatStructure M).IsSaddleConnection ι a b γ) := by
  simp only [isSaddleConnection_iff]
  have := hS.1.t2Space
  constructor
  · rintro h a b γ ⟨hab, hγ, ⟨y, hy, hlim⟩, y', hy', hlim'⟩
    have hL : 0 < b - a := sub_pos.2 hab
    have h1 : (toFlatStructure M).IsHorizontal (Ioo 0 (b - a)) fun t => γ (a + t) := by
      simpa [add_comm] using isHorizontal_comp hγ 1 a (J := Ioo 0 (b - a)) fun t ht => by
        simpa using ⟨ht.1, by linarith [ht.2]⟩
    have h2 : (toFlatStructure M).IsHorizontal (Ioo 0 (b - a)) fun t => γ (b - t) := by
      simpa [← sub_eq_neg_add] using isHorizontal_comp hγ (-1) b (J := Ioo 0 (b - a)) fun t ht => by
        simpa using ⟨by linarith [ht.2], ht.1⟩
    obtain ⟨q, k, hk⟩ := exists_quarter_of_tendsto hS.2.1 hL h1 hy hlim
    obtain ⟨q', k', hk'⟩ := exists_quarter_of_tendsto hS.2.1 hL h2 hy' hlim'
    refine h (fun t => γ (a + t)) _ q q' k k' hL (isNatural_re_iff.2 h1) hk
      (hk'.mono fun t ht => ?_)
    rw [← ht, ← add_sub_assoc, add_sub_cancel]
  · intro h γ a q q' k k' ha hγ hk hk'
    exact h 0 a γ ⟨ha, (isNatural_re_iff (F := toFlatStructure M)).1 hγ,
      by simpa [toFlatStructure] using exists_tendsto_of_quarter hS hk,
      exists_tendsto_of_quarter hS hk'⟩

/-- The special points of a transverse pair of measured foliations agree. -/
theorem flatSpecial_eq (F : Surface.TransverseMeasuredFoliations ι) :
    Surface.flatSpecial F = specialPoints ι F.singular :=
  rfl

end Published2.Links.FlatModel
