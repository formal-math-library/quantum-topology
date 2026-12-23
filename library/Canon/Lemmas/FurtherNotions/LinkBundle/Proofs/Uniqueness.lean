import Canon.Lemmas.FurtherNotions.LinkBundle.Proofs.Segment
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.UnitInterval

/-!
# The embedding of a bundle is unique up to homotopy

Over a paracompact space of labels any two embeddings of a bundle of closed manifolds with
singularities in `ℝ^∞` are joined by a homotopy of embeddings.

## Main definitions

* `FurtherNotions.LinkBundle.BundleAtlas.IsHomotopic A e e'`: a homotopy of embeddings joins `e` and
  `e'`.

## Main results

* `FurtherNotions.LinkBundle.BundleAtlas.IsEmbedding.isHomotopic`: the uniqueness.
-/

open CobordismSingularities Filter HigherBord Set unitInterval

open scoped Topology

noncomputable section

namespace FurtherNotions.LinkBundle

open FibreFamily

variable {n k : ℕ} {X : StructuredShape n (k + 1)} {E : FibreFamily X}

namespace BundleAtlas

variable {A : BundleAtlas E} {e e' e'' : E.Placement (topBundle X).Base}

variable (A e e') in
/-- A homotopy of embeddings joins `e` and `e'`: an embedding over the unit interval times the
labels that is `e` at time `0` and `e'` at time `1`. -/
def IsHomotopic : Prop :=
  ∃ H : E.Placement (I × (topBundle X).Base), A.IsEmbedding Prod.snd H ∧
    ∀ j x, ∀ v ∈ E.vectors j x, H j (0, x) v = e j x v ∧ H j (1, x) v = e' j x v

namespace IsHomotopic

/-- A homotopy backwards. -/
theorem symm (h : A.IsHomotopic e e') : A.IsHomotopic e' e := by
  obtain ⟨H, hH, h01⟩ := h
  have hc : Continuous fun p : I × (topBundle X).Base => (σ p.1, p.2) :=
    (continuous_symm.comp continuous_fst).prodMk continuous_snd
  refine ⟨fun j p => H j (σ p.1, p.2), fun p => (hH _).comp_param hc, fun j x v hv => ⟨?_, ?_⟩⟩
  · simpa using (h01 j x v hv).2
  · simpa using (h01 j x v hv).1

/-- One homotopy after another. -/
theorem trans (h : A.IsHomotopic e e') (h' : A.IsHomotopic e' e'') : A.IsHomotopic e e'' := by
  classical
  obtain ⟨H, hH, h01⟩ := h
  obtain ⟨H', hH', h01'⟩ := h'
  let f : I × (topBundle X).Base → I × (topBundle X).Base := fun p =>
    (projIcc 0 1 zero_le_one (3 * (p.1 : ℝ)), p.2)
  let g : I × (topBundle X).Base → I × (topBundle X).Base := fun p =>
    (projIcc 0 1 zero_le_one (3 * (p.1 : ℝ) - 2), p.2)
  have hf : Continuous f := by fun_prop
  have hg : Continuous g := by fun_prop
  refine ⟨fun j p => if (p.1 : ℝ) ≤ 1 / 2 then H j (f p) else H' j (g p), fun p => ?_,
    fun j x v hv => ⟨?_, ?_⟩⟩
  · rcases le_or_gt (p.1 : ℝ) (1 / 2) with hp | hp
    · refine ((hH (f p)).comp_param hf).congr ?_
      have hlt : ∀ᶠ q : I × (topBundle X).Base in 𝓝 p, (q.1 : ℝ) < 2 / 3 :=
        (continuous_subtype_val.comp continuous_fst).continuousAt.eventually
          (gt_mem_nhds (show (p.1 : ℝ) < 2 / 3 by linarith))
      filter_upwards [hlt] with q hq j v hv
      split_ifs with hq'
      · rfl
      · have h1 : f q = (1, q.2) := Prod.ext (projIcc_of_right_le zero_le_one (by linarith)) rfl
        have h2 : g q = (0, q.2) := Prod.ext (projIcc_of_le_left zero_le_one (by linarith)) rfl
        rw [h1, h2, (h01 j q.2 v hv).2, (h01' j q.2 v hv).1]
    · refine ((hH' (g p)).comp_param hg).congr ?_
      have hlt : ∀ᶠ q : I × (topBundle X).Base in 𝓝 p, 1 / 2 < (q.1 : ℝ) :=
        (continuous_subtype_val.comp continuous_fst).continuousAt.eventually (lt_mem_nhds hp)
      filter_upwards [hlt] with q hq j v _
      rw [if_neg hq.not_ge]
  · have h1 : f (0, x) = (0, x) := Prod.ext (projIcc_of_le_left zero_le_one (by simp)) rfl
    simp only [Icc.coe_zero]
    rw [if_pos (by norm_num), h1, (h01 j x v hv).1]
  · have h1 : g (1, x) = (1, x) := Prod.ext (projIcc_of_right_le zero_le_one (by norm_num)) rfl
    simp only [Icc.coe_one]
    rw [if_neg (by norm_num), h1, (h01' j x v hv).2]

end IsHomotopic

/-- An embedding is joined to one that uses, near every label, later body coordinates. -/
theorem IsEmbedding.isHomotopic_of_disjoint (he : A.IsEmbedding id e) (he' : A.IsEmbedding id e')
    (h : ∀ x₀, ∃ M : ℕ, ∀ᶠ x in 𝓝 x₀, ∀ j, ∀ v ∈ E.vectors j x,
      (∀ c, k + M ≤ c → (e j x v).1 c = 0 ∧ (e j x v).2 c = 0) ∧
        ∀ c, k ≤ c → c < k + M → (e' j x v).1 c = 0 ∧ (e' j x v).2 c = 0) :
    A.IsHomotopic e e' := by
  refine ⟨segment (fun p => (p.1 : ℝ)) (fun j p => e j p.2) fun j p => e' j p.2, fun p => ?_,
    fun j x v _ => ⟨by simp [segment], by simp [segment]⟩⟩
  obtain ⟨M, hM⟩ := h p.2
  exact isEmbeddingAt_segment ((he p.2).comp_param continuous_snd)
    ((he' p.2).comp_param continuous_snd) (continuous_snd.continuousAt.eventually hM)
    (continuous_subtype_val.comp continuous_fst)

/-- The vectors of the fibres near a label use finitely many coordinates in an embedding. -/
theorem IsEmbedding.exists_length (he : A.IsEmbedding id e) (x₀ : (topBundle X).Base) :
    ∃ R : ℕ, ∀ᶠ x in 𝓝 x₀, ∀ j, ∀ v ∈ E.vectors j x, ∀ c, R ≤ c →
      (e j x v).1 c = 0 ∧ (e j x v).2 c = 0 := by
  obtain ⟨U, R, ε, ψ, hU, hp, -, -, h⟩ := (he x₀).of_chart
  refine ⟨R, eventually_of_mem (hU.mem_nhds hp) fun x hx j v hv c hc => ?_⟩
  rw [← h.map j x hx v hv]
  simp [vectorMap, extendZero, hc.not_gt]

/-- **The embedding of a bundle over a paracompact space of labels is unique up to homotopy.** -/
theorem IsEmbedding.isHomotopic [T2Space (topBundle X).Base] [ParacompactSpace (topBundle X).Base]
    (he : A.IsEmbedding id e) (he' : A.IsEmbedding id e') : A.IsHomotopic e e' := by
  classical
  -- where the fibres of both embeddings use no body coordinates from `m` on
  let W : ℕ → Set (topBundle X).Base := fun m => {x₀ | ∀ᶠ x in 𝓝 x₀, ∀ j, ∀ v ∈ E.vectors j x,
    ∀ c, k + m ≤ c → ((e j x v).1 c = 0 ∧ (e j x v).2 c = 0) ∧
      (e' j x v).1 c = 0 ∧ (e' j x v).2 c = 0}
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ W
    (fun m => isOpen_setOfPred_eventually_nhds) fun x _ => by
      obtain ⟨R, hR⟩ := he.exists_length x
      obtain ⟨R', hR'⟩ := he'.exists_length x
      refine mem_iUnion.2 ⟨max R R', ?_⟩
      filter_upwards [hR, hR'] with y hy hy' j v hv c hc
      exact ⟨hy j v hv c (by omega), hy' j v hv c (by omega)⟩
  let G : E.Placement (topBundle X).Base := A.glue id (fun m => ρ m) fun _ => e
  have hG : A.IsEmbedding id G := fun x => by
    obtain ⟨V, hV, hfin⟩ := ρ.locallyFinite x
    obtain ⟨N, hN⟩ := hfin.bddAbove
    refine isEmbeddingAt_glue continuous_id (fun m => (ρ m).continuous) (N := N + 1)
      (eventually_of_mem hV fun y hy m hm => ?_) ?_ fun _ _ => he x
    · by_contra hne
      exact absurd (hN ⟨y, hne, hy⟩) (by omega)
    · obtain ⟨m, hm⟩ := ρ.exists_pos (mem_univ x)
      exact ⟨m, hm.ne'⟩
  -- near a label only the functions from some `M` on count, and both use no coordinates from it on
  have key : ∀ x₀, ∃ M : ℕ, x₀ ∈ W M ∧ ∀ᶠ x in 𝓝 x₀, ∀ j, ∀ v ∈ E.vectors j x, ∀ c, k ≤ c →
      c < k + M → (G j x v).1 c = 0 ∧ (G j x v).2 c = 0 := by
    intro x₀
    have hex : ∃ m, x₀ ∈ tsupport (ρ m) := by
      obtain ⟨m, hm⟩ := ρ.exists_pos (mem_univ x₀)
      exact ⟨m, subset_tsupport _ hm.ne'⟩
    refine ⟨Nat.find hex, hρ _ (Nat.find_spec hex), ?_⟩
    have h0 : ∀ᶠ x in 𝓝 x₀, ∀ m ∈ Finset.range (Nat.find hex), ρ m x = 0 := by
      refine (Filter.eventually_all_finset _).2 fun m hm => ?_
      have hm' := Nat.find_min hex (Finset.mem_range.1 hm)
      filter_upwards [(isClosed_tsupport (ρ m)).isOpen_compl.mem_nhds hm'] with x hx
      exact image_eq_zero_of_notMem_tsupport hx
    filter_upwards [h0] with x hx j v _ c hc hcM
    rcases eq_or_exists_slot k c with hck | ⟨m, b, rfl⟩
    · exact absurd hck hc.not_gt
    · have hm : ρ m x = 0 := hx m (Finset.mem_range.2 (by have := le_slot m b; omega))
      simp [G, glue, sideBySide_slot, hm]
  refine (he.isHomotopic_of_disjoint hG fun x₀ => ?_).trans
    (he'.isHomotopic_of_disjoint hG fun x₀ => ?_).symm
  · obtain ⟨M, hW, hM⟩ := key x₀
    refine ⟨M, ?_⟩
    filter_upwards [hW, hM] with x hx hx' j v hv
    exact ⟨fun c hc => (hx j v hv c hc).1, hx' j v hv⟩
  · obtain ⟨M, hW, hM⟩ := key x₀
    refine ⟨M, ?_⟩
    filter_upwards [hW, hM] with x hx hx' j v hv
    exact ⟨fun c hc => (hx j v hv c hc).2, hx' j v hv⟩

end BundleAtlas

end FurtherNotions.LinkBundle
