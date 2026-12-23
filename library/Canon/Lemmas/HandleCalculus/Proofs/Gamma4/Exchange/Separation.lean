/-
Points in different components of a level section are in different sheets of thin bands.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Levels.Open
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Thin bands separate the components of a section

If two points of a section of the boundary are in different components of it, they are in
different components of the boundary in every thin band around the level. Levels are valid if
each two tangencies of opposite signs have a level between them or lie in different sheets.

## Main results

* `HandleCalculus.Gamma4.eventually_notMem_band_component`
* `HandleCalculus.Gamma4.isValid_of_separated_or`
* `HandleCalculus.Gamma4.notMem_sheet_of_band`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

variable {A : Finset ℝ} {B : Set (ℂ × ℝ)} {c : ℝ} {x y : ℂ × ℝ}

/-- **Thin bands separate components of the section.** -/
theorem eventually_notMem_band_component (hB : IsCompact (frontier B))
    (hx : x ∈ frontier B) (hxc : x.2 = c)
    (hne : y ∉ connectedComponentIn (frontier B ∩ Prod.snd ⁻¹' {c}) x) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), y ∉ connectedComponentIn (frontier B ∩ {p | |p.2 - c| ≤ h}) x := by
  by_cases hy : y ∈ frontier B ∧ y.2 = c
  swap
  · rcases not_and_or.1 hy with hy | hy
    · exact .of_forall fun h hm => hy (connectedComponentIn_subset _ _ hm).1
    · filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds (abs_pos.2 (sub_ne_zero.2 hy)))]
        with h hh hm
      have hb : |y.2 - c| ≤ h := (connectedComponentIn_subset _ _ hm).2
      linarith
  set S := frontier B ∩ Prod.snd ⁻¹' {c}
  have hS : IsCompact S := hB.inter_right (isClosed_singleton.preimage continuous_snd)
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  have hxS : x ∈ S := ⟨hx, hxc⟩
  have hyS : y ∈ S := hy
  have hsub : (⟨y, hyS⟩ : S) ∉ connectedComponent (⟨x, hxS⟩ : S) := fun h => hne (by
    rw [connectedComponentIn_eq_image hxS]
    exact ⟨_, h, rfl⟩)
  rw [connectedComponent_eq_iInter_isClopen, mem_iInter, not_forall] at hsub
  obtain ⟨⟨C, hC, hxC⟩, hyC⟩ := hsub
  obtain ⟨U, V, hU, hV, hCU, hCV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
    (hC.isClosed.isCompact.image continuous_subtype_val)
    (hC.compl.isClosed.isCompact.image continuous_subtype_val)
    ((disjoint_compl_right (a := C)).image Subtype.val_injective.injOn (subset_univ _)
      (subset_univ _))
  set R := frontier B \ (U ∪ V)
  have hR : IsCompact R := hB.diff (hU.union hV)
  have hRc : ∀ p ∈ R, p.2 ≠ c := fun p hp hpc => by
    by_cases hpC : (⟨p, hp.1, hpc⟩ : S) ∈ C
    exacts [hp.2 (.inl (hCU ⟨_, hpC, rfl⟩)), hp.2 (.inr (hCV ⟨_, hpC, rfl⟩))]
  have hev : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ p ∈ R, h < |p.2 - c| :=
    hR.eventually_forall_of_forall_eventually fun p hp =>
      continuousAt_fst.eventually_lt ((continuous_snd.comp continuous_snd).sub
        continuous_const).abs.continuousAt (abs_pos.2 (sub_ne_zero.2 (hRc p hp)))
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with h hh (h0 : 0 < h) hm
  have hxU : x ∈ U := hCU ⟨_, hxC, rfl⟩
  have hyV : y ∈ V := hCV ⟨_, hyC, rfl⟩
  have hcov : connectedComponentIn (frontier B ∩ {p | |p.2 - c| ≤ h}) x ⊆ U ∪ V := fun p hp => by
    obtain ⟨hpB, hpb⟩ := connectedComponentIn_subset _ _ hp
    by_contra hpUV
    exact (hh p ⟨hpB, hpUV⟩).not_ge hpb
  obtain ⟨q, -, hqU, hqV⟩ := isPreconnected_connectedComponentIn U V hU hV hcov
    ⟨x, mem_connectedComponentIn ⟨hx, by simp [hxc, h0.le]⟩, hxU⟩ ⟨y, hm, hyV⟩
  exact disjoint_left.1 hUV hqU hqV

/-- Levels are valid if tangencies of opposite signs are separated by a level or by their
sheets. -/
theorem isValid_of_separated_or (hreg : ∀ a ∈ A, IsRegularLevel B a)
    (hsep : ∀ y τ y' τ', IsTangency B y τ → IsTangency B y' τ' → τ * τ' < 0 →
      (∃ a ∈ A, a ∈ uIcc y.2 y'.2) ∨ y' ∉ sheet A B y) : IsValid A B := by
  refine ⟨hreg, fun x _ _ => by_contra fun hx => ?_⟩
  obtain ⟨y, τ, y', τ', hy, hy', hneg, hs⟩ := exists_pair_of_not_isOneSigned hx
  rcases hsep y τ y' τ' hy hy' hneg with ⟨a, ha, haz⟩ | hns
  exacts [notMem_uIcc_of_mem_sheet hs haz ha, hns hs]

/-- A sheet between the two edges of a band lies in one component of the boundary in the band. -/
theorem notMem_sheet_of_band {h : ℝ} (hlo : c - h ∈ A) (hhi : c + h ∈ A) (hh : 0 < h)
    (hxc : x.2 = c) (hne : y ∉ connectedComponentIn (frontier B ∩ {p | |p.2 - c| ≤ h}) x) :
    y ∉ sheet A B x := by
  intro hy
  have hx : x ∈ sheet A B x :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩)
  refine hne (isPreconnected_connectedComponentIn.subset_connectedComponentIn hx (fun p hp => ?_)
    hy)
  refine ⟨(connectedComponentIn_subset _ _ hp).1, (abs_le.2 ⟨?_, ?_⟩ : |p.2 - c| ≤ h)⟩
  · by_contra! hlt
    exact notMem_uIcc_of_mem_sheet hp (mem_uIcc_of_ge (by linarith) (by linarith)) hlo
  · by_contra! hlt
    exact notMem_uIcc_of_mem_sheet hp (mem_uIcc_of_le (by linarith) (by linarith)) hhi

end HandleCalculus.Gamma4

end
