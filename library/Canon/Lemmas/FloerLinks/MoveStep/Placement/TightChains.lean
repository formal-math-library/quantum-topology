/-
The arcs of a tangle that touches the rim of a round disc only at its ends.
-/
import Canon.Lemmas.FloerLinks.MoveStep.Placement.ArcIndex
import Canon.Lemmas.FloerLinks.MoveStep.Placement.ChainSystem
import Canon.Lemmas.FoamCategories.Lasagna.Insertion

/-!
# Tight tangles as chains

Where the segments of a diagram in a round disc reach the rim only where they leave the disc, the
numbered arcs are a system of chains in this disc.

## Main definitions and results

* `FloerLinks.MovePlacement.mem_interior_roundDisc_iff`: the open disc.
* `FloerLinks.MovePlacement.IsArcIndex.chain`: an arc as a chain.
* `FloerLinks.MovePlacement.IsArcIndex.isChainSystem`: the arcs are a system of chains.
-/

noncomputable section

open Set GlFoam FoamCat

namespace FloerLinks.MovePlacement

/-- The interior of a round disc is the open disc. -/
theorem mem_interior_roundDisc_iff {c : ℝ × ℝ} {r : ℝ} (hr : 0 < r) {x : ℝ × ℝ} :
    x ∈ interior (roundDisc c r) ↔ ‖planeVector c x‖ < r := by
  refine ⟨fun hx => ?_, fun hx => lt_mem_interior ?_⟩
  · refine lt_of_le_of_ne ((mem_roundDisc_iff hr.le).1 (interior_subset hx)) fun e => ?_
    -- moving outwards leaves the disc
    have hlim : Filter.Tendsto (fun t : ℝ => polarPoint c (r + t) (planeVector c x).arg)
        (nhdsWithin 0 (Ioi 0)) (nhds x) := by
      have hc : Continuous fun t : ℝ => polarPoint c (r + t) (planeVector c x).arg := by
        unfold polarPoint; fun_prop
      refine tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto' 0 x ?_)
      rw [add_zero, ← e, polarPoint_planeVector]
    obtain ⟨t, ht, ht₀⟩ := ((hlim.eventually (isOpen_interior.eventually_mem hx)).and
      self_mem_nhdsWithin).exists
    have := (mem_roundDisc_iff hr.le).1 (interior_subset ht)
    have ht' : (0 : ℝ) < t := ht₀
    rw [norm_planeVector_polarPoint c (by linarith)] at this
    linarith
  · have := (sq_lt_sq₀ (norm_nonneg _) hr.le).2 hx
    rw [← dot2_self] at this
    simp only [dot2, Prod.fst_sub, Prod.snd_sub] at this
    linarith

namespace IsArcIndex

variable {D : DrawnDiagram} {a : ℕ} {L : Fin a → ℕ} {g : Fin a → ℕ → Fin D.numEdges}

/-- An arc, from one end to the other, as a chain. -/
def chain {U : Set (ℝ × ℝ)} (h : IsArcIndex D U L g) (i : Fin a) : EdgeChain D where
  length := L i
  edge := g i
  first := 0
  last := 1
  length_pos := h.length_pos i
  first_mem := ⟨le_rfl, one_pos⟩
  last_mem := ⟨one_pos, le_rfl⟩
  first_lt_last _ := one_pos
  next := h.next i
  edge_inj _ hk _ hl e := (h.inj i i _ hk _ hl e).2

theorem vertex_chain {U : Set (ℝ × ℝ)} (h : IsArcIndex D U L g) (i : Fin a) {k : ℕ}
    (hk : k < L i) : (h.chain i).vertex k = D.tail (g i k) := by
  simp [EdgeChain.vertex, EdgeChain.lo, chain, hk]

theorem vertex_chain_length {U : Set (ℝ × ℝ)} (h : IsArcIndex D U L g) (i : Fin a) :
    (h.chain i).vertex (L i) = D.head (g i (L i - 1)) := by
  simp [EdgeChain.vertex, chain]

theorem runs_iff {U : Set (ℝ × ℝ)} (h : IsArcIndex D U L g) {i : Fin a} {k : ℕ} {τ : ℝ} :
    IsChainSystem.Runs h.chain i k τ ↔ k < L i ∧ τ ∈ Icc (0 : ℝ) 1 := by
  have hlo : (h.chain i).lo k = 0 := by
    by_cases hk : k = 0
    · exact if_pos hk
    · exact if_neg hk
  have hhi : (h.chain i).hi k = 1 := by
    by_cases hk : k + 1 = L i
    · exact if_pos hk
    · exact if_neg hk
  rw [IsChainSystem.Runs, hlo, hhi]
  rfl

variable {c : ℝ × ℝ} {r : ℝ} {m : ℕ}

/-- An arc starts and ends on the rim. -/
theorem norm_ends (h : IsArcIndex D (roundDisc c r) L g) (hr : 0 < r)
    (hD : FitsDisc D (roundDisc c r) m) (i : Fin a) :
    ‖planeVector c (D.tail (g i 0))‖ = r ∧ ‖planeVector c (D.head (g i (L i - 1)))‖ = r := by
  have key : ∀ e, ¬InDisc D (roundDisc c r) e → ∀ x ∈ segment ℝ (D.tail e) (D.head e),
      x ∈ roundDisc c r → ‖planeVector c x‖ = r := fun e he x hx hxU =>
    le_antisymm ((mem_roundDisc_iff hr.le).1 hxU) (not_lt.1 fun hlt =>
      notMem_interior_of_not_inDisc hD he hx ((mem_interior_roundDisc_iff hr).2 hlt))
  obtain ⟨e, he⟩ := (D.existsUnique_prev (g i 0)).exists
  obtain ⟨e', he'⟩ := (D.existsUnique_next (g i (L i - 1))).exists
  exact ⟨key e ((h.isEntry i).2 e he) _ (he ▸ right_mem_segment ℝ _ _) (h.isEntry i).1.1,
    key e' ((h.isExit i).2 e' he') _ (he' ▸ left_mem_segment ℝ _ _) (h.isExit i).1.2⟩

/-- The last end of an arc is not the first end of one. -/
theorem ends_ne {U : Set (ℝ × ℝ)} (h : IsArcIndex D U L g) (i j : Fin a) :
    D.head (g i (L i - 1)) ≠ D.tail (g j 0) := fun e =>
  (h.isEntry j).2 _ e (h.isExit i).1

/-- A point inside two crossing segments in the disc is inside the disc. -/
theorem norm_crossing (h : IsArcIndex D (roundDisc c r) L g) (hr : 0 < r)
    {x : Fin D.numCrossings} {i : Fin a} {k : ℕ} (hk : k < L i) (hx : g i k = D.overEdge x)
    {s t : ℝ} (he : edgePoint D (D.overEdge x) s = edgePoint D (D.underEdge x) t) :
    ‖planeVector c (edgePoint D (D.overEdge x) s)‖ < r := by
  obtain ⟨h₁, h₂⟩ := h.inDisc i k hk
  rw [hx, mem_roundDisc_iff hr.le] at h₁ h₂
  exact norm_lt_of_lineMap h₁ h₂ (D.tail_ne_head _) (param_mem_Ioo x he).1

/-- **Tight arcs are a system of chains.** -/
theorem isChainSystem (h : IsArcIndex D (roundDisc c r) L g) (hr : 0 < r)
    (hD : FitsDisc D (roundDisc c r) m) (hrim : TouchesRimAtEnds D (roundDisc c r)) :
    IsChainSystem D c r h.chain where
  pos := hr
  edge_inj i j k hk l hl e := (h.inj i j k hk l hl e).1
  norm_ends i := by
    rw [h.vertex_chain i (h.length_pos i), show (h.chain i).length = L i from rfl,
      h.vertex_chain_length]
    exact h.norm_ends hr hD i
  norm_inner i k hk hkL := by
    rw [h.vertex_chain i hkL]
    obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
    rcases (hrim _ (h.inDisc i _ hkL)).1 with hint | ⟨e, he, hee⟩
    · exact (mem_interior_roundDisc_iff hr).1 hint
    · exact absurd ((D.head_injective (hee.trans (h.next i d hkL))) ▸
        h.inDisc i d (Nat.lt_of_succ_lt hkL)) he
  ends_ne i j := by
    rw [show (h.chain i).length = L i from rfl, h.vertex_chain_length,
      h.vertex_chain j (h.length_pos j)]
    exact h.ends_ne i j
  norm_crossing x i k s hk _ hx _ _ _ _ _ _ he := h.norm_crossing hr hk hx he

end IsArcIndex

end FloerLinks.MovePlacement

end
