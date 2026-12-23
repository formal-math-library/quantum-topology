import Canon.Lemmas.Links.ToricCode.LinkBoundary
import Canon.Lemmas.ToricCode.MinWeight

/-!
# A chosen chain with the least number of links

For a graph with the ends `s` and `t` of its edges and a vertex function `d` modulo 2,
`EdgeTrail.minChain` chooses a set of edges of least size with the boundary `d`. The candidates are
the chains of `Published.ToricCode.IsMinimalChain` for the weight `1` of every edge.

## Main results

* `Published.Links.MinimalChain.isMinimalChain_minChain_iff`: the chosen set is such a chain if there
  is one.
* `Published.Links.MinimalChain.isMinimalChain_iff`: the other such chains have as many edges.
-/

namespace Published.Links.MinimalChain

open EdgeTrail Published.ToricCode

variable {V ι : Type*} [DecidableEq V] [Fintype ι] {s t : ι → V}

/-- The two boundaries of a chain agree. -/
theorem linkBoundary_eq (c : ι → ZMod 2) : linkBoundary ⟨V, ι, s, t⟩ c = boundary s t c :=
  funext fun x => linkBoundary_apply ⟨V, ι, s, t⟩ c x

omit [DecidableEq V] in
/-- The weight of a chain for the weight `1` of every edge is its number of edges. -/
theorem sum_one_eq_card (c : ι → ZMod 2) :
    ∑ e with c e = 1, (1 : ι → ℝ) e = (support c).card := by
  simp [support]

variable [Fintype V] [DecidableEq ι] {d : V → ZMod 2}

/-- The chosen set has the least size among the sets of edges with the boundary `d`. -/
theorem minChain_spec_of_exists (hd : ∃ c, boundary s t c = d) :
    boundary s t (chain (minChain s t d)) = d ∧
      ∀ c, boundary s t c = d → (minChain s t d).card ≤ (support c).card := by
  obtain ⟨c₀, rfl⟩ := hd
  have h := minChain_spec (s := s) (t := t) (support c₀)
  rw [chain_support] at h
  exact ⟨h.1, fun c hc => h.2 (support c) ((congrArg _ (chain_support c)).trans hc)⟩

/-- **Minimal chains.** Let `d` be a boundary. A chain is a chain
`Published.ToricCode.IsMinimalChain` of least size with the boundary `d` if and only if it has the
boundary `d` and as many edges as the chosen set `EdgeTrail.minChain`. -/
theorem isMinimalChain_iff (hd : ∃ c, boundary s t c = d) (c : ι → ZMod 2) :
    IsMinimalChain ⟨V, ι, s, t⟩ 1 d c ↔
      boundary s t c = d ∧ (support c).card = (minChain s t d).card := by
  obtain ⟨h₁, h₂⟩ := minChain_spec_of_exists hd
  constructor
  · rintro ⟨hb, hc⟩
    rw [linkBoundary_eq] at hb
    refine ⟨hb, le_antisymm ?_ (h₂ c hb)⟩
    have h := hc (chain (minChain s t d)) ((linkBoundary_eq _).trans h₁)
    rw [sum_one_eq_card, sum_one_eq_card, support_chain] at h
    exact_mod_cast h
  · rintro ⟨hb, hc⟩
    refine ⟨(linkBoundary_eq c).trans hb, fun c' hc' => ?_⟩
    rw [sum_one_eq_card, sum_one_eq_card, hc]
    exact_mod_cast h₂ c' ((linkBoundary_eq c').symm.trans hc')

/-- The set chosen by `EdgeTrail.minChain` is a chain `Published.ToricCode.IsMinimalChain` of least
size with the boundary `d` if and only if `d` is a boundary. -/
theorem isMinimalChain_minChain_iff :
    IsMinimalChain ⟨V, ι, s, t⟩ 1 d (chain (minChain s t d)) ↔ ∃ c, boundary s t c = d :=
  ⟨fun h => ⟨_, (linkBoundary_eq _).symm.trans h.boundary_eq⟩, fun h =>
    (isMinimalChain_iff h _).2 ⟨(minChain_spec_of_exists h).1, by rw [support_chain]⟩⟩

/-- If `d` is no boundary, there is no chain `Published.ToricCode.IsMinimalChain` with the boundary
`d`, and the chosen set is empty. -/
theorem minChain_eq_empty (h : ¬ ∃ c, boundary s t c = d) :
    (∀ c, ¬ IsMinimalChain ⟨V, ι, s, t⟩ 1 d c) ∧ minChain s t d = ∅ := by
  refine ⟨fun c hc => h ⟨c, (linkBoundary_eq c).symm.trans hc.boundary_eq⟩, ?_⟩
  rw [minChain, dif_neg]
  rintro ⟨S, hS⟩
  exact h ⟨chain S, by simpa using hS⟩

end Published.Links.MinimalChain
