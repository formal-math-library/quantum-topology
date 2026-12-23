import Canon.Lemmas.GaussDiagram.PlaneDiagram
import Canon.Virtual.GaussDiagramOf

/-!
# Renumbering the arrows of a Gauss diagram

The crossings of a projection determine its Gauss diagram up to the numbering of the arrows, and
every numbering occurs.

* `Virtual.IsGaussDiagramOfCrossings.iff_exists_equiv`: the Gauss diagrams with given crossings.
* `Diagram.PlaneDiagram.exists_forall_hasGaussDiagram_iff`: the Gauss diagrams of a plane diagram.
-/

variable {n : ℕ}

/-- The Gauss diagrams that record the same crossings as `G` are those obtained from `G` by a
renumbering of the arrows. -/
theorem Virtual.IsGaussDiagramOfCrossings.iff_exists_equiv
    {cross pos : Fin n → ℝ → Fin n → ℝ → Prop} {G : GaussDiagramB n}
    (h : IsGaussDiagramOfCrossings cross pos G) (G' : GaussDiagramB n) :
    IsGaussDiagramOfCrossings cross pos G' ↔ ∃ σ : Fin G.arrows ≃ Fin G'.arrows,
      (∀ i, (G.circle i).map (Prod.map σ id) = G'.circle i) ∧ ∀ a, G.sign a = G'.sign (σ a) := by
  refine ⟨fun h' => GaussDiagramB.exists_equiv_of_crossings h h', fun ⟨σ, hc, hs⟩ => ?_⟩
  obtain ⟨ends, θ, h1, h2, h3, h4, h5⟩ := h
  have hm : ∀ i a b, (a, b) ∈ (ends i).map (Prod.map σ id) ↔ (σ.symm a, b) ∈ ends i := fun i a b =>
    ⟨fun h => by
      obtain ⟨⟨x, c⟩, hx, e⟩ := List.mem_map.1 h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      simpa using hx, fun h => List.mem_map.2 ⟨_, h, by simp⟩⟩
  refine ⟨fun i => (ends i).map (Prod.map σ id), fun e => θ (σ.symm e.1, e.2), fun i => ?_,
    fun i => ?_, fun e => h3 _, fun a i j hi hj => ?_, fun i s j t hs0 hs1 ht0 ht1 hst => ?_⟩
  · rw [← hc, h1]
    rfl
  · simpa [List.pairwise_map] using h2 i
  · have := h4 (σ.symm a) i j ((hm ..).1 hi) ((hm ..).1 hj)
    rwa [hs, σ.apply_symm_apply] at this
  · obtain ⟨a, hi, hj, e1, e2⟩ := h5 i s j t hs0 hs1 ht0 ht1 hst
    exact ⟨σ a, (hm ..).2 (by simpa using hi), (hm ..).2 (by simpa using hj), by simpa using e1,
      by simpa using e2⟩

/-- **A plane diagram has one Gauss diagram, up to the numbering of its arrows.** -/
theorem Diagram.PlaneDiagram.exists_forall_hasGaussDiagram_iff (D : PlaneDiagram n) :
    ∃ G : GaussDiagramB n, ∀ G', D.HasGaussDiagram G' ↔ ∃ σ : Fin G.arrows ≃ Fin G'.arrows,
      (∀ i, (G.circle i).map (Prod.map σ id) = G'.circle i) ∧ ∀ a, G.sign a = G'.sign (σ a) := by
  obtain ⟨G, hG⟩ := D.exists_gaussDiagram fun i s _ _ => D.localWrithe (D i s) = 1
  exact ⟨G, Virtual.IsGaussDiagramOfCrossings.iff_exists_equiv hG⟩
