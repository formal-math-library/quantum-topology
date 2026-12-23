/-
Bordered codes are kept by matches that carry the curves.
-/
import Canon.Lemmas.FloerTheory.BorderedMoves.Matches
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Analytic.CodeTransport
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Export.Loops

/-!
# Codes under matches

A match of diagrams of the torus that carries the arcs carries loop pairs to loop pairs, since
near the puncture it keeps each end.  When it carries the circles as well, a code of the first
diagram is one of the second with the circles renumbered.

## Main results

* `FloerTheory.BorderedUniqueness.isBorderedCodeAt_renumber`: renumbered circles.
* `FloerTheory.BorderedUniqueness.isLoopPair_of_match`: the loops are carried.
* `FloerTheory.BorderedUniqueness.exists_isBorderedCode_of_match`: the code is carried.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric Function HeegaardFloer BorderedFloer BorderedFloer.Gluing
open BorderedFloer.AnalyticDiagramTest FloerTheory.BorderedMoves

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- A code names the circles by their numbers only. -/
theorem isBorderedCodeAt_renumber {M : Type*} [TopologicalSpace M] {S : Set M} {g g' m : ℕ}
    {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M}
    {a' : Fin g' → Circle → M} {b' : Fin (g' + 1) → Circle → M} (σ : Fin g ≃ Fin g')
    (τ : Fin (g + 1) ≃ Fin (g' + 1)) (ha : ∀ i, range (a' (σ i)) = range (a i))
    (hb : ∀ j, range (b' (τ j)) = range (b j)) {p₀ : Fin m}
    {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin g ⊕ Fin 2}
    {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)} {pt : Fin m → M}
    {c : Fin m → OpenPartialHomeomorph S ℂ} {w : M}
    (h : IsBorderedCodeAt S a b l p₀ edge low up P pt c w) :
    IsBorderedCodeAt S a' b' l p₀ edge (Sum.map σ id ∘ low) (τ ∘ up) P pt c w := by
  have hA : (⋃ i, range (a' i)) = ⋃ i, range (a i) :=
    (σ.surjective.iUnion_comp fun i => range (a' i)).symm.trans (iUnion_congr ha)
  have hB : (⋃ j, range (b' j)) = ⋃ j, range (b j) :=
    (τ.surjective.iUnion_comp fun j => range (b' j)).symm.trans (iUnion_congr hb)
  obtain ⟨h1, h2, hrest⟩ := h
  dsimp only [IsBorderedCodeAt] at h1 hrest ⊢
  rw [hA, hB]
  refine ⟨h1, fun p hp => ?_, hrest⟩
  obtain ⟨hl, hu⟩ := h2 p hp
  constructor
  · show pt p ∈ range (Sum.elim a' l (Sum.map σ id (low p)))
    rcases hlp : low p with i | s <;> rw [hlp] at hl
    · exact (ha i).ge hl
    · exact hl
  · show pt p ∈ range (b' (τ (up p)))
    exact (hb _).ge hu

variable {H T : AnalyticBorderedDiagram torusCircle} {γ : Fin 2 → Circle → H.Surface}

/-- **Loop pairs are carried** by matches of the arcs. -/
theorem isLoopPair_of_match (hγ : IsLoopPair H γ) (e : SurfaceMatch H T) (hc : e.MatchesArcs) :
    IsLoopPair T fun s => e.map ∘ γ s := by
  obtain ⟨δ, hδ, g, hg⟩ := e.exists_endRadius
  intro s
  obtain ⟨hemb, hran, h1, hback⟩ := hγ s
  refine ⟨e.map.toHomeomorph.isEmbedding.comp hemb, by rw [range_comp, hran, hc s],
    (congrArg e.map h1).trans e.map_puncture, ?_⟩
  have hnhds : H.endChart.symm '' ball 0 δ ∈ 𝓝 (γ s 1) :=
    h1 ▸ endDisc_mem_nhds (H := H) ⟨hδ.1, hδ.2.le⟩
  have hcont : Tendsto (fun t : ℝ => γ s (Circle.exp (2 * π * -t))) (𝓝[>] 0) (𝓝 (γ s 1)) := by
    have hct : ContinuousAt (fun t : ℝ => γ s (Circle.exp (2 * π * -t))) 0 :=
      (hemb.continuous.comp (Circle.exp.continuous.comp (by fun_prop))).continuousAt
    have h' := hct.tendsto
    simp only [neg_zero, mul_zero, Circle.exp_zero] at h'
    exact h'.mono_left nhdsWithin_le_nhds
  filter_upwards [hback, hcont.eventually_mem hnhds] with t ⟨r, hr, he⟩ hmem
  rw [he, chartPolar_mem_ball_iff H ⟨hr.1.le, hr.2⟩ hδ.2.le] at hmem
  obtain ⟨hgI, hge⟩ := (hg (backEnd s)).2.2 r ⟨hr.1, hmem.le⟩
  exact ⟨_, hgI, (congrArg e.map he).trans hge⟩

variable {m : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin H.alphaCount ⊕ Fin 2} {up : Fin m → Fin (H.alphaCount + 1)}
  {P : Finset (Fin m × ZMod 4)}

/-- **Codes are carried** by matches of the circles, the circles renumbered. -/
theorem exists_isBorderedCode_of_match
    (hX : IsBorderedCode univ H.alpha (upperCircles H) γ p₀ edge low up P)
    (e : SurfaceMatch H T) (ha : e.MatchesAlpha) (hb : e.MatchesBeta) :
    ∃ (σ : Fin H.alphaCount ≃ Fin T.alphaCount)
      (τ : Fin (H.alphaCount + 1) ≃ Fin (T.alphaCount + 1)),
      (∀ i, e.map '' range (H.alpha i) = range (T.alpha (σ i))) ∧
      (∀ j, e.map '' range (upperCircles H j) = range (upperCircles T (τ j))) ∧
      IsBorderedCode univ T.alpha (upperCircles T) (fun s => e.map ∘ γ s) p₀ edge
        (Sum.map σ id ∘ low) (τ ∘ up) P := by
  obtain ⟨σ, hσ⟩ := ha
  obtain ⟨τ, hτ⟩ := hb
  obtain ⟨pt, c, w, h⟩ := hX
  set τ' : Fin (H.alphaCount + 1) ≃ Fin (T.alphaCount + 1) :=
    ((finCongr (add_comm _ _)).trans τ).trans (finCongr (add_comm _ _))
  have hτ' : ∀ j, e.map '' range (upperCircles H j) = range (upperCircles T (τ' j)) := fun j =>
    hτ _
  let Φ : T.Surface ≃ₜ (univ : Set H.Surface) :=
    e.map.symm.toHomeomorph.trans (Homeomorph.Set.univ _).symm
  have hmem : ∀ (A : Set H.Surface) (x : T.Surface),
      x ∈ e.map '' A ↔ e.map.symm x ∈ A := fun A x =>
    ⟨fun ⟨y, hy, he⟩ => he ▸ (e.map.symm_apply_apply y).symm ▸ hy,
      fun hx => ⟨_, hx, e.map.apply_symm_apply x⟩⟩
  obtain ⟨pt', w', -, -, h'⟩ := isBorderedCodeAt_pullback Φ (a' := fun i => T.alpha (σ i))
    (b' := fun j => upperCircles T (τ' j)) (l' := fun s => e.map ∘ γ s)
    (fun i x => by rw [← hσ]; exact hmem _ x) (fun j x => by rw [← hτ']; exact hmem _ x)
    (fun s u => e.map.symm_apply_apply _) (subset_univ _) h
  exact ⟨σ, τ', hσ, hτ', pt', _, w',
    isBorderedCodeAt_renumber σ τ' (fun _ => rfl) (fun _ => rfl) h'⟩

end FloerTheory.BorderedUniqueness

end
