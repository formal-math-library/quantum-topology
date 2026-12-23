import Canon.Lemmas.Links2.Proofs.TrivalentGraph.Embedded
import Canon.WRT.Colouring

/-!
# Colourings of embedded trivalent graphs

The even `p`-admissible colourings of a parametrised trivalent graph, `p ≥ 3` odd, are the official
colourings at the level `p` of the graph with the same incidences and no banded points.

## Main results

* `Published2.Links.TrivalentGraph.IsPresentation.isEvenAdmissibleColouring_iff`
-/

open Function

namespace Published2.Links.TrivalentGraph

variable {X : Type*} [TopologicalSpace X] {V E : Type*} {Γ : Canon.EmbeddedTrivalentGraph X}
  {ends : V → Fin 3 → E} {vert : V → X} {edge : E → Set X} {a : V ≃ Fin Γ.numVertices}
  {b : E ≃ Fin Γ.numEdges} {s : V × Fin 3 → Fin Γ.numEdges × Bool}

/-- Admissibility of a triple of colours does not depend on their order. -/
theorem isAdmissibleTriple_comp {r : ℕ} {c : Fin 3 → ℕ} {π : Fin 3 → Fin 3} (hπ : Injective π)
    (h : Canon.IsAdmissibleTriple r (c 0) (c 1) (c 2)) :
    Canon.IsAdmissibleTriple r (c (π 0)) (c (π 1)) (c (π 2)) := by
  obtain ⟨⟨h0, h1, h2⟩, ⟨h3, h4, h5⟩, h6, h7⟩ := h
  rw [Nat.even_iff] at h6
  have h01 : π 0 ≠ π 1 := hπ.ne (by decide)
  have h02 : π 0 ≠ π 2 := hπ.ne (by decide)
  have h12 : π 1 ≠ π 2 := hπ.ne (by decide)
  unfold Canon.IsAdmissibleTriple
  rw [Nat.even_iff]
  generalize π 0 = x at *
  generalize π 1 = y at *
  generalize π 2 = z at *
  fin_cases x <;> fin_cases y <;> fin_cases z <;> simp at h01 h02 h12 ⊢ <;> omega

/-- **Even admissible colourings.** Let a parametrised trivalent graph and a graph with the
incidences `ends` be the same graph.  A colouring of the parametrised graph is even and
`p`-admissible exactly when `p ≥ 3` is odd and it is an official colouring at the level `p` of the
graph with these incidences and without banded points. -/
theorem IsPresentation.isEvenAdmissibleColouring_iff
    (h : IsPresentation Γ ends vert edge a b s) {p : ℕ} {σ : Fin Γ.numEdges → ℕ} :
    Γ.IsEvenAdmissibleColouring p σ ↔
      (3 ≤ p ∧ Odd p) ∧ σ ∘ b ∈ WRT.colourings p ends Empty.elim Empty.elim := by
  refine and_congr_right fun ⟨hp, hodd⟩ => ?_
  have hlevel : WRT.colourLevel p = p := if_pos hodd
  have hcol : ∀ r : V × Fin 3, σ (s r).1 = σ (b (ends r.1 r.2)) := fun r => by rw [h.fst_eq]
  simp only [WRT.colourings, hlevel, Set.mem_ofPred_eq, comp_apply]
  constructor
  · rintro ⟨hev, htri⟩
    refine ⟨fun e => ⟨?_, fun _ => (hev _).1⟩, fun v => ?_, fun x => x.elim⟩
    · have := (hev (b e)).2
      omega
    · have := htri (a v) (fun k => s (v, k)) (fun k l hkl => congrArg Prod.snd (h.injective hkl))
        fun k => h.endVertex_eq (v, k)
      simp only [hcol] at this
      obtain ⟨⟨h0, h1, h2⟩, ⟨h3, h4, h5⟩, h6, h7⟩ := this
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, h6, by omega⟩
  · rintro ⟨hev, htri, -⟩
    refine ⟨fun e => ?_, fun v q hq hqv => ?_⟩
    · obtain ⟨e, rfl⟩ := b.surjective e
      have := (hev e).1
      exact ⟨(hev e).2 hodd, by omega⟩
    · obtain ⟨v, rfl⟩ := a.surjective v
      choose π hπ using fun k => h.exists_eq (hqv k)
      have hπi : Injective π := fun k l hkl => hq (by rw [← hπ k, ← hπ l, hkl])
      simp only [← hπ, hcol]
      refine isAdmissibleTriple_comp (c := fun k => σ (b (ends v k))) hπi ?_
      obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := htri v
      exact ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, h6, by omega⟩

end Published2.Links.TrivalentGraph
