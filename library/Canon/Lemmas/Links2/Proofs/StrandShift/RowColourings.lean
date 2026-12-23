import Canon.Other.Proofs.Lemmas.QuantumInvariant.Comb.Colourings
import Canon.WRT.Colouring

/-!
# Colourings of a row of petals

A row of petals is the graph with vertices `0, …, 2 g - 1` on a line, the edges of the line, one of
them before the first vertex and one after the last, and for every `i < g` a petal from the vertex
`2 i` to the vertex `2 i + 1`. The proofs list its colourings at level `k` as pairs of the colours
of the petals and of those of the line (`Canon.StrandShift.rowColourings`). These are the official
colourings (`WRT.colourings`) of this graph in the `SU(2)` theory at `r = k + 2`, with the colours
`0` and `c` at its two ends.
-/

namespace Published2.Links.StrandShift

/-- The edges at the vertices of a row of petals: the line before the vertex, the petal, the line
after the vertex. -/
def rowEnds (g : ℕ) (t : Fin (2 * g)) : Fin 3 → Fin g ⊕ Fin (2 * g + 1) :=
  ![.inr t.castSucc, .inl ⟨t / 2, by omega⟩, .inr t.succ]

/-- The first and the last edge of the line of a row of petals. -/
def rowLeg (g : ℕ) : Fin 2 → Fin g ⊕ Fin (2 * g + 1) :=
  ![.inr 0, .inr (Fin.last (2 * g))]

/-- The colours of all edges, from those of the petals and those of the line. -/
def rowColour {g k : ℕ} (x : (_ : Fin g → Fin (k + 1)) × (Fin (2 * g + 1) → Fin (k + 1))) :
    Fin g ⊕ Fin (2 * g + 1) → ℕ :=
  Sum.elim (fun i => x.1 i) fun t => x.2 t

/-- The bound on the colours at an even level is half the level. -/
theorem colourLevel_two_mul (r : ℕ) : WRT.colourLevel (2 * r) = r := by
  simp [WRT.colourLevel, Nat.not_odd_iff_even]

/-- A colouring of the edges of a row of petals by colours up to `k` is one of the proofs exactly if
it is an official one. -/
theorem rowColour_mem_iff {g k c : ℕ}
    (x : (_ : Fin g → Fin (k + 1)) × (Fin (2 * g + 1) → Fin (k + 1))) :
    rowColour x ∈ WRT.colourings (2 * (k + 2)) (rowEnds g) (rowLeg g) ![0, c] ↔
      x ∈ Canon.StrandShift.rowColourings g k c := by
  have hv (a b d : Fin (k + 1)) :
      TuraevViro.Admissible (k + 2) a b d ↔ Canon.TL.truncatedCG k a b d = 1 := by
    simp only [TuraevViro.Admissible, Canon.TL.truncatedCG, Nat.even_iff]
    have := a.2
    have := b.2
    have := d.2
    split_ifs <;> simp <;> omega
  simp only [WRT.colourings, colourLevel_two_mul, Set.mem_ofPred_eq, Canon.StrandShift.rowColourings,
    Finset.mem_sigma, Finset.mem_univ, true_and, Canon.TL.colourPaths, Finset.mem_filter]
  constructor
  · rintro ⟨-, h, h'⟩
    exact ⟨h' 0, h' 1, fun t => (hv _ _ _).1 (h t)⟩
  · rintro ⟨h0, h1, h⟩
    refine ⟨fun e => ⟨?_, fun ho => absurd ho (by simp [Nat.not_odd_iff_even])⟩,
      fun t => (hv _ _ _).2 (h t), fun i => ?_⟩
    · rcases e with i | t
      · have := (x.1 i).2
        show (x.1 i : ℕ) + 2 ≤ k + 2
        omega
      · have := (x.2 t).2
        show (x.2 t : ℕ) + 2 ≤ k + 2
        omega
    · fin_cases i
      · exact h0
      · exact h1

/-- The colourings of a row of `g` petals in the proofs are the official colourings of this graph
at the level `2 (k + 2)`, with the colours `0` and `c` at its ends. -/
theorem bijOn_rowColour (g k c : ℕ) :
    Set.BijOn rowColour
      (Canon.StrandShift.rowColourings g k c :
        Set ((_ : Fin g → Fin (k + 1)) × (Fin (2 * g + 1) → Fin (k + 1))))
      (WRT.colourings (2 * (k + 2)) (rowEnds g) (rowLeg g) ![0, c]) := by
  refine ⟨fun x hx => (rowColour_mem_iff x).2 hx, fun x _ y _ h => ?_, fun σ hσ => ?_⟩
  · obtain ⟨a, p⟩ := x
    obtain ⟨b, q⟩ := y
    obtain rfl : a = b := funext fun i => Fin.ext (congrFun h (.inl i))
    obtain rfl : p = q := funext fun i => Fin.ext (congrFun h (.inr i))
    rfl
  · have hlt (e) : σ e < k + 1 := by
      have := (hσ.1 e).1
      rw [colourLevel_two_mul] at this
      omega
    have hx : rowColour ⟨fun i => ⟨σ (.inl i), hlt _⟩, fun t => ⟨σ (.inr t), hlt _⟩⟩ = σ :=
      funext fun e => by cases e <;> rfl
    exact ⟨_, (rowColour_mem_iff _).1 (by rwa [hx]), hx⟩

end Published2.Links.StrandShift
