/-
The quantum invariants of sl₂ of the connected sums of figure-eight knots.
-/
import Canon.Bridge.Proofs.KnotPolynomial.BraidJones
import Canon.Bridge.Proofs.QuantumLie.KillingColouredBracket
import Canon.Lemmas.FurtherProofs.FigureEightSurgery.Word

/-!
# The coloured invariants of connected sums of figure-eight knots

The quantum invariant of `sl₂` on the closure of the word of a connected sum of figure-eight knots,
coloured by the module of dimension `k + 1`, is the value of the coloured Jones polynomial of the
word for that dimension.

## Main results

* `FurtherProofs.FigureEight.isKnotDiagram_sumWord`: the closure of the word is a knot diagram.
* `FurtherProofs.FigureEight.braidValue_sumWord`: the coloured invariant.
-/

noncomputable section

namespace FurtherProofs.FigureEight

open QuantumGroup QuantumInvariant IsLinkValue LaurentPolynomial ColoredJones

/-- Every index of a letter occurs in the word. -/
theorem exists_mem_sumWord (p i : ℕ) (hi : i < 2 * p) : ∃ y ∈ sumWord p, (y.1 : ℕ) = i := by
  induction p with
  | zero => omega
  | succ p ih =>
    rw [sumWord_succ]
    rcases Nat.lt_or_ge i (2 * p) with h | h
    · obtain ⟨y, hy, hyi⟩ := ih h
      exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem hy), by simpa [Braid.shiftLetter]⟩
    · obtain ⟨y, hy, hyi⟩ : ∃ y ∈ knotWord, 2 * p + (y.1 : ℕ) = i := by
        obtain rfl | rfl : i = 2 * p ∨ i = 2 * p + 1 := by omega
        · exact ⟨(0, true), by decide, rfl⟩
        · exact ⟨(1, false), by decide, rfl⟩
      exact ⟨_, List.mem_append_right _ (List.mem_map_of_mem hy), hyi⟩

/-- The letters of the word go up one by one. -/
theorem isAscending_sumWord (p : ℕ) : Canon.BraidWord.IsAscending (sumWord p) := by
  have h8 : Canon.BraidWord.IsAscending (n := 3) knotWord := by
    intro a x b h
    rcases a with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, a⟩⟩⟩⟩ <;>
      simp only [knotWord, List.nil_append, List.cons_append, List.cons.injEq] at h
    · exact Or.inl (by rw [← h.1]; rfl)
    · exact Or.inr ⟨a₀, by simp, by rw [← h.1, ← h.2.1]; decide⟩
    · exact Or.inl (by rw [← h.2.2.1]; rfl)
    · exact Or.inr ⟨a₀, by simp, by rw [← h.1, ← h.2.2.2.1]; decide⟩
    · simp at h
  induction p with
  | zero => exact fun a x b h => absurd h (by simp [sumWord])
  | succ p ih =>
    -- the letters of the last summand
    have H : ∀ (c : List (Fin (3 - 1) × Bool)) x b, knotWord = c ++ x :: b →
        2 * p + (x.1 : ℕ) = 0 ∨ ∃ y ∈ (sumWord p).map (Braid.shiftLetter (N := 2 * p + 2 + 1) 0
          (by omega)) ++ c.map (Braid.shiftLetter (2 * p) (by omega)),
            2 * p + (x.1 : ℕ) ≤ (y.1 : ℕ) + 1 := by
      intro c x b h
      rcases h8 c x b h with hx | ⟨y, hy, hxy⟩
      · rcases Nat.eq_zero_or_pos p with rfl | hp
        · exact Or.inl (by omega)
        · obtain ⟨y, hy, hyi⟩ := exists_mem_sumWord p (2 * p - 1) (by omega)
          refine Or.inr ⟨_, List.mem_append_left _ (List.mem_map_of_mem hy), ?_⟩
          simp only [Braid.shiftLetter]
          omega
      · refine Or.inr ⟨_, List.mem_append_right _ (List.mem_map_of_mem hy), ?_⟩
        simp only [Braid.shiftLetter]
        omega
    intro a x b h
    rw [sumWord_succ] at h
    rcases List.append_eq_append_iff.1 h with ⟨c, rfl, hc⟩ | ⟨c, hc, hd⟩
    · obtain ⟨c', l, hw, rfl, hl⟩ := List.map_eq_append_iff.1 hc
      obtain ⟨x', b', rfl, rfl, -⟩ := List.map_eq_cons_iff.1 hl
      exact H c' x' b' hw
    · rcases c with _ | ⟨z, c⟩
      · obtain ⟨x', b', hw, rfl, -⟩ := List.map_eq_cons_iff.1 hd.symm
        have h1 := H [] x' b' hw
        rw [List.map_nil, List.append_nil, hc, List.append_nil] at h1
        exact h1
      · obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 hd
        obtain ⟨a', l, hw, rfl, hl⟩ := List.map_eq_append_iff.1 hc
        obtain ⟨x', b', rfl, rfl, -⟩ := List.map_eq_cons_iff.1 hl
        rcases ih a' x' b' hw with h1 | ⟨y, hy, h1⟩
        · exact Or.inl (by simp only [Braid.shiftLetter]; omega)
        · refine Or.inr ⟨_, List.mem_map_of_mem hy, ?_⟩
          simp only [Braid.shiftLetter]
          omega

/-- The closure of the word is the diagram of a knot. -/
theorem isKnotDiagram_sumWord (p : ℕ) :
    (Canon.BraidWord.closureDiagram (sumWord p)).IsKnotDiagram := by
  have h := subsingleton_component_sumWord p
  refine (Canon.BraidWord.numComponents_closureDiagram (sumWord p)).trans
    (Nat.card_eq_one_iff_unique.2 ⟨⟨fun x y => ?_⟩, ⟨Quotient.mk _ 0⟩⟩)
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y =>
      refine Quotient.sound ?_
      have h1 : (Braid.strandPerm (sumWord p)).SameCycle x y := Quotient.exact
        (h.elim (ReshetikhinTuraev.Component.mk _ x) (ReshetikhinTuraev.Component.mk _ y))
      rwa [← Braid.inv_toPerm_ofWord, Equiv.Perm.sameCycle_inv] at h1

section Word

variable {K : Type} [Field K] [CharZero K] {s : Kˣ}
  (hs : Function.Injective (Canon.evalLaurent (s ^ (CartanDatum.typeA 1).index)))
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ρ : Uq K (s ^ (CartanDatum.typeA 1).index) (RootDatum.rootLattice (CartanDatum.typeA 1))
    →ₐ[K] Matrix ι ι K}
  {col : ι → Fin 1 → ℤ} (hcol : IsHighestWeightSum (CartanDatum.typeA 1) s ρ col)

include hs hcol in
/-- The connected sum coloured by the module `V_k` has the value of its coloured Jones polynomial
for the dimension `k + 1`. -/
theorem braidValue_sumWord {p : ℕ} (hp : p ≠ 0) (k : ℕ) (hk : (fun _ => (k : ℤ)) ∈ Set.range col) :
    braidValue (CartanDatum.typeA 1) s ρ col (braiding (CartanDatum.typeA 1) s ρ ρ [0]) (sumWord p)
        (fun _ μ => if (fun _ => (k : ℤ)) = μ then 1 else 0) =
      eval₂ (Int.castRingHom K) s (invert (framed (k + 1) (2 * p + 1) (sumWord p))) := by
  have h := isColouredInvariant_braidValue_indicator hs hcol (J := Unit) (fun _ => k)
    (fun _ _ _ => rfl) (sumWord p) (fun _ => ()) (fun _ => hk)
  have h1 := (Canon.RankOneBridge.isColouredInvariant_iff_eval_framedColoredJones (s := s) rfl
    (n := 2 * p + 1) (by omega) (hw := Canon.MelvinMorton.isTouched_of_isKnotDiagram (by omega)
      (isKnotDiagram_sumWord p)) (isAscending_sumWord p) (fun _ => rfl)
    (nC := fun _ => k + 1) (fun _ => rfl) _).1 h
  have hK := isKnotDiagram_sumWord p
  have hcard : Fintype.card (Canon.BraidWord.closureDiagram (sumWord p)).Component = 1 :=
    (Canon.UnorientedDiagram.card_component_eq_numComponents _).trans hK
  have hsub : Subsingleton (Canon.BraidWord.closureDiagram (sumWord p)).Component :=
    Fintype.card_le_one_iff_subsingleton.1 hcard.le
  have h2 := coloredJones_closureDiagram (sumWord p) hK (k + 1)
  rw [unnormalized, wordExponent_sumWord, mul_zero, T_zero, one_mul] at h2
  have hself : ∀ x, (Canon.BraidWord.closureDiagram (sumWord p)).selfWrithe x = 0 := fun x => by
    rw [← wordExponent_sumWord p, ← writhe_closureDiagram_eq_wordExponent]
    refine Finset.sum_congr (Finset.filter_true_of_mem fun _ _ => ?_) fun _ _ => rfl
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  rw [h1, ← h2, Canon.LinkDiagram.framedColoredJones, Canon.LinkDiagram.coloredJones]
  simp only [hself, Finset.prod_const, Finset.card_univ, hcard, pow_one,
    writhe_closureDiagram_eq_wordExponent, wordExponent_sumWord, mul_zero, neg_zero, T_zero,
    mul_one, zero_add, add_zero]

end Word

end FurtherProofs.FigureEight
