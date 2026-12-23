/-
Joining the ends of a diagram of a Kirby tangle by arcs through dotted unknots.
-/
import Canon.Lemmas.Kirby.SignatureInvariance

/-!
# Diagrams whose ends are joined

A diagram with pairs of ends represents a 4-dimensional 2-handlebody built on a thickened
3-dimensional handlebody, which has a handle of index one for each pair.  These handles are drawn as
dotted unknots: a pair of ends is joined by an arc that runs through one.  This keeps the signature.

## Main results

* `Kirby.KirbyDiagram.signature_congr`: the signature only depends on the charges that vanish at the
  ends.
* `Kirby.KirbyDiagram.signature_closeBelow`, `Kirby.KirbyDiagram.signature_closeAbove`: the
  signature when two ends at the bottom or at the top are joined.
-/

noncomputable section

namespace Kirby.KirbyDiagram

/-- The columns of a zero tuple of rows are zero. -/
theorem columns_zero (N a : ℕ) :
    (columns fun (_ : Fin N) (_ : Fin a) => (0 : ℝ)) = List.replicate a 0 :=
  List.ofFn_const a _

/-- Diagrams with the same linking of the charges that vanish at the ends have the same
signature. -/
theorem signature_congr {a b a' b' : ℕ} {D : KirbyDiagram a b} {D' : KirbyDiagram a' b'}
    (h : ∀ N G, charges (outerProduct N) D (List.replicate a 0) (List.replicate b 0) G ↔
      charges (outerProduct N) D' (List.replicate a' 0) (List.replicate b' 0) G) :
    D.signature = D'.signature := by
  have hp : sigPos ((linkingForm D).restrict (cycleSpace D)) =
      sigPos ((linkingForm D').restrict (cycleSpace D')) := eq_of_forall_le_iff fun N => by
    simp only [le_sigPos_signature_iff, columns_zero, h]
  have hn : sigNeg ((linkingForm D).restrict (cycleSpace D)) =
      sigNeg ((linkingForm D').restrict (cycleSpace D')) := eq_of_forall_le_iff fun N => by
    simp only [le_sigNeg_signature_iff, columns_zero, h]
  rw [signature, signature, hp, hn]

/-- A pair of bottom ends joined by an arc through a dotted unknot carries no charge. -/
theorem signature_closeBelow {a b : ℕ} (D : KirbyDiagram (a + 2) b) :
    (((KirbyDiagram.id a).tensor (cup.comp ((KirbyDiagram.id 1).tensor (ring 1)))).comp
      D).signature = D.signature := by
  refine signature_congr fun N G => ?_
  constructor
  · rintro ⟨Z, _, _, rfl, ⟨X₁, X₂, Y₁, Y₂, _, _, h, rfl, rfl, ⟨rfl, h', rfl⟩, W, _, _, rfl,
      ⟨rfl, ⟨c, rfl⟩, rfl⟩, A, B, A', B', _, _, e, rfl, rfl, ⟨rfl, hA, rfl⟩, hB, h0, rfl, rfl⟩, hD⟩
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hA
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hB
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain rfl : c = 0 := by simpa using h0
    rw [List.append_nil] at h
    subst h
    rw [List.replicate_add]
    simpa [List.replicate_succ] using hD
  · intro hD
    refine ⟨List.replicate (a + 2) 0, 0, G, (zero_add G).symm, ⟨List.replicate a 0, [],
      List.replicate a 0, [0, 0], 0, 0, (List.append_nil _).symm, List.replicate_add .., ?_,
      ⟨rfl, List.length_replicate, rfl⟩, [0, 0], 0, 0, ?_, ⟨rfl, ⟨0, by simp⟩, rfl⟩, [0], [0], [0],
      [0], 0, 0, rfl, rfl, ?_, ⟨rfl, rfl, rfl⟩, rfl, by simp, rfl, rfl⟩, hD⟩
    all_goals simp

/-- A pair of top ends joined by an arc through a dotted unknot carries no charge. -/
theorem signature_closeAbove {a b : ℕ} (D : KirbyDiagram a (b + 2)) :
    (D.comp ((KirbyDiagram.id b).tensor
      (((KirbyDiagram.id 1).tensor (ring 1)).comp cap))).signature = D.signature := by
  refine signature_congr fun N G => ?_
  constructor
  · rintro ⟨Z, _, _, rfl, hD, X₁, X₂, Y₁, Y₂, _, _, rfl, h, rfl, ⟨rfl, h', rfl⟩, W, _, _, rfl,
      ⟨A, B, A', B', _, _, rfl, e, rfl, ⟨rfl, hA, rfl⟩, hB, h0, rfl, rfl⟩, rfl, ⟨c, rfl⟩, rfl⟩
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hA
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hB
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain rfl : c = 0 := by simpa using h0
    rw [List.append_nil] at h
    subst h
    rw [List.replicate_add]
    simpa [List.replicate_succ] using hD
  · intro hD
    refine ⟨List.replicate (b + 2) 0, G, 0, (add_zero G).symm, hD, List.replicate b 0, [0, 0],
      List.replicate b 0, [], 0, 0, List.replicate_add .., (List.append_nil _).symm, ?_,
      ⟨rfl, List.length_replicate, rfl⟩, [0, 0], 0, 0, ?_, ⟨[0], [0], [0], [0], 0, 0, rfl, rfl, ?_,
        ⟨rfl, rfl, rfl⟩, rfl, by simp, rfl, rfl⟩, rfl, ⟨0, by simp⟩, rfl⟩
    all_goals simp

end Kirby.KirbyDiagram

end
