/-
Induction over the planar codes with a given number of crossings.
-/
import Canon.Lemmas.Diagram.Depth
import Canon.Lemmas.Diagram.ReducibleFace
import Canon.Lemmas.Diagram.TriangleDepth
import Canon.Lemmas.FurtherProofs.RationalSurgery.Diagram.SkeinTriples

/-!
# Induction over the planar codes with a given number of crossings

A link diagram in the plane with at least one crossing can be changed, by changes of crossings
and by moves of a strand across a triangle, neither of which alters the number of crossings, into
a diagram with a curl or with a face with two sides whose two strands lie one above the other:
a diagram in which a first or a second Reidemeister move removes crossings.  This file proves
that statement for planar codes, as an induction principle.

A planar code has a depth function on its faces (`Diagram.PD.IsPlanar.exists_depth`), and a
planar code with a depth function has a curl, a face with two sides, or a triangle with a top
corner (`Diagram.PD.IsPlanar.exists_curl_or_bigon_or_triangle`).  A change of a crossing keeps
the depth function, and makes the two strands of a face with two sides lie one above the other,
or the three strands of a triangle lie in three layers.  A move of a strand across a triangle
with a top corner gives a code with a depth function of smaller sum
(`Diagram.PD.exists_depth_flipTriangle`); the induction runs on that sum.

## Main results

* `Diagram.PD.IsPlanar.shadow_induction`: the induction principle.
-/

namespace FurtherProofs.RationalSurgery.Diagram.PD

open _root_.Diagram _root_.Diagram.PD
open FurtherProofs.RationalSurgery

/-- A depth function of a code is a depth function of the code with a crossing changed. -/
theorem IsDepth.crossingChange {D : PD} {l : D.Dart → ℕ} (hl : D.IsDepth l) (c : D.Crossing) :
    (D.crossingChange c).IsDepth l := hl

/-- The labels of the darts after the change of a crossing. -/
theorem crossingChange_isOver (D : PD) (c : D.Crossing) (d : D.Dart) :
    (D.crossingChange c).isOver d = if d.1 = c then !D.isOver d else D.isOver d := rfl

/-- **Induction over the planar codes with `n` crossings.**  Let `n` be positive, and let `E`
be a property of codes such that, among the planar codes with `n` crossings,

* `E` holds for a code as soon as it holds for the code with one crossing changed;
* `E` holds for every code with a curl;
* `E` holds for every code with a face with two sides at two different crossings, one strand
  of which passes over the other at both crossings;
* `E` holds for a code with a triangle at three different crossings whose strands lie in three
  layers as soon as it holds for the code with a strand moved across that triangle.

Then `E` holds for every planar code with `n` crossings. -/
theorem IsPlanar.shadow_induction {E : PD → Prop} {n : ℕ}
    (hcc : ∀ (D : PD) (c : D.Crossing), D.IsPlanar → D.numCrossings = n →
      E (D.crossingChange c) → E D)
    (hcurl : ∀ (D : PD) (d : D.Dart), D.IsPlanar → D.numCrossings = n →
      D.edge d = D.rot d → E D)
    (hbigon : ∀ (D : PD) (a b : D.Dart), D.IsPlanar → D.numCrossings = n → a.1 ≠ b.1 →
      D.edge (D.rot a) = b → D.edge (D.rot b) = a → D.isOver a ≠ D.isOver b → E D)
    (htri : ∀ (D : PD) (a b c : D.Dart), D.IsPlanar → D.numCrossings = n →
      a.1 ≠ b.1 → b.1 ≠ c.1 → a.1 ≠ c.1 →
      D.edge (D.rot a) = b → D.edge (D.rot b) = c → D.edge (D.rot c) = a →
      ¬ (D.isOver a = D.isOver b ∧ D.isOver b = D.isOver c) → E (D.flipTriangle a b c) → E D)
    (D : PD) (hD : D.IsPlanar) (hn : D.numCrossings = n) (hpos : 0 < n) : E D := by
  have key : ∀ (N : ℕ) (D : PD) (l : D.Dart → ℕ), D.IsPlanar → D.numCrossings = n →
      D.IsDepth l → ∑ d, l d = N → E D := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro D l hD hn hl hN
      -- a triangle with a top corner and strands in three layers: the move lowers the sum
      have flip : ∀ (D' : PD) (a b c : D'.Dart) (l : D'.Dart → ℕ), D'.IsPlanar →
          D'.numCrossings = n → D'.IsDepth l → ∑ d, l d = N → a.1 ≠ b.1 → b.1 ≠ c.1 → a.1 ≠ c.1 →
          D'.edge (D'.rot a) = b → D'.edge (D'.rot b) = c → D'.edge (D'.rot c) = a →
          l (D'.rot a) = l a + 1 ∧ l (D'.rot a) = l (D'.rot (D'.rot a)) + 1 ∧
            l (D'.rot a) = l (D'.rot (D'.rot (D'.rot a))) + 2 →
          ¬ (D'.isOver a = D'.isOver b ∧ D'.isOver b = D'.isOver c) → E D' := by
        intro D' a b c l hD' hn' hl' hN' hab hbc hac h1 h2 h3 hT ho
        obtain ⟨l', hf, hs, hd, hb, hlt⟩ := exists_depth_flipTriangle hD' hab hbc hac h1 h2 h3
          hl'.1 hl'.2.1 hl'.2.2.1 hl'.2.2.2 hT
        exact htri D' a b c hD' hn' hab hbc hac h1 h2 h3 ho
          (ih _ (hN' ▸ hlt) (D'.flipTriangle a b c) l'
            ((isPlanar_flipTriangle_iff hab hbc hac h1 h2 h3).2 hD') hn' ⟨hf, hs, hd, hb⟩ rfl)
      rcases hD.exists_curl_or_bigon_or_triangle (hn ▸ hpos) hl with
        ⟨d, hd⟩ | ⟨a, b, hab, h1, h2⟩ | ⟨a, b, c, hab, hbc, hac, h1, h2, h3, hT⟩
      · exact hcurl D d hD hn hd
      · by_cases ho : D.isOver a = D.isOver b
        · refine hcc D a.1 hD hn (hbigon (D.crossingChange a.1) a b
            ((crossingChange_isPlanar_iff D a.1).2 hD) hn hab h1 h2 ?_)
          rw [crossingChange_isOver, crossingChange_isOver, if_pos rfl, if_neg (Ne.symm hab), ho]
          cases D.isOver b <;> simp
        · exact hbigon D a b hD hn hab h1 h2 ho
      · by_cases ho : D.isOver a = D.isOver b ∧ D.isOver b = D.isOver c
        · refine hcc D a.1 hD hn (flip (D.crossingChange a.1) a b c l
            ((crossingChange_isPlanar_iff D a.1).2 hD) hn (hl.crossingChange a.1) hN hab hbc hac
            h1 h2 h3 hT ?_)
          rw [crossingChange_isOver, crossingChange_isOver, if_pos rfl, if_neg (Ne.symm hab),
            ho.1]
          intro h
          cases hb : D.isOver b <;> simp [hb] at h
        · exact flip D a b c l hD hn hl hN hab hbc hac h1 h2 h3 hT ho
  obtain ⟨l, hl⟩ := hD.exists_depth
  exact key _ D l hD hn hl rfl

end FurtherProofs.RationalSurgery.Diagram.PD
