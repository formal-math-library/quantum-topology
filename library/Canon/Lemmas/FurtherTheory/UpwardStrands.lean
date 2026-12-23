/-
The combinatorial integral with the strands of all levels taken upwards.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramValue

/-!
# The combinatorial integral with the strands of all levels taken upwards

The combinatorial integral of a diagram takes the strands of every level downwards and turns over
those that are directed upwards.  One may as well take them upwards and turn over those that are
directed downwards, level by level, and then follow every strand from its bottom to its top.

* `FurtherTheory.glue_prod_levelValue`: strands are turned over level by level.
* `FurtherTheory.composite_eq_glue_upward`: both ways give the same composite.
-/

namespace FurtherTheory

open StrandChord Kontsevich
open StrandChord.CompletedChordAlgebra (glue SupportedOn)

variable {R : Type*} [CommRing R] [Algebra ℚ R] {k : ℕ} (D : ParenthesizedDiagram k)

/-- The short strands of a diagram are turned over level by level, as those of different levels are
different. -/
theorem glue_prod_levelValue (Φ : CompletedChordAlgebra R (Fin 3)) (r : D.Strand → Bool) :
    glue R (fun s => (s, 0)) r (List.ofFn (D.levelValue Φ)).prod =
      (List.ofFn fun j => glue R (fun s => (s, 0)) r (D.levelValue Φ j)).prod := by
  have hp : Function.Injective fun s : D.Strand => (s, 0) := fun _ _ h => (Prod.mk.inj h).1
  have key : ∀ l : List (Fin D.levels.length), l.Pairwise (· < ·) →
      glue R (fun s => (s, 0)) r (l.map (D.levelValue Φ)).prod =
          (l.map fun j => glue R (fun s => (s, 0)) r (D.levelValue Φ j)).prod ∧
        SupportedOn R {s : D.Strand | ∃ j ∈ l, s.1.1 = ((j : Fin D.levels.length) : ℕ)}
          (l.map (D.levelValue Φ)).prod := by
    intro l hl
    induction l with
    | nil =>
      refine ⟨CompletedChordAlgebra.glue_one hp r, ?_⟩
      have h1 := CompletedChordAlgebra.supportedOn_pull (R := R)
        (fun _ : D.Strand => (none : Option (Fin 1))) 1
      rw [map_one] at h1
      exact h1.mono fun s hs => absurd rfl hs
    | cons a l ih =>
      rw [List.pairwise_cons] at hl
      obtain ⟨h1, h2⟩ := ih hl.2
      simp only [List.map_cons, List.prod_cons]
      refine ⟨?_, ((D.supportedOn_levelValue Φ a).mono ?_).mul (h2.mono ?_)⟩
      · rw [CompletedChordAlgebra.glue_mul_of_supportedOn hp ?_ (D.supportedOn_levelValue Φ a) h2,
          h1]
        rintro s hs t ⟨j, hj, ht⟩ rfl
        exact absurd (Fin.ext (hs.symm.trans ht)) (hl.1 j hj).ne
      · exact fun s hs => ⟨a, List.mem_cons_self, hs⟩
      · exact fun s ⟨j, hj, ht⟩ => ⟨j, List.mem_cons_of_mem _ hj, ht⟩
  rw [List.ofFn_eq_map, List.ofFn_eq_map]
  exact (key _ (List.pairwise_lt_finRange _)).1

/-- **The strands of all levels may be taken upwards**: turning over those directed downwards, level
by level, and then every strand, turns over those directed upwards. -/
theorem composite_eq_glue_upward (Φ : CompletedChordAlgebra R (Fin 3)) :
    D.composite Φ = glue R (fun s => (s, 0)) (fun _ => true)
      (List.ofFn fun j => glue R (fun s => (s, 0)) (fun s => !D.isUp s.1)
        (D.levelValue Φ j)).prod := by
  have hp : Function.Injective fun s : D.Strand => (s, 0) := fun _ _ h => (Prod.mk.inj h).1
  rw [← glue_prod_levelValue]
  exact (CompletedChordAlgebra.glue_glue R hp hp _ _ hp (fun _ => rfl)
    (fun _ _ _ h => absurd h (lt_irrefl _)) (fun s => by cases D.isUp s.1 <;> rfl) _).symm

end FurtherTheory
