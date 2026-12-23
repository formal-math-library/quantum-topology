/-
Circuits of explicit diagrams can be checked.
-/
import Canon.FoamCategories.Kirby.TangleWord

/-!
# Circuits of explicit diagrams

A diagram has finitely many segments, so whether a list of them is a circuit of a component is
decidable, and a link without nameless segments has no nameless curve.
-/

namespace FoamCat

variable {r : ℕ} {ls : List (TangleLayer r)}

/-- What holds for all segments is a matter of finitely many places. -/
theorem forall_segmentAt_iff {p : ℕ × ℕ → Segment r → Prop} :
    (∀ s σ, segmentAt ls s = some σ → p s σ) ↔ ∀ j < ls.length,
      ∀ m < ((ls[j]?).elim [] fun l => layerSegments l j).length,
        ∀ σ ∈ segmentAt ls (j, m), p (j, m) σ := by
  refine ⟨fun h j _ m _ σ => h (j, m) σ, fun h s σ hs => ?_⟩
  obtain ⟨l, hl, hm⟩ := Option.bind_eq_some_iff.1 hs
  obtain ⟨hm, -⟩ := List.getElem?_eq_some_iff.1 hm
  exact h s.1 (List.getElem?_eq_some_iff.1 hl).1 s.2 (by simpa [hl] using hm) σ hs

instance (s t : ℕ × ℕ) : Decidable (Follows ls s t) :=
  decidable_of_iff (∃ σ ∈ segmentAt ls s, ∃ τ ∈ segmentAt ls t, σ.head = τ.tail) <| by
    simp [Follows]

instance (c : Option (Fin r)) (path : List (ℕ × ℕ)) : Decidable (IsCycle ls c path) :=
  have (s : ℕ × ℕ) : Decidable (∃ σ, segmentAt ls s = some σ ∧ σ.strand.1 = c) :=
    inferInstanceAs (Decidable (∃ σ ∈ segmentAt ls s, σ.strand.1 = c))
  inferInstanceAs (Decidable (_ ∧ _))

instance (i : Fin r) (path : List (ℕ × ℕ)) : Decidable (IsCircuit ls i path) :=
  have := decidable_of_iff' _ (forall_segmentAt_iff (ls := ls)
    (p := fun s σ => σ.strand.1 = some i → s ∈ path))
  inferInstanceAs (Decidable (_ ∧ _))

/-- Without segments of a component there is no closed curve of it. -/
theorem not_isCycle_of_forall {c : Option (Fin r)} (h : ∀ j < ls.length,
    ∀ m < ((ls[j]?).elim [] fun l => layerSegments l j).length,
      ∀ σ ∈ segmentAt ls (j, m), σ.strand.1 ≠ c) (path : List (ℕ × ℕ)) : ¬ IsCycle ls c path := by
  rintro ⟨hne, -, hs, -⟩
  obtain ⟨s, hs'⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨σ, hσ, e⟩ := hs s hs'
  exact (forall_segmentAt_iff (p := fun _ σ => σ.strand.1 ≠ c)).2 h s σ hσ e

end FoamCat
