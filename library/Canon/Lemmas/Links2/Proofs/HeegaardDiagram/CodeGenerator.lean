/-
The generators of a code and those of a pointed Heegaard diagram.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.Triangular
import Canon.Topology.ThreeManifold.HeegaardFloer.AdmissibleDiagram

/-!
# Generators of codes and of pointed Heegaard diagrams

A code numbers the crossing points of a Heegaard diagram and records by `circ` the lower and the
upper circle through each of them.  `FloerAnalysis.Gadget.Gen circ` is the type of the sets of
numbers with exactly one crossing point on every circle.  `PointedHeegaardDiagram.Generator` asks
for as many points as there are circles of one kind, and for a point on every circle.  When `circ`
records the circles of a pointed Heegaard diagram, the two are the same sets of points.

## Main statements

* `Published2.Links.HeegaardDiagram.isGenerator_map_iff`: which sets of points are generators.
* `Published2.Links.HeegaardDiagram.genEquiv`: the bijection of the generators.
-/

namespace Published2.Links.HeegaardDiagram

/-- A map from a finite set to `n` elements takes every value exactly once if and only if it takes
every value and the set has `n` elements. -/
theorem card_filter_eq_one_iff {X : Type*} {n : ℕ} (s : Finset X) (f : X → Fin n) :
    (∀ i, (s.filter fun p => f p = i).card = 1) ↔ s.card = n ∧ ∀ i, ∃ p ∈ s, f p = i := by
  have hsum : s.card = ∑ i, (s.filter fun p => f p = i).card :=
    Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
  have hpos : ∀ i, (∃ p ∈ s, f p = i) ↔ 1 ≤ (s.filter fun p => f p = i).card := fun i => by
    rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
    simp [Finset.Nonempty]
  constructor
  · intro h
    exact ⟨by simp [hsum, h], fun i => (hpos i).2 (h i).ge⟩
  · rintro ⟨h, h'⟩ i
    have h1 : ∑ _i : Fin n, 1 = ∑ i, (s.filter fun p => f p = i).card := by
      rw [← hsum, h]
      simp
    exact (((Finset.sum_eq_sum_iff_of_le fun i _ => (hpos i).1 (h' i)).1 h1) i
      (Finset.mem_univ i)).symm

variable (D : PointedHeegaardDiagram) {m : ℕ} (e : D.Point ≃ Fin m)
  {circ : Fin m × Bool → Fin (D.g + D.k - 1)} (hα : ∀ p, circ (e p, false) = D.alphaOf p)
  (hβ : ∀ p, circ (e p, true) = D.betaOf p)

include hα hβ

/-- A set of crossing points is a generator of the code exactly when it is the set of the points of
a generator of the diagram. -/
theorem isGenerator_map_iff (x : Finset D.Point) :
    HeegaardFloer.IsGenerator circ (x.map e.toEmbedding) ↔ ∃ y : D.Generator, y.points = x := by
  have key : ∀ s, (∀ i, ((x.map e.toEmbedding).filter fun p => circ (p, s) = i).card = 1) ↔
      x.card = D.g + D.k - 1 ∧ ∀ i, ∃ p ∈ x, circ (e p, s) = i := fun s => by
    simp only [card_filter_eq_one_iff, Finset.card_map, Finset.mem_map, Equiv.coe_toEmbedding,
      exists_exists_and_eq_and]
  rw [HeegaardFloer.IsGenerator, Bool.forall_bool, key, key]
  simp only [hα, hβ]
  exact ⟨fun h => ⟨⟨x, h.1.1, h.1.2, h.2.2⟩, rfl⟩, by
    rintro ⟨y, rfl⟩
    exact ⟨⟨y.card_points, y.alpha_mem⟩, y.card_points, y.beta_mem⟩⟩

/-- The generators of a pointed Heegaard diagram are the generators of a code that records its
circles: a generator corresponds to the set of the numbers of its points. -/
noncomputable def genEquiv : D.Generator ≃ FloerAnalysis.Gadget.Gen circ :=
  Equiv.ofBijective
    (fun y => ⟨y.points.map e.toEmbedding, (isGenerator_map_iff D e hα hβ _).2 ⟨y, rfl⟩⟩)
    ⟨fun y y' h => by
      have : y.points = y'.points := Finset.map_injective _ (Subtype.ext_iff.1 h)
      cases y
      cases y'
      simpa using this, fun x => by
      have hx : (x.1.map e.symm.toEmbedding).map e.toEmbedding = x.1 := by
        ext
        simp
      obtain ⟨y, hy⟩ := (isGenerator_map_iff D e hα hβ (x.1.map e.symm.toEmbedding)).1
        (by rw [hx]; exact x.2)
      exact ⟨y, Subtype.ext ((congrArg (Finset.map e.toEmbedding) hy).trans hx)⟩⟩

/-- Corresponding generators have the same points. -/
theorem coe_genEquiv (y : D.Generator) :
    (genEquiv D e hα hβ y).1 = y.points.map e.toEmbedding := rfl

end Published2.Links.HeegaardDiagram
