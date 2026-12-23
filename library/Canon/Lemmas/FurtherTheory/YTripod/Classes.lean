/-
Homology cylinders presented by three clasps and a commutator.
-/
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ValueClasses
import Canon.Lemmas.FurtherTheory.RealisedLinking
import Canon.Lemmas.FurtherTheory.YTripod.Arcs

/-!
# Homology cylinders presented by three clasps below a commutator

The two double crossings of the commutator are undone afterwards, so the arcs have the linking
numbers of the three clasps, those of the product `F_3 × [-1, 1]`.

## Main results

* `FurtherTheory.YTripod.exists_class`: the diagram presents a class with this linking matrix.
-/

noncomputable section

namespace FurtherTheory.YTripod

open FiniteTypeFoundations

/-- Signed crossings: each top arc and the bottom arc of the same number cross twice. -/
theorem writhe_arcs (σ : Fin 4 → Bool) (x y : ArcIndex 3 3) :
    (arcs σ).writhe (.inl x) (.inl y) =
      (if x = y then 1 else 2) * (Matrix.fromBlocks 0 1 1 0 : Matrix (ArcIndex 3 3) _ ℤ) x y := by
  let t (j i : ℕ) : Option (ArcIndex 3 3 ⊕ Fin 0) :=
    if i < (table.getD j []).length then some (piece (Relations.thread table (j, i))).1 else none
  have ht : ∀ j i x, (j, i) ∈ walk x ↔ t j i = some x := fun j i x => by
    simp only [t, mem_walk, Option.ite_none_right_eq_some, Option.some.injEq]
  let g (l : List Kontsevich.Level) (x y : ArcIndex 3 3 ⊕ Fin 0) : Fin l.length → ℤ := fun j =>
    match l[j].shape with
    | .crossing pos _ i =>
      if (t j i = some x ∧ t j (i + 1) = some y) ∨ (t j i = some y ∧ t j (i + 1) = some x) then
        (if pos then 1 else -1) *
          (if QTangle.isUp (bulletWord tripleWord) l (j, i) =
            QTangle.isUp (bulletWord tripleWord) l (j, i + 1) then 1 else -1)
      else 0
    | _ => 0
  have e : ∀ σ x y, (arcs σ).writhe x y = ∑ j, g (levels σ) x y j :=
    fun σ x y => Finset.sum_congr rfl fun j _ => by
      simp only [g, ← ht]
      cases h : (arcs σ).levels[j].shape <;>
        simp_all [QTangleDecomposition.crossingSign, arcs, QTangleDecomposition.isUp]
  have key : ∀ a b c d, ∀ x y : ArcIndex 3 3, ∑ j, g (levels ![a, b, c, d]) (.inl x) (.inl y) j =
      (if x = y then 1 else 2) * Sum.elim
        (fun i => Sum.elim (fun _ => 0) fun j => if i = j then 1 else 0)
        (fun i => Sum.elim (fun j => if i = j then 1 else 0) fun _ => 0) x y := by
    decide +kernel
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, σ = ![a, b, c, d] :=
    ⟨σ 0, σ 1, σ 2, σ 3, by ext i; fin_cases i <;> rfl⟩
  rw [e, key]
  rfl

/-- The arcs have the places of standard ends. -/
theorem places_arcs (σ : Fin 4 → Bool) (i : ArcIndex 3 3) :
    (arcs σ).entryPlace (.inl i) = endPlace i false ∧
      (arcs σ).exitPlace (.inl i) = endPlace i true := by
  have key : ∀ a b c d (j : Fin 3),
      ((arcs ![a, b, c, d]).entryPlace (.inl (.inl j)) = (true, 2 * (j : ℕ)) ∧
        (arcs ![a, b, c, d]).exitPlace (.inl (.inl j)) = (true, 2 * (j : ℕ) + 1)) ∧
      (arcs ![a, b, c, d]).entryPlace (.inl (.inr j)) = (false, 2 * (j : ℕ) + 1) ∧
        (arcs ![a, b, c, d]).exitPlace (.inl (.inr j)) = (false, 2 * (j : ℕ)) := by
    decide +kernel
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, σ = ![a, b, c, d] :=
    ⟨σ 0, σ 1, σ 2, σ 3, by ext i; fin_cases i <;> rfl⟩
  rcases i with j | j
  · simpa [endPlace, pairRank_eq] using (key a b c d j).1
  · simpa [endPlace, pairRank_eq] using (key a b c d j).2

/-- **Three clasps below a commutator present a homology cylinder**: the class has the linking
matrix `(0 1; 1 0)` of the product. -/
theorem exists_class (σ : Fin 4 → Bool) :
    ∃ (c : LagrangianClass 3 3) (S : FramedTangleB (3 + 3) 0),
      (arcs σ).Presents (presentationComponents 3 3 0) S ∧ IsPresentedClass S c.1 ∧
        c.HasLinking (Matrix.fromBlocks 0 1 1 0) := by
  obtain ⟨S, hS, hD⟩ := QTangleDecomposition.exists_presents_standard (D := arcs σ)
    (fun _ => rfl) (fun i => (places_arcs σ i).1) fun i => (places_arcs σ i).2
  obtain ⟨S', x, -, hD', hx, -⟩ := hS.exists_presents_isPresentedClass hD
  obtain ⟨M, rfl, hM⟩ := hx.exists_isLinkingMatrix hD' (writhe_arcs σ)
  exact ⟨⟨_, M, rfl, hM.isLagrangian fun _ _ => rfl⟩, S', hD', hx, M, rfl, hM⟩

end FurtherTheory.YTripod

end
