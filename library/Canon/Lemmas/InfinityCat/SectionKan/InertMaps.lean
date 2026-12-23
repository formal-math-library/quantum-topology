import Canon.InfinityCat.DeltaAlgebra
import Canon.Lemmas.InfinityCat.SectionKan.CutsCombinatorics
import Canon.Lemmas.InfinityCat.SectionKan.FinPtdCombinatorics

/-!
# Inert maps as classes of maps

The inert maps of pointed finite sets and of the opposite of the simplex category, as classes of
maps: they are those whose edges of the nerve are inert, they are semi-inert, respectively
cellular, and the first maps of the factorisations into active maps belong to them, as do the
maps to the points and to the cells (Lurie, *Higher algebra*, 2.1.2 and 4.1.2).

## Main definitions

* `InfinityCat.FinPtd.inertMaps`, `InfinityCat.Cuts.inertMaps`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

namespace FinPtd

/-- The inert maps as a class of maps. -/
def inertMaps : MorphismProperty FinPtd.{u} := fun _ _ f ↦ IsInert f

/-- A map is inert if and only if its edge of the nerve is. -/
theorem inertMaps_iff {a b : FinPtd.{u}} {f : a ⟶ b} :
    inertMaps f ↔ NFin.IsInertEdge (ComposableArrows.mk₁ f : NFin.{u} _⦋1⦌) :=
  Iff.rfl

/-- An edge of the nerve is inert if and only if its map is. -/
theorem isInertEdge_iff {e : NFin.{u} _⦋1⦌} :
    NFin.IsInertEdge e ↔ inertMaps (ComposableArrows.hom e) :=
  Iff.rfl

/-- Inert maps are semi-inert. -/
theorem inertMaps_le_semiInert : inertMaps.{u} ≤ semiInert :=
  fun _ _ _ h ↦ IsInert.semiInert h

/-- The first map of the factorisation is inert. -/
theorem inertMaps_toMid {a b : FinPtd.{u}} (f : a ⟶ b) : inertMaps (factor f).toMid :=
  isInert_toSupport f

/-- The map to a point is inert. -/
theorem inertMaps_rho (n : ℕ) (j : Fin n) : inertMaps (rho.{u} n j) := fun i ↦ by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  refine ⟨j, if_pos rfl, fun l hl ↦ ?_⟩
  by_contra h
  exact absurd ((if_neg h).symm.trans hl) (by simp)

end FinPtd

namespace Cuts

/-- The inert maps as a class of maps. -/
def inertMaps : MorphismProperty (DeltaN.{u} 1)ᵒᵖ := fun _ _ f ↦ DeltaN.IsInert f.unop

/-- A map is inert if and only if its edge of the nerve is. -/
theorem inertMaps_iff {a b : (DeltaN.{u} 1)ᵒᵖ} {f : a ⟶ b} :
    inertMaps f ↔ NDelta.IsInertEdge (ComposableArrows.mk₁ f : (NDelta.{u} 1) _⦋1⦌) :=
  Iff.rfl

/-- An edge of the nerve is inert if and only if its map is. -/
theorem isInertEdge_iff {e : (NDelta.{u} 1) _⦋1⦌} :
    NDelta.IsInertEdge e ↔ inertMaps (ComposableArrows.hom e) :=
  Iff.rfl

/-- In terms of natural numbers, an inert map shifts by its value at `0`. -/
theorem inertMaps_app_iff {a b : (DeltaN.{u} 1)ᵒᵖ} {f : a ⟶ b} :
    inertMaps f ↔ ∀ i ≤ len b, app f i = app f 0 + i := by
  refine ⟨fun h i hi ↦ ?_, fun h k ↦ ?_⟩
  · have := h 0 ⟨i, Nat.lt_succ_of_le hi⟩
    rw [← app_val, ← app_val] at this
    exact this
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    intro i
    rw [← app_val, ← app_val]
    exact h i (Nat.le_of_lt_succ i.is_lt)

/-- Inert maps are cellular. -/
theorem inertMaps_le_cellular : inertMaps.{u} ≤ cellular := fun _ b f h ↦
  cellular_iff.2 fun i ↦ by
    rcases lt_or_ge i (len b) with hi | hi
    · rw [inertMaps_app_iff.1 h (i + 1) hi, inertMaps_app_iff.1 h i hi.le]
      omega
    · rw [app_of_le _ hi, app_of_le _ (hi.trans i.le_succ)]
      exact Nat.le_succ _

/-- The first map of the factorisation is inert. -/
theorem inertMaps_toMid {a b : (DeltaN.{u} 1)ᵒᵖ} (f : a ⟶ b) : inertMaps (factor f).toMid :=
  isInert_toSpan f

/-- The map to a cell is inert. -/
theorem inertMaps_cell (b : (DeltaN.{u} 1)ᵒᵖ) (j : Fin (len b)) : inertMaps (cell b j) :=
  inertMaps_app_iff.2 fun i hi ↦ by
    rw [app_homMk hi, app_homMk (Nat.zero_le _)]
    have : i ≤ 1 := hi
    omega

end Cuts

end InfinityCat
