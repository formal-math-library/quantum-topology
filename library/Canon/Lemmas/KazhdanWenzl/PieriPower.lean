import Canon.Lemmas.KazhdanWenzl.PieriPath
import Canon.Lemmas.Young.Covers
import Mathlib.CategoryTheory.Retract
import Mathlib.CategoryTheory.Simple
import Mathlib.Data.Nat.ModEq

/-!
# Tensor powers of the object of a Pieri system: vanishing and generation

Let `P` be a Pieri system for an object `X` of a linear monoidal category. The `m`-th tensor
power of `X` is the direct sum of the objects `P.T m i` along the paths to the labels `i` of
level `m`, so that statements about the objects of the system pass to the tensor powers.

* `KazhdanWenzl.PieriSystem.hom_lpow_eq_zero`: if there are no nonzero morphisms from the
  objects of level `m` to the objects of level `m'`, there are none from the `m`-th to the
  `m'`-th tensor power.
* `KazhdanWenzl.PieriSystem.hom_lpow_eq_zero_of_not_modEq`: the same for all pairs of levels
  that are not congruent modulo `n`.
* `KazhdanWenzl.PieriSystem.retract`: the object of a label is a retract of the tensor power,
  along a path.
* `KazhdanWenzl.PieriSystem.exists_retract_lpow`: if every label is reached by a path and every
  simple object is isomorphic to the object of a label, every simple object is a retract of a
  tensor power of `X`.
* `KazhdanWenzl.YDn.exists_edge`, `KazhdanWenzl.YDn.nonempty_pieriPath`: for the labels of
  `SL_n`, every label is reached by a path: a Young diagram that is not empty has a cell whose
  removal leaves a Young diagram.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory

universe v u

namespace PieriSystem

variable {I : ℕ → Type} [∀ m, Fintype (I m)] {edge : ∀ m, I m → I (m + 1) → Prop}
  {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] {X : C} (P : PieriSystem k X I edge)

/-- If every morphism from an object of level `m` to an object of level `m'` of a Pieri system
is zero, every morphism from the `m`-th to the `m'`-th tensor power is zero. -/
theorem hom_lpow_eq_zero {m m' : ℕ}
    (h : ∀ (i : I m) (i' : I m') (f : P.T m i ⟶ P.T m' i'), f = 0)
    (f : lpow X m ⟶ lpow X m') : f = 0 := by
  refine P.hom_ext_incl fun i p => P.hom_ext_proj fun i' p' => ?_
  rw [Limits.comp_zero, Limits.zero_comp, Category.assoc]
  exact h i i' _

/-- If the objects of a Pieri system at levels that are not congruent modulo `n` have no
nonzero morphisms between them, the same holds for the tensor powers. -/
theorem hom_lpow_eq_zero_of_not_modEq (n : ℕ)
    (hfar : ∀ {m m' : ℕ} (i : I m) (i' : I m') (f : P.T m i ⟶ P.T m' i'),
      ¬ m ≡ m' [MOD n] → f = 0)
    {m m' : ℕ} (f : lpow X m ⟶ lpow X m') (hm : ¬ m ≡ m' [MOD n]) : f = 0 :=
  P.hom_lpow_eq_zero (fun i i' g => hfar i i' g hm) f

/-- The object of a label is a retract of the tensor power, by the inclusion and the
projection along a path to the label. -/
noncomputable def retract {m : ℕ} {i : I m} (p : P.Path m i) : Retract (P.T m i) (lpow X m) where
  i := P.incl m i p
  r := P.proj m i p
  retract := P.incl_proj_self p

/-- If every label of a Pieri system is reached by a path and every simple object is isomorphic
to the object of a label, every simple object is a retract of a tensor power. -/
theorem exists_retract_lpow (hpath : ∀ (m : ℕ) (i : I m), Nonempty (P.Path m i))
    (hsimple : ∀ S : C, Simple S → ∃ (m : ℕ) (i : I m), Nonempty (S ≅ P.T m i))
    (S : C) (hS : Simple S) : ∃ m, Nonempty (Retract S (lpow X m)) := by
  obtain ⟨m, i, ⟨φ⟩⟩ := hsimple S hS
  obtain ⟨p⟩ := hpath m i
  exact ⟨m, ⟨(Retract.ofIso φ).trans (P.retract p)⟩⟩

end PieriSystem

namespace YDn

/-- A Young diagram with `m + 1` boxes and at most `n` rows contains one with `m` boxes and at
most `n` rows: a cell with no cell below it and none to its right can be removed. -/
theorem exists_edge (n m : ℕ) (l : YDn n (m + 1)) : ∃ l' : YDn n m, YDn.edge n m l' l := by
  obtain ⟨ν, hcard, hrows⟩ := l
  have hne : ν.cells.Nonempty := by
    rw [← Finset.card_pos]
    have : ν.cells.card = m + 1 := hcard
    omega
  obtain ⟨c, hc, hmax⟩ := ν.cells.exists_maximal hne
  have h₁ : (c.1 + 1, c.2) ∉ ν := fun h => by
    have hle : c ≤ (c.1 + 1, c.2) := Prod.le_def.mpr ⟨Nat.le_succ _, le_rfl⟩
    have := Prod.le_def.mp (hmax ((YoungDiagram.mem_cells _).mpr h) hle)
    simp only at this
    omega
  have h₂ : (c.1, c.2 + 1) ∉ ν := fun h => by
    have hle : c ≤ (c.1, c.2 + 1) := Prod.le_def.mpr ⟨le_rfl, Nat.le_succ _⟩
    have := Prod.le_def.mp (hmax ((YoungDiagram.mem_cells _).mpr h) hle)
    simp only at this
    omega
  have hle : ν.eraseCell c h₁ h₂ ≤ ν :=
    YoungDiagram.cells_subset_iff.mp (Finset.erase_subset _ _)
  refine ⟨⟨ν.eraseCell c h₁ h₂, ?_, ?_⟩, hle⟩
  · have h := Finset.card_erase_add_one hc
    have hν : ν.cells.card = m + 1 := hcard
    change (ν.cells.erase c).card = m
    omega
  · refine le_trans ?_ hrows
    rw [YoungDiagram.colLen_le_iff]
    intro h
    exact (YoungDiagram.colLen_le_iff.mp le_rfl) (hle h)

/-- Every Young diagram with `m` boxes and at most `n` rows is reached by a path of such
diagrams from the empty diagram, one box added at each step. -/
theorem nonempty_pieriPath (n : ℕ) :
    ∀ (m : ℕ) (l : YDn n m), Nonempty (PieriPath (YDn.edge n) m l)
  | 0, _ => ⟨()⟩
  | m + 1, l => by
    obtain ⟨l', h⟩ := exists_edge n m l
    obtain ⟨p⟩ := nonempty_pieriPath n m l'
    exact ⟨⟨⟨l', h⟩, p⟩⟩

end YDn

end KazhdanWenzl
