import Canon.Lemmas.InfinityCat.OrderedElementsInd
import Mathlib.Data.ENat.Lattice

/-!
# Diagrams of one monotone map

A monotone endomorphism of a partial order is a diagram over `0 < 1` with both values that
order; its ordered elements are the two-step family with the map as transition.

## Main definitions

* `InfinityCat.TwoTermDiagram.diagram g`, `InfinityCat.TwoTermDiagram.lax`.
* `InfinityCat.TwoTermDiagram.jump`: a monotone map of the extended natural numbers that does
  not preserve the supremum of the natural numbers.
-/

open CategoryTheory SSet Simplicial

namespace InfinityCat.TwoTermDiagram

variable {Q : Type} [PartialOrder Q] (g : Q →o Q)

/-- The transition from the `i`-th to the `j`-th step. -/
def step (i j : Fin 2) : Q →o Q :=
  if i = j then OrderHom.id else g

/-- The diagram `Q → Q` of a monotone map, over `0 < 1`. -/
def diagram : Fin 2 ⥤ PartOrd.{0} where
  obj _ := PartOrd.of Q
  map {i j} _ := PartOrd.ofHom (step g i j)
  map_id i := by simp [step]
  map_comp {i j k} h h' := by
    have h1 := leOfHom h
    have h2 := leOfHom h'
    ext x
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [step]

/-- The transition from `0` to `1` is the map. -/
theorem diagram_map_zero_one (x : Q) :
    (diagram g).map (homOfLE (Fin.zero_le 1)) x = g x :=
  rfl

/-- A square that commutes up to order gives a lax family. -/
theorem lax {R : Type} [PartialOrder R] {k : R →o R} (e : Q →o R)
    (h : ∀ x, k (e x) ≤ e (g x)) {i j : Fin 2} (f : i ⟶ j) (x : Q) :
    (diagram k).map f (e x) ≤ e ((diagram g).map f x) := by
  change step k i j (e x) ≤ e (step g i j x)
  unfold step
  split_ifs
  · exact le_rfl
  · exact h x

/-- A commutative square gives a strict family. -/
theorem strict {R : Type} [PartialOrder R] {k : R →o R} (e : Q →o R)
    (h : ∀ x, k (e x) = e (g x)) {i j : Fin 2} (f : i ⟶ j) (x : Q) :
    (diagram k).map f (e x) = e ((diagram g).map f x) := by
  change step k i j (e x) = e (step g i j x)
  unfold step
  split_ifs
  · rfl
  · exact h x

/-- The natural numbers in the extended natural numbers. -/
def natHom : ℕ →o ℕ∞ := ⟨fun n => (n : ℕ∞), fun _ _ h => ENat.natCast_le_natCast.2 h⟩

/-- The constant map `0` of the natural numbers. -/
def zeroNat : ℕ →o ℕ := ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

/-- The constant map `0` of the extended natural numbers. -/
def zeroENat : ℕ∞ →o ℕ∞ := ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

/-- The map that is `0` below `⊤` and `1` at `⊤`. -/
noncomputable def jump : ℕ∞ →o ℕ∞ where
  toFun x := if x = ⊤ then 1 else 0
  monotone' x y h := by
    by_cases hx : x = ⊤
    · simp [top_le_iff.1 (hx ▸ h), hx]
    · simp [hx]

/-- The inclusion intertwines the constant map `0` with `jump`. -/
theorem jump_natHom (n : ℕ) : jump (natHom n) = natHom (zeroNat n) :=
  show (if (n : ℕ∞) = ⊤ then (1 : ℕ∞) else 0) = ((0 : ℕ) : ℕ∞) from
    (if_neg (ENat.natCast_ne_top n)).trans Nat.cast_zero.symm

end InfinityCat.TwoTermDiagram
