/-
The signature of enhanced sl2 webs.
-/
import Canon.Skein.Spider.PlanarWeb
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The signature of enhanced `sl_2` webs

An enhanced `sl_2` web is a directed plane graph with edges labelled `1` and `2`. At a vertex two
edges labelled `1` come in and one labelled `2` goes out, or conversely.

* `FoamCat.Sl2.webSignature`: the signature of these webs.
* `FoamCat.Sl2.wordLabels`: the labels of the strands of a word, with their directions as signs.
-/

open Skein

namespace FoamCat.Sl2

/-- The legs of a vertex, all read upwards. -/
def vertexLegs (e : ℤˣ) : List {c : ℤ // c ≠ 0 ∧ |c| ≤ 2} :=
  have h : |(e : ℤ)| = 1 := by rcases Int.units_eq_one_or e with rfl | rfl <;> rfl
  [⟨e, e.ne_zero, by omega⟩, ⟨e, e.ne_zero, by omega⟩, ⟨-2 * e, by simp, by simp [abs_mul, h]⟩]

/-- The local models of webs with edges labelled `1` and `2`. A colour is the label of an edge, with
the sign `-1` if the edge is directed upwards. At a vertex two edges labelled `1` come in and one
labelled `2` goes out, or conversely. -/
def webSignature : PlanarWebSignature where
  Colour := {c : ℤ // c ≠ 0 ∧ |c| ≤ 2}
  Vertex := ℤˣ × Fin 3
  dual c := ⟨-c.1, neg_ne_zero.2 c.2.1, (abs_neg c.1).trans_le c.2.2⟩
  dual_dual c := Subtype.ext (neg_neg c.1)
  legs v := (vertexLegs v.1).rotate v.2
  turn v := (v.1, v.2 + 1)
  legs_turn := by
    rintro ⟨e, i⟩
    fin_cases i <;> rfl
  turn_orbit := by
    rintro ⟨e, i⟩
    refine .inr ⟨by simp [vertexLegs], ?_⟩
    rw [List.length_rotate]
    refine minimalPeriod_eq_of_iterate (by simp [vertexLegs]) ?_ fun j hj h => ?_
    · fin_cases i <;> rfl
    · have hj : j < 3 := hj
      fin_cases i <;> interval_cases j <;> simp [Prod.ext_iff] at h ⊢

/-- A vertex has three legs, and the sum of their labels, all read upwards, is zero. -/
theorem exists_legs (v : webSignature.Vertex) : ∃ c₀ c₁ c₂ : webSignature.Colour,
    webSignature.legs v = [c₀, c₁, c₂] ∧ c₀.1 + c₁.1 + c₂.1 = 0 := by
  obtain ⟨e, i⟩ := v
  fin_cases i <;> refine ⟨_, _, _, rfl, ?_⟩ <;> dsimp <;> ring

/-- A piece has at most three legs. -/
theorem length_legs_le (p : webSignature.Piece) : p.dom.length ≤ 3 ∧ p.cod.length ≤ 3 := by
  cases p with
  | cup c => exact ⟨by simp [PlanarWebSignature.Piece.dom], by simp [PlanarWebSignature.Piece.cod]⟩
  | cap c => exact ⟨by simp [PlanarWebSignature.Piece.dom], by simp [PlanarWebSignature.Piece.cod]⟩
  | vertex v =>
    obtain ⟨c₀, c₁, c₂, h, -⟩ := exists_legs v
    exact ⟨by simp [PlanarWebSignature.Piece.dom], by simp [PlanarWebSignature.Piece.cod, h]⟩

/-- The labels of the strands of a word, with the sign `-1` for strands that are directed upwards.
-/
def wordLabels (s : List webSignature.Colour) : List ℤ := s.map Subtype.val

/-- Each strand has a label. -/
@[simp] theorem length_wordLabels (s : List webSignature.Colour) :
    (wordLabels s).length = s.length := List.length_map _

/-- A word without strands. -/
@[simp] theorem wordLabels_nil : wordLabels [] = [] := rfl

/-- The labels of two words beside each other. -/
theorem wordLabels_append (s t : List webSignature.Colour) :
    wordLabels (s ++ t) = wordLabels s ++ wordLabels t := List.map_append

/-- There are no strands labelled `0`. -/
theorem wordLabels_ne_zero {s : List webSignature.Colour} : ∀ c ∈ wordLabels s, c ≠ 0 := by
  rintro _ hc
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hc
  exact c.2.1

/-- The labels are at most `2`. -/
theorem natAbs_wordLabels_le {s : List webSignature.Colour} : ∀ c ∈ wordLabels s, c.natAbs ≤ 2 := by
  rintro _ hc
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hc
  have := c.2.2
  rw [Int.abs_eq_natAbs] at this
  exact_mod_cast this

end FoamCat.Sl2
