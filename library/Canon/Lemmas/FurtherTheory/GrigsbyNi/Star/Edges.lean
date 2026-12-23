/-
Lemmas only: a copy of the development in Detection/Balance/StarEdges
over the quick check of stars.
-/
import Canon.Lemmas.FurtherTheory.GrigsbyNi.Star.Cycle
import Canon.Lemmas.FloerLinks.Detection.Tongue.Sampled
import Canon.Lemmas.FloerLinks.Detection.Tongue.Sector

/-!
# Stars of signed chains

Every square at a vertex is one of the twelve numbered ones, the four of a numbered edge are all
that have a boundary on it, and their signed boundaries there are the senses of turning, up to
the direction of the edge.

## Main results

* `FurtherTheory.GrigsbyNi.Star.exists_side_octantFace`: the numbering.
* `FurtherTheory.GrigsbyNi.Star.boundary_roundEnd`: the signed boundary is the sense of turning.
* `FurtherTheory.GrigsbyNi.Star.exists_entry_of_boundary_ne_zero`: only four squares at an edge.
-/

open Grid.Cubical

namespace FurtherTheory.GrigsbyNi.Star

open FloerLinks FloerLinks.Detection

/-- The number of an octant. -/
def octantNum (o : Lattice.Octant) : ℕ :=
  (if o.1 then 4 else 0) + (if o.2.1 then 2 else 0) + if o.2.2 then 1 else 0

/-- The numbering of the octants is right. -/
theorem octant_octantNum : ∀ o, octant (octantNum o) = o ∧ octantNum o < 8 := by
  decide +kernel

/-- Octants below eight have their own numbers. -/
theorem octantNum_octant : ∀ i < 8, octantNum (octant i) = i := by
  decide +kernel

/-- Every face of an octant is a numbered square, with the octant as one of its sides. -/
theorem exists_side_octantFace (v : Vertex) (o : Lattice.Octant) (p : Plane) :
    ∃ s ∈ sides, starSquare v s.1 = Lattice.octantFace v o p ∧
      octant s.2.2 = (octant s.2.1).flip p ∧ (octant s.2.1).side p = false ∧
      o = if o.side p then octant s.2.2 else octant s.2.1 := by
  have key : ∀ (o : Lattice.Octant) (p : Plane), p = .xy ∨ p = .xz ∨ p = .yz →
      ∃ s ∈ sides, planeOf s.1 = p ∧ sides.getD s.1 (0, 0, 0) = s ∧
        octant s.2.2 = (octant s.2.1).flip p ∧ (octant s.2.1).side p = false ∧
        o = if o.side p then octant s.2.2 else octant s.2.1 := by
    rintro ⟨a, b, c⟩ p hp
    rcases hp with rfl | rfl | rfl <;> cases a <;> cases b <;> cases c <;> decide +kernel
  obtain ⟨s, hs, hpl, hget, hflip, hlow, ho⟩ := key o p (by cases p <;> simp)
  refine ⟨s, hs, ?_, hflip, hlow, ho⟩
  rw [starSquare, hget, hpl]
  cases hside : o.side p
  · rw [hside] at ho
    rw [ho]
    rfl
  · rw [hside] at ho
    rw [ho, if_pos rfl, hflip, Lattice.octantFace_flip]

/-- The other end of a numbered edge and the sign of its direction. -/
def roundEnd (k : ℕ) (v : Vertex) : Vertex × ℤ :=
  if k % 2 = 0 then
    (⟨v.x - (axisStep (k / 2)).x, v.y - (axisStep (k / 2)).y, v.z - (axisStep (k / 2)).z⟩, -1)
  else ((axisStep (k / 2)).translate v, 1)

/-- The squares of an edge. -/
def entries : Round → List (ℕ × Bool × ℕ)
  | (a, b, c, d) => [a, b, c, d]

/-- **The signed boundary is the sense of turning.** -/
theorem boundary_roundEnd (v : Vertex) (τ : ℤˣ) {k : ℕ} (hk : k < 6) {e : ℕ × Bool × ℕ}
    (he : e ∈ entries (rounds.getD k ((0, false, 0), (0, false, 0), (0, false, 0), (0, false, 0)))) :
    (τ : ℤ) * (starSquare v e.1).boundary v (roundEnd k v).1 =
      (roundEnd k v).2 * if (starSquare v e.1).negSide τ != e.2.1 then 1 else -1 := by
  obtain ⟨x, y, z⟩ := v
  interval_cases k <;> simp only [rounds, entries, List.getD_cons_zero, List.getD_cons_succ,
    List.mem_cons, List.not_mem_nil, or_false] at he <;>
    rcases he with rfl | rfl | rfl | rfl <;> rcases Int.units_eq_one_or τ with rfl | rfl <;>
    simp [starSquare, planeOf, octant, sides, roundEnd, axisStep, Lattice.octantFace,
      Square.boundary, Square.top, Square.middle₁, Square.middle₂, edgeChain, Vertex.translate,
      Square.negSide, Plane.orientation, Nat.testBit, Nat.shiftRight_eq_div_pow, Vertex.ext_iff] <;>
    omega

/-- **Only four squares at an edge.**  A square with boundary on a numbered edge is one of its
entries. -/
theorem exists_entry_of_boundary_ne_zero {v : Vertex} {t : Square} {k : ℕ} (hk : k < 6)
    (h : t.boundary v (roundEnd k v).1 ≠ 0) :
    ∃ e ∈ entries (rounds.getD k ((0, false, 0), (0, false, 0), (0, false, 0), (0, false, 0))),
      starSquare v e.1 = t := by
  obtain ⟨o, hface, -, -⟩ :=
    exists_octantFace_eq (mem_squareVertices.1 (mem_squareVertices_of_boundary_ne_zero h)) true
  obtain ⟨s, hs, hsq, -⟩ := exists_side_octantFace v o t.plane
  rw [hface] at hsq
  by_contra hn
  push Not at hn
  refine h ?_
  rw [← hsq]
  have hne : ∀ e ∈ entries (rounds.getD k ((0, false, 0), (0, false, 0), (0, false, 0), (0, false, 0))),
      s.1 ≠ e.1 := fun e he h' => hn e he (h' ▸ hsq)
  obtain ⟨x, y, z⟩ := v
  interval_cases k <;> fin_cases hs <;>
    first
      | (simp [rounds, entries] at hne; done)
      | (simp [starSquare, planeOf, octant, sides, roundEnd, axisStep, Lattice.octantFace,
          Square.boundary, Square.top, Square.middle₁, Square.middle₂, edgeChain, Vertex.translate,
          Nat.testBit, Nat.shiftRight_eq_div_pow, Vertex.ext_iff] <;> omega)

/-- The numbered edges are the six neighbours. -/
theorem exists_roundEnd_of_adjacent {v w : Vertex} (h : Adjacent v w) :
    ∃ k < 6, (roundEnd k v).1 = w := by
  obtain ⟨a, b, c⟩ := v
  obtain ⟨a', b', c'⟩ := w
  simp only [Adjacent] at h
  by_cases ha : a' = a
  · by_cases hb : b' = b
    · rcases (show c' = c - 1 ∨ c' = c + 1 by omega) with hc | hc
      · exact ⟨4, by decide, by simp [roundEnd, axisStep, ha, hb, hc]⟩
      · exact ⟨5, by decide, by simp [roundEnd, axisStep, Vertex.translate, ha, hb, hc]⟩
    · have hc : c' = c := by omega
      rcases (show b' = b - 1 ∨ b' = b + 1 by omega) with hb | hb
      · exact ⟨2, by decide, by simp [roundEnd, axisStep, ha, hb, hc]⟩
      · exact ⟨3, by decide, by simp [roundEnd, axisStep, Vertex.translate, ha, hb, hc]⟩
  · have hb : b' = b := by omega
    have hc : c' = c := by omega
    rcases (show a' = a - 1 ∨ a' = a + 1 by omega) with ha | ha
    · exact ⟨0, by decide, by simp [roundEnd, axisStep, ha, hb, hc]⟩
    · exact ⟨1, by decide, by simp [roundEnd, axisStep, Vertex.translate, ha, hb, hc]⟩

/-- Different numbered edges have different ends. -/
theorem roundEnd_injective (v : Vertex) {k l : ℕ} (hk : k < 6) (hl : l < 6)
    (h : (roundEnd k v).1 = (roundEnd l v).1) : k = l := by
  let o : Vertex := ⟨0, 0, 0⟩
  have key : ∀ k : ℕ, (roundEnd k v).1 = ⟨v.x + (roundEnd k o).1.x, v.y + (roundEnd k o).1.y,
      v.z + (roundEnd k o).1.z⟩ := fun k => by
    unfold roundEnd
    split_ifs <;> simp [o, Vertex.translate, sub_eq_add_neg]
  have inj : ∀ k < 6, ∀ l < 6, (roundEnd k o).1 = (roundEnd l o).1 → k = l := by decide +kernel
  refine inj k hk l hl ?_
  rw [key, key, Vertex.mk.injEq] at h
  ext <;> omega

end FurtherTheory.GrigsbyNi.Star
