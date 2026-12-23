/-
Lemmas only: the cubes round an even vertex on one side of the squares there.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Sector
import Canon.Lemmas.FloerLinks.Detection.Lattice.TameSplit
import Canon.Lemmas.FloerLinks.Detection.Tongue.Sector

/-!
# Fans of cubes at an even vertex

The eight cubes at a vertex of even level are seen from the octants there, and the three squares
of an octant join the odd neighbours in a triangle.  A *fan* of a square `s` at such a vertex is a
set of cubes there containing the negative cube of `s` and not the other one, closed under the
squares off the sheets and meeting the other squares of the sheets in negative sides only
(`FloerLinks.IsFan`).  Whatever the two ends of `s` measure on its negative cube is then the
same, even if `s` itself is not seen from there (`FloerLinks.IsFan.potential_eq`).
-/

open Finset Grid.Cubical

namespace FloerLinks

variable {lo hi : Vertex} {sheets : Set Square} {neg : Square → Bool} {a : Vertex}
  {Z : Set Vertex} {s₀ : Square}

/-- The plane of a square of an octant. -/
def octantPlane : Fin 3 → Plane := ![.xy, .yz, .xz]

/-- The orientation of an octant. -/
def octantOrientation (o : Grid.Cubical.Octant) : ℤ :=
  dirSign o.1 * dirSign o.2.1 * dirSign o.2.2

/-- The square of an octant is its face in the plane of that square. -/
theorem octantSquare_eq_octantFace (a : Vertex) (o : Grid.Cubical.Octant) (k : Fin 3) :
    octantSquare a o k = Lattice.octantFace a o (octantPlane k) := by
  obtain ⟨o₁, o₂, o₃⟩ := o
  fin_cases k <;> cases o₁ <;> cases o₂ <;> cases o₃ <;>
    simp [octantSquare, squareAt, octantPlane, Lattice.octantFace, sub_eq_add_neg]

/-- The cube of an octant lies on its side of each of the three squares. -/
theorem cubeOn_side (a : Vertex) (o : Grid.Cubical.Octant) (k : Fin 3) :
    (octantSquare a o k).cubeOn (Lattice.Octant.side o (octantPlane k)) =
      Lattice.octantCube a o := by
  rw [octantSquare_eq_octantFace, Lattice.cubeOn_octantFace]

/-- The octant across a square has the same square. -/
theorem octantSquare_flip (a : Vertex) (o : Grid.Cubical.Octant) (k : Fin 3) :
    octantSquare a (Lattice.Octant.flip o (octantPlane k)) k = octantSquare a o k := by
  rw [octantSquare_eq_octantFace, octantSquare_eq_octantFace, Lattice.octantFace_flip]

/-- The cube across a square is that of the octant across it. -/
theorem cubeOn_not_side (a : Vertex) (o : Grid.Cubical.Octant) (k : Fin 3) :
    (octantSquare a o k).cubeOn (!Lattice.Octant.side o (octantPlane k)) =
      Lattice.octantCube a (Lattice.Octant.flip o (octantPlane k)) := by
  rw [← Lattice.Octant.side_flip_self, ← octantSquare_flip a o k, cubeOn_side]

/-- The two octants at a square see it with the same sign and opposite orientations. -/
theorem octantOrientation_mul_sign_flip (a : Vertex) (o : Grid.Cubical.Octant) (k : Fin 3) :
    octantOrientation (Lattice.Octant.flip o (octantPlane k)) *
        octantSign a (Lattice.Octant.flip o (octantPlane k)) k =
      -(octantOrientation o * octantSign a o k) := by
  have hrow : octantRow a (Lattice.Octant.flip o (octantPlane k)) k = octantRow a o k := by
    fin_cases k <;> rfl
  have hor : octantOrientation (Lattice.Octant.flip o (octantPlane k)) = -octantOrientation o := by
    obtain ⟨o₁, o₂, o₃⟩ := o
    fin_cases k <;> cases o₁ <;> cases o₂ <;> cases o₃ <;> rfl
  simp only [octantSign, octantSquare_flip, hrow, hor, neg_mul]

/-- An octant is not across a square from itself. -/
theorem octant_flip_ne (o : Lattice.Octant) (p : Plane) : o.flip p ≠ o := fun h => by
  have := o.side_flip_self p
  simp [h] at this

/-- A square with the vertex as a corner of both its cubes is a square of an octant there, seen
from the prescribed side. -/
theorem exists_octantSquare_eq (s : Square) (up : Bool)
    (h : ∀ b, HasCorner (s.cubeOn b) a) :
    ∃ o k, octantSquare a o k = s ∧ Lattice.Octant.side o (octantPlane k) = up := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  obtain ⟨e, f, g⟩ := a
  have h₁ := h true
  have h₂ := h false
  cases p <;> simp [HasCorner, Square.cubeOn, Plane.normal] at h₁ h₂
  · refine ⟨(decide (x = e), decide (y = f), up), 0, ?_, rfl⟩
    by_cases hx : x = e <;> by_cases hy : y = f <;>
      simp [octantSquare, squareAt, Vertex.ext_iff, hx, hy] <;> omega
  · refine ⟨(decide (x = e), up, decide (z = g)), 2, ?_, rfl⟩
    by_cases hx : x = e <;> by_cases hz : z = g <;>
      simp [octantSquare, squareAt, Vertex.ext_iff, hx, hz] <;> omega
  · refine ⟨(up, decide (y = f), decide (z = g)), 1, ?_, rfl⟩
    by_cases hy : y = f <;> by_cases hz : z = g <;>
      simp [octantSquare, squareAt, Vertex.ext_iff, hy, hz] <;> omega

/-- The three squares of an octant lie in different planes. -/
theorem octantSquare_plane_inj {o o' : Octant} {k k' : Fin 3}
    (h : octantSquare a o k = octantSquare a o' k') : k = k' := by
  have := congrArg Square.plane h
  fin_cases k <;> fin_cases k' <;> simp [octantSquare, squareAt] at this ⊢

/-- A set of cubes at an even vertex of a square, containing its negative cube and not the other,
closed under the squares off the sheets and meeting the other squares of the sheets at the vertex
in negative sides only. -/
structure IsFan (lo hi : Vertex) (sheets : Set Square) (neg : Square → Bool) (s₀ : Square)
    (a : Vertex) (Z : Set Vertex) : Prop where
  /-- The vertex has even level. -/
  even : a.level % 2 = 0
  /-- The vertex is a corner of the cubes of the fan. -/
  subset : ∀ x ∈ Z, HasCorner x a
  /-- The cubes of the fan lie in the box. -/
  isBoxCube : ∀ x ∈ Z, IsBoxCube lo hi x
  /-- The vertex is a corner of the square. -/
  hasCorner : ∀ up, HasCorner (s₀.cubeOn up) a
  /-- The negative cube of the square is in the fan. -/
  mem : s₀.cubeOn (neg s₀) ∈ Z
  /-- The other cube of the square is not in the fan. -/
  notMem : s₀.cubeOn (!neg s₀) ∉ Z
  /-- The fan is closed under the squares off the sheets. -/
  free : ∀ s ∉ sheets, ∀ up, s.cubeOn up ∈ Z → HasCorner (s.cubeOn (!up)) a →
    s.cubeOn (!up) ∈ Z
  /-- The other squares of the sheets have only negative sides in the fan. -/
  negative : ∀ t ∈ sheets, t ≠ s₀ → HasCorner (t.cubeOn (neg t)) a → t.cubeOn (!neg t) ∉ Z

open Classical in
/-- **A fan forces equal values at both ends.**  Functions `u b` round the odd vertices fitting
`A` on all squares at the vertex of a fan other than `s₀` agree at the ends of `s₀` on its
negative cube. -/
theorem IsFan.potential_eq {neg' : Square → Bool} {A : Square → ℚ} {u : Vertex → Vertex → ℚ}
    (hfan : IsFan lo hi sheets neg s₀ a Z) (hinner : ∀ s ∈ sheets, s.IsInner lo hi)
    (hs₀ : s₀ ∈ sheets) (hneg : ∀ t ∈ sheets, t ≠ s₀ → neg' t = neg t)
    (hu : ∀ b : Vertex, b.level % 2 = 1 →
      IsCubeCoboundary lo hi sheets neg' A (u b) fun s => s.IsRowEnd b) :
    u s₀.rowStop (s₀.cubeOn (neg s₀)) = u s₀.rowStart (s₀.cubeOn (neg s₀)) := by
  obtain ⟨o₀, k₀, hsq₀, hup₀⟩ := exists_octantSquare_eq s₀ (neg s₀) hfan.hasCorner
  have hcube₀ : Lattice.octantCube a o₀ = s₀.cubeOn (neg s₀) := by
    rw [← cubeOn_side a o₀ k₀, hsq₀, hup₀]
  let Zo : Finset Grid.Cubical.Octant := univ.filter fun o => Lattice.octantCube a o ∈ Z
  let D : Grid.Cubical.Octant → Fin 3 → ℚ := fun o k =>
    u (octantSquare a o k).rowStop (Lattice.octantCube a o) -
      u (octantSquare a o k).rowStart (Lattice.octantCube a o)
  let term : Grid.Cubical.Octant → Fin 3 → ℚ := fun o k =>
    ((octantOrientation o * octantSign a o k : ℤ) : ℚ) * D o k
  have hcycle : ∀ o, ∑ k, term o k = 0 := fun o => by
    have key : ∀ k, term o k = (octantOrientation o : ℚ) *
        (u (octantRow a o (k + 1)) (Lattice.octantCube a o) -
          u (octantRow a o k) (Lattice.octantCube a o)) :=
      fun k => by
        rcases (octantSquare_ends hfan.even o k).2 with ⟨hs, h₁, h₂⟩ | ⟨hs, h₁, h₂⟩ <;>
          simp only [term, D, hs, h₁, h₂] <;> push_cast <;> ring
    simp only [key, Fin.sum_univ_three, zero_add, Fin.reduceAdd]
    ring
  have hsum : ∀ k, ∑ o ∈ Zo, term o k = if k = k₀ then term o₀ k₀ else 0 := fun k => by
    have hsame : ∀ o ∈ Zo, octantSquare a o k = s₀ → k = k₀ ∧ o = o₀ := fun o ho h => by
      refine ⟨octantSquare_plane_inj (h.trans hsq₀.symm), Lattice.octantCube_injective a ?_⟩
      have hZ : Lattice.octantCube a o ∈ Z := (mem_filter.1 ho).2
      rw [← cubeOn_side a o k, h] at hZ ⊢
      rw [hcube₀]
      rcases Bool.eq_or_eq_not (Lattice.Octant.side o (octantPlane k)) (neg s₀) with e | e <;>
        rw [e] at hZ ⊢
      exact absurd hZ hfan.notMem
    have hzero : ∀ o ∈ Zo, octantSquare a o k ∈ sheets → octantSquare a o k ≠ s₀ →
        term o k = 0 := fun o ho hs hne => by
      set s := octantSquare a o k with hsdef
      have hup : Lattice.Octant.side o (octantPlane k) = neg s := by
        rcases Bool.eq_or_eq_not (Lattice.Octant.side o (octantPlane k)) (neg s) with e | e
        · exact e
        refine absurd ((mem_filter.1 ho).2) ?_
        rw [← cubeOn_side a o k, e]
        refine hfan.negative s hs hne ?_
        rw [← Bool.not_not (neg s), ← e, cubeOn_not_side]
        exact Lattice.hasCorner_octantCube _ _
      obtain ⟨-, -, l₁, l₂⟩ := s.level_ends
      have h₁ := (hu _ l₁ s (hinner s hs) (Or.inl rfl)).2 hs
      have h₂ := (hu _ l₂ s (hinner s hs) (Or.inr rfl)).2 hs
      rw [hneg s hs hne, ← hup, cubeOn_side] at h₁ h₂
      have hD : D o k = 0 := by simp only [D, ← hsdef, ← h₁, ← h₂, sub_self]
      simp only [term, hD, mul_zero]
    have hpair : ∑ o ∈ Zo.filter (fun o => octantSquare a o k ∉ sheets), term o k = 0 := by
      refine sum_involution (fun o _ => Lattice.Octant.flip o (octantPlane k)) (fun o ho => ?_)
        (fun o _ _ => octant_flip_ne o (octantPlane k)) (fun o ho => ?_)
        fun o _ => Lattice.Octant.flip_flip o (octantPlane k)
      · obtain ⟨hZ, hs⟩ := mem_filter.1 ho
        have hZ' : Lattice.octantCube a (Lattice.Octant.flip o (octantPlane k)) ∈ Z := by
          rw [← cubeOn_not_side]
          exact hfan.free _ hs _ (by rw [cubeOn_side]; exact (mem_filter.1 hZ).2)
            (by rw [cubeOn_not_side]; exact Lattice.hasCorner_octantCube _ _)
        have hin : (octantSquare a o k).IsInner lo hi := fun up => by
          rcases Bool.eq_or_eq_not up (Lattice.Octant.side o (octantPlane k)) with rfl | rfl
          · rw [cubeOn_side]; exact hfan.isBoxCube _ (mem_filter.1 hZ).2
          · rw [cubeOn_not_side]; exact hfan.isBoxCube _ hZ'
        obtain ⟨-, -, l₁, l₂⟩ := (octantSquare a o k).level_ends
        have h₁ := (hu _ l₁ _ hin (Or.inl rfl)).1 hs
        have h₂ := (hu _ l₂ _ hin (Or.inr rfl)).1 hs
        have hD : D o k = D (Lattice.Octant.flip o (octantPlane k)) k := by
          have e₁ := cubeOn_side a o k
          have e₂ := cubeOn_not_side a o k
          simp only [D, octantSquare_flip, ← e₁, ← e₂]
          cases Lattice.Octant.side o (octantPlane k) <;>
            simp only [Bool.not_true, Bool.not_false] <;> linarith
        simp only [term, octantOrientation_mul_sign_flip, ← hD]
        push_cast
        ring
      · obtain ⟨hZ, hs⟩ := mem_filter.1 ho
        simp only [Zo, mem_filter, mem_univ, true_and, octantSquare_flip]
        refine ⟨?_, hs⟩
        rw [← cubeOn_not_side]
        exact hfan.free _ hs _ (by rw [cubeOn_side]; exact (mem_filter.1 hZ).2)
          (by rw [cubeOn_not_side]; exact Lattice.hasCorner_octantCube _ _)
    rw [← sum_filter_not_add_sum_filter Zo (fun o => octantSquare a o k ∈ sheets), hpair, zero_add]
    split_ifs with hk
    · subst hk
      refine sum_eq_single_of_mem o₀ ?_ fun o ho hne => ?_
      · simp [Zo, hsq₀, hs₀, hcube₀, hfan.mem]
      · exact hzero o (mem_filter.1 ho).1 (mem_filter.1 ho).2
          fun h => hne (hsame o (mem_filter.1 ho).1 h).2
    · exact sum_eq_zero fun o ho => hzero o (mem_filter.1 ho).1 (mem_filter.1 ho).2
        fun h => hk (hsame o (mem_filter.1 ho).1 h).1
  have h : ∑ k, ∑ o ∈ Zo, term o k = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun o _ => hcycle o
  simp only [hsum, sum_ite_eq', mem_univ, if_true, term, D, hsq₀, hcube₀] at h
  have hne : ((octantOrientation o₀ * octantSign a o₀ k₀ : ℤ) : ℚ) ≠ 0 := by
    refine Int.cast_ne_zero.2 (mul_ne_zero ?_ ?_)
    · obtain ⟨o₁, o₂, o₃⟩ := o₀
      cases o₁ <;> cases o₂ <;> cases o₃ <;> decide
    · unfold octantSign
      split_ifs <;> decide
  exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hne)

end FloerLinks
