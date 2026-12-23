/-
The Cayley graph of a right-angled Artin group.
-/
import Canon.Lemmas.GroupTheory.CayleyGraph
import Canon.Lemmas.GroupTheory.RightAngledArtinGroup.Length

/-!
# The Cayley graph of a right-angled Artin group

For the standard generators the word metric is the distance `length (g⁻¹ * h)` of reduced words,
and the vertices of geodesic walks are the elements between the ends.
-/

open SimpleGraph (mulCayley mulCayley_adj Walk connected_mulCayley)

namespace SimpleGraph.RightAngledArtinGroup

universe u

variable {V : Type u} {G : SimpleGraph V}

variable (G) in
/-- The Cayley graph of a right-angled Artin group for its generators. -/
abbrev cayley : SimpleGraph G.RightAngledArtinGroup := mulCayley (Set.range G.artinGenerator)

variable (G) in
/-- The Cayley graph of the generators is connected. -/
theorem connected_cayley : (cayley G).Connected :=
  connected_mulCayley (PresentedGroup.closure_range_of _)

/-- A step of the Cayley graph changes the element by a letter. -/
theorem exists_letterVal_of_adj {g h : G.RightAngledArtinGroup} (e : (cayley G).Adj g h) :
    ∃ x, g⁻¹ * h = letterVal G x := by
  rcases ((mulCayley_adj _ _ _).1 e).2 with ⟨v, hv⟩ | ⟨v, hv⟩
  · exact ⟨(v, true), by simp [letterVal, hv]⟩
  · exact ⟨(v, false), by simp [letterVal, hv]⟩

/-- Multiplication by a letter gives a neighbour. -/
theorem adj_mul_letterVal (g : G.RightAngledArtinGroup) (x : V × Bool) :
    (cayley G).Adj g (g * letterVal G x) := by
  refine (mulCayley_adj _ _ _).2 ⟨fun h => ?_, ?_⟩
  · have e : letterVal G x = 1 := by simpa using h.symm
    simpa [e] using length_letterVal (G := G) x
  · rcases x with ⟨v, _ | _⟩ <;> simp [letterVal]

/-- The distance in the Cayley graph is the length of the quotient. -/
theorem dist_cayley (g h : G.RightAngledArtinGroup) :
    (cayley G).dist g h = length (g⁻¹ * h) := by
  refine le_antisymm ?_ ?_
  · suffices ∀ (w : List (V × Bool)) (a : G.RightAngledArtinGroup),
        (cayley G).dist a (a * wordProd G w) ≤ w.length by
      simpa [length] using this (normalWord (g⁻¹ * h)) g
    intro w
    induction w with
    | nil => simp
    | cons x w ih =>
      intro a
      have h₁ := (connected_cayley G).dist_triangle (u := a) (v := a * letterVal G x)
        (w := a * wordProd G (x :: w))
      have h₂ := SimpleGraph.dist_eq_one_iff_adj.2 (adj_mul_letterVal a x)
      have h₃ := ih (a * letterVal G x)
      rw [wordProd_cons, ← mul_assoc] at h₁ ⊢
      rw [List.length_cons]
      omega
  · obtain ⟨p, hp⟩ := (connected_cayley G).exists_walk_length_eq_dist g h
    rw [← hp]
    clear hp
    induction p with
    | nil => simp
    | @cons a b c e p ih =>
      obtain ⟨x, hx⟩ := exists_letterVal_of_adj e
      have h₁ := length_inv_mul_le a b c
      rw [hx, length_letterVal] at h₁
      rw [Walk.length_cons]
      omega

/-- An element between two others lies on a geodesic walk. -/
theorem Between.exists_mem_support {a m b : G.RightAngledArtinGroup} (h : Between a m b) :
    ∃ p : (cayley G).Walk a b, p.length = (cayley G).dist a b ∧ m ∈ p.support := by
  obtain ⟨p, hp⟩ := (connected_cayley G).exists_walk_length_eq_dist a m
  obtain ⟨q, hq⟩ := (connected_cayley G).exists_walk_length_eq_dist m b
  refine ⟨p.append q, ?_, by simp [Walk.mem_support_append_iff]⟩
  rw [Walk.length_append, hp, hq, dist_cayley, dist_cayley, dist_cayley]
  exact h

/-- A vertex of a geodesic walk is between the ends. -/
theorem between_of_mem_support {a m b : G.RightAngledArtinGroup} (p : (cayley G).Walk a b)
    (hp : p.length = (cayley G).dist a b) (hm : m ∈ p.support) : Between a m b := by
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.1 hm
  have h₁ := SimpleGraph.dist_le (p.take i)
  have h₂ := SimpleGraph.dist_le (p.drop i)
  have h₃ := (connected_cayley G).dist_triangle (u := a) (v := p.getVert i) (w := b)
  rw [Walk.take_length, min_eq_left hi] at h₁
  rw [Walk.drop_length] at h₂
  show length _ + length _ = length _
  rw [← dist_cayley, ← dist_cayley, ← dist_cayley]
  omega

end SimpleGraph.RightAngledArtinGroup
