import Canon.QuantumTrace.Trace
import Canon.Lemmas.QuantumTrace.TriangleArc
import Canon.Lemmas.Skein.VerticalArcEnds
import Canon.Lemmas.Surface.Cut.SelfGluing
import Canon.Lemmas.Surface.IdealTriangulation.GlueSide

/-!
# The quantum trace of the ideal triangle

The ideal triangle, triangulated by itself, and a function on its stated tangles with the elementary
values of the quantum trace.
-/

open scoped Manifold ContDiff

namespace Published2.QuantumTraceExamples

open Skein Surface Surface.IdealTriangulation MulOpposite

/-- The ideal triangle, triangulated by itself. -/
def triangle : IdealTriangulation (IdealRealization triangleSide) Unit (Fin 3) :=
  ofSideEquiv triangleSide (Equiv.refl _) inferInstance (fun e => ⟨(), e, rfl⟩) Fact.out

theorem triangle_isSmooth :
    triangle.IsSmooth (𝓡∂ 2) (IdealRealization.orientation (side := triangleSide)) :=
  isSmooth_ofSideEquiv _ _

/-- A stated tangle of the ideal triangle has at most one elementary value. -/
theorem isElementaryValue_unique {R : Type*} [CommRing R] {w : Rˣ}
    {K : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide)} {x y : ChekhovFock R w triangle.side}
    (hx : IsQuantumTrace.IsElementaryValue w triangle () K x)
    (hy : IsQuantumTrace.IsElementaryValue w triangle () K y) : x = y := by
  have hside : Function.Injective (triangle.side ()) := fun _ _ h => h
  have hne : ∀ k : Fin 3, k + 1 ≠ k := by decide
  obtain ⟨p₁, p₂, ε₁, ε₂, k, hK, hx⟩ := hx
  obtain ⟨q₁, q₂, δ₁, δ₂, k', hK', hy⟩ := hy
  rcases hx with ⟨a₁, a₂, rfl⟩ | ⟨-, ⟨s₁, s₂, a₁, a₂, hs⟩, rfl⟩ <;>
    rcases hy with ⟨b₁, b₂, rfl⟩ | ⟨-, ⟨t₁, t₂, b₁, b₂, ht⟩, rfl⟩ <;>
    rcases hK.eq_or_eq_swap hK' with ⟨e₁, e₂, rfl, rfl⟩ | ⟨e₁, e₂, rfl, rfl⟩ <;> rw [e₁] at b₁ <;> rw [e₂] at b₂
  · rw [index_eq_of_mem_edgeSet hside a₂ b₂]
  · have h₁ := index_eq_of_mem_edgeSet hside a₁ b₂
    have h₂ := index_eq_of_mem_edgeSet hside a₂ b₁
    rw [h₂] at h₁
    exact absurd h₁ ((by decide : ∀ k : Fin 3, k + 1 + 1 ≠ k) k')
  · exact absurd ((index_eq_of_mem_edgeSet hside a₁ b₁.mem_edgeSet).trans
      (index_eq_of_mem_edgeSet hside a₂ b₂.mem_edgeSet).symm) (hne k)
  · exact absurd ((index_eq_of_mem_edgeSet hside a₁ b₂.mem_edgeSet).trans
      (index_eq_of_mem_edgeSet hside a₂ b₁.mem_edgeSet).symm) (hne k)
  · exact absurd ((index_eq_of_mem_edgeSet hside b₁ a₁.mem_edgeSet).trans
      (index_eq_of_mem_edgeSet hside b₂ a₂.mem_edgeSet).symm) (hne k')
  · exact absurd ((index_eq_of_mem_edgeSet hside b₁ a₂.mem_edgeSet).trans
      (index_eq_of_mem_edgeSet hside b₂ a₁.mem_edgeSet).symm) (hne k')
  · obtain rfl := index_eq_of_mem_edgeSet hside a₁.mem_edgeSet b₂.mem_edgeSet
    rw [a₁.param_eq b₂, a₂.param_eq b₁] at hs
    exact absurd hs ht.asymm

/-- Some function on the stated tangles of the ideal triangle has the elementary values. -/
theorem exists_elementaryValues {R : Type*} [CommRing R] (w : Rˣ) :
    ∃ t : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide) → ChekhovFock R w triangle.side,
      ∀ K x, IsQuantumTrace.IsElementaryValue w triangle () K x → t K = x := by
  classical
  refine ⟨fun K => if h : ∃ x, IsQuantumTrace.IsElementaryValue w triangle () K x then h.choose else 0,
    fun K x hx => ?_⟩
  have h : ∃ x, IsQuantumTrace.IsElementaryValue w triangle () K x := ⟨x, hx⟩
  exact (dif_pos h).trans (isElementaryValue_unique h.choose_spec hx)

/-- For all states there is a vertical arc around each corner of the triangle. -/
theorem exists_cornerArc (k : Fin 3) (ε₁ ε₂ : ℤˣ) :
    ∃ (K : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide))
      (p₁ p₂ : IdealRealization triangleSide × ℝ), K.IsVerticalArc p₁ p₂ ε₁ ε₂ ∧
        p₁.1 ∈ triangle.edgeSet (triangle.side () (k + 1)) ∧
          p₂.1 ∈ triangle.edgeSet (triangle.side () k) := by
  obtain ⟨K, hK⟩ := exists_isVerticalArc_corner (side := triangleSide) (L := ℤˣ)
    (fun _ _ _ h => h) () k (zero_ne_one (α := ℝ)) ε₁ ε₂
  exact ⟨K, _, _, hK,
    (triangle.isSidePoint_faceMap_sideAt () (k + 1) (t := 1 / 2) (by norm_num) (by norm_num)).mem_edgeSet,
    (triangle.isSidePoint_faceMap_sideAt () k (t := 1 / 2) (by norm_num) (by norm_num)).mem_edgeSet⟩

/-- For all states there is a vertical arc with both ends on a side, the first end higher. -/
theorem exists_returnArc (k : Fin 3) (ε₁ ε₂ : ℤˣ) :
    ∃ (K : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide))
      (p₁ p₂ : IdealRealization triangleSide × ℝ), K.IsVerticalArc p₁ p₂ ε₁ ε₂ ∧
        triangle.IsSidePoint () k (1 / 3) p₁.1 ∧ triangle.IsSidePoint () k (2 / 3) p₂.1 ∧
          p₂.2 < p₁.2 := by
  obtain ⟨K, hK⟩ := exists_isVerticalArc_return (side := triangleSide) (L := ℤˣ)
    (fun _ _ _ h => h) () k (one_ne_zero (α := ℝ)) ε₁ ε₂
  exact ⟨K, _, _, hK, triangle.isSidePoint_faceMap_sideAt () k (t := 1 / 3) (by norm_num) (by norm_num),
    triangle.isSidePoint_faceMap_sideAt () k (t := 2 / 3) (by norm_num) (by norm_num), zero_lt_one⟩

/-- A vertical arc with both ends on a side, the first end lower, has no elementary value. -/
theorem exists_returnArc_of_lt (k : Fin 3) (ε₁ ε₂ : ℤˣ) :
    ∃ (K : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide))
      (p₁ p₂ : IdealRealization triangleSide × ℝ), K.IsVerticalArc p₁ p₂ ε₁ ε₂ ∧
        triangle.IsSidePoint () k (1 / 3) p₁.1 ∧ triangle.IsSidePoint () k (2 / 3) p₂.1 ∧
          p₁.2 < p₂.2 ∧ ∀ {R : Type} [CommRing R] (w : Rˣ) (x : ChekhovFock R w triangle.side),
            ¬ IsQuantumTrace.IsElementaryValue w triangle () K x := by
  obtain ⟨K, hK⟩ := exists_isVerticalArc_return (side := triangleSide) (L := ℤˣ)
    (fun _ _ _ h => h) () k (zero_ne_one (α := ℝ)) ε₁ ε₂
  have s₁ := triangle.isSidePoint_faceMap_sideAt () k (t := 1 / 3) (by norm_num) (by norm_num)
  have s₂ := triangle.isSidePoint_faceMap_sideAt () k (t := 2 / 3) (by norm_num) (by norm_num)
  refine ⟨K, _, _, hK, s₁, s₂, zero_lt_one, ?_⟩
  rintro R _ w x ⟨q₁, q₂, δ₁, δ₂, k', hK', hcase⟩
  have hside : Function.Injective (triangle.side ()) := fun _ _ h => h
  have hc := IsSidePoint.connectedComponentIn_boundary_eq (side := triangleSide)
    (hsurj := fun e => ⟨(), e, rfl⟩) (isBoundarySide_of_injective (fun _ _ _ h => h) () k) s₁ s₂
  have m₁ := s₁.mem_edgeSet
  have m₂ := s₂.mem_edgeSet
  rcases hK.eq_or_eq_swap hK' with ⟨e1, e2, rfl, rfl⟩ | ⟨e1, e2, rfl, rfl⟩
  · rcases hcase with ⟨g₁, g₂, -⟩ | ⟨hq, -, -⟩
    · rw [e1] at g₁
      rw [e2] at g₂
      obtain rfl : k' = k := index_eq_of_mem_edgeSet hside g₂ m₂
      exact absurd (index_eq_of_mem_edgeSet hside g₁ m₁) ((by decide : ∀ k : Fin 3, k + 1 ≠ k) k')
    · exact lt_asymm hq ((hK.lt_iff_lt hc hK'.left_mem hK'.right_mem e1 e2).2 zero_lt_one)
  · rcases hcase with ⟨g₁, g₂, -⟩ | ⟨-, ⟨t₁, t₂, a, b, hs⟩, -⟩
    · rw [e1] at g₁
      rw [e2] at g₂
      obtain rfl : k' = k := index_eq_of_mem_edgeSet hside g₂ m₁
      exact absurd (index_eq_of_mem_edgeSet hside g₁ m₂) ((by decide : ∀ k : Fin 3, k + 1 ≠ k) k')
    · rw [e1] at a
      rw [e2] at b
      obtain rfl : k' = k := index_eq_of_mem_edgeSet hside a.mem_edgeSet m₂
      rw [a.param_eq s₂, b.param_eq s₁] at hs
      norm_num at hs

end Published2.QuantumTraceExamples
