/-
Rows and columns of the matrices of steps on pieces.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CrossingRoundTrip

/-!
# Rows and columns of steps

A step on pieces that removes a piece of thickness one has at most one entry in each row that is
not zero, and one that makes such a piece at most one in each column.  Products along such rows
and columns are products of entries.

* `GlFoam.DrawnDiagram.IsPieceStep.eq_of_row`, `GlFoam.DrawnDiagram.IsPieceStep.eq_of_column`: the
  single entries.
* `GlFoam.DrawnDiagram.IsPieceStep.exists_entry`: a change gives one.
* `GlFoam.mul_apply_of_row`, `GlFoam.mul_apply_of_row₂`, `GlFoam.vecMul_apply_of_column`: products
  along them.
-/

namespace GlFoam

section Products

variable {K : Type*} [NonUnitalNonAssocSemiring K] {α β γ : Type*} [Fintype β]

/-- A product along a row with one entry. -/
theorem mul_apply_of_row {A : Matrix α β K} {B : Matrix β γ K} {i : α} {m : β}
    (h : ∀ x, A i x ≠ 0 → x = m) (j : γ) : (A * B) i j = A i m * B m j := by
  classical
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single m (fun x _ hx => ?_) fun hm => absurd (Finset.mem_univ _) hm
  rw [show A i x = 0 from not_ne_iff.1 (mt (h x) hx), zero_mul]

/-- A product along a row with two entries. -/
theorem mul_apply_of_row₂ {A : Matrix α β K} {B : Matrix β γ K} {i : α} {m n : β} (hmn : m ≠ n)
    (h : ∀ x, A i x ≠ 0 → x = m ∨ x = n) (j : γ) :
    (A * B) i j = A i m * B m j + A i n * B n j := by
  classical
  rw [Matrix.mul_apply, ← Finset.sum_pair (f := fun x => A i x * B x j) hmn]
  refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
  rw [show A i x = 0 from not_ne_iff.1 fun hne => hx (by simpa using h x hne), zero_mul]

/-- A product of a vector along a column with one entry. -/
theorem vecMul_apply_of_column {v : β → K} {B : Matrix β γ K} {m : β} {j : γ}
    (h : ∀ x, B x j ≠ 0 → x = m) : Matrix.vecMul v B j = v m * B m j := by
  classical
  refine (Finset.sum_eq_single m (fun x _ hx => ?_) fun hm => absurd (Finset.mem_univ _) hm :
    ∑ x, v x * B x j = v m * B m j)
  rw [show B x j = 0 from not_ne_iff.1 (mt (h x) hx), mul_zero]

end Products

namespace DrawnDiagram

namespace IsPieceStep

variable {N : ℕ} {D : DrawnDiagram} {r r' : D.State} {g g' : D.Piece → ℕ} {a : Fin N}
  {hg : D.IsThinning r g} {hg' : D.IsThinning r' g'}
  {W : SlabFoam (D.pieceWeb hg) (D.pieceWeb hg')}
  {γ γ₁ γ₂ : Fin (D.pieceWeb hg).numEdges → Finset (Fin N)}
  {δ δ₁ δ₂ : Fin (D.pieceWeb hg').numEdges → Finset (Fin N)} {x : D.Piece}

/-- A step that removes a piece of thickness one has one entry in a row. -/
theorem eq_of_row (hW : IsPieceStep N W) (hx : g x = 1) (hx' : g' x = 0)
    (h₁ : SlabFoam.colourMatrix N W γ δ₁ ≠ 0)
    (h₂ : SlabFoam.colourMatrix N W γ δ₂ ≠ 0) :
    δ₁ = δ₂ := by
  obtain ⟨hγ, -, a, ha⟩ := hW.exists_of_ne_zero h₁
  obtain ⟨-, -, b, hb⟩ := hW.exists_of_ne_zero h₂
  exact webColour_injective
    (ha.eq_of_one_zero ((isPieceColouring_webColour_iff hg).2 hγ) hb hx hx')

/-- A step that makes a piece of thickness one has one entry in a column. -/
theorem eq_of_column (hW : IsPieceStep N W) (hx : g x = 0) (hx' : g' x = 1)
    (h₁ : SlabFoam.colourMatrix N W γ₁ δ ≠ 0)
    (h₂ : SlabFoam.colourMatrix N W γ₂ δ ≠ 0) :
    γ₁ = γ₂ := by
  obtain ⟨-, hδ, a, ha⟩ := hW.exists_of_ne_zero h₁
  obtain ⟨-, -, b, hb⟩ := hW.exists_of_ne_zero h₂
  exact webColour_injective
    (ha.symm.eq_of_one_zero ((isPieceColouring_webColour_iff hg').2 hδ) hb.symm hx' hx)

/-- A change from a colouring gives an entry. -/
theorem exists_entry (hW : IsPieceStep N W) (hγ : (D.pieceWeb hg).IsColouring γ)
    {κ' : D.Piece → Finset (Fin N)} (hκ' : D.IsPieceColouring g' κ')
    (hs : D.IsPigmentChange a g g' (D.webColour g γ) κ') :
    ∃ δ, (D.pieceWeb hg').IsColouring δ ∧ D.webColour g' δ = κ' ∧
      SlabFoam.colourMatrix N W γ δ ≠ 0 := by
  obtain ⟨δ, hδ, rfl⟩ := hκ'.exists_colouring hg'
  exact ⟨δ, hδ, rfl, (hW.colourMatrix_ne_zero_iff (hg.isFillable γ hγ)
    (hg'.isFillable δ hδ)).2 ⟨hγ, hδ, a, hs⟩⟩

end IsPieceStep

end DrawnDiagram

end GlFoam
