/-
The boundary surface of the standard handlebody and the two sheets of its double.
-/
import Canon.Lemmas.Manifold3.Handlebody

/-!
# The double of the standard handlebody as a union of two sheets

The double of the standard handlebody of genus `g` is modelled in `(ℂ × ℝ) × ℝ` as the union of
the graphs over the handlebody of the distance to its boundary surface and of the negative of that
distance. This file parametrises the two sheets by the handlebody.

## Main definitions

* `Published3.Heegaard.boundaryPoint`, `Published3.Heegaard.boundaryHomeo`: the boundary surface as
  a part of the standard handlebody.
* `Published3.Heegaard.doubleSheet`: the two sheets of the double.

## Main results

* `Published3.Heegaard.isEmbedding_doubleSheet`: each sheet is an embedded handlebody.
* `Published3.Heegaard.doubleSheet_eq_iff`: the sheets meet in the boundary surface only.
-/

namespace Published3.Heegaard

open Manifold3 Set Topology Metric

variable {g : ℕ}

/-- A point of the boundary surface, as a point of the standard handlebody. -/
def boundaryPoint (x : frontier (handlebody g)) : handlebody g :=
  inclusion (isCompact_handlebody g).isClosed.frontier_subset x

/-- The boundary surface, as a part of the standard handlebody. -/
def boundaryHomeo (g : ℕ) : frontier (handlebody g) ≃ₜ
    {x : handlebody g // (x : ℂ × ℝ) ∈ frontier (handlebody g)} where
  toFun x := ⟨boundaryPoint x, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- A sheet of the double of the standard handlebody: the graph of the distance to the boundary
surface, or of its negative. -/
noncomputable def doubleSheet (g : ℕ) (ε : ℝ) (hε : |ε| = 1) (x : handlebody g) :
    {q : (ℂ × ℝ) × ℝ | q.1 ∈ handlebody g ∧ |q.2| = infDist q.1 (frontier (handlebody g))} :=
  ⟨(x, ε * infDist (x : ℂ × ℝ) (frontier (handlebody g))), x.2, by
    rw [abs_mul, hε, one_mul, abs_of_nonneg infDist_nonneg]⟩

/-- Each sheet of the double is an embedded copy of the standard handlebody. -/
theorem isEmbedding_doubleSheet (g : ℕ) (ε : ℝ) (hε : |ε| = 1) :
    IsEmbedding (doubleSheet g ε hε) := by
  have : CompactSpace (handlebody g) := isCompact_iff_compactSpace.1 (isCompact_handlebody g)
  refine (Continuous.isClosedEmbedding ?_ fun x y h => Subtype.ext ?_).isEmbedding
  · exact (continuous_subtype_val.prodMk (continuous_const.mul
      ((continuous_infDist_pt _).comp continuous_subtype_val))).subtype_mk _
  · exact congrArg (fun q => q.1.1) h

/-- The two sheets cover the double. -/
theorem range_doubleSheet_union (g : ℕ) (h₁ : |(1 : ℝ)| = 1) (h₂ : |(-1 : ℝ)| = 1) :
    range (doubleSheet g 1 h₁) ∪ range (doubleSheet g (-1) h₂) = univ := by
  refine eq_univ_of_forall fun q => ?_
  obtain ⟨⟨q, t⟩, hq, ht⟩ := q
  rcases le_total 0 t with h | h
  · refine Or.inl ⟨⟨q, hq⟩, Subtype.ext (Prod.ext rfl ?_)⟩
    rw [abs_of_nonneg h] at ht
    exact (one_mul _).trans ht.symm
  · refine Or.inr ⟨⟨q, hq⟩, Subtype.ext (Prod.ext rfl ?_)⟩
    rw [abs_of_nonpos h] at ht
    have ht' : -t = infDist q (frontier (handlebody g)) := ht
    change -1 * infDist q (frontier (handlebody g)) = t
    rw [← ht']
    ring

/-- A point of one sheet of the double equals a point of the other exactly when both lie over the
same point of the boundary surface. -/
theorem doubleSheet_eq_iff (g : ℕ) (h₁ : |(1 : ℝ)| = 1) (h₂ : |(-1 : ℝ)| = 1)
    (x y : handlebody g) : doubleSheet g 1 h₁ x = doubleSheet g (-1) h₂ y ↔
      x = y ∧ (x : ℂ × ℝ) ∈ frontier (handlebody g) := by
  constructor
  · intro h
    obtain rfl : x = y := Subtype.ext (congrArg (fun q => q.1.1) h)
    have h2 : 1 * infDist (x : ℂ × ℝ) (frontier (handlebody g)) =
        -1 * infDist (x : ℂ × ℝ) (frontier (handlebody g)) := congrArg (fun q => q.1.2) h
    exact ⟨rfl, (isClosed_frontier.mem_iff_infDist_zero (frontier_handlebody_nonempty g)).2
      (by linarith)⟩
  · rintro ⟨rfl, h⟩
    refine Subtype.ext (Prod.ext rfl ?_)
    change 1 * infDist (x : ℂ × ℝ) (frontier (handlebody g)) =
      -1 * infDist (x : ℂ × ℝ) (frontier (handlebody g))
    rw [infDist_zero_of_mem h]
    ring

end Published3.Heegaard
