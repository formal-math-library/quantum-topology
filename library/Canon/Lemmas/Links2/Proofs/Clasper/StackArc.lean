import Canon.Clasper.StringLinkMonoid
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.Composite

/-!
# Stacks of the arcs of string links

`Canon.SurfaceStringLink.stackArc` runs through the arcs of one family in the lower half of the
cylinder over a surface and then through those of a second family in the upper half.  On the arcs of
string links in vertical position it is the official stack `Clasper.VerticalStringLink.stack` at the
height `1 / 2`.

## Main result

* `Published2.Links.Clasper.stackArc_arcs`
-/

open _root_.Clasper Canon.SurfaceStringLink

noncomputable section

namespace Published2.Links.Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}
  {x : Fin n ↪ I.interior S}

/-- The arcs of a string link in vertical position, as curves in the cylinder. -/
def verticalArcs (γ : VerticalStringLink I x) (i : Fin n) (t : ℝ) : S × unitInterval :=
  cylinderPoint (γ.strand i t) (γ.height i t)

/-- **Stacking.**  For all string links in vertical position, the stack of their arcs consists of
the arcs of their official stack at the height `1 / 2`. -/
theorem stackArc_arcs (γ γ' : VerticalStringLink I x) :
    stackArc (verticalArcs γ) (verticalArcs γ') =
      verticalArcs (VerticalStringLink.stack (1 / 2) one_half_pos one_half_lt_one γ γ') := by
  funext i t
  unfold stackArc verticalArcs
  rw [VerticalStringLink.stack_strand, VerticalStringLink.stack_height]
  split_ifs with h
  · rw [VerticalStringLink.rescale_strand, VerticalStringLink.rescale_height, lowerHalf_eq,
      show (t - 0) / (1 / 2) = 2 * t by ring]
    refine Prod.ext rfl (Subtype.ext ?_)
    have h1 := γ.height_le_one i (show 2 * t ≤ 1 by linarith)
    simp only [cylinderPoint, Set.coe_projIcc]
    rcases le_total 0 (γ.height i (2 * t)) with h0 | h0
    · rw [min_eq_right h1, max_eq_right h0]
      ring_nf
    · rw [min_eq_right h1, max_eq_left h0, zero_div, min_eq_right zero_le_one, max_self,
        max_eq_left (min_le_of_right_le (by linarith))]
  · rw [VerticalStringLink.rescale_strand, VerticalStringLink.rescale_height, upperHalf_eq,
      show (t - 1 / 2) / (1 - 1 / 2) = 2 * t - 1 by ring]
    refine Prod.ext rfl (Subtype.ext ?_)
    have h0 := (γ'.height_pos i (show 0 < 2 * t - 1 by linarith)).le
    simp only [cylinderPoint, Set.coe_projIcc]
    rcases le_total (γ'.height i (2 * t - 1)) 1 with h1 | h1
    · rw [min_eq_right h1, max_eq_right h0]
      ring_nf
    · rw [min_eq_left h1, max_eq_right zero_le_one, min_eq_left (by norm_num),
        min_eq_left (by linarith)]

end Published2.Links.Clasper
