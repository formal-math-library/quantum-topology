/-
The corners of a domain of a glued diagram and of its pieces.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Generators
import Canon.Lemmas.FloerTheory.BorderedPairing.GluedDomain
import Canon.Lemmas.FloerTheory.BorderedPairing.PieceCorners

/-!
# Corners in a glued diagram

The points of a generator of a glued diagram in a piece are those of its part there.  Corner jumps
of two pieces between the parts make corners of the glued domain between the generators.

## Main results

* `FloerTheory.BorderedPairing.left_mem_points_iff`: the points of a generator in the first piece.
* `FloerTheory.BorderedPairing.hasCorners_of_pieces`: corners glue.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing

noncomputable section

namespace FloerTheory.BorderedPairing

variable {k : ℕ} {W : PointedMatchedCircle k} (H₁ : AnalyticBorderedDiagram W.reverse)
  (H₂ : AnalyticBorderedDiagram W) (hd : 0 < H₁.genus + H₂.genus)

/-- The β-circles of the first diagram are upper circles of the glued diagram. -/
theorem exists_upper_left (i : Fin H₁.genus) :
    ∃ j, range ((gluedDiagram H₁ H₂ hd).upper j) = left H₁ H₂ '' range (H₁.beta i) :=
  ⟨(upperIndex H₁ H₂).symm (.inl i), by
    show range (upperCircle H₁ H₂ (upperIndex H₁ H₂ ((upperIndex H₁ H₂).symm _))) = _
    rw [Equiv.apply_symm_apply, upperCircle]
    rw [Sum.elim_inl]
    exact range_comp _ _⟩

/-- So are those of the second. -/
theorem exists_upper_right (i : Fin H₂.genus) :
    ∃ j, range ((gluedDiagram H₁ H₂ hd).upper j) = right H₁ H₂ '' range (H₂.beta i) :=
  ⟨(upperIndex H₁ H₂).symm (.inr i), by
    show range (upperCircle H₁ H₂ (upperIndex H₁ H₂ ((upperIndex H₁ H₂).symm _))) = _
    rw [Equiv.apply_symm_apply, upperCircle]
    rw [Sum.elim_inr]
    exact range_comp _ _⟩

/-- A crossing of a diagram is one off the puncture. -/
theorem mem_crossings_iff {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
    {p : H.Surface} : p ∈ Gluing.crossings H ↔ p ∈ H.alphaSet ∩ H.betaSet := by
  refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun he => notMem_source_of_crossing h ?_⟩, h.2⟩⟩
  rw [mem_singleton_iff.1 he]
  exact H.endChart_spec.1

variable (z : (gluedDiagram H₁ H₂ hd).Generator) {x₁ : H₁.Generator} {x₂ : H₂.Generator}
  (hz : ∀ t, SymmetricProductSpace.mk t = z.1 →
    range t = left H₁ H₂ '' x₁.1 ∪ right H₁ H₂ '' x₂.1)
include hz

/-- The points of a generator are those of its parts. -/
theorem mem_points_iff (q : (gluedDiagram H₁ H₂ hd).Surface) :
    q ∈ SymmetricProductSpace.points z.1 ↔
      q ∈ left H₁ H₂ '' x₁.1 ∪ right H₁ H₂ '' x₂.1 := by
  obtain ⟨t, ht, -, -⟩ := Cells.CurvePair.exists_lift_of_mem_torus
    (P := Cells.cellPair (gluedDiagram H₁ H₂ hd)) false z.2.1
  rw [← hz t ht, ← ht, SymmetricProductSpace.mem_points_mk]
  rfl

/-- **The points of a generator in the first piece** are those of its part there. -/
theorem left_mem_points_iff {p : H₁.Surface} (hp : p ∈ H₁.alphaSet ∩ H₁.betaSet) :
    left H₁ H₂ p ∈ SymmetricProductSpace.points z.1 ↔ p ∈ x₁.1 := by
  refine (mem_points_iff H₁ H₂ hd z hz _).trans ?_
  conv_rhs => rw [← (preimage_left_union H₁ H₂ (generator_subset H₁ x₁)
    (generator_subset H₂ x₂)).1]
  exact ⟨fun h => ⟨mem_crossings_iff.2 hp, h⟩, fun h => h.2⟩

/-- So in the second. -/
theorem right_mem_points_iff {p : H₂.Surface} (hp : p ∈ H₂.alphaSet ∩ H₂.betaSet) :
    right H₁ H₂ p ∈ SymmetricProductSpace.points z.1 ↔ p ∈ x₂.1 := by
  refine (mem_points_iff H₁ H₂ hd z hz _).trans ?_
  conv_rhs => rw [← (preimage_left_union H₁ H₂ (generator_subset H₁ x₁)
    (generator_subset H₂ x₂)).2]
  exact ⟨fun h => ⟨mem_crossings_iff.2 hp, h⟩, fun h => h.2⟩

variable (w : (gluedDiagram H₁ H₂ hd).Generator) {y₁ : H₁.Generator} {y₂ : H₂.Generator}
  (hw : ∀ t, SymmetricProductSpace.mk t = w.1 →
    range t = left H₁ H₂ '' y₁.1 ∪ right H₁ H₂ '' y₂.1)
  {f : GluedSurface H₁ H₂ → ℤ}
  (hf : ∀ p ∉ circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂),
    ∀ p' ∈ connectedComponentIn
      (circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂))ᶜ p, f p' = f p)
include hw hf

/-- **Corners glue**: corner jumps of both pieces between the parts are corners of the domain. -/
theorem hasCorners_of_pieces
    (h₁ : IndexAdditivity.HasCornerJumps (pieceDomain H₁ (left H₁ H₂) f) x₁ y₁)
    (h₂ : IndexAdditivity.HasCornerJumps (pieceDomain H₂ (right H₁ H₂) f) x₂ y₂) :
    DomainBoundary.HasCorners (circleSet (gluedDiagram H₁ H₂ hd).lower)
      (circleSet (gluedDiagram H₁ H₂ hd).upper) f z.1 w.1 := by
  classical
  rw [circleSet_lower_eq H₁ H₂ hd, circleSet_upper_eq H₁ H₂ hd]
  rintro p ⟨hpL, hpU⟩
  rcases exists_of_mem_crossings H₁ H₂ hpL hpU with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · have hq' := mem_crossings_iff.1 hq
    obtain ⟨Ψ, hΨ, hax, halt⟩ := h₁ q hq'
    obtain ⟨Φ, hΦ, hax', -⟩ := (isPieceOf_left H₁ H₂).exists_chart hq' hΨ hax hf
    refine ⟨Φ, hΦ, hax', ?_⟩
    refine (((isPieceOf_left H₁ H₂).alternatingSum_eq hq' hΨ hax hΦ hax' hf).symm.trans
      halt).trans ((congrArg₂ (· - ·) ?_ ?_).trans
        (congrArg₂ (· - ·) (Cells.count_points z _).symm (Cells.count_points w _).symm))
    · by_cases h : q ∈ x₁.1
      · exact (Set.indicator_of_mem h _).trans
          (if_pos ((left_mem_points_iff H₁ H₂ hd z hz hq').2 h)).symm
      · exact (Set.indicator_of_notMem h _).trans
          (if_neg fun h' => h ((left_mem_points_iff H₁ H₂ hd z hz hq').1 h')).symm
    · by_cases h : q ∈ y₁.1
      · exact (Set.indicator_of_mem h _).trans
          (if_pos ((left_mem_points_iff H₁ H₂ hd w hw hq').2 h)).symm
      · exact (Set.indicator_of_notMem h _).trans
          (if_neg fun h' => h ((left_mem_points_iff H₁ H₂ hd w hw hq').1 h')).symm
  · have hq' := mem_crossings_iff.1 hq
    obtain ⟨Ψ, hΨ, hax, halt⟩ := h₂ q hq'
    obtain ⟨Φ, hΦ, hax', -⟩ := (isPieceOf_right H₁ H₂).exists_chart hq' hΨ hax hf
    refine ⟨Φ, hΦ, hax', ?_⟩
    refine (((isPieceOf_right H₁ H₂).alternatingSum_eq hq' hΨ hax hΦ hax' hf).symm.trans
      halt).trans ((congrArg₂ (· - ·) ?_ ?_).trans
        (congrArg₂ (· - ·) (Cells.count_points z _).symm (Cells.count_points w _).symm))
    · by_cases h : q ∈ x₂.1
      · exact (Set.indicator_of_mem h _).trans
          (if_pos ((right_mem_points_iff H₁ H₂ hd z hz hq').2 h)).symm
      · exact (Set.indicator_of_notMem h _).trans
          (if_neg fun h' => h ((right_mem_points_iff H₁ H₂ hd z hz hq').1 h')).symm
    · by_cases h : q ∈ y₂.1
      · exact (Set.indicator_of_mem h _).trans
          (if_pos ((right_mem_points_iff H₁ H₂ hd w hw hq').2 h)).symm
      · exact (Set.indicator_of_notMem h _).trans
          (if_neg fun h' => h ((right_mem_points_iff H₁ H₂ hd w hw hq').1 h')).symm

end FloerTheory.BorderedPairing
