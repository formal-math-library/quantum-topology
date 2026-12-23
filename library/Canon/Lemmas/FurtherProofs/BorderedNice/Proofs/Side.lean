/-
The side of the diagram in the capped surface as the punctured surface.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Nice.Side
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.Cap

/-!
# The punctured surface as a side of the collar

The shift along the radii followed by the inclusion of the second piece carries the punctured
surface onto the side of the diagram in the capped surface.  The α-curves go to the lower circles
and each arc to the part of its glued arc on that side, which therefore is connected.

## Main definitions

* `FurtherProofs.BorderedNice.sideMap`: the homeomorphism onto that side.

## Main results

* `FurtherProofs.BorderedNice.sideMap_mem_lower_iff`: it carries the curves.
* `FurtherProofs.BorderedNice.sideMap_polar`: it near the puncture.
-/

open Set Filter Metric Manifold3 BorderedFloer BorderedFloer.Gluing
open FloerTheory.BorderedUniqueness.Nice
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.BorderedNice

variable {k : ℕ} {Z : PointedMatchedCircle k} (C : AnalyticBorderedDiagram Z.reverse)
  (H : AnalyticBorderedDiagram Z) {ρ : ℝ}

/-- The punctured surface onto the side of the diagram: along the radii, then into the capped
surface. -/
def sideMap (hρ : ρ ∈ Ioo (1 / 2 : ℝ) 1) :
    OpenPartialHomeomorph H.Surface (GluedSurface C H) where
  toFun := right C H ∘ shift H ρ
  invFun := unshift H ρ ∘ (right C H).symm
  source := {H.puncture}ᶜ
  target := outer C H
  map_source' _ hx := ⟨_, shift_mem H hρ hx, rfl⟩
  map_target' := by
    rintro _ ⟨y, hy, rfl⟩
    show unshift H ρ ((right C H).symm (right C H y)) ∈ _
    rw [(right C H).left_inv (outside_subset_source C H hy)]
    exact unshift_ne H hρ hy
  left_inv' x hx := by
    show unshift H ρ ((right C H).symm (right C H (shift H ρ x))) = x
    rw [(right C H).left_inv (outside_subset_source C H (shift_mem H hρ hx))]
    exact congrArg Subtype.val ((shiftHomeomorph H hρ).symm_apply_apply ⟨x, hx⟩)
  right_inv' := by
    rintro _ ⟨y, hy, rfl⟩
    show right C H (shift H ρ (unshift H ρ ((right C H).symm (right C H y)))) = _
    rw [(right C H).left_inv (outside_subset_source C H hy)]
    exact congrArg (right C H)
      (congrArg Subtype.val ((shiftHomeomorph H hρ).apply_symm_apply ⟨y, hy⟩))
  open_source := isOpen_compl_singleton
  open_target := isOpen_outer C H
  continuousOn_toFun := (right C H).continuousOn.comp (continuousOn_shift H hρ) fun _ hx =>
    outside_subset_source C H (shift_mem H hρ hx)
  continuousOn_invFun := (continuousOn_unshift H hρ).comp ((right C H).continuousOn_symm.mono
    (image_subset_iff.2 fun _ hy => (right C H).map_source (outside_subset_source C H hy)))
    (by
      rintro _ ⟨y, hy, rfl⟩
      rwa [(right C H).left_inv (outside_subset_source C H hy)])

variable (hρ : ρ ∈ Ioo (1 / 2 : ℝ) 1)

/-- The side map at a point. -/
theorem sideMap_apply (x : H.Surface) : sideMap C H hρ x = right C H (shift H ρ x) := rfl

/-- The α-curves go to the lower circles. -/
theorem sideMap_mem_lower_iff {x : H.Surface} (hx : x ≠ H.puncture) :
    sideMap C H hρ x ∈ circleSet (lowerCircle C H) ↔ x ∈ H.alphaSet := by
  rw [sideMap_apply, right_mem_lower_iff C H
    fun h => shift_mem H hρ hx (image_mono ball_subset_closedBall h)]
  exact shift_mem_iff H hρ (alphaSet_radial H) hx

/-- An arc goes to its glued arc. -/
theorem sideMap_mem_gluedArc_iff {x : H.Surface} (hx : x ≠ H.puncture) (i : Fin (2 * k)) :
    sideMap C H hρ x ∈ gluedArc C H i ↔ x ∈ range (H.arc i) := by
  have hb : shift H ρ x ∉ H.endChart.symm '' ball 0 (1 / 2) :=
    fun h => shift_mem H hρ hx (image_mono ball_subset_closedBall h)
  rw [← shift_mem_iff H hρ (isRadial_arc H i) hx, sideMap_apply]
  exact ⟨mem_arc_of_right C H hb,
    fun h => (mem_gluedArc_iff C H i _).2 (.inr (.inl ⟨_, ⟨h, hb⟩, rfl⟩))⟩

/-- A set on the side of the diagram is the image of the points that go into it. -/
theorem image_sideMap_preimage {s : Set (GluedSurface C H)} :
    sideMap C H hρ '' ({H.puncture}ᶜ ∩ sideMap C H hρ ⁻¹' s) = outer C H ∩ s :=
  (sideMap C H hρ).image_source_inter_eq' _ |>.trans (by
    ext z
    refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, ?_⟩⟩
    · simpa [(sideMap C H hρ).right_inv h.1] using h.2
    · simpa [(sideMap C H hρ).right_inv h.1] using h.2)

/-- A glued arc is connected on the side of the diagram. -/
theorem isPreconnected_gluedArc_inter_outer (i : Fin (2 * k)) :
    IsPreconnected (gluedArc C H i ∩ outer C H) := by
  have hρ : (3 / 4 : ℝ) ∈ Ioo (1 / 2 : ℝ) 1 := by norm_num
  have h : sideMap C H hρ '' (range (H.arc i) \ {H.puncture}) = gluedArc C H i ∩ outer C H := by
    rw [inter_comm (gluedArc C H i), ← image_sideMap_preimage C H hρ]
    congr 1
    ext x
    exact ⟨fun h => ⟨h.2, (sideMap_mem_gluedArc_iff C H hρ h.2 i).2 h.1⟩,
      fun h => ⟨(sideMap_mem_gluedArc_iff C H hρ h.1 i).1 h.2, h.1⟩⟩
  rw [← h]
  exact (isPreconnected_arc H i).image _
    ((sideMap C H hρ).continuousOn.mono fun x hx => hx.2)

/-- On a radius up to `ρ` the side map moves the radius affinely beyond `1/2`. -/
theorem sideMap_polar {t : ℝ} (ht : t ∈ Ioc 0 ρ) {e : ℂ} (he : ‖e‖ = 1) :
    sideMap C H hρ (H.endChart.symm ((t : ℂ) * e)) =
      right C H (H.endChart.symm (((1 / 2 + t * ((ρ - 1 / 2) / ρ) : ℝ) : ℂ) * e)) := by
  have hn : ‖(t : ℂ) * e‖ = t := by
    rw [norm_mul, he, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
  have htg := mem_endChart_target H (hn.trans_lt (ht.2.trans_lt hρ.2))
  rw [sideMap_apply, shift, if_pos (H.endChart.map_target htg), H.endChart.right_inv htg, hn,
    ← mul_shiftScale hρ.1 ht, Complex.ofReal_mul]
  ring_nf

end FurtherProofs.BorderedNice
