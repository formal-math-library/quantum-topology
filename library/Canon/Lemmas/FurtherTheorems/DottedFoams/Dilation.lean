/-
Dilations of the 3-sphere from the point at infinity.
-/
import Canon.Lemmas.GaugeAnalysis.EmptyWebFlat.Lift

/-!
# Dilations of the 3-sphere

The two coordinate systems of the 3-sphere are open embeddings of space.  In the coordinates at
infinity a dilation carries the marked ball with its Hopf link and arc to those of another size.

## Main results

* `FurtherTheorems.DottedFoams.isOpenEmbedding_signedPoint`: the coordinate systems.
* `FurtherTheorems.DottedFoams.dilate_mem_offArc`: the marked balls.
-/

open scoped ContDiff
open Set InstantonWeb InstantonWeb.SphereModel GaugeAnalysis.EmptyWebFlat GaugeAnalysis.WebAtlas

noncomputable section

namespace FurtherTheorems.DottedFoams

/-- Stereographic projections are open embeddings of space. -/
theorem isOpenEmbedding_signedPoint (ε : Fin 4 → ℤˣ) : Topology.IsOpenEmbedding (signedPoint ε) :=
  .of_continuous_injective_isOpenMap (continuous_signedPoint ε) (signedPoint_injective ε)
    fun U hU => by
      rw [image_signedPoint]
      exact ((contDiffOn_coords ε).continuousOn.isOpen_inter_preimage (isOpen_half ε) hU).preimage
        continuous_subtype_val

variable {r c : ℝ}

/-- The regular part of the marked ball off the arc in the coordinates at infinity. -/
theorem fromInfinity_mem_offArc {y : Space} :
    fromInfinity y ∈ offArc r ↔ ‖y‖ < r ∧ y ∉ hopfLink r ∧ y ∉ hopfSegment r := by
  rw [offArc, sharpSet, show (Web.empty).carrier = ∅ from rfl, image_empty, empty_union, mem_sdiff,
    mem_union, markedBall, hopfArc, fromInfinity_injective.mem_set_image,
    fromInfinity_injective.mem_set_image, fromInfinity_injective.mem_set_image, not_or,
    mem_ball_zero_iff]

/-- The Hopf link grows with the size of the ball. -/
theorem smul_mem_hopfLink (hc : 0 < c) {y : Space} : c • y ∈ hopfLink (c * r) ↔ y ∈ hopfLink r := by
  have h : ∀ a b d : ℝ, c ^ 2 * (a ^ 2 + b ^ 2) = c ^ 2 * d ^ 2 ↔ a ^ 2 + b ^ 2 = d ^ 2 :=
    fun a b d => mul_right_inj' (pow_ne_zero 2 hc.ne')
  simp only [hopfLink, mem_union, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, mul_eq_zero,
    hc.ne', false_or]
  refine or_congr (and_congr_right fun _ => Iff.trans ?_ (h _ _ _))
    (and_congr_right fun _ => Iff.trans ?_ (h _ _ _)) <;>
  constructor <;> intro e <;> linear_combination e

/-- The arc of the Hopf link grows with the size of the ball. -/
theorem smul_mem_hopfSegment (hc : 0 < c) {y : Space} :
    c • y ∈ hopfSegment (c * r) ↔ y ∈ hopfSegment r := by
  simp only [hopfSegment, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, mul_eq_zero, hc.ne',
    false_or]
  rw [show -(3 * (c * r) / 8) = c * -(3 * r / 8) by ring,
    show -(c * r / 8) = c * -(r / 8) by ring, mul_le_mul_iff_right₀ hc, mul_le_mul_iff_right₀ hc]

/-- The regular part of the marked ball off the arc grows with the size of the ball. -/
theorem fromInfinity_smul_mem_offArc (hc : 0 < c) {y : Space} :
    fromInfinity (c • y) ∈ offArc (c * r) ↔ fromInfinity y ∈ offArc r := by
  rw [fromInfinity_mem_offArc, fromInfinity_mem_offArc, norm_smul, Real.norm_of_nonneg hc.le,
    mul_lt_mul_iff_right₀ hc, smul_mem_hopfLink hc, smul_mem_hopfSegment hc]

/-- The dilation of the 3-sphere by the factor `c` from the point at infinity. -/
def dilate (c : ℝ) (p : ThreeSphere) : ThreeSphere :=
  fromInfinity (c • coords (standardSigns false) p)

/-- A dilation in the coordinates at infinity. -/
theorem dilate_fromInfinity (c : ℝ) (y : Space) :
    dilate c (fromInfinity y) = fromInfinity (c • y) :=
  congrArg (fun z => fromInfinity (c • z))
    (signedPoint_false ▸ coords_signedPoint (standardSigns false) y)

/-- A dilation carries the marked ball with its link and arc to those of another size. -/
theorem dilate_mem_offArc (hc : 0 < c) {p : ThreeSphere} (hp : p ∈ offArc r) :
    dilate c p ∈ offArc (c * r) := by
  obtain ⟨y, -, rfl⟩ := hp.1
  rw [dilate_fromInfinity]
  exact (fromInfinity_smul_mem_offArc hc).2 hp

/-- The dilations are continuous where there are coordinates at infinity. -/
theorem continuousOn_dilate : ContinuousOn (fun q : ℝ × ThreeSphere => dilate q.1 q.2)
    (univ ×ˢ range fromInfinity) := by
  refine continuous_fromInfinity.comp_continuousOn (continuousOn_fst.smul
    ((contDiffOn_coords _).continuousOn.comp
      (continuous_subtype_val.comp continuous_snd).continuousOn ?_))
  rintro ⟨-, _⟩ ⟨-, y, rfl⟩
  exact signedPoint_false ▸ signedPoint_mem_half (standardSigns false) y

end FurtherTheorems.DottedFoams
