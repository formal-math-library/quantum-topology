/-
The inversion in a circle centred inside a Jordan curve exchanges the two complementary domains.
-/
import Canon.Lemmas.Jordan.CurveTheorem
import Canon.Lemmas.Jordan.PlaneCurve
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Inversion and Jordan curves

The inversion `PlaneCurve.inversion z₀` of the plane in the unit circle centred at `z₀` is an
involution, smooth off its centre.

## Main statements

* `PlaneCurve.inside_inversion`: if `z₀` lies inside a Jordan curve, then the inside of the
  image curve is the image of the outside, together with `z₀`.
* `PlaneCurve.IsCurveAt.inversion`: the image of a smooth regular curve under an inversion
  centred off the point considered is a smooth regular curve.
-/

open scoped ContDiff
open Set Metric

namespace PlaneCurve

/-- The inversion in a unit circle fixes the centre, by the convention `1 / 0 = 0`. -/
theorem inversion_self (z₀ : ℂ) : inversion z₀ z₀ = z₀ := by
  simp [inversion]

/-- The inversion in a unit circle, with its centre fixed, is an involution of the plane. -/
theorem inversion_involutive (z₀ : ℂ) : Function.Involutive (inversion z₀) := by
  intro z
  by_cases hz : z = z₀
  · rw [hz, inversion_self, inversion_self]
  · exact inversion_inversion hz

/-- The inversion in a unit circle inverts the distance to the centre. -/
theorem norm_inversion_sub (z₀ z : ℂ) : ‖inversion z₀ z - z₀‖ = ‖z - z₀‖⁻¹ := by
  rw [inversion, add_sub_cancel_left, norm_div, norm_one, one_div, RCLike.norm_conj]

/-- The image of a set under the inversion in a unit circle is its preimage. -/
theorem image_inversion (z₀ : ℂ) (S : Set ℂ) : inversion z₀ '' S = inversion z₀ ⁻¹' S :=
  congrFun (image_eq_preimage_of_inverse (inversion_involutive z₀) (inversion_involutive z₀)) S

/-- The inversion in a unit circle is smooth off its centre. -/
theorem contDiffOn_inversion (z₀ : ℂ) : ContDiffOn ℝ ∞ (inversion z₀) {z₀}ᶜ := by
  intro z hz
  have h1 : ContDiff ℝ ∞ fun z : ℂ => (starRingEnd ℂ) (z - z₀) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (contDiff_id.sub contDiff_const)
  have h2 : (starRingEnd ℂ) (z - z₀) ≠ 0 := by
    rw [Ne, map_eq_zero]
    exact sub_ne_zero.2 hz
  have h3 : ContDiffAt ℝ ∞ (fun z : ℂ => z₀ + ((starRingEnd ℂ) (z - z₀))⁻¹) z :=
    contDiffAt_const.add (h1.contDiffAt.inv h2)
  have h4 : inversion z₀ = fun z : ℂ => z₀ + ((starRingEnd ℂ) (z - z₀))⁻¹ := by
    funext w
    rw [inversion, one_div]
  rw [h4]
  exact h3.contDiffWithinAt

/-- The inversion in a unit circle is continuous off its centre. -/
theorem continuousOn_inversion (z₀ : ℂ) : ContinuousOn (inversion z₀) {z₀}ᶜ :=
  (contDiffOn_inversion z₀).continuousOn

/-- The image of an open set that misses the centre under the inversion in a unit circle is
open. -/
theorem isOpen_image_inversion {z₀ : ℂ} {S : Set ℂ} (hS : IsOpen S) (hz : z₀ ∉ S) :
    IsOpen (inversion z₀ '' S) := by
  have h : inversion z₀ '' S = {z₀}ᶜ ∩ inversion z₀ ⁻¹' S := by
    rw [image_inversion]
    ext w
    constructor
    · intro hw
      refine ⟨fun hw0 => hz ?_, hw⟩
      have hw' : inversion z₀ w ∈ S := hw
      rwa [show w = z₀ from hw0, inversion_self] at hw'
    · exact fun hw => hw.2
  rw [h]
  exact (continuousOn_inversion z₀).isOpen_inter_preimage isOpen_compl_singleton hS

/-- **The inversion centred inside a Jordan curve exchanges the two complementary domains.**
If `z₀` lies inside the Jordan curve `γ`, then the inside of the image of `γ` under the inversion
in the unit circle centred at `z₀` is the image of the outside of `γ`, together with the point
`z₀`. -/
theorem inside_inversion {γ : Circle → ℂ} (hγ : Continuous γ) (hinj : Function.Injective γ)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Jordan.inside (range γ)) :
    Jordan.inside (inversion z₀ '' range γ) =
      insert z₀ (inversion z₀ '' Jordan.outside (range γ)) := by
  have hinv := inversion_involutive z₀
  have hK : IsCompact (range γ) := isCompact_range hγ
  have hz₀J : z₀ ∉ range γ := hz₀.1
  have hin_open : IsOpen (Jordan.inside (range γ)) := Jordan.isOpen_inside hK.isClosed
  have hout_open : IsOpen (Jordan.outside (range γ)) := Jordan.isOpen_outside hK.isClosed
  have hz₀out : z₀ ∉ Jordan.outside (range γ) := fun h =>
    (Jordan.disjoint_inside_outside (range γ)).le_bot ⟨hz₀, h⟩
  -- the image curve is a Jordan curve
  have hγ' : Continuous fun ζ => inversion z₀ (γ ζ) :=
    (continuousOn_inversion z₀).comp_continuous hγ fun ζ hζ => hz₀J ⟨ζ, hζ⟩
  have hinj' : Function.Injective fun ζ => inversion z₀ (γ ζ) := hinv.injective.comp hinj
  have hrange : range (fun ζ => inversion z₀ (γ ζ)) = inversion z₀ '' range γ :=
    range_comp (inversion z₀) γ
  -- the two open pieces of the complement of the image curve
  set A : Set ℂ := insert z₀ (inversion z₀ '' Jordan.outside (range γ)) with hA
  set B : Set ℂ := inversion z₀ '' (Jordan.inside (range γ) \ {z₀}) with hB
  have hBopen : IsOpen B :=
    isOpen_image_inversion (hin_open.sdiff isClosed_singleton) fun h => h.2 rfl
  have hAopen : IsOpen A := by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall z₀
    have hRpos : 0 < max R 1 := lt_max_of_lt_right one_pos
    have hR' : range γ ⊆ closedBall z₀ (max R 1) :=
      hR.trans (closedBall_subset_closedBall (le_max_left R 1))
    have hball : ball z₀ (max R 1)⁻¹ ⊆ A := by
      intro w hw
      by_cases hw0 : w = z₀
      · exact hw0 ▸ mem_insert z₀ _
      · refine mem_insert_of_mem _ ⟨inversion z₀ w, ?_, hinv w⟩
        refine Jordan.compl_closedBall_subset_outside hR' ?_
        rw [mem_compl_iff, mem_closedBall, dist_eq_norm, norm_inversion_sub, not_le]
        rw [mem_ball, dist_eq_norm] at hw
        have hpos : 0 < ‖w - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hw0)
        rw [lt_inv_comm₀ hRpos hpos]
        exact hw
    have hAeq : A = inversion z₀ '' Jordan.outside (range γ) ∪ ball z₀ (max R 1)⁻¹ := by
      apply Subset.antisymm
      · rintro w (rfl | hw)
        · exact Or.inr (mem_ball_self (inv_pos.2 hRpos))
        · exact Or.inl hw
      · rintro w (hw | hw)
        · exact mem_insert_of_mem _ hw
        · exact hball hw
    rw [hAeq]
    exact (isOpen_image_inversion hout_open hz₀out).union isOpen_ball
  have hAB : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro w (rfl | ⟨x, hx, rfl⟩) ⟨y, hy, hxy⟩
    · have : y = w := by rw [← hinv y, hxy, inversion_self]
      exact hy.2 this
    · have : y = x := hinv.injective hxy
      exact (Jordan.disjoint_inside_outside (range γ)).le_bot ⟨this ▸ hy.1, hx⟩
  have hcompl : (inversion z₀ '' range γ)ᶜ = A ∪ B := by
    ext w
    rw [image_inversion, mem_compl_iff, mem_preimage]
    constructor
    · intro hw
      have hw' : inversion z₀ w ∈ Jordan.inside (range γ) ∪ Jordan.outside (range γ) := by
        rw [Jordan.inside_union_outside]
        exact hw
      rcases hw' with h | h
      · by_cases h0 : inversion z₀ w = z₀
        · refine Or.inl (Or.inl ?_)
          rw [← hinv w, h0, inversion_self]
        · exact Or.inr ⟨inversion z₀ w, ⟨h, h0⟩, hinv w⟩
      · exact Or.inl (Or.inr ⟨inversion z₀ w, h, hinv w⟩)
    · rintro ((rfl | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩)
      · rw [inversion_self]
        exact hz₀J
      · rw [hinv x]
        exact hx.1
      · rw [hinv x]
        exact hx.1.1
  have hAbdd : Bornology.IsBounded A := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hin_open z₀ hz₀
    refine (isBounded_closedBall (x := z₀) (r := r⁻¹)).subset ?_
    rintro w (rfl | ⟨x, hx, rfl⟩)
    · exact mem_closedBall_self (inv_pos.2 hr).le
    · rw [mem_closedBall, dist_eq_norm, norm_inversion_sub]
      have hxr : r ≤ ‖x - z₀‖ := by
        by_contra hlt
        rw [not_le] at hlt
        have hxin : x ∈ Jordan.inside (range γ) := hball (by rwa [mem_ball, dist_eq_norm])
        exact (Jordan.disjoint_inside_outside (range γ)).le_bot ⟨hxin, hx⟩
      exact inv_anti₀ hr hxr
  -- every point of `A` lies inside the image curve
  have hAin : A ⊆ Jordan.inside (inversion z₀ '' range γ) := by
    intro w hw
    have hwc : w ∈ (inversion z₀ '' range γ)ᶜ := by
      rw [hcompl]
      exact Or.inl hw
    refine ⟨hwc, hAbdd.subset ?_⟩
    refine IsPreconnected.subset_left_of_subset_union hAopen hBopen hAB ?_
      ⟨w, mem_connectedComponentIn hwc, hw⟩ isPreconnected_connectedComponentIn
    rw [← hcompl]
    exact connectedComponentIn_subset _ _
  apply Subset.antisymm
  · -- the inside of the image curve is connected and meets `A`
    have hconn : IsPreconnected (Jordan.inside (inversion z₀ '' range γ)) := by
      rw [← hrange]
      exact (Jordan.isConnected_inside_range hγ' hinj').isPreconnected
    refine IsPreconnected.subset_left_of_subset_union hAopen hBopen hAB ?_
      ⟨z₀, hAin (mem_insert z₀ _), mem_insert z₀ _⟩ hconn
    rw [← hcompl]
    exact Jordan.inside_subset_compl
  · exact hAin

/-- **The image of a smooth curve under an inversion is a smooth curve.**  If near `p` the set
`X` is a smooth regular curve of the plane and the centre `z₀` of the inversion is not `p`, then
near the image of `p` the image of `X` is a smooth regular curve.  The centre may lie on `X`: it
is fixed by `PlaneCurve.inversion z₀`. -/
theorem IsCurveAt.inversion {X : Set ℂ} {p z₀ : ℂ} (h : IsCurveAt X p) (hp : p ≠ z₀) :
    IsCurveAt (inversion z₀ '' X) (inversion z₀ p) := by
  have hinv := inversion_involutive z₀
  obtain ⟨U, f, hU, hpU, hf, hdf, hXU⟩ := h
  have hV : IsOpen ({z₀}ᶜ ∩ PlaneCurve.inversion z₀ ⁻¹' U) :=
    (continuousOn_inversion z₀).isOpen_inter_preimage isOpen_compl_singleton hU
  have hqV : PlaneCurve.inversion z₀ p ∈ {z₀}ᶜ ∩ PlaneCurve.inversion z₀ ⁻¹' U :=
    ⟨inversion_ne hp, by rw [mem_preimage, hinv p]; exact hpU⟩
  have hcomp : ContDiffOn ℝ ∞ (fun w => f (PlaneCurve.inversion z₀ w))
      ({z₀}ᶜ ∩ PlaneCurve.inversion z₀ ⁻¹' U) :=
    hf.comp ((contDiffOn_inversion z₀).mono inter_subset_left) fun w hw => hw.2
  refine ⟨{z₀}ᶜ ∩ PlaneCurve.inversion z₀ ⁻¹' U, fun w => f (PlaneCurve.inversion z₀ w), hV, hqV,
    hcomp, ?_, ?_⟩
  · -- the differential: `f` is the new function composed with the inversion
    intro h0
    apply hdf
    have hd1 : DifferentiableAt ℝ (fun w => f (PlaneCurve.inversion z₀ w))
        (PlaneCurve.inversion z₀ p) :=
      (hcomp.contDiffAt (hV.mem_nhds hqV)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (PlaneCurve.inversion z₀) p :=
      ((contDiffOn_inversion z₀).contDiffAt (isOpen_compl_singleton.mem_nhds hp)).differentiableAt
        (by simp)
    have hfeq : f = (fun w => f (PlaneCurve.inversion z₀ w)) ∘ PlaneCurve.inversion z₀ := by
      funext w
      simp only [Function.comp_apply]
      rw [hinv w]
    rw [hfeq, fderiv_comp p hd1 hd2, h0, ContinuousLinearMap.zero_comp]
  · ext w
    rw [image_inversion]
    constructor
    · rintro ⟨hwX, hw⟩
      have h1 : PlaneCurve.inversion z₀ w ∈ X ∩ U := ⟨hwX, hw.2⟩
      rw [hXU] at h1
      exact ⟨h1.1, hw⟩
    · rintro ⟨hw0, hw⟩
      have h1 : PlaneCurve.inversion z₀ w ∈ {z | f z = 0} ∩ U := ⟨hw0, hw.2⟩
      rw [← hXU] at h1
      exact ⟨h1.1, hw⟩

end PlaneCurve
