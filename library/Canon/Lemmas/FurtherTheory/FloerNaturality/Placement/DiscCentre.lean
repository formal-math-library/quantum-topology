/-
Holomorphic charts onto one disc with another centre.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Lemmas.Complex.DiscMoebiusMap
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Moving the centre of a holomorphic disc

A Möbius map of the unit disc moves its centre to any other point and is a chart of a neighbourhood
of the closed disc.  So every point inside a holomorphic disc of a Riemann surface is the centre of
this disc in another holomorphic chart.

## Main results

* `FurtherTheory.FloerNaturality.Placement.exists_chart_centre`
-/

noncomputable section

open Set Metric Complex
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherTheory.FloerNaturality.Placement

/-- A Möbius transformation with centre `a` undoes the one with centre `-a` wherever both are
defined. -/
theorem discMoebius_neg_apply {a w : ℂ} (ha : ‖a‖ < 1) (hw : 1 + conj a * w ≠ 0) :
    1 + conj (-a) * discMoebius a 1 w ≠ 0 ∧ discMoebius (-a) 1 (discMoebius a 1 w) = w := by
  have haa : 1 - conj a * a ≠ 0 := one_sub_conj_mul_ne_zero ha ha.le
  have hm : discMoebius a 1 w * (1 + conj a * w) = w + a := by
    rw [discMoebius, one_mul, mul_one, div_mul_cancel₀ _ hw]
  have h2 : 1 + conj (-a) * discMoebius a 1 w = (1 - conj a * a) / (1 + conj a * w) := by
    rw [eq_div_iff hw, add_mul, map_neg, mul_assoc, hm]
    ring
  have h3 : discMoebius a 1 w + -a = w * (1 - conj a * a) / (1 + conj a * w) := by
    rw [eq_div_iff hw, add_mul, hm]
    ring
  refine ⟨h2 ▸ div_ne_zero haa hw, ?_⟩
  rw [discMoebius, one_mul, mul_one, h2, h3, div_div_div_cancel_right₀ hw,
    mul_div_cancel_right₀ _ haa]

/-- The Möbius transformation which moves the centre of the unit disc to `a`, on its domain. -/
def discShift (a : ℂ) (ha : ‖a‖ < 1) : OpenPartialHomeomorph ℂ ℂ where
  toFun := discMoebius a 1
  invFun := discMoebius (-a) 1
  source := {w | 1 + conj a * w ≠ 0}
  target := {w | 1 + conj (-a) * w ≠ 0}
  map_source' _ hw := (discMoebius_neg_apply ha hw).1
  map_target' w hw := by
    have h := (discMoebius_neg_apply (a := -a) (by rwa [norm_neg]) hw).1
    rwa [neg_neg] at h
  left_inv' _ hw := (discMoebius_neg_apply ha hw).2
  right_inv' w hw := by
    have h := (discMoebius_neg_apply (a := -a) (by rwa [norm_neg]) hw).2
    rwa [neg_neg] at h
  open_source := isOpen_ne_fun (by fun_prop) continuous_const
  open_target := isOpen_ne_fun (by fun_prop) continuous_const
  continuousOn_toFun := ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw => by simpa using hw
  continuousOn_invFun := ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw => by simpa using hw

/-- A Möbius transformation of the disc is analytic where it is defined. -/
theorem contDiffOn_discMoebius (a : ℂ) :
    ContDiffOn ℂ ω (discMoebius a 1) {w | 1 + conj a * w ≠ 0} :=
  ContDiffOn.div (by fun_prop) (by fun_prop) fun w hw => by simpa using hw

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **Any point inside a holomorphic disc is its centre** in some holomorphic chart. -/
theorem exists_chart_centre {z : OpenPartialHomeomorph S ℂ}
    (hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hz : closedBall (0 : ℂ) 1 ⊆ z.target) {a : ℂ}
    (ha : ‖a‖ < 1) :
    ∃ z' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, closedBall (0 : ℂ) 1 ⊆ z'.target ∧
      z'.symm 0 = z.symm a ∧ z'.symm '' closedBall 0 1 = z.symm '' closedBall 0 1 ∧
        z'.symm '' ball 0 1 = z.symm '' ball 0 1 := by
  set z' := z ≫ₕ (discShift a ha).symm
  have hsymm : ∀ v, z'.symm v = z.symm (discMoebius a 1 v) := fun v => rfl
  have hbij := bijOn_discMoebius_closedBall ha norm_one
  have hfun : (z'.symm : ℂ → S) = z.symm ∘ discMoebius a 1 := funext hsymm
  refine ⟨z', z'.mem_maximalAtlas_of_contMDiffOn ?_ ?_, fun v hv => ⟨?_, hz (hbij.mapsTo hv)⟩, ?_,
    ?_, ?_⟩
  · exact (contDiffOn_discMoebius (-a)).contMDiffOn.comp
      ((contMDiffOn_of_mem_maximalAtlas hzm).mono inter_subset_left) fun x hx => hx.2
  · exact (contMDiffOn_symm_of_mem_maximalAtlas hzm).comp
      ((contDiffOn_discMoebius a).contMDiffOn.mono inter_subset_left) fun v hv => hv.2
  · have h := one_add_conj_mul_mul_ne_zero_of_le ha norm_one (mem_closedBall_zero_iff.1 hv)
    rwa [mul_one] at h
  · rw [hsymm]
    simp [discMoebius]
  · rw [hfun, image_comp, hbij.image_eq]
  · rw [hfun, image_comp, (bijOn_discMoebius_ball ha norm_one).image_eq]

end FurtherTheory.FloerNaturality.Placement

end
