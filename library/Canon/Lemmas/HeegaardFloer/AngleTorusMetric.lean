/-
The flat Hermitian metric of the torus of two angles.
-/
import Canon.Lemmas.HeegaardFloer.AngleTorus
import Canon.Lemmas.HeegaardFloer.AngleTorusMetric.Basic
import Canon.Lemmas.RiemannSurface.AngleTorusSurface
import Canon.Geometry.Manifold.SymmetricProduct
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Tactic

/-!
# The flat Hermitian metric of the torus of two angles

The changes of charts of the torus of two angles are locally translations, so the real inner
product `Re (conj u * v)` of the plane, put on every tangent space in the chart at its point, is
a smooth Riemannian metric on the torus.  Multiplication by `i` is an isometry of it: it is the
metric of a Kähler form, the area form `dx ∧ dy` of the two angles.

## Main definitions and results

* `HeegaardFloer.AngleTorus.flatMetric`: the metric.
* `HeegaardFloer.AngleTorus.flatMetric_mul_I`: multiplication by `i` is an isometry of it.
-/

open scoped Manifold ContDiff Topology
open Bundle Filter Set

namespace HeegaardFloer

namespace AngleTorus

/-- The changes of coordinates of the tangent bundle of the torus of two angles are the
identity: the changes of charts are locally translations. -/
theorem coordChange_eq_id {x y z : AngleTorus} (hx : z ∈ (chartAt ℂ x).source)
    (hy : z ∈ (chartAt ℂ y).source) :
    (tangentBundleCore 𝓘(ℝ, ℂ) AngleTorus).coordChange (achart ℂ x) (achart ℂ y) z =
      ContinuousLinearMap.id ℝ ℂ := by
  rw [tangentBundleCore_coordChange]
  simp only [coe_achart, OpenPartialHomeomorph.extend, modelWithCornersSelf_coe, Set.range_id,
    fderivWithin_univ, modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl,
    OpenPartialHomeomorph.toFun_eq_coe]
  set w := chart x z with hw
  have hz : (chart x).symm w = z := (chart x).left_inv hx
  set s : ℂ := ((x.1 : ℂ).arg : ℂ) + ((x.2 : ℂ).arg : ℂ) * Complex.I with hs
  have hz' : proj (w + s) = z := by rw [← hz, chart_symm_eq_proj]
  obtain ⟨c, hc⟩ := eventually_chart_proj y (w + s) (by rw [hz']; exact hy)
  have hev : (fun u => chart y ((chart x).symm u)) =ᶠ[𝓝 w] fun u => u + (s + c) := by
    filter_upwards [(continuous_id.add continuous_const).continuousAt.eventually hc] with u hu
    rw [chart_symm_eq_proj]
    simp only [id, Pi.add_apply] at hu
    rw [hu, add_assoc]
  change fderiv ℝ (fun u => chart y ((chart x).symm u)) w = _
  rw [hev.fderiv_eq, fderiv_add_const]
  exact fderiv_fun_id

set_option backward.isDefEq.respectTransparency false in
/-- The flat metric `Re (conj u * v)` of the torus of two angles, in the chart at each point: a
smooth Riemannian metric. -/
noncomputable def flatMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun x : AngleTorus => TangentSpace 𝓘(ℝ, ℂ) x where
  inner _ := flatForm
  symm _ v w := by
    change flatForm v w = flatForm w v
    rw [flatForm_apply, flatForm_apply]
    ring
  pos _ v hv := by
    change 0 < flatForm v v
    rw [flatForm_apply]
    have h : v.re ≠ 0 ∨ v.im ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (Complex.ext h.1 h.2)
    rcases h with h | h
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg v.im]
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg v.re]
  isVonNBounded _ := by
    change Bornology.IsVonNBounded ℝ {v : ℂ | flatForm v v < 1}
    refine (NormedSpace.isVonNBounded_ball ℝ ℂ 1).subset fun v hv => ?_
    rw [Set.mem_ofPred_eq, flatForm_apply] at hv
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖v‖ ^ 2 < 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      exact hv
    by_contra h2
    push Not at h2
    nlinarith [norm_nonneg v]
  contMDiff := by
    intro x
    rw [contMDiffAt_section]
    refine (contMDiffAt_const (c := flatForm)).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)] with y hy
    ext v w
    have h : (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x).symmL ℝ y =
        ContinuousLinearMap.id ℝ ℂ := by
      rw [TangentBundle.symmL_trivializationAt_eq_core hy]
      exact coordChange_eq_id hy (mem_chart_source ℂ y)
    simp only [TangentSpace] at h
    have hy' : y ∈ (chartAt ℂ x).source ∩ (Trivial.trivialization AngleTorus ℝ).baseSet :=
      ⟨hy, Set.mem_univ _⟩
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, h, TangentSpace,
      Trivialization.linearMapAt_apply]
    exact congrArg (fun L : ℂ →L[ℝ] ℝ => L w) (if_pos hy')

/-- The formula of the flat metric of the torus. -/
theorem flatMetric_inner (x : AngleTorus) (u v : ℂ) :
    flatMetric.inner x u v = u.re * v.re + u.im * v.im :=
  flatForm_apply u v

/-- Multiplication by `i` is an isometry of the flat metric of the torus: it is the metric of a
Kähler form. -/
theorem flatMetric_mul_I (x : AngleTorus) (u v : ℂ) :
    flatMetric.inner x (Complex.I * u) (Complex.I * v) = flatMetric.inner x u v := by
  rw [flatMetric_inner, flatMetric_inner]
  simp
  ring

end AngleTorus

end HeegaardFloer
