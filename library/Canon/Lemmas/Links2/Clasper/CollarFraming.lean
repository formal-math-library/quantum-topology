/-
The turning of a collar of a circle whose outer end can be contracted off the circle.
-/
import Canon.Lemmas.Clasper.CoreWinding
import Canon.Lemmas.Clasper.TwistedYLeaf
import Canon.Lemmas.Links2.CircleMapDegree

/-!
# The turning of a collar

Let `e` be an open embedding of `ℝ × ℂ` in a space.  A collar of the image of the unit circle that
leaves the point of parameter `z` in the direction `u z`, turned from the outward direction of the
plane to the downward direction, turns about the circle as often as the degree of `u` says.

## Main result

* `Clasper.mapDegree_eq_zero_of_contraction`: if a parallel of the circle on the collar can be
  contracted in the complement of the circle, then the collar does not turn about the circle.
-/

open Set Topology

noncomputable section

namespace Clasper

variable {M : Type*} [TopologicalSpace M]

/-- The winding function of the image of the unit circle under the embedding `e`. -/
private def frameWinding (e : ℝ × ℂ → M) : M → Circle :=
  Function.extend e (fun p => wedgeCollapse ⟨‖p.2‖ - 1, p.1⟩) fun _ => 1

private theorem continuousAt_frameWinding [T2Space M] {e : ℝ × ℂ → M} (he : IsOpenEmbedding e)
    {x : M} (hx : ∀ z : Circle, x ≠ e (0, z)) : ContinuousAt (frameWinding e) x := by
  have hval (p : ℝ × ℂ) : frameWinding e (e p) = wedgeCollapse ⟨‖p.2‖ - 1, p.1⟩ :=
    he.injective.extend_apply _ _ p
  by_cases h : x ∈ range e
  · obtain ⟨p, rfl⟩ := h
    refine (he.continuousAt_iff (g := frameWinding e)).1 ?_
    have h1 : frameWinding e ∘ e = wedgeCollapse ∘ fun p => (⟨‖p.2‖ - 1, p.1⟩ : ℂ) := funext hval
    have h2 : Continuous fun p : ℝ × ℂ => (⟨‖p.2‖ - 1, p.1⟩ : ℂ) := by
      have h3 : (fun p : ℝ × ℂ => (⟨‖p.2‖ - 1, p.1⟩ : ℂ)) =
          fun p => ((‖p.2‖ - 1 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I :=
        funext fun p => Complex.mk_eq_add_mul_I _ _
      rw [h3]
      fun_prop
    rw [h1]
    refine ContinuousAt.comp (continuousOn_wedgeCollapse.continuousAt
      (isOpen_ne.mem_nhds fun h0 => ?_)) h2.continuousAt
    have h3 : ‖p.2‖ = 1 := sub_eq_zero.1 (congrArg Complex.re h0)
    exact hx ⟨p.2, mem_sphere_zero_iff_norm.2 h3⟩
      (congrArg e (Prod.ext (congrArg Complex.im h0) rfl))
  · have hK : IsClosed (e '' (Icc (-(1 / 8)) (1 / 8) ×ˢ Metric.closedBall 0 1)) :=
      ((isCompact_Icc.prod (isCompact_closedBall _ _)).image he.continuous).isClosed
    refine continuousAt_const.congr (f := fun _ => (1 : Circle)) ?_
    filter_upwards [hK.isOpen_compl.mem_nhds fun ⟨p, _, hp⟩ => h ⟨p, hp⟩] with y hy
    by_cases hr : y ∈ range e
    · obtain ⟨p, rfl⟩ := hr
      rw [hval, wedgeCollapse_eq_one]
      rintro ⟨h3, h4⟩
      have h5 : 8 * |p.1| < 1 := h4.trans_le (min_le_left _ _)
      have h6 : ‖p.2‖ - 1 < 0 := h3
      exact hy ⟨p, ⟨abs_le.1 (by linarith), mem_closedBall_zero_iff.2 (by linarith)⟩, rfl⟩
    · exact (Function.extend_apply' (fun p : ℝ × ℂ => wedgeCollapse ⟨‖p.2‖ - 1, p.1⟩)
        (fun _ => 1) y hr).symm

/-- If the end of a collar of the unit circle can be contracted off the circle, then the collar does
not turn about the circle. -/
theorem mapDegree_eq_zero_of_contraction [T2Space M] {e : ℝ × ℂ → M} (he : IsOpenEmbedding e)
    (u : C(Circle, Circle)) {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1 / 20) {F : unitInterval × Circle → M}
    (hF : Continuous F)
    (hF0 : ∀ z : Circle, F (0, z) =
      e (-(s * (u z : ℂ).im), (1 + s * (u z : ℂ).re : ℝ) * (z : ℂ)))
    (hF1 : ∀ z z', F (1, z) = F (1, z')) (hc : ∀ x, x.1 ≠ 0 → ∀ z : Circle, F x ≠ e (0, z)) :
    Circle.mapDegree u = 0 := by
  have hnorm (z : Circle) :
      ‖((1 + s * (u z : ℂ).re : ℝ) : ℂ) * (z : ℂ)‖ - 1 = s * (u z : ℂ).re := by
    have hu := Complex.abs_re_le_norm (u z : ℂ)
    rw [Circle.norm_coe, abs_le] at hu
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]
    ring
  replace hc : ∀ x (z : Circle), F x ≠ e (0, z) := by
    rintro ⟨t, z⟩ z' h
    by_cases ht : t = 0
    · rw [ht, hF0] at h
      obtain ⟨h2, h3⟩ := Prod.ext_iff.1 (he.injective h)
      have h4 := hnorm z
      rw [show ((1 + s * (u z : ℂ).re : ℝ) : ℂ) * (z : ℂ) = z' from h3, Circle.norm_coe,
        sub_self] at h4
      have h5 := re_sq_add_im_sq (Circle.norm_coe (u z))
      have h6 : s * (u z : ℂ).im = 0 := neg_eq_zero.1 h2
      rw [(mul_eq_zero.1 h4.symm).resolve_left h0.ne', (mul_eq_zero.1 h6).resolve_left h0.ne'] at h5
      norm_num at h5
    · exact hc _ ht z' h
  have hW : Continuous fun x => frameWinding e (F x) :=
    continuous_iff_continuousAt.2 fun x =>
      (continuousAt_frameWinding he (hc x)).comp hF.continuousAt
  let g : C(Circle, Circle) := ⟨fun z => frameWinding e (F (0, z)),
    hW.comp (continuous_const.prodMk continuous_id)⟩
  have hg : Circle.degree g = 0 := by
    rw [← Circle.degree_const (frameWinding e (F (1, 1)))]
    exact Circle.degree_eq_of_homotopic ⟨{
      toFun := fun x => frameWinding e (F x)
      continuous_toFun := hW
      map_zero_left := fun _ => rfl
      map_one_left := fun z => congrArg (frameWinding e) (hF1 z 1) }⟩
  have hgu : ∀ z, g z ≠ -u z := by
    intro z
    have h2 : g z = coreWinding (stdTube (0, ((20 * s : ℝ) : ℂ) * u z)) := by
      have hu := Complex.abs_re_le_norm (u z : ℂ)
      rw [Circle.norm_coe, abs_le] at hu
      show frameWinding e (F (0, z)) = wedgeCollapse (coreLevel _)
      rw [hF0, frameWinding, he.injective.extend_apply, hnorm]
      congr 1
      refine Complex.ext ?_ ?_
      · rw [coreLevel_stdTube_re, Complex.re_ofReal_mul]
        · show s * (u z : ℂ).re = _
          ring
        · rw [Complex.re_ofReal_mul]
          nlinarith
      · rw [coreLevel_stdTube_zero_im, Complex.im_ofReal_mul]
        show -(s * (u z : ℂ).im) = _
        ring
    rw [h2]
    exact coreWinding_stdTube_zero_ne_neg (by linarith) (by linarith) _
  have h2 := Circle.degree_zpow_mul_zpow g u 1 (-1)
  rw [Circle.degree_eq_zero_of_forall_ne_neg_one, hg] at h2
  · rw [Published2.CircleDegree.mapDegree_eq_degree]
    omega
  · intro z hz
    apply hgu z
    simp only [ContinuousMap.coe_mk, zpow_one, zpow_neg] at hz
    rw [mul_inv_eq_iff_eq_mul] at hz
    rw [hz, neg_one_mul]

end Clasper
