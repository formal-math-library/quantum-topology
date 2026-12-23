/-
A vertical arc of the cylinder over the flat three-torus run at a speed with a corner.
-/
import Canon.Lemmas.InstantonFloer.TorusArc

/-!
# Vertical arcs run at a speed with a corner

A vertical arc `t ↦ (t, x)` of the cylinder `[0, 1] × ℝ³ / ℤ³` can be run along any continuous
map `g` of the segment: `t ↦ (g t, x)`.  If the reparametrised arc is a smooth curve, then `g` is
differentiable inside the segment.  The piecewise linear map `kink`, which is the identity
outside `(1 / 3, 1 / 2)` and has slopes `3 / 2` and `1 / 2` on the two halves of that interval,
is a strictly increasing continuous map of the segment onto itself that is not differentiable at
`5 / 12`: the vertical arc run along it has the same points as the vertical arc, but is not a
smooth curve, and neither is its first half run at half speed.

* `InstantonFloer.TorusAxis.contMDiff_arc`: the vertical arc is a smooth curve.
* `InstantonFloer.TorusAxis.differentiableAt_of_contMDiff_arc`: smooth reparametrised arcs have
  differentiable speed.
* `InstantonFloer.TorusAxis.kink`, with `strictMono_kink`, `continuous_kink`, `kink_of_le`,
  `kink_of_ge`.
* `InstantonFloer.TorusAxis.not_contMDiff_arc_kink`,
  `InstantonFloer.TorusAxis.not_contMDiff_arc_kink_half`: the arcs that are not smooth.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Manifold.ProdOverHalfSpace

noncomputable section

namespace InstantonFloer.TorusAxis

open InstantonFloer.OrientedCylinder

/-- The vertical arc through `x` is a smooth curve of the cylinder. -/
theorem contMDiff_arc (x : FlatTorus 3) :
    ContMDiff (𝓡∂ 1) (𝓡∂ (3 + 1)) ∞
      (fun t : unitInterval => (arc x t : Space 3 (FlatTorus 3))) := by
  have h1 : ContMDiff (𝓡∂ 1) ((𝓡∂ 1).prod (𝓡 3)) ∞
      (fun t : Icc (0 : ℝ) 1 => ((t, x) : Icc (0 : ℝ) 1 × FlatTorus 3)) :=
    contMDiff_id.prodMk contMDiff_const
  exact (ProdOverHalfSpace.diffeomorph 3 (Icc (0 : ℝ) 1 × FlatTorus 3) ∞).contMDiff.comp h1

/-- The level of a point of the cylinder over the flat three-torus is a smooth function. -/
theorem contMDiff_level :
    ContMDiff (𝓡∂ (3 + 1)) 𝓘(ℝ) ∞
      (fun p : Space 3 (FlatTorus 3) => ((toProd p).1 : ℝ)) := by
  have h1 := (ProdOverHalfSpace.diffeomorph 3 (Icc (0 : ℝ) 1 × FlatTorus 3) ∞).symm.contMDiff
  exact contMDiff_subtypeVal_Icc.comp (contMDiff_fst.comp h1)

/-- If the vertical arc through `x` run along a map `g` of the segment is a smooth curve of the
cylinder, then `g`, read on the real line, is differentiable at the times strictly between `0`
and `1`. -/
theorem differentiableAt_of_contMDiff_arc {g : unitInterval → unitInterval} {x : FlatTorus 3}
    (h : ContMDiff (𝓡∂ 1) (𝓡∂ (3 + 1)) ∞
      (fun t : unitInterval => (arc x (g t) : Space 3 (FlatTorus 3))))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (fun s : ℝ => (g (projIcc (0 : ℝ) 1 zero_le_one s) : ℝ)) r := by
  have h1 : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (fun t : unitInterval => (g t : ℝ)) :=
    contMDiff_level.comp h
  have h2 : ContMDiffAt 𝓘(ℝ) (𝓡∂ 1) ∞ (projIcc (0 : ℝ) 1 zero_le_one) r :=
    (contMDiffOn_projIcc r (Ioo_subset_Icc_self hr)).contMDiffAt (Icc_mem_nhds hr.1 hr.2)
  have h3 : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞
      (fun s : ℝ => (g (projIcc (0 : ℝ) 1 zero_le_one s) : ℝ)) r :=
    h1.contMDiffAt.comp r h2
  exact (contMDiffAt_iff_contDiffAt.1 h3).differentiableAt (by simp)

/-! ### A speed with a corner -/

/-- The piecewise linear function that is the identity outside `(1 / 3, 1 / 2)` and has the
slope `3 / 2` on `[1 / 3, 5 / 12]` and the slope `1 / 2` on `[5 / 12, 1 / 2]`. -/
def kinkFun (r : ℝ) : ℝ :=
  max r (min (3 / 2 * r - 1 / 6) (r / 2 + 1 / 4))

/-- The function with a corner is the identity up to `1 / 3`. -/
theorem kinkFun_of_le {r : ℝ} (h : r ≤ 1 / 3) : kinkFun r = r :=
  max_eq_left ((min_le_left _ _).trans (by linarith))

/-- The function with a corner is the identity from `1 / 2` on. -/
theorem kinkFun_of_ge {r : ℝ} (h : 1 / 2 ≤ r) : kinkFun r = r :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

/-- The function with a corner has the slope `3 / 2` on `[1 / 3, 5 / 12]`. -/
theorem kinkFun_of_mem_left {r : ℝ} (h1 : 1 / 3 ≤ r) (h2 : r ≤ 5 / 12) :
    kinkFun r = 3 / 2 * r - 1 / 6 := by
  unfold kinkFun
  rw [min_eq_left (by linarith), max_eq_right (by linarith)]

/-- The function with a corner has the slope `1 / 2` on `[5 / 12, 1 / 2]`. -/
theorem kinkFun_of_mem_right {r : ℝ} (h1 : 5 / 12 ≤ r) (h2 : r ≤ 1 / 2) :
    kinkFun r = r / 2 + 1 / 4 := by
  unfold kinkFun
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

/-- The function with a corner is continuous. -/
theorem continuous_kinkFun : Continuous kinkFun := by
  unfold kinkFun
  fun_prop

/-- The function with a corner is strictly increasing. -/
theorem strictMono_kinkFun : StrictMono kinkFun := fun a b hab =>
  max_lt_max hab (min_lt_min (by linarith) (by linarith))

/-- The function with a corner is not differentiable at `5 / 12`: its slope is `3 / 2` before
and `1 / 2` after. -/
theorem not_differentiableAt_kinkFun : ¬ DifferentiableAt ℝ kinkFun (5 / 12) := by
  intro h
  have hd := h.hasDerivAt
  have h1 : HasDerivWithinAt kinkFun (3 / 2) (Icc (1 / 3) (5 / 12)) (5 / 12) := by
    have h3 : HasDerivAt (fun r : ℝ => 3 / 2 * r - 1 / 6) (3 / 2) (5 / 12) := by
      simpa using ((hasDerivAt_id (5 / 12 : ℝ)).const_mul (3 / 2 : ℝ)).sub_const (1 / 6)
    exact h3.hasDerivWithinAt.congr (fun r hr => kinkFun_of_mem_left hr.1 hr.2)
      (kinkFun_of_mem_left (by norm_num) le_rfl)
  have h2 : HasDerivWithinAt kinkFun (1 / 2) (Icc (5 / 12) (1 / 2)) (5 / 12) := by
    have h3 : HasDerivAt (fun r : ℝ => r / 2 + 1 / 4) (1 / 2) (5 / 12) := by
      simpa using ((hasDerivAt_id (5 / 12 : ℝ)).div_const 2).add_const (1 / 4)
    exact h3.hasDerivWithinAt.congr (fun r hr => kinkFun_of_mem_right hr.1 hr.2)
      (kinkFun_of_mem_right le_rfl (by norm_num))
  have e1 := (uniqueDiffOn_Icc (show (1 / 3 : ℝ) < 5 / 12 by norm_num) _
    (right_mem_Icc.2 (by norm_num))).eq_deriv _ hd.hasDerivWithinAt h1
  have e2 := (uniqueDiffOn_Icc (show (5 / 12 : ℝ) < 1 / 2 by norm_num) _
    (left_mem_Icc.2 (by norm_num))).eq_deriv _ hd.hasDerivWithinAt h2
  rw [e1] at e2
  norm_num at e2

/-- The map of the segment `[0, 1]` with a corner: the identity outside `(1 / 3, 1 / 2)`, with
the slope `3 / 2` on `[1 / 3, 5 / 12]` and the slope `1 / 2` on `[5 / 12, 1 / 2]`. -/
def kink (t : unitInterval) : unitInterval :=
  ⟨kinkFun t, t.2.1.trans (le_max_left _ _),
    max_le t.2.2 ((min_le_right _ _).trans (by linarith [t.2.2]))⟩

/-- The value of the map with a corner. -/
theorem coe_kink (t : unitInterval) : (kink t : ℝ) = kinkFun t :=
  rfl

/-- The map with a corner is continuous. -/
theorem continuous_kink : Continuous kink :=
  (continuous_kinkFun.comp continuous_subtype_val).subtype_mk _

/-- The map with a corner is strictly increasing. -/
theorem strictMono_kink : StrictMono kink := fun _ _ hab =>
  strictMono_kinkFun hab

/-- The map with a corner fixes the times up to `1 / 3`. -/
theorem kink_of_le {t : unitInterval} (h : (t : ℝ) ≤ 1 / 3) : kink t = t :=
  Subtype.ext (kinkFun_of_le h)

/-- The map with a corner fixes the times from `1 / 2` on. -/
theorem kink_of_ge {t : unitInterval} (h : 1 / 2 ≤ (t : ℝ)) : kink t = t :=
  Subtype.ext (kinkFun_of_ge h)

/-- The map with a corner fixes the time `0`. -/
theorem kink_zero : kink 0 = 0 :=
  kink_of_le (by norm_num)

/-- The map with a corner fixes the time `1`. -/
theorem kink_one : kink 1 = 1 :=
  kink_of_ge (by norm_num)

/-- The vertical arc through `x` run along the map with a corner is not a smooth curve of the
cylinder. -/
theorem not_contMDiff_arc_kink (x : FlatTorus 3) :
    ¬ ContMDiff (𝓡∂ 1) (𝓡∂ (3 + 1)) ∞
      (fun t : unitInterval => (arc x (kink t) : Space 3 (FlatTorus 3))) := by
  intro h
  have h1 := differentiableAt_of_contMDiff_arc h (r := 5 / 12) ⟨by norm_num, by norm_num⟩
  refine not_differentiableAt_kinkFun (h1.congr_of_eventuallyEq ?_)
  filter_upwards [Icc_mem_nhds (show (0 : ℝ) < 5 / 12 by norm_num)
    (show (5 / 12 : ℝ) < 1 by norm_num)] with s hs
  rw [projIcc_of_mem zero_le_one hs]
  rfl

/-- The first half of the vertical arc through `x` run along the map with a corner, itself run
at half speed, is not a smooth curve of the cylinder. -/
theorem not_contMDiff_arc_kink_half (x : FlatTorus 3) :
    ¬ ContMDiff (𝓡∂ 1) (𝓡∂ (3 + 1)) ∞ (fun s : unitInterval =>
      (arc x (kink (projIcc (0 : ℝ) 1 zero_le_one ((s : ℝ) / 2))) : Space 3 (FlatTorus 3))) := by
  intro h
  have h1 := differentiableAt_of_contMDiff_arc
    (g := fun s => kink (projIcc (0 : ℝ) 1 zero_le_one ((s : ℝ) / 2))) h (r := 5 / 6)
    ⟨by norm_num, by norm_num⟩
  have h2 : DifferentiableAt ℝ (fun s : ℝ => kinkFun (s / 2)) (5 / 6) := by
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds (show (0 : ℝ) < 5 / 6 by norm_num)
      (show (5 / 6 : ℝ) < 1 by norm_num)] with s hs
    rw [projIcc_of_mem zero_le_one hs,
      projIcc_of_mem zero_le_one ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    rfl
  have h3 : DifferentiableAt ℝ (fun u : ℝ => 2 * u) (5 / 12) := by fun_prop
  have h4 : DifferentiableAt ℝ (fun s : ℝ => kinkFun (s / 2)) (2 * (5 / 12)) := by
    convert h2 using 1
    norm_num
  have h5 : DifferentiableAt ℝ (fun u : ℝ => kinkFun (2 * u / 2)) (5 / 12) :=
    DifferentiableAt.comp (5 / 12 : ℝ) (g := fun s : ℝ => kinkFun (s / 2))
      (f := fun u : ℝ => 2 * u) h4 h3
  refine not_differentiableAt_kinkFun (h5.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u => ?_))
  change kinkFun u = kinkFun (2 * u / 2)
  rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]

end InstantonFloer.TorusAxis
