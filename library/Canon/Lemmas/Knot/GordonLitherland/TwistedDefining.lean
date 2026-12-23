/-
A defining field of a surface with edge that is twisted by the normal line.
-/
import Canon.Lemmas.Knot.GordonLitherland.EdgeChart
import Canon.Lemmas.Manifold.AdaptedChart
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Twisted defining fields of surfaces with edge

A one-sided surface is not the zero set of a function with nowhere zero differential, but it is
the zero set of such a function up to sign.  Equations of the surface in finitely many charts,
each paired with its unit gradient, are added with the signs that make the unit gradients agree:
the result is a vector field `h` near the surface that is locally a defining function `g` times a
unit field.  A depth function `f` cuts the surface out of the zero set of `h` by `0 ≤ f`.

## Main results

* `Knot.EdgeParam.eventually_mem_of_eq_zero`: near a point of the surface, the surface is cut out
  by an equation and, at the edge, by a depth function.
* `Knot.exists_twistedDefining`: the field `h` with its local forms.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Filter

noncomputable section

namespace Knot

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace EdgeParam

variable {F C : Set E3} (c : EdgeParam F C)

/-- The chart of a half-plane parametrisation is smooth. -/
theorem contDiffOn_chart : ContDiffOn ℝ ∞ c.chart c.chart.source := by
  have h := contMDiffOn_of_mem_maximalAtlas c.mem_atlas
  rwa [contMDiffOn_iff_contDiffOn] at h

/-- A point of the chart whose image is in the half-plane is a point of the surface. -/
theorem symm_mem_surface {z : E3} (hz : z ∈ c.chart.target) (h0 : z 0 = 0) (h1 : 0 ≤ z 1) :
    c.chart.symm z ∈ F := by
  have h : z ∈ c.chart '' (c.chart.source ∩ F) := by
    rw [c.image_surface]
    exact ⟨hz, h0, h1⟩
  obtain ⟨x, ⟨hx, hxF⟩, rfl⟩ := h
  rwa [c.chart.left_inv hx]

/-- A point of the chart whose image is on the edge of the half-plane is a point of the edge. -/
theorem symm_mem_edge {z : E3} (hz : z ∈ c.chart.target) (h0 : z 0 = 0) (h1 : z 1 = 0) :
    c.chart.symm z ∈ C := by
  have h : z ∈ c.chart '' (c.chart.source ∩ C) := by
    rw [c.image_edge]
    exact ⟨hz, h0, h1⟩
  obtain ⟨x, ⟨hx, hxC⟩, rfl⟩ := h
  rwa [c.chart.left_inv hx]

/-- A point of the surface is on the edge if and only if its middle coordinate vanishes. -/
theorem mem_edge_iff {x : E3} (hx : x ∈ c.chart.source) (hxF : x ∈ F) :
    x ∈ C ↔ c.chart x 1 = 0 := by
  refine ⟨fun h => (chart_mem_of_mem c.image_edge hx h).2, fun h => ?_⟩
  simpa [c.chart.left_inv hx] using
    c.symm_mem_edge (c.chart.map_source hx) (c.chart_flat hx hxF).1 h

/-- The strict derivative of a function read in the chart. -/
theorem hasStrictFDerivAt_comp_symm {f : E3 → ℝ} {p : E3} (hp : p ∈ c.chart.source)
    (hf : ContDiffAt ℝ ∞ f p) :
    HasStrictFDerivAt (f ∘ c.chart.symm)
      ((fderiv ℝ f p).comp (fderiv ℝ c.chart.symm (c.chart p))) (c.chart p) := by
  have hs : ContDiffAt ℝ ∞ c.chart.symm (c.chart p) := by
    have h := contMDiffOn_symm_of_mem_maximalAtlas c.mem_atlas
    rw [contMDiffOn_iff_contDiffOn] at h
    exact h.contDiffAt (c.chart.open_target.mem_nhds (c.chart.map_source hp))
  have hf' : HasStrictFDerivAt f (fderiv ℝ f p) (c.chart.symm (c.chart p)) := by
    rw [c.chart.left_inv hp]
    exact hf.hasStrictFDerivAt (by simp)
  exact hf'.comp (c.chart p) (hs.hasStrictFDerivAt (by simp))

/-- A function that vanishes on the surface has derivative zero along the chart's plane. -/
theorem fderiv_eq_zero_of_forall_mem {g : E3 → ℝ} {p v : E3} (hp : p ∈ c.chart.source)
    (hpF : p ∈ F) (hg : ContDiffAt ℝ ∞ g p) (hg0 : ∀ᶠ x in 𝓝 p, x ∈ F → g x = 0)
    (hv : v 0 = 0) : fderiv ℝ g p (fderiv ℝ c.chart.symm (c.chart p) v) = 0 := by
  obtain ⟨s, hs, hs1⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 ≤ s * v 1 := by
    rcases le_total 0 (v 1) with h | h
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
    · exact ⟨-1, Or.inr rfl, by linarith⟩
  set D := (fderiv ℝ g p).comp (fderiv ℝ c.chart.symm (c.chart p))
  have hd : HasDerivAt (fun t : ℝ => g (c.chart.symm (c.chart p + t • s • v))) (D (s • v)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => c.chart p + t • s • v) (s • v) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (s • v)).const_add (c.chart p)
    exact (c.hasStrictFDerivAt_comp_symm hp hg).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1
      (by simp)
  have hflat := c.chart_flat hp hpF
  have hev : ∀ᶠ t in 𝓝[≥] (0 : ℝ), g (c.chart.symm (c.chart p + t • s • v)) = 0 := by
    have hl : Tendsto (fun t : ℝ => c.chart p + t • s • v) (𝓝[≥] 0) (𝓝 (c.chart p)) :=
      ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 _
        (by simp)).mono_left nhdsWithin_le_nhds
    have hl' := ((c.chart.continuousAt_symm (c.chart.map_source hp)).tendsto.comp hl)
    rw [c.chart.left_inv hp] at hl'
    filter_upwards [hl'.eventually hg0, hl.eventually (c.chart.open_target.mem_nhds
      (c.chart.map_source hp)), self_mem_nhdsWithin] with t ht htt ht0
    refine ht (c.symm_mem_surface htt ?_ ?_)
    · simp [hflat.1, hv]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have := mul_nonneg (mem_Ici.1 ht0) hs1
      linarith [hflat.2]
  have h0 : HasDerivWithinAt (fun t : ℝ => g (c.chart.symm (c.chart p + t • s • v))) 0 (Ici 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ)).congr_of_eventuallyEq hev
      (by simpa [c.chart.left_inv hp] using (mem_of_mem_nhds hg0) hpF)
  have he : D (s • v) = 0 :=
    (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hd.hasDerivWithinAt h0
  rw [map_smul, smul_eq_zero] at he
  refine he.resolve_left ?_
  rcases hs with rfl | rfl <;> norm_num

/-- **The surface is cut out by an equation and an inequality.**  Near a point of the surface
where a function `g` that vanishes on the surface has nonzero differential, a zero of `g` is a
point of the surface, provided that, at a point of the edge, it has nonnegative depth. -/
theorem eventually_mem_of_eq_zero {g f : E3 → ℝ} {p : E3} (hp : p ∈ c.chart.source) (hpF : p ∈ F)
    (hg : ContDiffAt ℝ ∞ g p) (hg0 : ∀ᶠ x in 𝓝 p, x ∈ F → g x = 0) (hdg : fderiv ℝ g p ≠ 0)
    (hf : ContDiffAt ℝ ∞ f p) (hf0 : ∀ x ∈ C, f x = 0)
    (hdf : p ∈ C → 0 < fderiv ℝ f p
      (fderiv ℝ c.chart.symm (c.chart p) (EuclideanSpace.single 1 1))) :
    ∀ᶠ x in 𝓝 p, g x = 0 → (p ∈ C → 0 ≤ f x) → x ∈ F := by
  set z₀ := c.chart p
  set S := fderiv ℝ c.chart.symm z₀
  set Dg := (fderiv ℝ g p).comp S with hDg
  set Df := (fderiv ℝ f p).comp S with hDf
  have hplane : ∀ v : E3, v 0 = 0 → Dg v = 0 := fun v hv =>
    c.fderiv_eq_zero_of_forall_mem hp hpF hg hg0 hv
  have hsplit : ∀ v : E3, v = v 0 • EuclideanSpace.single 0 1 +
      v 1 • EuclideanSpace.single 1 1 + v 2 • EuclideanSpace.single 2 1 := fun v => by
    ext k
    fin_cases k <;> simp
  set α := Dg (EuclideanSpace.single 0 1) with hαdef
  have hDgv : ∀ v : E3, Dg v = v 0 * α := fun v => by
    conv_lhs => rw [hsplit v]
    simp only [map_add, map_smul, smul_eq_mul]
    rw [hplane (EuclideanSpace.single 1 1) (by simp), hplane (EuclideanSpace.single 2 1) (by simp)]
    simp [hαdef]
  have hα : α ≠ 0 := fun h => hdg <| ContinuousLinearMap.ext fun w => by
    have := hDgv (fderiv ℝ c.chart p w)
    rw [h, mul_zero, hDg, ContinuousLinearMap.comp_apply] at this
    simpa [S, z₀, fderiv_chart_symm_comp c.mem_atlas hp] using this
  have hαpos : 0 < |α| := abs_pos.2 hα
  set a := Df (EuclideanSpace.single 0 1) with hadef
  set b := Df (EuclideanSpace.single 1 1) with hbdef
  have hDfv : ∀ v : E3, v 2 = 0 → Df v = v 0 * a + v 1 * b := fun v hv => by
    conv_lhs => rw [hsplit v]
    simp [hv, hadef, hbdef]
  -- a small enough error
  obtain ⟨ε, hε, hεα, hεb⟩ : ∃ ε, 0 < ε ∧ ε * 2 ≤ |α| ∧
      (p ∈ C → (|a| + ε) * (2 * ε) + ε * |α| < b * |α|) := by
    have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * 2 ≤ |α| ∧
        (p ∈ C → (|a| + ε) * (2 * ε) + ε * |α| < b * |α|) := by
      have h1 : Tendsto (fun ε : ℝ => ε * 2) (𝓝[>] 0) (𝓝 0) :=
        ((continuous_id.mul continuous_const).tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
      refine (h1.eventually (eventually_le_nhds hαpos)).and ?_
      by_cases hC : p ∈ C
      · have hb : 0 < b := hdf hC
        have h2 : Tendsto (fun ε : ℝ => (|a| + ε) * (2 * ε) + ε * |α|) (𝓝[>] 0) (𝓝 0) :=
          ((by fun_prop : Continuous fun ε : ℝ => (|a| + ε) * (2 * ε) + ε * |α|).tendsto' 0 _
            (by simp)).mono_left nhdsWithin_le_nhds
        exact (h2.eventually (eventually_lt_nhds (mul_pos hb hαpos))).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => absurd h hC
    obtain ⟨ε, hε, hε'⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and h).exists
    exact ⟨ε, hε, hε'⟩
  have hG : ∀ᶠ q : E3 × E3 in 𝓝 (z₀, z₀),
      ‖(g ∘ c.chart.symm) q.1 - (g ∘ c.chart.symm) q.2 - Dg (q.1 - q.2)‖ ≤ ε * ‖q.1 - q.2‖ :=
    (c.hasStrictFDerivAt_comp_symm hp hg).isLittleO.def hε
  have hF' : ∀ᶠ q : E3 × E3 in 𝓝 (z₀, z₀),
      ‖(f ∘ c.chart.symm) q.1 - (f ∘ c.chart.symm) q.2 - Df (q.1 - q.2)‖ ≤ ε * ‖q.1 - q.2‖ :=
    (c.hasStrictFDerivAt_comp_symm hp hf).isLittleO.def hε
  have hflat := c.chart_flat hp hpF
  set P₁ : E3 → E3 := fun z => z - z 0 • EuclideanSpace.single 0 1 with hP₁
  set P₂ : E3 → E3 := fun z => z 2 • EuclideanSpace.single 2 1 with hP₂
  have hP₁c : Tendsto P₁ (𝓝 z₀) (𝓝 z₀) :=
    (continuous_id.sub (((EuclideanSpace.proj (0 : Fin 3)).continuous).smul
      continuous_const)).tendsto' z₀ z₀ (by simp [z₀, hflat.1])
  have hg0' : ∀ᶠ z in 𝓝 z₀, c.chart.symm z ∈ F → g (c.chart.symm z) = 0 := by
    have h := (c.chart.continuousAt_symm (c.chart.map_source hp)).tendsto
    rw [c.chart.left_inv hp] at h
    exact h.eventually hg0
  have htgt : ∀ᶠ z in 𝓝 z₀, z ∈ c.chart.target :=
    c.chart.open_target.mem_nhds (c.chart.map_source hp)
  have key : ∀ᶠ z in 𝓝 z₀, g (c.chart.symm z) = 0 → 0 ≤ z 1 → z 0 = 0 := by
    filter_upwards [(tendsto_id.prodMk_nhds hP₁c).eventually hG, hP₁c.eventually htgt,
      hP₁c.eventually hg0'] with z hz hzt hz0 hgz h1
    have hmem : c.chart.symm (P₁ z) ∈ F := c.symm_mem_surface hzt (by simp [hP₁])
      (by simp [hP₁, h1])
    have hsub : z - P₁ z = z 0 • EuclideanSpace.single 0 1 := by simp [hP₁]
    simp only [id, Function.comp_apply, hgz, hz0 hmem, sub_zero, zero_sub, norm_neg, hsub,
      hDgv, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, norm_smul,
      PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, if_true, abs_mul] at hz
    by_contra h
    have := le_of_mul_le_mul_left (by linarith : |z 0| * |α| ≤ |z 0| * ε) (abs_pos.2 h)
    linarith
  suffices h : ∀ᶠ z in 𝓝 z₀, g (c.chart.symm z) = 0 → (p ∈ C → 0 ≤ f (c.chart.symm z)) →
      c.chart.symm z ∈ F by
    filter_upwards [(c.chart.continuousAt hp).tendsto.eventually h,
      c.chart.open_source.mem_nhds hp] with x hx hxs
    simpa [c.chart.left_inv hxs] using hx
  by_cases hC : p ∈ C
  · have hP₂c : Tendsto P₂ (𝓝 z₀) (𝓝 z₀) := by
      refine (((EuclideanSpace.proj (2 : Fin 3)).continuous).smul
        continuous_const).tendsto' z₀ z₀ ?_
      ext k
      fin_cases k <;> simp [z₀, hflat.1, (c.mem_edge_iff hp hpF).1 hC]
    filter_upwards [key, htgt, (tendsto_id.prodMk_nhds hP₂c).eventually hG,
      (tendsto_id.prodMk_nhds hP₂c).eventually hF', hP₂c.eventually htgt,
      hP₂c.eventually hg0'] with z hkey hzt hz hzf hzt₂ hz0 hgz hfz
    suffices h1 : 0 ≤ z 1 from c.symm_mem_surface hzt (hkey hgz h1) h1
    by_contra h1
    have hmem : c.chart.symm (P₂ z) ∈ C := c.symm_mem_edge hzt₂ (by simp [hP₂]) (by simp [hP₂])
    have hmemF : c.chart.symm (P₂ z) ∈ F :=
      c.symm_mem_surface hzt₂ (by simp [hP₂]) (by simp [hP₂])
    have hd2 : (z - P₂ z) 2 = 0 := by simp [hP₂]
    have hnorm : ‖z - P₂ z‖ ≤ |z 0| + |z 1| := by
      have he : z - P₂ z = z 0 • EuclideanSpace.single 0 1 + z 1 • EuclideanSpace.single 1 1 := by
        ext k
        fin_cases k <;> simp [hP₂]
      rw [he]
      refine (norm_add_le _ _).trans ?_
      simp [norm_smul]
    simp only [id, Function.comp_apply, hgz, hz0 hmemF, sub_zero, zero_sub, norm_neg, hDgv,
      Real.norm_eq_abs, abs_mul] at hz
    simp only [id, Function.comp_apply, hf0 _ hmem, sub_zero, hDfv _ hd2, Real.norm_eq_abs]
      at hzf
    have e0 : (z - P₂ z) 0 = z 0 := by simp [hP₂]
    have e1 : (z - P₂ z) 1 = z 1 := by simp [hP₂]
    rw [e0] at hz
    rw [e0, e1] at hzf
    have hz1 : z 1 < 0 := not_le.1 h1
    have hab : z 0 * a ≤ |z 0| * |a| := (le_abs_self _).trans_eq (abs_mul _ _)
    have h2 : |z 0| * |α| ≤ 2 * ε * -z 1 := by
      rw [abs_of_neg hz1] at hnorm
      nlinarith [mul_le_mul_of_nonneg_left hnorm hε.le, abs_nonneg (z 0)]
    have h3 := hfz hC
    have h4 : 0 ≤ |z 0| * |a| + z 1 * b + ε * (|z 0| + -z 1) := by
      rw [abs_of_neg hz1] at hnorm
      linarith [(abs_le.1 hzf).2, mul_le_mul_of_nonneg_left hnorm hε.le]
    nlinarith [hεb hC, mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ |a| + ε),
      mul_le_mul_of_nonneg_left h4 hαpos.le]
  · have hpos : 0 < z₀ 1 :=
      lt_of_le_of_ne hflat.2 fun h => hC ((c.mem_edge_iff hp hpF).2 h.symm)
    filter_upwards [key, htgt, (EuclideanSpace.proj (1 : Fin 3)).continuous.tendsto z₀
      |>.eventually (lt_mem_nhds hpos)] with z hkey hzt h1 hgz _
    exact c.symm_mem_surface hzt (hkey hgz (le_of_lt h1)) (le_of_lt h1)

end EdgeParam

namespace EdgeParam

variable {F C : Set E3} (c : EdgeParam F C)

/-- The differential of the equation of the surface in a chart is not zero. -/
theorem fderiv_chart_zero_ne_zero {x : E3} (hx : x ∈ c.chart.source) :
    fderiv ℝ (fun y => c.chart y 0) x ≠ 0 := by
  intro h
  have hd : fderiv ℝ (fun y => c.chart y 0) x =
      (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).comp (fderiv ℝ c.chart x) :=
    ((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.comp x
      (differentiableAt_chart c.mem_atlas hx).hasFDerivAt).fderiv
  have := congrArg (fun D : E3 →L[ℝ] ℝ =>
    D (fderiv ℝ c.chart.symm (c.chart x) (EuclideanSpace.single 0 1))) h
  rw [hd] at this
  simp [fderiv_chart_comp_symm c.mem_atlas hx] at this

/-- The equation of the surface in a chart is smooth. -/
theorem contDiffAt_chart_zero {x : E3} (hx : x ∈ c.chart.source) :
    ContDiffAt ℝ ∞ (fun y => c.chart y 0) x :=
  (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff.contDiffAt.comp x
    (c.contDiffOn_chart.contDiffAt (c.chart.open_source.mem_nhds hx))

/-- The gradient of the equation of the surface in a chart is not zero. -/
theorem gradient_chart_zero_ne_zero {x : E3} (hx : x ∈ c.chart.source) :
    gradient (fun y => c.chart y 0) x ≠ 0 := fun h =>
  c.fderiv_chart_zero_ne_zero hx (by simpa [gradient] using h)

/-- The gradient of the equation of the surface in a chart is smooth. -/
theorem contDiffAt_gradient_chart_zero {x : E3} (hx : x ∈ c.chart.source) :
    ContDiffAt ℝ ∞ (gradient fun y => c.chart y 0) x :=
  (InnerProductSpace.toDual ℝ E3).symm.contDiff.contDiffAt.comp x
    (((c.contDiffAt_chart_zero hx).fderiv_right (m := ∞) (by simp)))

/-- At a point of the surface the gradient of the equation in a chart is normal to the tangent
plane. -/
theorem fderiv_chart_zero_eq_zero_of_ker {d : EdgeParam F C} {x v : E3} (hx : x ∈ c.chart.source)
    (hx' : x ∈ d.chart.source) (hxF : x ∈ F) (hv : fderiv ℝ d.chart x v 0 = 0) :
    fderiv ℝ (fun y => c.chart y 0) x v = 0 := by
  have h := d.fderiv_eq_zero_of_forall_mem hx' hxF (c.contDiffAt_chart_zero hx)
    (eventually_of_mem (c.chart.open_source.mem_nhds hx)
      fun y hy hyF => (c.chart_flat hy hyF).1) hv
  rwa [fderiv_chart_symm_comp d.mem_atlas hx'] at h

end EdgeParam

/-- The unit vectors that two vectors of inner product above nine tenths with a unit vector have
an inner product of the same sign. -/
theorem inner_pos_of_inner_gt {u v k : E3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hk : ‖k‖ = 1)
    (h₁ : 9 / 10 < ⟪u, k⟫_ℝ) (h₂ : 9 / 10 < ⟪v, k⟫_ℝ) : 0 < ⟪u, v⟫_ℝ := by
  have h : ‖u - v‖ ≤ ‖u - k‖ + ‖v - k‖ := by
    rw [show u - v = (u - k) - (v - k) by abel]
    exact norm_sub_le _ _
  have e : ∀ a b : E3, ‖a‖ = 1 → ‖b‖ = 1 → ‖a - b‖ ^ 2 = 2 - 2 * ⟪a, b⟫_ℝ := fun a b ha hb => by
    rw [norm_sub_sq_real, ha, hb]
    ring
  nlinarith [e u k hu hk, e v k hv hk, e u v hu hv, norm_nonneg (u - v),
    sq_nonneg (‖u - k‖ - ‖v - k‖)]

open Classical in
/-- **The twisted defining field.**  Near a compact surface with edge `C` there is a vector field
`h` which is locally a function `g` times a unit field, `g` having nonzero differential, such
that the surface is where `h` vanishes and the depth function `f` is not negative.  The function
`g` is the first coordinate of a chart, whose second coordinate at the edge is `f`. -/
theorem exists_twistedDefining {F C : Set E3} (hC : IsClosed C) (hFc : IsCompact F)
    (hCF : C ⊆ F) (hint : ∀ p ∈ F \ C, IsSurfaceAt F p)
    (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p) {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ x ∈ C, f x = 0) (hfpos : ∀ x ∈ F \ C, 0 < f x)
    (hdf : ∀ (c : EdgeParam F C) p, p ∈ C → p ∈ c.chart.source → 0 < fderiv ℝ f p
      (fderiv ℝ c.chart.symm (c.chart p) (EuclideanSpace.single 1 1))) :
    ∃ (h : E3 → E3) (U : Set E3), IsOpen U ∧ F ⊆ U ∧ ContDiffOn ℝ ∞ h U ∧
      (∀ x ∈ U, x ∈ F ↔ h x = 0 ∧ 0 ≤ f x) ∧
      ∀ p ∈ F, ∃ ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3, ∃ ν : E3 → E3,
        p ∈ ψ.source ∧ ψ.source ⊆ U ∧ ContDiffOn ℝ ∞ ν ψ.source ∧
        (∀ x ∈ ψ.source, ‖ν x‖ = 1 ∧ h x = ψ x 0 • ν x) ∧
        (p ∈ C → ∀ x ∈ ψ.source, ψ x 1 = f x) ∧ (p ∉ C → ∀ x ∈ ψ.source, 0 < f x) := by
  -- finitely many charts, with bumps
  rcases F.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact ⟨0, ∅, isOpen_empty, subset_rfl, contDiffOn_const, fun x hx => absurd hx (notMem_empty x),
      fun p hp => absurd hp (notMem_empty p)⟩
  have : Nonempty (EdgeParam F C) := (exists_edgeParam hC hint hedge hp₀).nonempty
  choose! c hc using fun p (hp : p ∈ F) => exists_edgeParam hC hint hedge hp
  have hb : ∀ p ∈ F, ∃ χ : E3 → ℝ, tsupport χ ⊆ (c p).chart.source ∧ HasCompactSupport χ ∧
      ContDiff ℝ ∞ χ ∧ range χ ⊆ Icc 0 1 ∧ χ p = 1 := fun p hp =>
    exists_contDiff_tsupport_subset ((c p).chart.open_source.mem_nhds (hc p hp))
  choose! χ hχU _ hχsm hχr hχ1 using hb
  obtain ⟨s, hsF, hcov⟩ := hFc.elim_nhds_subcover (fun p => {q | 0 < χ p q}) fun p hp =>
    (isOpen_lt continuous_const (hχsm p hp).continuous).mem_nhds (by simp [hχ1 p hp])
  set g : E3 → E3 → ℝ := fun i x => (c i).chart x 0 with hg
  set ν : E3 → E3 → E3 := fun i x => ‖gradient (g i) x‖⁻¹ • gradient (g i) x with hνdef
  set σ : E3 → E3 → E3 → ℝ := fun i j x => if 0 ≤ ⟪ν i x, ν j x⟫_ℝ then 1 else -1 with hσ
  have hU : ∀ i ∈ s, ∀ x, χ i x ≠ 0 → x ∈ (c i).chart.source := fun i hi x hx =>
    hχU i (hsF i hi) (subset_tsupport _ hx)
  have hgsm : ∀ i, ∀ x ∈ (c i).chart.source, ContDiffAt ℝ ∞ (g i) x := fun i x hx =>
    (c i).contDiffAt_chart_zero hx
  have hνsm : ∀ i, ∀ x ∈ (c i).chart.source, ContDiffAt ℝ ∞ (ν i) x := fun i x hx =>
    (((c i).contDiffAt_gradient_chart_zero hx).norm ℝ ((c i).gradient_chart_zero_ne_zero hx)
      |>.inv (norm_ne_zero_iff.2 ((c i).gradient_chart_zero_ne_zero hx))).smul
      ((c i).contDiffAt_gradient_chart_zero hx)
  have hν1 : ∀ i, ∀ x ∈ (c i).chart.source, ‖ν i x‖ = 1 := fun i x hx => by
    simp [hνdef, norm_smul, hg, (c i).gradient_chart_zero_ne_zero hx]
  have hdg : ∀ i, ∀ x ∈ (c i).chart.source, ∀ v,
      fderiv ℝ (g i) x v = ‖gradient (g i) x‖ * ⟪ν i x, v⟫_ℝ := fun i x hx v => by
    have hne : ‖gradient (g i) x‖ ≠ 0 :=
      norm_ne_zero_iff.2 ((c i).gradient_chart_zero_ne_zero hx)
    simp only [hνdef, inner_smul_left, RCLike.conj_to_real]
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    simp [gradient]
  -- the signs
  have hσ1 : ∀ i j x, σ i j x = 1 ∨ σ i j x = -1 := fun i j x => by
    simp only [hσ]
    split_ifs <;> simp
  have hσinner : ∀ i j x, σ i j x * ⟪ν i x, ν j x⟫_ℝ = |⟪ν i x, ν j x⟫_ℝ| := fun i j x => by
    simp only [hσ]
    split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.1 h), neg_one_mul]
  have hσev : ∀ i j x, x ∈ (c i).chart.source → x ∈ (c j).chart.source → ⟪ν i x, ν j x⟫_ℝ ≠ 0 →
      ∀ᶠ y in 𝓝 x, σ i j y = σ i j x := fun i j x hi hj h0 => by
    have hcont : ContinuousAt (fun y => ⟪ν i y, ν j y⟫_ℝ) x :=
      (hνsm i x hi).continuousAt.inner (hνsm j x hj).continuousAt
    rcases lt_or_gt_of_ne h0 with h | h
    · filter_upwards [hcont.eventually (eventually_lt_nhds h)] with y hy
      simp only [hσ, if_neg (not_le.2 h), if_neg (not_le.2 hy)]
    · filter_upwards [hcont.eventually (eventually_gt_nhds h)] with y hy
      simp only [hσ, if_pos h.le, if_pos hy.le]
  -- where the unit gradients agree up to sign
  set B : Set E3 := ⋃ i ∈ s, ⋃ j ∈ s,
    tsupport (χ i) ∩ tsupport (χ j) ∩ (fun y => |⟪ν i y, ν j y⟫_ℝ|) ⁻¹' Iic (9 / 10) with hBdef
  have hBc : IsClosed B := by
    refine isClosed_biUnion_finset fun i hi => isClosed_biUnion_finset fun j hj => ?_
    refine ContinuousOn.preimage_isClosed_of_isClosed ?_
      ((isClosed_tsupport _).inter (isClosed_tsupport _)) isClosed_Iic
    exact fun y hy => (((hνsm i y (hχU i (hsF i hi) hy.1)).continuousAt.inner
      (hνsm j y (hχU j (hsF j hj) hy.2)).continuousAt).abs).continuousWithinAt
  have hgood : ∀ x ∉ B, ∀ i ∈ s, ∀ j ∈ s, x ∈ tsupport (χ i) → x ∈ tsupport (χ j) →
      9 / 10 < |⟪ν i x, ν j x⟫_ℝ| := fun x hx i hi j hj hxi hxj => by
    by_contra hcon
    exact hx (mem_iUnion₂.2 ⟨i, hi, mem_iUnion₂.2 ⟨j, hj, ⟨hxi, hxj⟩, not_lt.1 hcon⟩⟩)
  have hFB : F ⊆ Bᶜ := fun x hx hxB => by
    obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 hxB
    obtain ⟨j, hj, ⟨hxi, hxj⟩, hle⟩ := mem_iUnion₂.1 h
    have hi' := hχU i (hsF i hi) hxi
    have hj' := hχU j (hsF j hj) hxj
    set G := gradient (g j) x with hGdef
    have hker : ∀ v, fderiv ℝ (g j) x v = 0 → fderiv ℝ (g i) x v = 0 := fun v hv => by
      refine (c i).fderiv_chart_zero_eq_zero_of_ker (d := c j) hi' hj' hx ?_
      have : fderiv ℝ (g j) x v = fderiv ℝ (c j).chart x v 0 := by
        have hd := ((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.comp x
          (differentiableAt_chart (c j).mem_atlas hj').hasFDerivAt).fderiv
        exact (DFunLike.congr_fun hd v).trans rfl
      rwa [← this]
    set w := ν i x - ⟪ν j x, ν i x⟫_ℝ • ν j x with hw
    have hw0 : fderiv ℝ (g j) x w = 0 := by
      rw [hdg j x hj']
      simp [hw, inner_sub_right, inner_smul_right, hν1 j x hj']
    have h := hker w hw0
    rw [hdg i x hi', mul_eq_zero] at h
    rcases h with h | h
    · exact (c i).gradient_chart_zero_ne_zero hi' (norm_eq_zero.1 h)
    · simp only [hw, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hν1 i x hi', real_inner_comm (ν i x) (ν j x)] at h
      simp only [mem_preimage, mem_Iic] at hle
      nlinarith [sq_abs ⟪ν i x, ν j x⟫_ℝ, abs_nonneg ⟪ν i x, ν j x⟫_ℝ]
  have hσtrans : ∀ x ∉ B, ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, x ∈ tsupport (χ i) → x ∈ tsupport (χ j) →
      x ∈ tsupport (χ k) → σ i j x = σ i k x * σ j k x := fun x hx i hi j hj k hk hxi hxj hxk => by
    have hh := inner_pos_of_inner_gt (u := σ i k x • ν i x) (v := σ j k x • ν j x) (k := ν k x)
      (by rcases hσ1 i k x with e | e <;> simp [e, hν1 i x (hχU i (hsF i hi) hxi)])
      (by rcases hσ1 j k x with e | e <;> simp [e, hν1 j x (hχU j (hsF j hj) hxj)])
      (hν1 k x (hχU k (hsF k hk) hxk))
      (by rw [inner_smul_left, RCLike.conj_to_real, hσinner]; exact hgood x hx i hi k hk hxi hxk)
      (by rw [inner_smul_left, RCLike.conj_to_real, hσinner]; exact hgood x hx j hj k hk hxj hxk)
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hh
    rcases hσ1 i k x with e | e <;> rcases hσ1 j k x with e' | e' <;>
      rw [e, e'] at hh ⊢ <;> simp only [hσ] <;> split_ifs with h <;> norm_num <;> linarith
  -- weighted sums
  have hsmooth : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (φ : E3 → ℝ) (a : E3 → W)
      (x : E3), ContDiff ℝ ∞ φ → (x ∈ tsupport φ → ContDiffAt ℝ ∞ a x) →
      ContDiffAt ℝ ∞ (fun y => φ y • a y) x := by
    intro W _ _ φ a x hφ ha
    by_cases hx : x ∈ tsupport φ
    · exact hφ.contDiffAt.smul (ha hx)
    · refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ => (0 : W)) ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
      simp [hy]
  set h : E3 → E3 := fun x =>
    ∑ i ∈ s, ∑ j ∈ s, (χ i x * χ j x) • ((σ i j x * g i x) • ν j x) with hhdef
  have hhsm : ∀ x ∉ B, ContDiffAt ℝ ∞ h x := fun x hx =>
    ContDiffAt.sum fun i hi => ContDiffAt.sum fun j hj => by
      refine hsmooth (fun y => χ i y * χ j y) _ x ((hχsm i (hsF i hi)).mul (hχsm j (hsF j hj)))
        fun hxt => ?_
      have hxi : x ∈ tsupport (χ i) := tsupport_mul_subset_left hxt
      have hxj : x ∈ tsupport (χ j) := tsupport_mul_subset_right hxt
      have hi' := hχU i (hsF i hi) hxi
      have hj' := hχU j (hsF j hj) hxj
      have h0 : ⟪ν i x, ν j x⟫_ℝ ≠ 0 := fun h0 => by
        have := hgood x hx i hi j hj hxi hxj
        rw [h0] at this
        norm_num at this
      refine ContDiffAt.congr_of_eventuallyEq ((hgsm i x hi').const_smul (σ i j x) |>.smul
        (hνsm j x hj')) ?_
      filter_upwards [hσev i j x hi' hj' h0] with y hy
      simp [hy]
  -- the local forms
  have hloc : ∀ p ∈ F, ∃ ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3, ∃ ν' : E3 → E3,
      p ∈ ψ.source ∧ ψ.source ⊆ Bᶜ ∧ ContDiffOn ℝ ∞ ν' ψ.source ∧
      (∀ x ∈ ψ.source, x ∈ F ↔ ψ x 0 = 0 ∧ 0 ≤ f x) ∧
      (∀ x ∈ ψ.source, ‖ν' x‖ = 1 ∧ h x = ψ x 0 • ν' x) ∧
      (p ∈ C → ∀ x ∈ ψ.source, ψ x 1 = f x) ∧ (p ∉ C → ∀ x ∈ ψ.source, 0 < f x) := by
    intro p hp
    obtain ⟨k, hk, hkp⟩ := mem_iUnion₂.1 (hcov hp)
    have hkp' : 0 < χ k p := hkp
    set V : Set E3 := Bᶜ ∩ {x | 0 < χ k x} with hV
    have hVo : IsOpen V :=
      hBc.isOpen_compl.inter (isOpen_lt continuous_const (hχsm k (hsF k hk)).continuous)
    have hpV : p ∈ V := ⟨hFB hp, hkp⟩
    have hVk : ∀ x ∈ V, x ∈ tsupport (χ k) := fun x hx => subset_tsupport _ (ne_of_gt hx.2)
    set G : E3 → ℝ := fun x => ∑ i ∈ s, χ i x • (σ i k x * g i x) with hG
    set S : E3 → E3 := fun x => ∑ i ∈ s, χ i x • (σ i k x • ν i x) with hS
    have hne : ∀ x ∈ V, ∀ i ∈ s, x ∈ tsupport (χ i) → ⟪ν i x, ν k x⟫_ℝ ≠ 0 :=
      fun x hx i hi hxi h0 => by
        have := hgood x hx.1 i hi k hk hxi (hVk x hx)
        rw [h0] at this
        norm_num at this
    have hsplit : ∀ x ∈ V, h x = G x • S x := fun x hx => by
      simp only [hhdef, hG, hS, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      by_cases hij : χ i x = 0 ∨ χ j x = 0
      · rcases hij with e | e <;> simp [e]
      rw [not_or] at hij
      rw [hσtrans x hx.1 i hi j hj k hk (subset_tsupport _ hij.1) (subset_tsupport _ hij.2)
        (hVk x hx)]
      simp only [smul_smul, smul_eq_mul]
      congr 1
      ring
    have hSk : ∀ x ∈ V, 0 < ⟪S x, ν k x⟫_ℝ := fun x hx => by
      simp only [hS, sum_inner, inner_smul_left, RCLike.conj_to_real, hσinner]
      refine Finset.sum_pos' (fun i hi => mul_nonneg ((hχr i (hsF i hi)) (mem_range_self x)).1
        (abs_nonneg _)) ⟨k, hk, mul_pos hx.2 (abs_pos.2 (hne x hx k hk (hVk x hx)))⟩
    have hS0 : ∀ x ∈ V, S x ≠ 0 := fun x hx h0 => by
      have := hSk x hx
      rw [h0, inner_zero_left] at this
      exact lt_irrefl _ this
    have hσk : ∀ x ∈ V, ∀ i ∈ s, x ∈ tsupport (χ i) → ∀ᶠ y in 𝓝 x, σ i k y = σ i k x :=
      fun x hx i hi hxi => hσev i k x (hχU i (hsF i hi) hxi) (hχU k (hsF k hk) (hVk x hx))
        (hne x hx i hi hxi)
    have hGsm : ∀ x ∈ V, ContDiffAt ℝ ∞ G x := fun x hx => ContDiffAt.sum fun i hi => by
      refine hsmooth (χ i) _ x (hχsm i (hsF i hi)) fun hxi => ?_
      refine ((hgsm i x (hχU i (hsF i hi) hxi)).const_smul (σ i k x)).congr_of_eventuallyEq ?_
      filter_upwards [hσk x hx i hi hxi] with y hy
      simp [hy]
    have hSsm : ∀ x ∈ V, ContDiffAt ℝ ∞ S x := fun x hx => ContDiffAt.sum fun i hi => by
      refine hsmooth (χ i) _ x (hχsm i (hsF i hi)) fun hxi => ?_
      refine ((hνsm i x (hχU i (hsF i hi) hxi)).const_smul (σ i k x)).congr_of_eventuallyEq ?_
      filter_upwards [hσk x hx i hi hxi] with y hy
      simp [hy]
    set Φ : E3 → ℝ := fun x => ‖S x‖ * G x with hΦ
    have hG0 : ∀ x ∈ F, G x = 0 := fun x hx => Finset.sum_eq_zero fun i hi => by
      by_cases hi0 : χ i x = 0
      · simp [hi0]
      · simp [hg, ((c i).chart_flat (hU i hi x hi0) hx).1]
    have hΦsm : ∀ x ∈ V, ContDiffAt ℝ ∞ Φ x := fun x hx =>
      ((hSsm x hx).norm ℝ (hS0 x hx)).mul (hGsm x hx)
    have hνp : 0 < fderiv ℝ Φ p (ν k p) := by
      have hterm : ∀ i ∈ s, HasFDerivAt (fun y => χ i y • (σ i k y * g i y))
          ((χ i p * σ i k p) • fderiv ℝ (g i) p) p := fun i hi => by
        by_cases hpi : p ∈ tsupport (χ i)
        · have hi' := hχU i (hsF i hi) hpi
          have h1 := (((hχsm i (hsF i hi)).differentiable (by simp)) p).hasFDerivAt.smul
            (((hgsm i p hi').differentiableAt (by simp)).hasFDerivAt.const_mul (σ i k p))
          have h2 : g i p = 0 := ((c i).chart_flat hi' hp).1
          refine (h1.congr_of_eventuallyEq ?_).congr_fderiv ?_
          · filter_upwards [hσk p hpV i hi hpi] with y hy
            simp [hy]
          · ext v
            simp [h2, mul_assoc]
        · rw [image_eq_zero_of_notMem_tsupport hpi, zero_mul, zero_smul]
          refine (hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq ?_
          filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hpi] with y hy
          simp [hy]
      have hdG : HasFDerivAt G (∑ i ∈ s, (χ i p * σ i k p) • fderiv ℝ (g i) p) p :=
        HasFDerivAt.fun_sum hterm
      have hdS := (((hSsm p hpV).norm ℝ (hS0 p hpV)).differentiableAt
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasFDerivAt
      have hd : fderiv ℝ Φ p = _ := (hdS.mul hdG).fderiv
      rw [hd]
      simp only [hG0 p hp, zero_smul, add_zero, smul_apply, smul_eq_mul, sum_apply]
      refine mul_pos (norm_pos_iff.2 (hS0 p hpV))
        (Finset.sum_pos' (fun i hi => ?_) ⟨k, hk, ?_⟩)
      · by_cases hi0 : χ i p = 0
        · simp [hi0]
        rw [hdg i p (hU i hi p hi0), mul_assoc, ← mul_assoc (σ i k p), mul_comm (σ i k p),
          mul_assoc, hσinner]
        exact mul_nonneg ((hχr i (hsF i hi)) (mem_range_self p)).1
          (mul_nonneg (norm_nonneg _) (abs_nonneg _))
      · rw [hdg k p (hU k hk p hkp'.ne'), mul_assoc, ← mul_assoc (σ k k p),
          mul_comm (σ k k p), mul_assoc, hσinner]
        exact mul_pos hkp' (mul_pos (norm_pos_iff.2 ((c k).gradient_chart_zero_ne_zero
          (hU k hk p hkp'.ne'))) (abs_pos.2 (hne p hpV k hk (hVk p hpV))))
    have hk' : p ∈ (c k).chart.source := hU k hk p hkp'.ne'
    have hΦ0 : ∀ᶠ x in 𝓝 p, x ∈ F → Φ x = 0 := Eventually.of_forall fun x hx => by
      simp [hΦ, hG0 x hx]
    have hdΦ : fderiv ℝ Φ p ≠ 0 := fun e => by simp [e] at hνp
    have hmem := (c k).eventually_mem_of_eq_zero hk' hp (hΦsm p hpV) hΦ0 hdΦ hf.contDiffAt hf0
      fun hpC => hdf _ _ hpC hk'
    -- the chart, with an open domain in the good set
    have hWex : ∃ W, IsOpen W ∧ p ∈ W ∧ W ⊆ V ∧
        (∀ x ∈ W, Φ x = 0 → (p ∈ C → 0 ≤ f x) → x ∈ F) ∧ (p ∉ C → ∀ x ∈ W, 0 < f x) := by
      have h1 : ∀ᶠ x in 𝓝 p, p ∉ C → 0 < f x := by
        by_cases hpC : p ∈ C
        · exact Eventually.of_forall fun _ h => absurd hpC h
        · exact (hf.continuous.continuousAt.eventually
            (eventually_gt_nhds (hfpos p ⟨hp, hpC⟩))).mono fun _ h _ => h
      obtain ⟨W, hW, hWo, hpW⟩ :=
        mem_nhds_iff.1 ((hmem.and h1).and (hVo.mem_nhds hpV : ∀ᶠ x in 𝓝 p, x ∈ V))
      exact ⟨W, hWo, hpW, fun x hx => (hW hx).2, fun x hx => (hW hx).1.1,
        fun hpC x hx => (hW hx).1.2 hpC⟩
    obtain ⟨W, hWo, hpW, hWV, hWmem, hWpos⟩ := hWex
    have hΦon : ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ Φ W :=
      (contMDiffOn_iff_contDiffOn).2 fun x hx => (hΦsm x (hWV hx)).contDiffWithinAt
    obtain ⟨ψ, hψ, hpψ, hψW, hψ0, hψ1⟩ : ∃ ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3,
        p ∈ ψ.source ∧ ψ.source ⊆ W ∧ (∀ x ∈ ψ.source, ψ x 0 = Φ x) ∧
        (p ∈ C → ∀ x ∈ ψ.source, ψ x 1 = f x) := by
      by_cases hpC : p ∈ C
      · set w := fderiv ℝ (c k).chart.symm ((c k).chart p) (EuclideanSpace.single 1 1)
        have hw : fderiv ℝ Φ p w = 0 :=
          (c k).fderiv_eq_zero_of_forall_mem hk' hp (hΦsm p hpV) hΦ0 (by simp)
        obtain ⟨ψ, h1, h2, h3, h45⟩ := Manifold.exists_mem_maximalAtlas_of_mfderiv hWo hpW hΦon
          ((contMDiffOn_iff_contDiffOn).2 hf.contDiffOn) (v := ν k p) (w := w)
          (by rw [mfderiv_eq_fderiv]; exact hνp.ne') (by rw [mfderiv_eq_fderiv]; exact hw)
          (by rw [mfderiv_eq_fderiv]; exact (hdf _ _ hpC hk').ne')
        exact ⟨ψ, h1, h2, h3, fun x hx => (h45 x hx).1, fun _ x hx => (h45 x hx).2⟩
      · obtain ⟨ψ, h1, h2, h3, h4⟩ := Manifold.exists_mem_maximalAtlas_of_mfderiv_ne_zero hWo hpW
          hΦon fun e => hdΦ (by rwa [mfderiv_eq_fderiv] at e)
        exact ⟨ψ, h1, h2, h3, h4, fun h => absurd h hpC⟩
    refine ⟨ψ, hψ, fun x => ‖S x‖⁻¹ • S x, hpψ, fun x hx => (hWV (hψW hx)).1, ?_,
      fun x hx => ⟨fun hxF => ⟨?_, ?_⟩, fun e => hWmem x (hψW hx) ?_ fun _ => e.2⟩,
      fun x hx => ⟨?_, ?_⟩, hψ1, fun hpC x hx => hWpos hpC x (hψW hx)⟩
    · exact fun x hx => (((hSsm x (hWV (hψW hx))).norm ℝ (hS0 x (hWV (hψW hx)))).inv
        (norm_ne_zero_iff.2 (hS0 x (hWV (hψW hx))))).smul
        (hSsm x (hWV (hψW hx))) |>.contDiffWithinAt
    · rw [hψ0 x hx]
      simp [hΦ, hG0 x hxF]
    · by_cases hxC : x ∈ C
      · exact (hf0 x hxC).ge
      · exact (hfpos x ⟨hxF, hxC⟩).le
    · rw [← hψ0 x hx]
      exact e.1
    · simp [norm_smul, hS0 x (hWV (hψW hx))]
    · rw [hψ0 x hx, hΦ, hsplit x (hWV (hψW hx)), smul_smul]
      congr 1
      field_simp [norm_ne_zero_iff.2 (hS0 x (hWV (hψW hx)))]
  have : Nonempty (OpenPartialHomeomorph E3 E3) := ⟨OpenPartialHomeomorph.refl E3⟩
  choose! ψ hψ ν' hpψ hψB hν'sm hψF hν' hψC hψI using hloc
  refine ⟨h, ⋃ p ∈ F, (ψ p).source, isOpen_biUnion fun p _ => (ψ p).open_source,
    fun p hp => mem_biUnion hp (hpψ p hp), fun x hx => ?_, fun x hx => ?_,
    fun p hp => ⟨ψ p, hψ p hp, ν' p, hpψ p hp, fun x hx => mem_biUnion hp hx, hν'sm p hp,
      hν' p hp, hψC p hp, hψI p hp⟩⟩
  · obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hx
    exact (hhsm x (hψB p hp hxp)).contDiffWithinAt
  · obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hx
    rw [hψF p hp x hxp, (hν' p hp x hxp).2, smul_eq_zero]
    have : ν' p x ≠ 0 := fun e => by simpa [e] using (hν' p hp x hxp).1
    simp [this]

end Knot
