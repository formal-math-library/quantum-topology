/-
The solid tori in the boundary of the rounded trace of a tube.
-/
import Canon.Lemmas.Kirby.ZeroTrace.RoundedTrace

/-!
# The solid tori in the boundary of the rounded trace

The side `‖b‖ = 1` of a handle is a solid torus in the boundary of the trace of a tube, and it
continues into the 3-sphere.  Rounding the corner between them keeps the sum of the two radii, so
the map of a solid torus of any radius given by this sum and the two angles is smooth with
injective differential, also across the corner.

## Main definitions

* `Kirby.edgeMap s`: the map of a solid torus to the boundary of the rounded region.
* `Kirby.roundedTorus T i s`: the map of a solid torus to the rounded trace.

## Main results

* `Kirby.roundedTorus_eq_handle`, `Kirby.roundedTorus_eq_ball`: its values on the handle and on
  the sphere.
* `Kirby.contMDiff_roundedTorus`, `Kirby.injective_mfderiv_roundedTorus`.
-/

open Set Metric Filter Function Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Kirby

open HandleRounding CornerRounding

/-- The two angles of a point of a solid torus turned `s` times, with the radius on the first. -/
def torusAngles (s : ℤ) (z : ℝ × ℂ) : ℂ × ℂ :=
  (Complex.exp ((s * z.1 : ℝ) * Complex.I) * z.2, Complex.exp ((-z.1 : ℝ) * Complex.I))

/-- The first radius on the rounded edge, for the sum `ρ + 1` of the two radii. -/
def edgeRadius (ρ : ℝ) : ℝ := (ρ + 1 - profile (ρ - 1)) / 2

/-- The map of a solid torus to the boundary of the rounded region. -/
def edgeMap (s : ℤ) (z : ℝ × ℂ) : ℂ × ℂ :=
  ((edgeRadius ‖z.2‖ / ‖z.2‖) • (torusAngles s z).1,
    (‖z.2‖ + 1 - edgeRadius ‖z.2‖) • (torusAngles s z).2)

/-- The first coordinate of `torusAngles` has the norm of the point of the disc. -/
theorem norm_torusAngles_fst (s : ℤ) (z : ℝ × ℂ) : ‖(torusAngles s z).1‖ = ‖z.2‖ := by
  rw [torusAngles, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The second coordinate of `torusAngles` lies on the unit circle. -/
theorem norm_torusAngles_snd (s : ℤ) (z : ℝ × ℂ) : ‖(torusAngles s z).2‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- Rounding an edge point, one where the first radius is `1` or the second. -/
theorem roundCorner_of_edge {q : ℂ × ℂ} {ρ : ℝ} (h1 : ‖q.1‖ = min ρ 1) (h2 : ‖q.2‖ = max ρ 1) :
    roundCorner q = ((edgeRadius ρ / ‖q.1‖) • q.1, ((ρ + 1 - edgeRadius ρ) / ‖q.2‖) • q.2) := by
  have hu : uCoord q = ρ - 1 := by
    rw [uCoord, h1, h2, min_add_max]; ring
  have hw : wCoord q = -|ρ - 1| := by
    rw [wCoord, h1, h2, max_sub_min_eq_abs' ρ 1 |>.symm]; ring
  have hp : push q = (|ρ - 1| - profile (ρ - 1)) / 2 := by
    have := lift_neg_abs (ρ - 1)
    rw [lift] at this
    rw [push, hu, hw]
    linarith
  have h3 : min ρ 1 = (ρ + 1 - |ρ - 1|) / 2 := by
    rw [← max_sub_min_eq_abs']; linarith [min_add_max ρ 1]
  have e1 : edgeRadius ρ = ‖q.1‖ + push q := by rw [h1, h3, hp, edgeRadius]; ring
  have e2 : ρ + 1 - edgeRadius ρ = ‖q.2‖ - push q := by
    rw [e1]; linarith [min_add_max ρ 1]
  have hn2 : ‖q.2‖ ≠ 0 := by
    rw [h2]; exact (lt_of_lt_of_le one_pos (le_max_right _ _)).ne'
  rw [e2, e1]
  rcases eq_or_ne (push q) 0 with h0 | h0
  · rw [roundCorner_eq_self h0, h0, add_zero, sub_zero, div_self hn2, one_smul]
    rcases eq_or_ne ‖q.1‖ 0 with h | h
    · exact Prod.ext (by rw [norm_eq_zero.1 h, smul_zero]) rfl
    · rw [div_self h, one_smul]
  · obtain ⟨m1, -, m2, -⟩ := near_of_push_ne_zero h0
    have hn1 : ‖q.1‖ ≠ 0 := (lt_trans (by norm_num) m1).ne'
    rw [roundCorner, max_eq_left (by linarith), max_eq_left (by linarith), add_div, sub_div,
      div_self hn1, div_self hn2, div_eq_mul_inv, div_eq_mul_inv]

/-- A point of the side of the handle rounds to the value of the edge map. -/
theorem roundCorner_torusAngles (s : ℤ) {z : ℝ × ℂ} (hz : ‖z.2‖ ≤ 1) :
    roundCorner (torusAngles s z) = edgeMap s z := by
  rw [roundCorner_of_edge (ρ := ‖z.2‖) (by rw [norm_torusAngles_fst, min_eq_left hz])
    (by rw [norm_torusAngles_snd, max_eq_right hz]), norm_torusAngles_fst, norm_torusAngles_snd,
    div_one, edgeMap]

/-- A point of the sphere rounds to the value of the edge map. -/
theorem roundCorner_smul_torusAngles (s : ℤ) {z : ℝ × ℂ} (hz : 1 ≤ ‖z.2‖) :
    roundCorner (‖z.2‖⁻¹ • (torusAngles s z).1, ‖z.2‖ • (torusAngles s z).2) = edgeMap s z := by
  have h0 : ‖z.2‖ ≠ 0 := (one_pos.trans_le hz).ne'
  have e1 : ‖‖z.2‖⁻¹ • (torusAngles s z).1‖ = 1 := by
    rw [norm_smul, norm_torusAngles_fst, norm_inv, norm_norm, inv_mul_cancel₀ h0]
  have e2 : ‖‖z.2‖ • (torusAngles s z).2‖ = ‖z.2‖ := by
    rw [norm_smul, norm_torusAngles_snd, norm_norm, mul_one]
  rw [roundCorner_of_edge (ρ := ‖z.2‖) (by rw [e1, min_eq_right hz]) (by rw [e2, max_eq_left hz]),
    e1, e2, edgeMap, smul_smul, smul_smul, div_one, div_mul_cancel₀ _ h0, div_eq_mul_inv]

/-- The values of the edge map lie in the rounded region. -/
theorem edgeMap_mem_region (s : ℤ) (z : ℝ × ℂ) : edgeMap s z ∈ region := by
  rcases le_total ‖z.2‖ 1 with h | h
  · rw [← roundCorner_torusAngles s h]
    exact roundCorner_mem_region_of_mem_bidisc (by rwa [norm_torusAngles_fst])
      (norm_torusAngles_snd s z).le
  · rw [← roundCorner_smul_torusAngles s h]
    have e : ‖‖z.2‖⁻¹ • (torusAngles s z).1‖ = 1 := by
      rw [norm_smul, norm_torusAngles_fst, norm_inv, norm_norm,
        inv_mul_cancel₀ (one_pos.trans_le h).ne']
    exact roundCorner_mem_region_of_mem_shell (mem_shell_of_norm_eq_one e) e.ge

/-- Near the core the edge map is given by the two angles and the radius. -/
theorem edgeMap_of_norm_le (s : ℤ) {z : ℝ × ℂ} (hz : ‖z.2‖ ≤ 9 / 10) :
    edgeMap s z = torusAngles s z := by
  rw [← roundCorner_torusAngles s (hz.trans (by norm_num))]
  exact roundCorner_eq_self (push_eq_zero (Or.inl (by rwa [norm_torusAngles_fst])))

/-- The radius on the edge is positive off the core. -/
theorem edgeRadius_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < edgeRadius ρ := by
  have := profile_le_abs (ρ - 1)
  rw [edgeRadius]
  rcases abs_cases (ρ - 1) with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith

/-- The radius on the edge leaves room for the second coordinate. -/
theorem edgeRadius_lt (ρ : ℝ) (hρ : 0 ≤ ρ) : edgeRadius ρ < ρ + 1 := by
  have : 0 ≤ profile (ρ - 1) := mul_nonneg (sub_nonneg.2 (window_le_one _)) (abs_nonneg _)
  rw [edgeRadius]
  linarith

/-- The map by the angles is smooth. -/
theorem contDiff_torusAngles (s : ℤ) : ContDiff ℝ ∞ (torusAngles s) := by
  have h : ∀ c : ℝ, ContDiff ℝ ∞ fun z : ℝ × ℂ => Complex.exp ((c * z.1 : ℝ) * Complex.I) :=
    fun c => Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).mul contDiff_const)
  refine ((h s).mul contDiff_snd).prodMk ?_
  simpa using h (-1)

/-- The edge map is smooth. -/
theorem contDiff_edgeMap (s : ℤ) : ContDiff ℝ ∞ (edgeMap s) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  rcases lt_or_ge ‖z.2‖ (9 / 10) with h | h
  · refine (contDiff_torusAngles s).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds h] with y hy
    exact edgeMap_of_norm_le s (le_of_lt hy)
  · have h0 : z.2 ≠ 0 := norm_ne_zero_iff.1 (lt_of_lt_of_le (by norm_num) h).ne'
    have hn : ContDiffAt ℝ ∞ (fun y : ℝ × ℂ => ‖y.2‖) z :=
      (contDiffAt_norm ℝ h0).comp z contDiffAt_snd
    have hr : ContDiffAt ℝ ∞ (fun y : ℝ × ℂ => edgeRadius ‖y.2‖) z :=
      ((hn.add contDiffAt_const).sub
        (contDiff_profile.contDiffAt.comp z (hn.sub contDiffAt_const))).div_const 2
    have ha := (contDiff_torusAngles s).contDiffAt (x := z)
    exact ((hr.div hn (norm_ne_zero_iff.2 h0)).smul ha.fst).prodMk
      (((hn.add contDiffAt_const).sub hr).smul ha.snd)

/-- The map by the angles has injective differential. -/
theorem injective_fderiv_torusAngles (s : ℤ) (z : ℝ × ℂ) :
    Injective (fderiv ℝ (torusAngles s) z) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hline : HasDerivAt (fun r : ℝ => z + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have h := (((contDiff_torusAngles s).differentiable (by simp)
    z).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp))
  rw [hv] at h
  have hexp : ∀ c : ℝ, HasDerivAt (fun r : ℝ => Complex.exp ((c * (z.1 + r * v.1) : ℝ) * Complex.I))
      (Complex.exp ((c * z.1 : ℝ) * Complex.I) * ((c * v.1 : ℝ) * Complex.I)) 0 := fun c => by
    have h1 : HasDerivAt (fun r : ℝ => c * (z.1 + r * v.1)) (c * v.1) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add z.1).const_mul c
    simpa using (h1.ofReal_comp.mul_const Complex.I).cexp
  have hfst : HasDerivAt (fun r : ℝ => (torusAngles s (z + r • v)).1) 0 0 := h.fst
  have hsnd : HasDerivAt (fun r : ℝ => (torusAngles s (z + r • v)).2) 0 0 := h.snd
  have h2 := hsnd.unique (by simpa [torusAngles] using hexp (-1))
  have h2' : v.1 = 0 := by simpa using h2
  have h3 : HasDerivAt (fun r : ℝ => z.2 + r • v.2) v.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v.2).const_add z.2
  have h4 := hfst.unique ((hexp s).mul h3)
  refine Prod.ext h2' ?_
  simpa [h2'] using h4

/-- The edge map has injective differential: the sum of the radii and the two angles determine the
point of the solid torus. -/
theorem injective_fderiv_edgeMap (s : ℤ) (z : ℝ × ℂ) : Injective (fderiv ℝ (edgeMap s) z) := by
  rcases lt_or_ge ‖z.2‖ (9 / 10) with h | h
  · have he : edgeMap s =ᶠ[𝓝 z] torusAngles s := by
      filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds h] with y hy
      exact edgeMap_of_norm_le s (le_of_lt hy)
    rw [he.fderiv_eq]
    exact injective_fderiv_torusAngles s z
  have hz : 0 < ‖z.2‖ := lt_of_lt_of_le (by norm_num) h
  have hnorm : ∀ y : ℝ × ℂ, 0 < ‖y.2‖ → ‖(edgeMap s y).1‖ = edgeRadius ‖y.2‖ ∧
      ‖(edgeMap s y).2‖ = ‖y.2‖ + 1 - edgeRadius ‖y.2‖ := fun y hy => by
    constructor
    · rw [edgeMap, norm_smul, norm_torusAngles_fst, norm_div, norm_norm,
        div_mul_cancel₀ _ hy.ne', Real.norm_of_nonneg (edgeRadius_pos hy).le]
    · rw [edgeMap, norm_smul, norm_torusAngles_snd, mul_one,
        Real.norm_of_nonneg (sub_nonneg.2 (edgeRadius_lt _ hy.le).le)]
  -- the point of the solid torus from the edge point
  let G : ℂ × ℂ → ℂ × ℂ := fun q => (((‖q.1‖ + ‖q.2‖ - 1) / ‖q.1‖) • q.1, ‖q.2‖⁻¹ • q.2)
  have hG : G ∘ edgeMap s =ᶠ[𝓝 z] torusAngles s := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd.norm).mem_nhds hz] with y hy
    obtain ⟨e1, e2⟩ := hnorm y hy
    have h1 := (edgeRadius_pos hy).ne'
    have h2 : ‖y.2‖ + 1 - edgeRadius ‖y.2‖ ≠ 0 := (sub_pos.2 (edgeRadius_lt _ (le_of_lt hy))).ne'
    simp only [comp_apply, G, e1, e2]
    rw [show edgeRadius ‖y.2‖ + (‖y.2‖ + 1 - edgeRadius ‖y.2‖) - 1 = ‖y.2‖ by ring]
    simp only [edgeMap, smul_smul, div_mul_div_cancel₀ h1, div_self (ne_of_gt hy), one_smul,
      inv_mul_cancel₀ h2]
  have hGd : DifferentiableAt ℝ G (edgeMap s z) := by
    have n1 : (edgeMap s z).1 ≠ 0 := norm_ne_zero_iff.1 (by
      rw [(hnorm z hz).1]; exact (edgeRadius_pos hz).ne')
    have n2 : (edgeMap s z).2 ≠ 0 := norm_ne_zero_iff.1 (by
      rw [(hnorm z hz).2]; exact (sub_pos.2 (edgeRadius_lt _ hz.le)).ne')
    have d1 := contDiffAt_norm_fst n1
    have d2 := contDiffAt_norm_snd n2
    exact (((((d1.add d2).sub contDiffAt_const).div d1 (norm_ne_zero_iff.2 n1)).smul
      contDiffAt_fst).prodMk ((d2.inv (norm_ne_zero_iff.2 n2)).smul
        contDiffAt_snd)).differentiableAt (by simp)
  have hc := hG.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z hGd ((contDiff_edgeMap s).differentiable (by simp) z)] at hc
  intro v w h
  refine injective_fderiv_torusAngles s z ?_
  rw [← hc, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h]

variable {n : ℕ} [NeZero n] {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  (T : Knot.Tube K)

/-- The `i`-th solid torus in the boundary of the rounded trace. -/
def roundedTorus (i : Fin n) (s : ℤ) (z : ℝ × ℂ) : (roundedGluing T).Space :=
  (roundedGluing T).inl (i, ⟨edgeMap s z, edgeMap_mem_region s z⟩)

/-- On the side of the handle the solid torus is given by the map of the handle. -/
theorem roundedTorus_eq_handle (i : Fin n) (s : ℤ) {z : ℝ × ℂ} (hz : ‖z.2‖ ≤ 1) :
    roundedTorus T i s z = roundedHandle T i (torusAngles s z) := by
  refine congrArg (fun x : region => (roundedGluing T).inl (i, x)) (Subtype.ext ?_)
  rw [val_toRegion (roundCorner_torusAngles s hz ▸ edgeMap_mem_region s z),
    roundCorner_torusAngles s hz]

/-- Beyond the side of the handle the solid torus is given by the map of the ball. -/
theorem roundedTorus_eq_ball (i : Fin n) (s : ℤ) {z : ℝ × ℂ} (hz : 1 ≤ ‖z.2‖) :
    roundedTorus T i s z = roundedBall T (collarMap T i
      (‖z.2‖⁻¹ • (torusAngles s z).1, ‖z.2‖ • (torusAngles s z).2)) := by
  have e : ‖‖z.2‖⁻¹ • (torusAngles s z).1‖ = 1 := by
    rw [norm_smul, norm_torusAngles_fst, norm_inv, norm_norm,
      inv_mul_cancel₀ (one_pos.trans_le hz).ne']
  rw [roundedBall_collarMap T i (mem_shell_of_norm_eq_one e)]
  refine congrArg (fun x : region => (roundedGluing T).inl (i, x)) (Subtype.ext ?_)
  rw [val_toRegion (roundCorner_smul_torusAngles s hz ▸ edgeMap_mem_region s z),
    roundCorner_smul_torusAngles s hz]

/-- The map of the solid torus is smooth. -/
theorem contMDiff_roundedTorus (i : Fin n) (s : ℤ) :
    ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 4) ∞ (roundedTorus T i s) := fun z =>
  (isLocalDiffeomorphAt_inl_roundedGluing T i _).contMDiffAt.comp z
    (Manifold.DomainChart.contMDiffAt_of_comp_val exists_domainChart 𝓘(ℝ, ℝ × ℂ)
      (fun z => (⟨edgeMap s z, edgeMap_mem_region s z⟩ : region)) z
      (contDiff_edgeMap s).contMDiff.contMDiffAt)

/-- The map of the solid torus has injective differentials. -/
theorem injective_mfderiv_roundedTorus (i : Fin n) (s : ℤ) (z : ℝ × ℂ) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 4) (roundedTorus T i s) z) := by
  let G : ℝ × ℂ → region := fun z => ⟨edgeMap s z, edgeMap_mem_region s z⟩
  have hG : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 4) G z :=
    (Manifold.DomainChart.contMDiffAt_of_comp_val exists_domainChart 𝓘(ℝ, ℝ × ℂ) G z
      (contDiff_edgeMap s).contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  have hι := isLocalDiffeomorphAt_inl_roundedGluing T i (G z)
  have h1 := mfderiv_comp z ((Manifold.DomainChart.contMDiff_val (I := 𝓡∂ 4) exists_domainChart
      (G z)).mdifferentiableAt (by simp)) hG
  have h2 := mfderiv_comp z (hι.contMDiffAt.mdifferentiableAt (by simp)) hG
  intro v w h
  refine injective_fderiv_edgeMap s z ?_
  rw [← mfderiv_eq_fderiv, show edgeMap s = Subtype.val ∘ G from rfl, h1]
  refine congrArg (mfderiv (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) (Subtype.val : region → ℂ × ℂ) (G z))
    ((hι.bijective_mfderiv (by simp)).1 ?_)
  rwa [show roundedTorus T i s = (fun x => (roundedGluing T).inl (i, x)) ∘ G from rfl, h2] at h

end Kirby

end
