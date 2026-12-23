/-
The Riemann sphere embedded onto the equatorial sphere of the 3-sphere.
-/
import Canon.Lemmas.Manifold3.UnknotDiagram
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The Riemann sphere on the equatorial sphere of the 3-sphere

The unit sphere of `ℝ⁴` is split into the hemispheres `0 ≤ x₁` and `x₁ ≤ 0`.  The inverse of the
stereographic projection from the point `(1, 0, 0, 0)` embeds the Riemann sphere `ℂ ∪ {∞}` onto
the equatorial 2-sphere `x₁ = 0`, with `0` going to `(-1, 0, 0, 0)` and `∞` to `(1, 0, 0, 0)`.

## Main results

* `HeegaardFloer.SphereDiagram.embed`: the embedding of the Riemann sphere.
* `HeegaardFloer.SphereDiagram.isEmbedding_embed`, `HeegaardFloer.SphereDiagram.range_embed`:
  it is an embedding onto the intersection of the two hemispheres.
* `HeegaardFloer.SphereDiagram.eq_embed`: a map with the same coordinates is this embedding.
-/

noncomputable section

namespace HeegaardFloer

namespace SphereDiagram

open Set Metric Topology Filter OnePoint Manifold3 Manifold3.UnknotDiagram

/-- The point `(|z|² - 1, 0, 2 Re z, 2 Im z) / (|z|² + 1)` of `ℝ⁴`. -/
def planeVec (z : ℂ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[(‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1), 0, 2 * z.re / (‖z‖ ^ 2 + 1), 2 * z.im / (‖z‖ ^ 2 + 1)]

/-- The square of the norm of a complex number. -/
theorem norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The point `planeVec z` lies on the unit sphere. -/
theorem norm_planeVec (z : ℂ) : ‖planeVec z‖ = 1 := by
  have h : ‖planeVec z‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    have hp : (0 : ℝ) < ‖z‖ ^ 2 + 1 := by positivity
    simp only [planeVec, Real.norm_eq_abs, sq_abs]
    have h2 := norm_sq_eq z
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp
    nlinarith [h2]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-- The inverse of the stereographic projection of the equatorial sphere `x₁ = 0` from the point
`(1, 0, 0, 0)`, on the Riemann sphere: `z ↦ (|z|² - 1, 0, 2 Re z, 2 Im z) / (|z|² + 1)` and
`∞ ↦ (1, 0, 0, 0)`. -/
def embed (x : OnePoint ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  x.elim zPt fun z => ⟨planeVec z, mem_sphere_zero_iff_norm.2 (norm_planeVec z)⟩

/-- The point at infinity goes to `(1, 0, 0, 0)`. -/
theorem embed_infty : embed ∞ = zPt := rfl

/-- The coordinates of the image of a point of the plane. -/
theorem coe_embed_coe (z : ℂ) :
    ((embed (z : OnePoint ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = planeVec z := rfl

/-- The coordinates of the point `(1, 0, 0, 0)`. -/
theorem coe_zPt : (zPt : EuclideanSpace ℝ (Fin 4)) = !₂[1, 0, 0, 0] := by
  rw [zPt, coe_unknot, Real.cos_zero, Real.sin_zero]

/-- The coordinates of the point `(-1, 0, 0, 0)`. -/
theorem coe_wPt : (wPt : EuclideanSpace ℝ (Fin 4)) = !₂[-1, 0, 0, 0] := by
  rw [wPt, coe_unknot, Real.cos_pi, Real.sin_pi]

/-- The origin of the plane goes to `(-1, 0, 0, 0)`. -/
theorem embed_zero : embed ((0 : ℂ) : OnePoint ℂ) = wPt := by
  refine Subtype.ext ?_
  rw [coe_embed_coe, coe_wPt, planeVec]
  simp

/-- The stereographic parametrisation of the plane is continuous. -/
theorem continuous_planeVec : Continuous planeVec := by
  have hn : Continuous fun z : ℂ => ‖z‖ ^ 2 + 1 := by fun_prop
  have h0 : ∀ z : ℂ, ‖z‖ ^ 2 + 1 ≠ 0 := fun z => by positivity
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (by fun_prop : Continuous fun z : ℂ => ‖z‖ ^ 2 - 1).div hn h0
  · exact continuous_const
  · exact (by fun_prop : Continuous fun z : ℂ => 2 * z.re).div hn h0
  · exact (by fun_prop : Continuous fun z : ℂ => 2 * z.im).div hn h0

/-- Far from the origin the points `planeVec z` approach `(1, 0, 0, 0)`. -/
theorem tendsto_planeVec :
    Tendsto planeVec (cocompact ℂ) (𝓝 (!₂[1, 0, 0, 0] : EuclideanSpace ℝ (Fin 4))) := by
  have hn : Tendsto (fun z : ℂ => ‖z‖) (cocompact ℂ) atTop := tendsto_norm_cocompact_atTop
  have hsq : Tendsto (fun z : ℂ => ‖z‖ ^ 2 + 1) (cocompact ℂ) atTop :=
    tendsto_atTop_add_const_right _ _ ((tendsto_pow_atTop two_ne_zero).comp hn)
  have hinv : Tendsto (fun z : ℂ => 2 / (‖z‖ ^ 2 + 1)) (cocompact ℂ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsq
  have hdiv : Tendsto (fun z : ℂ => 2 / ‖z‖) (cocompact ℂ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn
  have hb : ∀ z : ℂ, ∀ t : ℝ, |t| ≤ ‖z‖ → ‖2 * t / (‖z‖ ^ 2 + 1)‖ ≤ 2 / ‖z‖ := by
    intro z t ht
    have hp : (0 : ℝ) < ‖z‖ ^ 2 + 1 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_two, abs_of_pos hp]
    rcases (norm_nonneg z).eq_or_lt with h | h
    · rw [← h] at ht
      rw [abs_nonpos_iff.1 ht, ← h]
      simp
    · rw [div_le_div_iff₀ hp h]
      nlinarith [abs_nonneg t]
  refine (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp (tendsto_pi_nhds.2 fun i => ?_)
  fin_cases i
  · have h1 : Tendsto (fun z : ℂ => 1 - 2 / (‖z‖ ^ 2 + 1)) (cocompact ℂ) (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hinv
    rw [sub_zero] at h1
    refine h1.congr fun z => ?_
    have hp : (‖z‖ ^ 2 + 1 : ℝ) ≠ 0 := by positivity
    simp only [Fin.zero_eta, Matrix.cons_val_zero]
    field_simp
    ring
  · exact tendsto_const_nhds
  · exact squeeze_zero_norm (fun z => hb z z.re (Complex.abs_re_le_norm z)) hdiv
  · exact squeeze_zero_norm (fun z => hb z z.im (Complex.abs_im_le_norm z)) hdiv

/-- The embedding of the Riemann sphere is continuous. -/
theorem continuous_embed : Continuous embed := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  induction x using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty', coclosedCompact_eq_cocompact]
    refine tendsto_subtype_rng.2 ?_
    rw [embed_infty, coe_zPt]
    exact tendsto_planeVec
  | coe z =>
    rw [OnePoint.continuousAt_coe]
    exact (continuous_planeVec.subtype_mk _).continuousAt

/-- The coordinates of `planeVec z`. -/
theorem planeVec_zero (z : ℂ) : planeVec z 0 = (‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1) := rfl

/-- The coordinates of `planeVec z`. -/
theorem planeVec_one (z : ℂ) : planeVec z 1 = 0 := rfl

/-- The coordinates of `planeVec z`. -/
theorem planeVec_two (z : ℂ) : planeVec z 2 = 2 * z.re / (‖z‖ ^ 2 + 1) := rfl

/-- The coordinates of `planeVec z`. -/
theorem planeVec_three (z : ℂ) : planeVec z 3 = 2 * z.im / (‖z‖ ^ 2 + 1) := rfl

/-- The stereographic parametrisation of the plane is injective. -/
theorem planeVec_injective : Function.Injective planeVec := by
  intro z z' h
  have hp : (0 : ℝ) < ‖z‖ ^ 2 + 1 := by positivity
  have hp' : (0 : ℝ) < ‖z'‖ ^ 2 + 1 := by positivity
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h
  have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h
  simp only [planeVec_zero, planeVec_two, planeVec_three] at h0 h2 h3
  rw [div_eq_div_iff hp.ne' hp'.ne'] at h0 h2 h3
  have ht : ‖z‖ ^ 2 = ‖z'‖ ^ 2 := by linarith
  rw [ht] at h2 h3
  have hre : z.re = z'.re := by
    have := mul_right_cancel₀ hp'.ne' h2
    linarith
  have him : z.im = z'.im := by
    have := mul_right_cancel₀ hp'.ne' h3
    linarith
  exact Complex.ext hre him

/-- No point of the plane goes to `(1, 0, 0, 0)`. -/
theorem planeVec_ne (z : ℂ) : planeVec z ≠ !₂[1, 0, 0, 0] := by
  intro h
  have hp : (0 : ℝ) < ‖z‖ ^ 2 + 1 := by positivity
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
  simp only [planeVec_zero] at h0
  rw [div_eq_iff hp.ne'] at h0
  simp at h0
  linarith

/-- The embedding of the Riemann sphere is injective. -/
theorem embed_injective : Function.Injective embed := by
  intro x y h
  have hz : ∀ z : ℂ, embed (z : OnePoint ℂ) ≠ embed ∞ := fun z hzz => by
    have := congrArg (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) hzz
    rw [coe_embed_coe, embed_infty, coe_zPt] at this
    exact planeVec_ne z this
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe z => exact absurd h.symm (hz z)
  | coe z =>
    induction y using OnePoint.rec with
    | infty => exact absurd h (hz z)
    | coe z' =>
      have := congrArg (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) h
      rw [coe_embed_coe, coe_embed_coe] at this
      rw [planeVec_injective this]

/-- The Riemann sphere is embedded in the 3-sphere. -/
theorem isEmbedding_embed : IsEmbedding embed :=
  (continuous_embed.isClosedEmbedding embed_injective).isEmbedding

/-- The image of the Riemann sphere is the equatorial sphere `x₁ = 0`, the intersection of the
two hemispheres. -/
theorem range_embed : range embed = lower ∩ upper := by
  ext y
  rw [mem_inter_iff, mem_lower_iff, mem_upper_iff]
  constructor
  · rintro ⟨x, rfl⟩
    induction x using OnePoint.rec with
    | infty =>
      rw [embed_infty, coe_zPt]
      simp
    | coe z =>
      rw [coe_embed_coe, planeVec_one]
      exact ⟨le_rfl, le_rfl⟩
  · rintro ⟨h1, h2⟩
    have h1' : (y : EuclideanSpace ℝ (Fin 4)) 1 = 0 := le_antisymm h2 h1
    have hs := sum_sq y
    rw [h1'] at hs
    set y0 := (y : EuclideanSpace ℝ (Fin 4)) 0 with hy0
    set y2 := (y : EuclideanSpace ℝ (Fin 4)) 2 with hy2
    set y3 := (y : EuclideanSpace ℝ (Fin 4)) 3 with hy3
    by_cases h0 : y0 = 1
    · refine ⟨∞, Subtype.ext ?_⟩
      rw [embed_infty, coe_zPt]
      rw [h0] at hs
      have h2' : y2 = 0 := by nlinarith [sq_nonneg y2, sq_nonneg y3]
      have h3' : y3 = 0 := by nlinarith [sq_nonneg y2, sq_nonneg y3]
      ext i
      fin_cases i
      · exact h0.symm
      · exact h1'.symm
      · exact h2'.symm
      · exact h3'.symm
    · have hne : 1 - y0 ≠ 0 := fun h => h0 (by linarith)
      set z : ℂ := ⟨y2 / (1 - y0), y3 / (1 - y0)⟩ with hz
      have hn : ‖z‖ ^ 2 = (1 + y0) / (1 - y0) := by
        rw [norm_sq_eq, hz]
        simp only
        rw [eq_div_iff hne]
        field_simp
        nlinarith
      have hadd : ‖z‖ ^ 2 + 1 = 2 / (1 - y0) := by
        rw [hn]
        field_simp
        ring
      have hsub : ‖z‖ ^ 2 - 1 = 2 * y0 / (1 - y0) := by
        rw [hn]
        field_simp
        ring
      refine ⟨(z : OnePoint ℂ), Subtype.ext ?_⟩
      rw [coe_embed_coe]
      ext i
      fin_cases i
      · change planeVec z 0 = y0
        rw [planeVec_zero, hadd, hsub]
        field_simp
      · exact h1'.symm
      · change planeVec z 2 = y2
        rw [planeVec_two, hadd, hz]
        simp only
        field_simp
      · change planeVec z 3 = y3
        rw [planeVec_three, hadd, hz]
        simp only
        field_simp

/-- The image of the point with the coordinate `z`, in the form used for both coordinates of the
Riemann sphere. -/
theorem planeVec_eq (z : ℂ) :
    planeVec z = !₂[1 * (z.re ^ 2 + z.im ^ 2 - 1) / (z.re ^ 2 + z.im ^ 2 + 1), 0,
      2 * z.re / (z.re ^ 2 + z.im ^ 2 + 1), 1 * (2 * z.im) / (z.re ^ 2 + z.im ^ 2 + 1)] := by
  rw [planeVec, norm_sq_eq, one_mul, one_mul]

/-- A map of the Riemann sphere into the 3-sphere with the coordinates of the inverse of the
stereographic projection is the embedding `embed`. -/
theorem eq_embed {ι : OnePoint ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hι : ∀ z : ℂ, (ι (z : OnePoint ℂ) : EuclideanSpace ℝ (Fin 4)) =
      !₂[(‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1), 0, 2 * z.re / (‖z‖ ^ 2 + 1), 2 * z.im / (‖z‖ ^ 2 + 1)])
    (hι' : (ι ∞ : EuclideanSpace ℝ (Fin 4)) = !₂[1, 0, 0, 0]) : ι = embed := by
  funext x
  refine Subtype.ext ?_
  induction x using OnePoint.rec with
  | infty => rw [hι', embed_infty, coe_zPt]
  | coe z => rw [hι z, coe_embed_coe, planeVec]

/-- The lower hemisphere is the set `0 ≤ x₁`. -/
theorem lower_eq : lower = {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
    0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 1} :=
  Set.ext mem_lower_iff

/-- The upper hemisphere is the set `x₁ ≤ 0`. -/
theorem upper_eq : upper = {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
    (x : EuclideanSpace ℝ (Fin 4)) 1 ≤ 0} :=
  Set.ext mem_upper_iff

end SphereDiagram

end HeegaardFloer
