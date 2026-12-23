/-
Two saddles in `ℝ × S³` that can be moved in time against each other.
-/
import Canon.Lemmas.InstantonFloer.CubeExample.Profile
import Canon.Lemmas.InstantonFloer.MovingTorus
import Canon.Lemmas.InstantonFloer.SurfaceCurves
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.ExactStructure
import Mathlib.Algebra.Order.Star.Real

/-!
# Two saddles

The curve `x₁² = x₂²` on the 2-sphere `x₃ = 0` in `S³` consists of two great circles, which cross at
the points `1` and `-1`.  Each crossing can be resolved in two ways.  The surfaces here are
cobordisms between the resolutions: near `1` they follow `x₁² - x₂² = p(t) / 8` and near `-1` they
follow `x₁² - x₂² = q(t) / 8`, for functions `p` and `q` with values in `[-1, 1]`.  Where such a
function crosses zero there is a saddle.

## Main definitions and results

* `SaddlePair.equation p q`, `SaddlePair.surface p q`: the surface and its equation.
* `SaddlePair.isSurface`, `SaddlePair.isOrbifoldMetricAlong`: it is a surface, with an orbifold
  metric.
* `SaddlePair.forall_curve_iff`, `SaddlePair.exists_curve`: the critical points of the time are
  saddles.
-/

open Filter Function FurtherProofs.SingularCube Set SingularInstanton Topology
open SingularInstanton.MovingTorus (contDiff_coord hasDerivAt_coord)
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SaddlePair

/-- The weight of a pole: `1` for `s ≥ 3/4` and `0` for `s ≤ 1/2`. -/
def weight (s : ℝ) : ℝ := Real.smoothTransition (4 * s - 2)

/-- The height over the crossing at `1`, which is `p`, and over that at `-1`, which is `q`. -/
def height (p q : ℝ → ℝ) (t s : ℝ) : ℝ := p t * weight s + q t * weight (-s)

/-- The equation of the two saddles. -/
def equation (p q : ℝ → ℝ) (t : ℝ) (x : ℍ[ℝ]) : ℂ :=
  ⟨x.imI ^ 2 - x.imJ ^ 2 - height p q t x.re / 8, x.imK⟩

/-- The two saddles. -/
def surface (p q : ℝ → ℝ) : Set (ℝ × ℍ[ℝ]) := {z | ‖z.2‖ = 1 ∧ equation p q z.1 z.2 = 0}

/-- The metric `M` plus the cone form of the equation. -/
def gram (M : Gram4) (p q : ℝ → ℝ) : Gram4 := fun t x => M t x + surfaceConeForm (equation p q) t x

theorem weight_of_ge {s : ℝ} (h : 3 / 4 ≤ s) : weight s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem weight_of_le {s : ℝ} (h : s ≤ 1 / 2) : weight s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem contDiff_weight : ContDiff ℝ ∞ weight :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

variable {p q : ℝ → ℝ}

theorem height_of_ge {t s : ℝ} (h : 3 / 4 ≤ s) : height p q t s = p t := by
  rw [height, weight_of_ge h, weight_of_le (by linarith), mul_one, mul_zero, add_zero]

theorem height_of_le {t s : ℝ} (h : s ≤ -(3 / 4)) : height p q t s = q t := by
  rw [height, weight_of_ge (s := -s) (by linarith), weight_of_le (by linarith), mul_one, mul_zero,
    zero_add]

/-- The surface passes through `1` at the zeros of `p`, and through `-1` at those of `q`. -/
theorem mem_surface_one {t : ℝ} : (t, 1) ∈ surface p q ↔ p t = 0 := by
  simp [surface, equation, height_of_ge (p := p) (q := q) (t := t) (s := 1) (by norm_num),
    Complex.ext_iff]

theorem mem_surface_neg_one {t : ℝ} : (t, -1) ∈ surface p q ↔ q t = 0 := by
  simp [surface, equation, height_of_le (p := p) (q := q) (t := t) (s := -1) (by norm_num),
    Complex.ext_iff]

/-- The height is at most one. -/
theorem abs_height_le (hp : ∀ t, |p t| ≤ 1) (hq : ∀ t, |q t| ≤ 1) (t s : ℝ) :
    |height p q t s| ≤ 1 := by
  have h0 (s) : |weight s| ≤ 1 := by
    rw [weight, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have h1 {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ ha (abs_nonneg _) hb
  rcases le_total s (1 / 2) with h | h
  · rw [height, weight_of_le h, mul_zero, zero_add]
    exact h1 (hq t) (h0 _)
  · rw [height, weight_of_le (s := -s) (by linarith), mul_zero, add_zero]
    exact h1 (hp t) (h0 _)

section Smooth

variable (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
include hp hq

theorem contDiff_height : ContDiff ℝ ∞ fun z : ℝ × ℝ => height p q z.1 z.2 :=
  ((hp.comp contDiff_fst).mul (contDiff_weight.comp contDiff_snd)).add
    ((hq.comp contDiff_fst).mul (contDiff_weight.comp contDiff_snd.neg))

/-- The equation is smooth. -/
theorem contDiff_equation : ContDiff ℝ ∞ fun z : ℝ × ℍ[ℝ] => equation p q z.1 z.2 := by
  obtain ⟨h0, h1, h2, h3⟩ := contDiff_coord
  have h4 : ContDiff ℝ ∞ fun z : ℝ × ℍ[ℝ] =>
      z.2.imI ^ 2 - z.2.imJ ^ 2 - height p q z.1 z.2.re / 8 :=
    (((h1.comp contDiff_snd).pow 2).sub ((h2.comp contDiff_snd).pow 2)).sub
      (((contDiff_height hp hq).comp (contDiff_fst.prodMk (h0.comp contDiff_snd))).div_const 8)
  exact (Complex.equivRealProdCLM.symm.contDiff.comp (h4.prodMk (h3.comp contDiff_snd)))

end Smooth

/-- The vector `v` at the point `z` has the image `d` under the differential of the equation. -/
private def HasImage (p q : ℝ → ℝ) (z v : ℝ × ℍ[ℝ]) (d : ℂ) : Prop :=
  HasDerivAt (fun s : ℝ => equation p q (z.1 + s * v.1) (z.2 + s • v.2)) d 0

/-- A line through a point of the sphere gives the image of its direction. -/
private theorem hasImage {z v : ℝ × ℍ[ℝ]} {h' : ℝ}
    (h : HasDerivAt (fun s : ℝ => height p q (z.1 + s * v.1) (z.2.re + s * v.2.re)) h' 0) :
    HasImage p q z v
      ⟨2 * z.2.imI * v.2.imI - 2 * z.2.imJ * v.2.imJ - h' / 8, v.2.imK⟩ := by
  have h2 (a b : ℝ) : HasDerivAt (fun s : ℝ => a + s * b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  have h1 (a b : ℝ) : HasDerivAt (fun s : ℝ => (a + s * b) ^ 2) (2 * a * b) 0 := by
    simpa using (h2 a b).fun_pow 2
  have h3 := (((h1 z.2.imI v.2.imI).sub (h1 z.2.imJ v.2.imJ)).sub (h.div_const 8)).prodMk
    (h2 z.2.imK v.2.imK)
  exact (Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h3)

/-- The image under the derivative. -/
private theorem HasImage.eq {z v : ℝ × ℍ[ℝ]} {d : ℂ} (h : HasImage p q z v d)
    {D : ℝ × ℍ[ℝ] →L[ℝ] ℂ} (hD : HasFDerivAt (fun z : ℝ × ℍ[ℝ] => equation p q z.1 z.2) D z) :
    D v = d := by
  have h1 : HasDerivAt (fun s : ℝ => z + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  exact (hD.comp_hasDerivAt_of_eq 0 h1 (by simp)).unique h

/-- Near the poles the height does not depend on the point. -/
private theorem hasDerivAt_height {t a b : ℝ} (h : 7 / 8 ≤ a ^ 2) :
    HasDerivAt (fun s : ℝ => height p q (t + s * 0) (a + s * b)) 0 0 := by
  have h2 : Tendsto (fun s : ℝ => a + s * b) (𝓝 0) (𝓝 a) := by
    simpa using
      ((continuous_id.mul continuous_const).const_add a (f := fun s : ℝ => s * b)).tendsto 0
  rcases le_total 0 a with h0 | h0
  · refine (hasDerivAt_const (0 : ℝ) (p t)).congr_of_eventuallyEq ?_
    filter_upwards [h2.eventually (lt_mem_nhds (show 3 / 4 < a by nlinarith))] with s hs
    rw [height_of_ge hs.le, mul_zero, add_zero]
  · refine (hasDerivAt_const (0 : ℝ) (q t)).congr_of_eventuallyEq ?_
    filter_upwards [h2.eventually (gt_mem_nhds (show a < -(3 / 4) by nlinarith))] with s hs
    rw [height_of_le hs.le, mul_zero, add_zero]

/-- The equations of a point of the surface. -/
private theorem coords {z : ℝ × ℍ[ℝ]} (hz : z ∈ surface p q) :
    z.2.re ^ 2 + z.2.imI ^ 2 + z.2.imJ ^ 2 = 1 ∧ z.2.imK = 0 ∧
      z.2.imI ^ 2 - z.2.imJ ^ 2 = height p q z.1 z.2.re / 8 := by
  have h1 : z.2.re ^ 2 + z.2.imI ^ 2 + z.2.imJ ^ 2 + z.2.imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hz.1, one_mul]
  have h2 : z.2.imK = 0 := congrArg Complex.im hz.2
  have h3 : z.2.imI ^ 2 - z.2.imJ ^ 2 - height p q z.1 z.2.re / 8 = 0 := congrArg Complex.re hz.2
  rw [h2] at h1
  exact ⟨by linarith, h2, by linarith⟩

/-- Off the poles a tangent vector of the sphere changes the real part of the equation only. -/
private theorem exists_hasImage (hp : ∀ t, |p t| ≤ 1) (hq : ∀ t, |q t| ≤ 1) {z : ℝ × ℍ[ℝ]}
    (hz : z ∈ surface p q) (h : z.2.imI ≠ 0 ∨ z.2.imJ ≠ 0) :
    ∃ (y : ℍ[ℝ]) (r : ℝ), ⟪z.2, y⟫ = 0 ∧ r ≠ 0 ∧ HasImage p q z (0, y) r := by
  obtain ⟨h1, h2, h3⟩ := coords hz
  have h4 := abs_le.1 (abs_height_le hp hq z.1 z.2.re)
  by_cases hbc : z.2.imI * z.2.imJ = 0
  · -- on an axis the point is near a pole
    have h5 : 7 / 8 ≤ z.2.re ^ 2 := by
      rcases mul_eq_zero.1 hbc with h5 | h5 <;> rw [h5] at h1 h3 <;> nlinarith
    refine ⟨⟨-(z.2.imI ^ 2 + z.2.imJ ^ 2), z.2.re * z.2.imI, z.2.re * z.2.imJ, 0⟩,
      2 * z.2.re * (z.2.imI ^ 2 - z.2.imJ ^ 2), ?_, ?_, ?_⟩
    · refine (inner_eq_components _ _).trans ?_
      dsimp only
      ring
    · refine mul_ne_zero (mul_ne_zero two_ne_zero fun h6 => ?_) ?_
      · rw [h6] at h5
        norm_num at h5
      · rcases mul_eq_zero.1 hbc with h6 | h6 <;> rw [h6] at h ⊢ <;> simpa using h
    · convert hasImage (p := p) (q := q) (z := z) (v := (0, ⟨_, _, _, 0⟩)) (hasDerivAt_height h5)
        using 1
      refine Complex.ext ((Complex.ofReal_re _).trans ?_) rfl
      dsimp only
      ring
  · refine ⟨⟨0, -z.2.imJ, z.2.imI, 0⟩, -(4 * (z.2.imI * z.2.imJ)), ?_, ?_, ?_⟩
    · refine (inner_eq_components _ _).trans ?_
      dsimp only
      ring
    · exact neg_ne_zero.2 (mul_ne_zero four_ne_zero hbc)
    · have h6 : HasDerivAt (fun s : ℝ => height p q (z.1 + s * 0) (z.2.re + s * 0)) 0 0 := by
        simpa using hasDerivAt_const (0 : ℝ) (height p q z.1 z.2.re)
      convert hasImage (p := p) (q := q) (z := z) (v := (0, ⟨0, -z.2.imJ, z.2.imI, 0⟩)) h6 using 1
      refine Complex.ext ((Complex.ofReal_re _).trans ?_) rfl
      dsimp only
      ring

/-- The image of the direction of time at a pole. -/
private theorem hasImage_time (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) {z : ℝ × ℍ[ℝ]}
    (hz : z ∈ surface p q) (hI : z.2.imI = 0) (hJ : z.2.imJ = 0) :
    (z.2 = 1 ∧ p z.1 = 0 ∧ HasImage p q z (1, 0) (-(deriv p z.1 / 8) : ℝ)) ∨
      z.2 = -1 ∧ q z.1 = 0 ∧ HasImage p q z (1, 0) (-(deriv q z.1 / 8) : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := coords hz
  rw [hI, hJ] at h1 h3
  have h5 {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
      (h : ∀ t, height p q t z.2.re = f t) : f z.1 = 0 ∧
        HasImage p q z (1, 0) (-(deriv f z.1 / 8) : ℝ) := by
    refine ⟨by rw [← h]; linarith, ?_⟩
    have h6 : HasDerivAt (fun s : ℝ => height p q (z.1 + s * 1) (z.2.re + s * 0))
        (deriv f z.1) 0 := by
      simp only [mul_one, mul_zero, add_zero, h]
      have h7 := (hf.differentiable (by simp) z.1).hasDerivAt
      simpa using HasDerivAt.comp_const_add z.1 0 (by simpa using h7)
    convert hasImage (p := p) (q := q) (z := z) (v := (1, 0)) h6 using 1
    refine Complex.ext ((Complex.ofReal_re _).trans ?_) rfl
    simp
  have h4 : (z.2.re - 1) * (z.2.re + 1) = 0 := by linarith
  rcases mul_eq_zero.1 h4 with h4 | h4
  · have h6 : z.2.re = 1 := by linarith
    exact .inl ⟨Quaternion.ext _ _ h6 hI hJ h2, h5 hp fun t => height_of_ge (by rw [h6]; norm_num)⟩
  · have h6 : z.2.re = -1 := by linarith
    exact .inr ⟨Quaternion.ext _ _ h6 (by simpa using hI) (by simpa using hJ) (by simpa using h2),
      h5 hq fun t => height_of_le (by rw [h6]; norm_num)⟩

/-- The functions of the two saddles: smooth, at most one, and nowhere stationary at zero. -/
structure IsProfile (p : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ p
  abs_le_one : ∀ t, |p t| ≤ 1
  deriv_ne_zero : ∀ t, p t = 0 → deriv p t ≠ 0

/-- The cone form moves with the function. -/
private theorem surfaceConeForm_congr {ζ ζ' : ℝ → ℍ[ℝ] → ℂ} {c t : ℝ} {x : ℍ[ℝ]}
    (h : ∀ᶠ z in 𝓝 (t, x), ζ (z.1 - c) z.2 = ζ' z.1 z.2) :
    surfaceConeForm ζ (t - c) x = surfaceConeForm ζ' t x := by
  have h1 (w : Fin 4 → ℝ) : surfaceDeriv ζ (t - c, x) w = surfaceDeriv ζ' (t, x) w := by
    have h2 (k : Fin 3) : frameDeriv k (ζ (t - c)) x = frameDeriv k (ζ' t) x := by
      refine EventuallyEq.deriv_eq ?_
      have h3 := (hasDerivAt_frameCurve x (imUnit k)).continuousAt.tendsto
      rw [frameCurve_zero] at h3
      exact (tendsto_const_nhds.prodMk_nhds h3).eventually h
    have h3 : deriv (fun s => ζ s x) (t - c) = deriv (fun s => ζ' s x) t := by
      rw [← deriv_comp_sub_const (f := fun s => ζ s x)]
      exact EventuallyEq.deriv_eq
        ((tendsto_id.prodMk_nhds (tendsto_const_nhds (x := x))).eventually h)
    simp only [surfaceDeriv, h2, h3]
  ext μ ν
  simp only [surfaceConeForm, Matrix.of_apply, h1, h.self_of_nhds]

variable {p' q' : ℝ → ℝ}

/-- On one side of the sphere only the function of the saddle there matters. -/
theorem equation_eq_left (t : ℝ) {x : ℍ[ℝ]} (hx : -(1 / 2) ≤ x.re) :
    equation p q t x = equation p q' t x := by
  rw [equation, equation, height, height, weight_of_le (s := -x.re) (by linarith), mul_zero,
    mul_zero]

theorem equation_eq_right (t : ℝ) {x : ℍ[ℝ]} (hx : x.re ≤ 1 / 2) :
    equation p q t x = equation p' q t x := by
  rw [equation, equation, height, height, weight_of_le hx, mul_zero, mul_zero]

/-- The round metric of `ℝ × S³` with the lengths in the direction of time multiplied by `1 + e`. -/
def stretched (e : ℝ → ℍ[ℝ] → ℝ) : Gram4 := fun t x => 1 + Matrix.single 0 0 (e t x)

/-- It is a smooth Riemannian metric. -/
theorem posDef_stretched {e : ℝ → ℍ[ℝ] → ℝ} {t : ℝ} {x : ℍ[ℝ]} (h : -1 < e t x) :
    (stretched e t x).PosDef := by
  have h1 : stretched e t x = Matrix.diagonal (Fin.cons (1 + e t x) 1) := by
    ext μ ν
    refine Fin.cases (Fin.cases ?_ (fun l => ?_) ν) (fun k => Fin.cases ?_ (fun l => ?_) ν) μ <;>
      simp [stretched, Matrix.diagonal_apply, Matrix.one_apply, (Fin.succ_ne_zero _).symm]
  rw [h1, Matrix.posDef_diagonal_iff]
  exact Fin.cases (by simpa using by linarith) fun _ => one_pos

theorem contDiffOn_stretched {e : ℝ → ℍ[ℝ] → ℝ}
    (h : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => e p.1 (‖p.2‖⁻¹ • p.2)) {p | p.2 ≠ 0}) (μ ν : Fin 4) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => stretched e p.1 (‖p.2‖⁻¹ • p.2) μ ν) {p | p.2 ≠ 0} := by
  simp only [stretched, Matrix.add_apply, Matrix.single_apply]
  refine contDiffOn_const.add ?_
  split_ifs
  exacts [h, contDiffOn_const]

/-- The length of `∂/∂t` in the metric of the saddles. -/
theorem lt_gram_stretched {e : ℝ → ℍ[ℝ] → ℝ} {t : ℝ} {x : ℍ[ℝ]} (h : 0 < e t x) :
    1 < gram (stretched e) p q t x 0 0 := by
  have h1 : 0 ≤ surfaceConeForm (equation p q) t x 0 0 := by
    rw [surfaceConeForm, Matrix.of_apply, Complex.mul_conj, Complex.ofReal_re]
    exact div_nonneg (Complex.normSq_nonneg _) (by positivity)
  simp only [gram, stretched, Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply_same]
  linarith

/-- The metric moves with `M` and the equation. -/
theorem gram_congr {M M' : Gram4} {c t : ℝ} {x : ℍ[ℝ]} (hM : M (t - c) x = M' t x)
    (h : ∀ᶠ z in 𝓝 (t, x), equation p q (z.1 - c) z.2 = equation p' q' z.1 z.2) :
    gram M p q (t - c) x = gram M' p' q' t x := by
  rw [gram, gram, hM, surfaceConeForm_congr h]

/-- Where the equation does not depend on the time and `M` is a product, the metric is a product. -/
theorem gram_eq_productGram {M : Gram4} {m : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ} {x : ℍ[ℝ]}
    (hM : M t x = productGram m) (h : ∀ᶠ s in 𝓝 t, equation p q s x = equation p q t x) :
    gram M p q t x =
      productGram fun k l => m k l + surfaceConeForm (equation p q) t x k.succ l.succ := by
  have h1 : surfaceDeriv (equation p q) (t, x) (Pi.single 0 1) = 0 := by
    have h2 : deriv (fun s => equation p q s x) t = 0 := by
      rw [EventuallyEq.deriv_eq h, deriv_const]
    simp [surfaceDeriv, h2]
  ext μ ν
  refine Fin.cases (Fin.cases ?_ (fun l => ?_) ν) (fun k => Fin.cases ?_ (fun l => ?_) ν) μ
  · simp [gram, hM, productGram, surfaceConeForm, h1]
  · simp [gram, hM, productGram, surfaceConeForm, h1]
  · simp [gram, hM, productGram, surfaceConeForm, h1]
  · simp [gram, hM, productGram]

variable (hp : IsProfile p) (hq : IsProfile q)
include hp hq

/-- The equation is regular. -/
theorem surjective_surfaceDeriv {z : ℝ × ℍ[ℝ]} (hz : z ∈ surface p q) :
    Surjective (surfaceDeriv (equation p q) z) := by
  have hD := ((contDiff_equation hp.1 hq.1).differentiable (by simp) z).hasFDerivAt
  obtain ⟨v, r, h1, h2, h3⟩ : ∃ (v : ℝ × ℍ[ℝ]) (r : ℝ), ⟪z.2, v.2⟫ = 0 ∧ r ≠ 0 ∧
      HasImage p q z v r := by
    by_cases h : z.2.imI = 0 ∧ z.2.imJ = 0
    · rcases hasImage_time hp.1 hq.1 hz h.1 h.2 with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
      · exact ⟨_, _, inner_zero_right _, neg_ne_zero.2 (div_ne_zero (hp.3 _ h1) (by norm_num)), h2⟩
      · exact ⟨_, _, inner_zero_right _, neg_ne_zero.2 (div_ne_zero (hq.3 _ h1) (by norm_num)), h2⟩
    · obtain ⟨y, r, h⟩ := exists_hasImage hp.2 hq.2 hz (by tauto)
      exact ⟨(0, y), r, h⟩
  have h4 : HasImage p q z (0, imUnit 2) Complex.I := by
    have h5 : HasDerivAt (fun s : ℝ =>
        height p q (z.1 + s * 0) (z.2.re + s * (imUnit 2).re)) 0 0 := by
      simpa [re_imUnit] using hasDerivAt_const (0 : ℝ) (height p q z.1 z.2.re)
    convert hasImage (p := p) (q := q) (z := z) (v := (0, imUnit 2)) h5 using 1
    simp [imUnit, Complex.ext_iff]
  intro d
  have h5 : ⟪z.2, ((d.re / r) • v + d.im • ((0 : ℝ), imUnit 2)).2⟫ = 0 := by
    have h6 : ⟪z.2, imUnit 2⟫ = 0 := by
      rw [real_inner_comm, ← (MovingTorus.coord_eq_inner z.2).2.2.2]
      exact (coords hz).2.1
    simp [inner_add_right, inner_smul_right, h1, h6]
  obtain ⟨w, hw, -⟩ := exists_ofComponents_eq hz.1 h5
  refine ⟨w, (surfaceDeriv_eq_of_hasFDerivAt hD w).trans ?_⟩
  rw [hw, map_add, map_smul, map_smul, h3.eq hD, h4.eq hD]
  apply Complex.ext <;> simp [h2]

/-- **The two saddles** are a surface with one equation. -/
theorem isSurfaceFunctionOn : IsSurfaceFunctionOn (surface p q) univ (equation p q) := by
  refine ⟨isOpen_univ, ?_, fun t x hx _ => ⟨fun h => ⟨hx, h⟩, And.right⟩, fun z hz =>
    surjective_surfaceDeriv hp hq hz.1⟩
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => (p.1, ‖p.2‖⁻¹ • p.2))
      {p | p.2 ≠ 0 ∧ (p.1, ‖p.2‖⁻¹ • p.2) ∈ univ} := fun p hp =>
    (contDiffAt_fst.prodMk (((contDiffAt_norm ℝ hp.1).comp p contDiffAt_snd |>.inv
      (norm_ne_zero_iff.2 hp.1)).smul contDiffAt_snd)).contDiffWithinAt
  exact (contDiff_equation hp.1 hq.1).comp_contDiffOn h1

theorem isSurface : IsSurface (surface p q) :=
  ⟨fun _ h => h.1, fun _ _ _ => ⟨univ, _, trivial, isSurfaceFunctionOn hp hq⟩⟩

/-- **The metric** is an orbifold metric along the surface. -/
theorem isOrbifoldMetricAlong {M : Gram4}
    (hM : ∀ μ ν, ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => M p.1 (‖p.2‖⁻¹ • p.2) μ ν) {p | p.2 ≠ 0})
    (hpos : ∀ t x, ‖x‖ = 1 → (M t x).PosDef) :
    IsOrbifoldMetricAlong (surface p q) (gram M p q) :=
  isOrbifoldMetricAlong_of_cone fun _ _ _ => ⟨univ, equation p q, M, fun _ _ => 1,
    trivial, isSurfaceFunctionOn hp hq, fun μ ν => (hM μ ν).mono fun _ h => h.1, contDiffOn_const,
    fun t x hx _ => ⟨hpos t x hx, zero_le_one, fun _ => one_pos, fun _ => by rw [one_smul]; rfl⟩⟩

/-- **The critical points of the time** are the saddles: the points over `1` where `p` vanishes,
and those over `-1` where `q` does. -/
theorem forall_surfaceDeriv_iff {z : ℝ × ℍ[ℝ]} (hz : z ∈ surface p q) :
    (∀ c, surfaceDeriv (equation p q) z c = 0 → c 0 = 0) ↔
      z.2 = 1 ∧ p z.1 = 0 ∨ z.2 = -1 ∧ q z.1 = 0 := by
  have hD := ((contDiff_equation hp.1 hq.1).differentiable (by simp) z).hasFDerivAt
  by_cases h : z.2.imI = 0 ∧ z.2.imJ = 0
  · have key {r : ℝ} (hr : r ≠ 0) (h1 : HasImage p q z (1, 0) r) (h2 : 7 / 8 ≤ z.2.re ^ 2) (c)
        (hc : surfaceDeriv (equation p q) z c = 0) : c 0 = 0 := by
      have h3 := hasImage (p := p) (q := q) (z := z) (v := (0, (ofComponents z c).2))
        (hasDerivAt_height h2)
      have h4 : ofComponents z c = c 0 • ((1 : ℝ), (0 : ℍ[ℝ])) + (0, (ofComponents z c).2) := by
        ext : 1 <;> simp [ofComponents]
      rw [surfaceDeriv_eq_of_hasFDerivAt hD, h4, map_add, map_smul, h1.eq hD, h3.eq hD, h.1,
        h.2] at hc
      simpa [hr] using congrArg Complex.re hc
    rcases hasImage_time hp.1 hq.1 hz h.1 h.2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨fun _ => .inl ⟨h1, h2⟩, fun _ => key (neg_ne_zero.2 (div_ne_zero (hp.3 _ h2)
        (by norm_num))) h3 (by rw [h1]; norm_num)⟩
    · exact ⟨fun _ => .inr ⟨h1, h2⟩, fun _ => key (neg_ne_zero.2 (div_ne_zero (hq.3 _ h2)
        (by norm_num))) h3 (by rw [h1]; norm_num)⟩
  · refine ⟨fun h1 => ?_, ?_⟩
    · obtain ⟨y, r, h2, h3, h4⟩ := exists_hasImage hp.2 hq.2 hz (by tauto)
      have h5 : HasDerivAt (fun s : ℝ => height p q (z.1 + s * 1) (z.2.re + s * 0))
          (deriv (fun s : ℝ => height p q (z.1 + s) z.2.re) 0) 0 := by
        simp only [mul_one, mul_zero, add_zero]
        exact (((contDiff_height hp.1 hq.1).comp (f := fun s : ℝ => (z.1 + s, z.2.re))
          ((contDiff_const.add contDiff_id).prodMk contDiff_const)).differentiable (by simp)
            0).hasDerivAt
      have h6 := hasImage (p := p) (q := q) (z := z) (v := (1, 0)) h5
      set a := deriv (fun s : ℝ => height p q (z.1 + s) z.2.re) 0
      obtain ⟨c, hc, hc0⟩ := exists_ofComponents_eq hz.1 (v := (1, (a / 8 / r) • y))
        (by simp [inner_smul_right, h2])
      refine absurd (h1 c ?_) (by rw [hc0]; exact one_ne_zero)
      have h7 : ((1 : ℝ), (a / 8 / r) • y) =
          ((1 : ℝ), (0 : ℍ[ℝ])) + (a / 8 / r) • ((0 : ℝ), y) := by
        ext : 1 <;> simp
      rw [surfaceDeriv_eq_of_hasFDerivAt hD, hc, h7, map_add, map_smul, h6.eq hD, h4.eq hD]
      apply Complex.ext <;> simp [h3]
    · rintro (⟨h1, -⟩ | ⟨h1, -⟩) <;> exact absurd ⟨by simp [h1], by simp [h1]⟩ h

/-- The critical points of the time, by the velocities of curves. -/
theorem forall_curve_iff {z : ℝ × ℍ[ℝ]} (hz : z ∈ surface p q) :
    (∀ (γ : ℝ → ℝ × ℍ[ℝ]) (w : ℝ × ℍ[ℝ]), γ 0 = z → (∀ s, γ s ∈ surface p q) → HasDerivAt γ w 0 →
      w.1 = 0) ↔ z.2 = 1 ∧ p z.1 = 0 ∨ z.2 = -1 ∧ q z.1 = 0 :=
  ((isSurfaceFunctionOn hp hq).forall_curve_iff trivial hz.1 hz fun _ h => h.1).trans
    (forall_surfaceDeriv_iff hp hq hz)

omit hp hq

/-! ### Moving the saddles -/

open InstantonFloer.CubeExample (saddleTime)

/-- The caps `x₀ > a` and `x₀ < b` of the sphere, which contain the saddles. -/
def caps (a b : ℝ) : Fin 2 → Set ℍ[ℝ] := ![{x | a < x.re}, {x | x.re < b}]

/-- The time at which the saddles moved by `τ` show what they showed before. -/
def movedBack (a b : ℝ) (τ : Fin 2 → ℝ) (t : ℝ) (x : ℍ[ℝ]) : ℝ :=
  t - ((if a < x.re then τ 0 else 0) + if x.re < b then τ 1 else 0)

/-- The two saddles at the times `τ 0 + 1/2` and `τ 1 + 1/2`. -/
def saddles (τ : Fin 2 → ℝ) : Set (ℝ × ℍ[ℝ]) :=
  surface (fun t => saddleTime (t - τ 0)) fun t => saddleTime (t - τ 1)

/-- Their metric. -/
def saddlesGram (M : Gram4) (τ : Fin 2 → ℝ) : Gram4 :=
  gram M (fun t => saddleTime (t - τ 0)) fun t => saddleTime (t - τ 1)

/-- The function of a saddle at the time `c + 1/2`. -/
theorem isProfile_saddleTime (c : ℝ) : IsProfile fun t => saddleTime (t - c) := by
  refine ⟨InstantonFloer.CubeExample.contDiff_saddleTime.comp (contDiff_id.sub contDiff_const),
    fun t => InstantonFloer.CubeExample.abs_saddleTime_le _, fun t ht => ?_⟩
  rw [deriv_comp_sub_const (f := saddleTime), InstantonFloer.CubeExample.saddleTime_eq_zero ht,
    InstantonFloer.CubeExample.hasDerivAt_saddleTime_half.deriv]
  exact two_ne_zero

/-- Between the caps the equation does not depend on the functions and the time. -/
theorem equation_middle {t s : ℝ} {x : ℍ[ℝ]} (hx : |x.re| < 1 / 2) :
    equation p q t x = equation p' q' s x := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  rw [equation, equation, height, height, weight_of_le h2.le,
    weight_of_le (s := -x.re) (by linarith)]
  simp

/-- There the length of `∂/∂t` is that of `M`. -/
theorem gram_middle (M : Gram4) {t : ℝ} {x : ℍ[ℝ]} (hx : |x.re| < 1 / 2) :
    gram M p q t x 0 0 = M t x 0 0 := by
  have h : deriv (fun s => equation p q s x) t = 0 :=
    (congrArg (deriv · t) (funext fun _ => equation_middle (p' := 0) (q' := 0) (s := 0) hx)).trans
      (deriv_const t _)
  simp [gram, surfaceConeForm, surfaceDeriv, h]

section Moved

variable {a b : ℝ} (ha : |a| < 1 / 2) (hb : |b| < 1 / 2)
include ha hb

/-- Near each point the moved saddles are the saddles at other times. -/
private theorem eventually_equation (τ : Fin 2 → ℝ) (t : ℝ) (x : ℍ[ℝ]) :
    ∀ᶠ z in 𝓝 (t, x), equation saddleTime saddleTime (z.1 - (t - movedBack a b τ t x)) z.2 =
      equation (fun t => saddleTime (t - τ 0)) (fun t => saddleTime (t - τ 1)) z.1 z.2 := by
  have h0 : Continuous fun z : ℝ × ℍ[ℝ] => z.2.re := Quaternion.continuous_re.comp continuous_snd
  obtain ⟨ha1, ha2⟩ := abs_lt.1 ha
  obtain ⟨hb1, hb2⟩ := abs_lt.1 hb
  by_cases h1 : |x.re| < 1 / 2
  · filter_upwards [h0.abs.continuousAt.eventually (gt_mem_nhds h1)] with z hz
    exact equation_middle hz
  rcases le_abs.1 (not_lt.1 h1) with h1 | h1
  · filter_upwards [h0.continuousAt.eventually (lt_mem_nhds (show a < x.re by linarith)),
      h0.continuousAt.eventually (lt_mem_nhds (show -(1 / 2) < x.re by linarith))] with z _ hz
    rw [movedBack, if_pos (by linarith), if_neg (by linarith), add_zero, sub_sub_cancel,
      equation_eq_left (q' := 0) _ hz.le, equation_eq_left (q' := 0) z.1 hz.le]
    rfl
  · filter_upwards [h0.continuousAt.eventually (gt_mem_nhds (show x.re < 1 / 2 by linarith))]
      with z hz
    rw [movedBack, if_neg (by linarith), if_pos (by linarith), zero_add, sub_sub_cancel,
      equation_eq_right (p' := 0) _ hz.le, equation_eq_right (p' := 0) z.1 hz.le]
    rfl

/-- **Moving the saddles** moves the times of the functions. -/
theorem movedBack_mem_iff (τ : Fin 2 → ℝ) (t : ℝ) (x : ℍ[ℝ]) :
    (movedBack a b τ t x, x) ∈ surface saddleTime saddleTime ↔ (t, x) ∈ saddles τ := by
  have h := (eventually_equation ha hb τ t x).self_of_nhds
  rw [sub_sub_cancel] at h
  exact and_congr_right fun _ => by rw [← h]

/-- The metric moves with the saddles. -/
theorem gram_movedBack (M : Gram4) (τ : Fin 2 → ℝ) (t : ℝ) (x : ℍ[ℝ]) :
    gram M saddleTime saddleTime (movedBack a b τ t x) x =
      saddlesGram (fun t x => M (movedBack a b τ t x) x) τ t x := by
  have h := gram_congr (M := M) (M' := fun t x => M (movedBack a b τ t x) x)
    (by rw [sub_sub_cancel]) (eventually_equation ha hb τ t x)
  rwa [sub_sub_cancel] at h

end Moved

/-- **Outside the pieces** `[0, 1] × {x₀ > a}` and `[0, 1] × {x₀ < b}` the saddles and their metric
do not depend on the time, and the metric is a product where `M` is one. -/
theorem static {M : Gram4} {m : Matrix (Fin 3) (Fin 3) ℝ} {t s : ℝ} {x : ℍ[ℝ]}
    (h : t ≤ 0 ∧ s ≤ 0 ∨ 1 ≤ t ∧ 1 ≤ s ∨ |x.re| < 1 / 2) :
    ((t, x) ∈ surface saddleTime saddleTime ↔ (s, x) ∈ surface saddleTime saddleTime) ∧
      (M t x = productGram m → gram M saddleTime saddleTime t x = productGram fun k l =>
        m k l + surfaceConeForm (equation saddleTime saddleTime) s x k.succ l.succ) := by
  -- near both times the equation is the same function of the point
  obtain ⟨e, ht, hs⟩ : ∃ e : ℍ[ℝ] → ℂ,
      (∀ᶠ z in 𝓝 (t, x), equation saddleTime saddleTime z.1 z.2 = e z.2) ∧
        ∀ᶠ z in 𝓝 (s, x), equation saddleTime saddleTime z.1 z.2 = e z.2 := by
    have h1 {c t : ℝ} (h : ∀ᶠ s in 𝓝 t, saddleTime s = c) : ∀ᶠ z in 𝓝 (t, x),
        equation saddleTime saddleTime z.1 z.2 = equation (fun _ => c) (fun _ => c) 0 z.2 := by
      filter_upwards [continuousAt_fst.eventually h] with z hz
      rw [equation, height, hz]
      rfl
    have h2 {t : ℝ} (h : t ≤ 0) : ∀ᶠ s in 𝓝 t, saddleTime s = -1 := by
      filter_upwards [gt_mem_nhds (show t < 1 / 8 by linarith)] with s hs
      exact InstantonFloer.CubeExample.saddleTime_of_le hs.le
    have h3 {t : ℝ} (h : 1 ≤ t) : ∀ᶠ s in 𝓝 t, saddleTime s = 1 := by
      filter_upwards [lt_mem_nhds (show 7 / 8 < t by linarith)] with s hs
      exact InstantonFloer.CubeExample.saddleTime_of_ge hs.le
    rcases h with h | h | h
    · exact ⟨_, h1 (h2 h.1), h1 (h2 h.2)⟩
    · exact ⟨_, h1 (h3 h.1), h1 (h3 h.2)⟩
    · have h0 : Continuous fun z : ℝ × ℍ[ℝ] => z.2.re :=
        Quaternion.continuous_re.comp continuous_snd
      have h4 (t : ℝ) : ∀ᶠ z in 𝓝 (t, x), equation saddleTime saddleTime z.1 z.2 =
          equation 0 0 0 z.2 := by
        filter_upwards [h0.abs.continuousAt.eventually (gt_mem_nhds h)] with z hz
        exact equation_middle hz
      exact ⟨_, h4 t, h4 s⟩
  refine ⟨and_congr_right fun _ => by rw [ht.self_of_nhds, hs.self_of_nhds], fun hM => ?_⟩
  rw [gram_eq_productGram hM]
  · have h0 : Tendsto (fun z : ℝ × ℍ[ℝ] => (z.1 - (s - t), z.2)) (𝓝 (s, x)) (𝓝 (t, x)) := by
      have h : Continuous fun z : ℝ × ℍ[ℝ] => (z.1 - (s - t), z.2) := by fun_prop
      simpa using h.tendsto (s, x)
    have h1 := surfaceConeForm_congr
      ((h0.eventually ht).and hs |>.mono fun z hz => hz.1.trans hz.2.symm)
    rw [sub_sub_cancel] at h1
    rw [h1]
  · filter_upwards [(tendsto_id.prodMk_nhds (tendsto_const_nhds (x := x))).eventually ht] with r hr
    exact hr.trans ht.self_of_nhds.symm

/-- **The critical points of the time** on the moved saddles. -/
theorem critical_iff (τ : Fin 2 → ℝ) (z : ℝ × ℍ[ℝ]) :
    (z ∈ saddles τ ∧ ∀ (γ : ℝ → ℝ × ℍ[ℝ]) (w : ℝ × ℍ[ℝ]), γ 0 = z → (∀ s, γ s ∈ saddles τ) →
      HasDerivAt γ w 0 → w.1 = 0) ↔ ∃ i, z = (τ i + 1 / 2, ![1, -1] i) := by
  have h1 (i : Fin 2) (t : ℝ) : saddleTime (t - τ i) = 0 ↔ t = τ i + 1 / 2 := by
    refine ⟨fun h => by linarith [InstantonFloer.CubeExample.saddleTime_eq_zero h], fun h => ?_⟩
    rw [h, add_sub_cancel_left, InstantonFloer.CubeExample.saddleTime_of_sq_le (by norm_num)]
    norm_num
  obtain ⟨t, x⟩ := z
  have h2 : (∃ i, (t, x) = (τ i + 1 / 2, (![1, -1] : Fin 2 → ℍ[ℝ]) i)) ↔
      x = 1 ∧ saddleTime (t - τ 0) = 0 ∨ x = -1 ∧ saddleTime (t - τ 1) = 0 := by
    simp [Fin.exists_fin_two, h1, and_comm]
  rw [h2]
  constructor
  · rintro ⟨hz, h⟩
    exact (forall_curve_iff (isProfile_saddleTime _) (isProfile_saddleTime _) hz).1 h
  · intro h
    have hz : (t, x) ∈ saddles τ := by
      rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
      exacts [mem_surface_one.2 h, mem_surface_neg_one.2 h]
    exact ⟨hz, (forall_curve_iff (isProfile_saddleTime _) (isProfile_saddleTime _) hz).2 h⟩

/-- The time is critical at the two saddles that are not moved. -/
theorem critical_surface (i : Fin 2) :
    ((1 / 2, ![1, -1] i) : ℝ × ℍ[ℝ]) ∈ surface saddleTime saddleTime ∧
      ∀ (γ : ℝ → ℝ × ℍ[ℝ]) (w : ℝ × ℍ[ℝ]), γ 0 = (1 / 2, ![1, -1] i) →
        (∀ s, γ s ∈ surface saddleTime saddleTime) → HasDerivAt γ w 0 → w.1 = 0 := by
  have h := (critical_iff 0 (1 / 2, ![1, -1] i)).2 ⟨i, by simp⟩
  rwa [show saddles 0 = surface saddleTime saddleTime by simp [saddles]] at h

/-- **The critical points are saddles**: on two curves through each of them the time grows and falls
like `s²`. -/
theorem exists_curve (i : Fin 2) : ∀ ε ∈ ({1, -1} : Set ℝ), ∃ γ : ℝ → ℝ × ℍ[ℝ],
    ContDiffAt ℝ ∞ γ 0 ∧ γ 0 = (1 / 2, ![1, -1] i) ∧
      ∀ᶠ s in 𝓝 0, γ s ∈ surface saddleTime saddleTime ∧ (γ s).1 = 1 / 2 + ε * s ^ 2 := by
  intro ε hε
  obtain ⟨u, h0, h1, h2, h3⟩ : ∃ u : ℍ[ℝ], u.re = 0 ∧ u.imK = 0 ∧ u.imI ^ 2 + u.imJ ^ 2 = 1 ∧
      u.imI ^ 2 - u.imJ ^ 2 = ε := by
    rcases hε with rfl | rfl
    exacts [⟨⟨0, 1, 0, 0⟩, by simp⟩, ⟨⟨0, 0, 1, 0⟩, by simp⟩]
  refine ⟨fun s => (1 / 2 + ε * s ^ 2, √(1 - s ^ 2 / 4) • ![1, -1] i + (s / 2) • u), ?_, by simp,
    ?_⟩
  · have h4 : ContDiffAt ℝ ∞ (fun s : ℝ => 1 - s ^ 2 / 4) 0 := by fun_prop
    exact (by fun_prop : ContDiffAt ℝ ∞ (fun s : ℝ => 1 / 2 + ε * s ^ 2) 0).prodMk
      (((h4.sqrt (by norm_num)).smul contDiffAt_const).add
        ((contDiff_id.div_const 2).smul contDiff_const).contDiffAt)
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
    obtain ⟨hs, hs'⟩ := abs_lt.1 (mem_ball_zero_iff.1 hs)
    have h4 : s ^ 2 < 1 / 4 := by nlinarith
    have h5 := Real.sq_sqrt (show 0 ≤ 1 - s ^ 2 / 4 by linarith)
    have h6 : 3 / 4 ≤ √(1 - s ^ 2 / 4) := Real.le_sqrt_of_sq_le (by linarith)
    have h7 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    have h8 : saddleTime (1 / 2 + ε * s ^ 2) = 2 * (ε * s ^ 2) := by
      rw [InstantonFloer.CubeExample.saddleTime_of_sq_le]
      · ring
      · rw [show (2 * (1 / 2 + ε * s ^ 2) - 1) ^ 2 = 4 * ε ^ 2 * (s ^ 2) ^ 2 by ring, h7]
        nlinarith [sq_nonneg s]
    have h9 : height saddleTime saddleTime (1 / 2 + ε * s ^ 2)
        (√(1 - s ^ 2 / 4) • (![1, -1] : Fin 2 → ℍ[ℝ]) i + (s / 2) • u).re = 2 * (ε * s ^ 2) := by
      fin_cases i
      exacts [(height_of_ge (by simpa [h0] using h6)).trans h8,
        (height_of_le (by simpa [h0] using h6)).trans h8]
    refine ⟨⟨?_, ?_⟩, rfl⟩
    · rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, sq,
        ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
      fin_cases i <;> simp [h0, h1] <;> nlinarith
    · rw [equation, h9]
      fin_cases i <;> simp [Complex.ext_iff, h1] <;> linear_combination s ^ 2 / 4 * h3

end SaddlePair
