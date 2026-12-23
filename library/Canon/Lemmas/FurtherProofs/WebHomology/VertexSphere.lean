/-
Homogeneous maps of space which are conformal over the corner map.
-/
import Canon.Lemmas.Analysis.Complex.ConformalPuncture
import Canon.Lemmas.FurtherProofs.WebHomology.VertexMap
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-!
# Conformal maps at the tripod

In the stereographic coordinate of the unit sphere the corner map is a rational function with a
double zero at the tips of the tripod.  So a homogeneous map of space is smooth at the tripod if its
composite with the corner map is smooth and conformal on the sphere.

## Main definitions

* `FurtherProofs.WebHomology.ofPlane`, `FurtherProofs.WebHomology.toPlane`: the stereographic
  coordinate.

## Main results

* `FurtherProofs.WebHomology.vertexMap_ofPlane`: the corner map in this coordinate.
* `FurtherProofs.WebHomology.isDiffeoAt_of_vertexMap`: smoothness at the tripod.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace ComplexConjugate
open Set Filter Function GaugeAnalysis.WebAtlas InstantonWeb.FlatModel
open InstantonWeb (IsFree)

noncomputable section

namespace FurtherProofs.WebHomology

open TightWeb

/-! ### The stereographic coordinate -/

/-- The point of the unit sphere with a given stereographic coordinate. -/
def ofPlane (z : ℂ) : Space :=
  (1 + Complex.normSq z)⁻¹ • !₂[1 - Complex.normSq z, 2 * z.re, 2 * z.im]

/-- The stereographic coordinate of the direction of a point. -/
def toPlane (x : Space) : ℂ := ⟨x 1 / (‖x‖ + x 0), x 2 / (‖x‖ + x 0)⟩

theorem one_add_normSq_pos (z : ℂ) : 0 < 1 + Complex.normSq z := by
  linarith [Complex.normSq_nonneg z]

theorem norm_ofPlane (z : ℂ) : ‖ofPlane z‖ = 1 := by
  have h := one_add_normSq_pos z
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eq]
  simp [ofPlane, sq3]
  field_simp
  rw [Complex.normSq_apply]
  ring

theorem toPlane_smul_ofPlane {t : ℝ} (ht : 0 < t) (z : ℂ) : toPlane (t • ofPlane z) = z := by
  have h := one_add_normSq_pos z
  have h1 : ‖t • ofPlane z‖ + (t • ofPlane z) 0 = 2 * t / (1 + Complex.normSq z) := by
    rw [norm_smul, norm_ofPlane, Real.norm_of_nonneg ht.le]
    simp [ofPlane]
    field_simp
    ring
  rw [toPlane, h1]
  apply Complex.ext <;> simp [ofPlane] <;> field_simp

theorem norm_smul_ofPlane_toPlane {x : Space} (hx : 0 < ‖x‖ + x 0) :
    ‖x‖ • ofPlane (toPlane x) = x := by
  have h1 := norm_sq_eq x
  have h2 : Complex.normSq (toPlane x) = (‖x‖ - x 0) / (‖x‖ + x 0) := by
    rw [eq_div_iff hx.ne']
    simp [toPlane, Complex.normSq_apply, sq3] at h1 ⊢
    field_simp
    linear_combination -h1
  have h3 : 1 + (‖x‖ - x 0) / (‖x‖ + x 0) = 2 * ‖x‖ / (‖x‖ + x 0) := by
    field_simp
    ring
  have h4 : ‖x‖ ≠ 0 := fun h => by simp [norm_eq_zero.1 h] at hx
  rw [ofPlane, h2, h3]
  refine coord_ext fun k => ?_
  fin_cases k <;> simp [toPlane] <;> field_simp
  ring

theorem ofPlane_injective : Injective ofPlane :=
  LeftInverse.injective (g := toPlane) fun z => by simpa using toPlane_smul_ofPlane one_pos z

theorem ofPlane_zero : ofPlane 0 = tip 0 :=
  coord_ext fun k => by fin_cases k <;> simp [ofPlane, tip]

theorem contDiff_ofPlane : ContDiff ℝ ∞ ofPlane := by
  have h1 : ContDiff ℝ ∞ Complex.normSq := by
    rw [show (Complex.normSq : ℂ → ℝ) = fun z => ‖z‖ ^ 2 from funext Complex.normSq_eq_norm_sq]
    exact contDiff_norm_sq ℝ
  refine ((contDiff_const.add h1).inv fun z => (one_add_normSq_pos z).ne').smul
    (contDiff_euclidean.2 fun k => ?_)
  fin_cases k
  · exact contDiff_const.sub h1
  · exact contDiff_const.mul Complex.reCLM.contDiff
  · exact contDiff_const.mul Complex.imCLM.contDiff

theorem contDiffAt_toPlane {x : Space} (hx : 0 < ‖x‖ + x 0) : ContDiffAt ℝ ∞ toPlane x := by
  have h1 : ContDiffAt ℝ ∞ (fun y : Space => ‖y‖ + y 0) x :=
    (contDiffAt_norm ℝ fun h => by simp [h] at hx).add (contDiffAt_apply 0 x)
  exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp x
    (((contDiffAt_apply 1 x).div h1 hx.ne').prodMk ((contDiffAt_apply 2 x).div h1 hx.ne'))

/-- The homogeneous map with a given map of the stereographic coordinate is smooth. -/
theorem contDiffAt_norm_smul_ofPlane {m : ℂ → ℂ} {x : Space} (hx : 0 < ‖x‖ + x 0)
    (hm : ContDiffAt ℝ ∞ m (toPlane x)) :
    ContDiffAt ℝ ∞ (fun y : Space => ‖y‖ • ofPlane (m (toPlane y))) x :=
  (contDiffAt_norm ℝ fun h => by simp [h] at hx).smul
    (contDiff_ofPlane.contDiffAt.comp x (hm.comp x (contDiffAt_toPlane hx)))

/-- The plane of the coordinate in space. -/
def planeIsometry : ℂ →ₗᵢ[ℝ] Space where
  toFun z := !₂[0, z.re, z.im]
  map_add' z w := coord_ext fun k => by fin_cases k <;> simp
  map_smul' t z := coord_ext fun k => by fin_cases k <;> simp
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, Complex.sq_norm,
      Complex.normSq_apply]
    simp [sq3]
    ring

theorem dist_planeIsometry_sq (z : ℂ) :
    dist (planeIsometry z) (-tip 0) ^ 2 = 1 + Complex.normSq z := by
  rw [dist_eq_norm, norm_sq_eq, Complex.normSq_apply]
  simp [sq3, planeIsometry, tip]
  ring

/-- The stereographic coordinate is an inversion. -/
theorem ofPlane_eq_inversion (z : ℂ) :
    ofPlane z = EuclideanGeometry.inversion (-tip 0) √2 (planeIsometry z) := by
  have h := one_add_normSq_pos z
  rw [EuclideanGeometry.inversion, div_pow, dist_planeIsometry_sq, Real.sq_sqrt zero_le_two,
    ofPlane]
  refine coord_ext fun k => ?_
  fin_cases k <;> simp [planeIsometry, tip] <;> field_simp
  ring

/-- The stereographic coordinate is conformal. -/
theorem norm_fderiv_ofPlane (z w : ℂ) :
    ‖fderiv ℝ ofPlane z w‖ = 2 / (1 + Complex.normSq z) * ‖w‖ := by
  have h : planeIsometry z ≠ -tip 0 := fun h => by
    have h1 := dist_planeIsometry_sq z
    rw [h, dist_self] at h1
    linarith [one_add_normSq_pos z]
  have h1 := (EuclideanGeometry.hasFDerivAt_inversion (R := √2) h).comp z
    planeIsometry.toContinuousLinearMap.hasFDerivAt
  rw [show ofPlane = EuclideanGeometry.inversion (-tip 0) √2 ∘ planeIsometry from
    funext ofPlane_eq_inversion, HasFDerivAt.fderiv h1]
  simp [norm_smul, div_pow, dist_planeIsometry_sq, abs_of_pos (one_add_normSq_pos z)]

theorem inner_fderiv_ofPlane (z w : ℂ) : ⟪ofPlane z, fderiv ℝ ofPlane z w⟫ = 0 := by
  have h := (contDiff_ofPlane.differentiable (by simp) z).hasFDerivAt.norm_sq
  have h1 := h.unique ((hasFDerivAt_const (1 : ℝ) z).congr_of_eventuallyEq
    (.of_forall fun y => by simp [norm_ofPlane]))
  simpa using DFunLike.congr_fun h1 w

/-! ### The corner map -/

theorem ofPlane_div (u : ℂ) {w : ℂ} (hw : w ≠ 0) : ofPlane (u / w) =
    (Complex.normSq w + Complex.normSq u)⁻¹ •
      !₂[Complex.normSq w - Complex.normSq u, 2 * (u * conj w).re, 2 * (u * conj w).im] := by
  have h1 := Complex.normSq_pos.2 hw
  have h2 : 0 < Complex.normSq w + Complex.normSq u := by linarith [Complex.normSq_nonneg u]
  have h3 := one_add_normSq_pos (u / w)
  rw [Complex.normSq_div] at h3
  rw [ofPlane, Complex.normSq_div]
  refine coord_ext fun k => ?_
  fin_cases k <;> simp [Complex.div_re, Complex.div_im] <;> field_simp
  ring

/-- The corner map in the stereographic coordinate. -/
def vertexFun (z : ℂ) : ℂ := 2 * √3 * z ^ 2 / (1 + z ^ 4)

/-- **The corner map in the stereographic coordinate** is a rational function. -/
theorem vertexMap_ofPlane {z : ℂ} (hz : 1 + z ^ 4 ≠ 0) :
    vertexMap (ofPlane z) = ofPlane (vertexFun z) := by
  have h := one_add_normSq_pos z
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : sq3 (ofPlane z) = 1 := by rw [← norm_sq_eq, norm_ofPlane, one_pow]
  obtain ⟨a, b⟩ := z
  have e1 : 1 + (⟨a, b⟩ : ℂ) ^ 4 =
      ⟨1 + a ^ 4 - 6 * a ^ 2 * b ^ 2 + b ^ 4, 4 * a ^ 3 * b - 4 * a * b ^ 3⟩ := by
    apply Complex.ext <;> simp [pow_succ] <;> ring
  have e2 : 2 * √3 * (⟨a, b⟩ : ℂ) ^ 2 = ⟨2 * √3 * (a ^ 2 - b ^ 2), 4 * √3 * a * b⟩ := by
    apply Complex.ext <;> simp [pow_succ]
    ring
  have e3 : Complex.normSq (2 * √3 * (⟨a, b⟩ : ℂ) ^ 2) = 12 * (a ^ 2 + b ^ 2) ^ 2 := by
    rw [e2, Complex.normSq_mk]
    linear_combination (4 * (a ^ 2 - b ^ 2) ^ 2 + 16 * a ^ 2 * b ^ 2) * h3
  have hw := Complex.normSq_pos.2 hz
  rw [vertexFun, ofPlane_div _ hz, e3, e2]
  rw [e1] at hw ⊢
  rw [Complex.normSq_mk] at h hw ⊢
  have hq : cq (ofPlane ⟨a, b⟩) = 4 * (a ^ 2 + b ^ 2) / (1 + (a * a + b * b)) ^ 2 := by
    simp [cq, ofPlane]
    field_simp
    ring
  have hA : cA (ofPlane ⟨a, b⟩) = 2 * (1 + (a ^ 2 + b ^ 2) ^ 2) / (1 + (a * a + b * b)) ^ 2 := by
    rw [cA, h1]
    simp [ofPlane]
    field_simp
    ring
  have hB : cB (ofPlane ⟨a, b⟩) = 4 * (a ^ 2 - b ^ 2) / (1 + (a * a + b * b)) ^ 2 := by
    simp [cB, ofPlane]
    field_simp
    ring
  have hn : cW (ofPlane ⟨a, b⟩) =
      4 * ((1 + (a ^ 2 + b ^ 2) ^ 2) ^ 2 + 4 * (a ^ 2 - b ^ 2) ^ 2) /
        (1 + (a * a + b * b)) ^ 4 := by
    rw [cW, hA, hB]
    field_simp
    ring
  rw [vertexMap, norm_corner, h1, corner, h1, hn, hq, hA, hB, norm_ofPlane]
  refine coord_ext fun k => ?_
  fin_cases k <;> simp [ofPlane] <;> field_simp <;> congr 1 <;> ring

theorem add_pow_four_ne_zero {z u : ℂ} (hz : ‖z‖ < 1) (hu : ‖u‖ = 1) : u + z ^ 4 ≠ 0 := fun h => by
  have h1 := congrArg norm (eq_neg_of_add_eq_zero_left h)
  rw [norm_neg, norm_pow, hu] at h1
  exact (pow_lt_one₀ (norm_nonneg z) hz (by simp)).ne h1.symm

theorem hasDerivAt_vertexFun {z : ℂ} (hz : 1 + z ^ 4 ≠ 0) :
    HasDerivAt vertexFun (4 * √3 * z * (1 - z ^ 4) / (1 + z ^ 4) ^ 2) z := by
  have h1 := (((hasDerivAt_id z).pow 2).const_mul (2 * √3 : ℂ)).div
    (((hasDerivAt_id z).pow 4).const_add 1) hz
  convert! h1 using 1
  simp
  ring

theorem vertexFun_zero : vertexFun 0 = 0 := by simp [vertexFun]

/-- Every small number is a value at a small number. -/
theorem nhds_le_map_vertexFun : 𝓝 0 ≤ map vertexFun (𝓝 0) := by
  have h : AnalyticAt ℂ vertexFun 0 := by
    unfold vertexFun
    fun_prop (disch := simp)
  obtain h1 | h1 := h.eventually_constant_or_nhds_le_map_nhds
  · have h2 : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ < 1 :=
      continuous_norm.continuousAt.eventually_lt_const (by simp)
    obtain ⟨z, ⟨h3, h4⟩, hz⟩ := ((eventually_nhdsWithin_of_eventually_nhds (h2.and h1)).and
      (self_mem_nhdsWithin (s := {0}ᶜ) (a := (0 : ℂ)))).exists
    simp [vertexFun, add_pow_four_ne_zero h3, show z ≠ 0 from hz] at h4
  · rwa [vertexFun_zero] at h1

theorem isFree_ofPlane {z : ℂ} (h0 : z ≠ 0) (hz : ‖z‖ < 1) :
    IsFree (Finset.univ : Finset (Fin 3)) (ofPlane z) := by
  have k := (one_add_normSq_pos z).ne'
  have k0 : ofPlane z 0 ≠ 0 := by
    have h1 : Complex.normSq z < 1 := by
      rw [Complex.normSq_eq_norm_sq]
      exact pow_lt_one₀ (norm_nonneg z) hz two_ne_zero
    simp [ofPlane, k, sub_ne_zero, h1.ne']
  have k1 : ofPlane z 1 = 0 → ofPlane z 2 ≠ 0 := fun h1 h2 => by
    simp [ofPlane, k] at h1 h2
    exact h0 (Complex.ext h1 h2)
  refine isFree_iff.2 fun i _ j _ h1 h2 => ?_
  clear * - h1 h2 k0 k1
  fin_cases i <;> fin_cases j <;> simp_all

/-! ### Local diffeomorphisms -/

theorem isDiffeoAt_iff {f : Space → Space} {x : Space} :
    IsDiffeoAt f x ↔ IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x := by
  refine ⟨fun h => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (h.smooth.mono fun y hy => hy.contMDiffAt)
    (by rw [mfderiv_eq_fderiv]; exact h.bij), fun h => ⟨?_, ?_⟩⟩
  · obtain ⟨Φ, hx, hΦ⟩ := h
    filter_upwards [Φ.open_source.mem_nhds hx] with y hy
    exact (IsLocalDiffeomorphAt.contMDiffAt ⟨Φ, hy, hΦ⟩).contDiffAt
  · rw [← mfderiv_eq_fderiv, ← h.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (h.mfderivToContinuousLinearEquiv (by simp)).bijective

/-- A map which is homogeneous is a local diffeomorphism on a ray if it is one at a point. -/
theorem isDiffeoAt_of_smul {f : Space → Space} {t c : ℝ} (ht : t ≠ 0) (hc : c ≠ 0)
    (h : ∀ y, f (t • y) = c • f y) {x : Space} (hx : IsDiffeoAt f (t • x)) : IsDiffeoAt f x := by
  have h1 : IsDiffeoAt (fun y => c⁻¹ • f (t • y)) x :=
    (IsDiffeoAt.of_linear (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)⁻¹)).comp
      (hx.comp (IsDiffeoAt.of_linear (ContinuousLinearEquiv.smulLeft (Units.mk0 t ht))))
  exact h1.congr (.of_forall fun y => by simp [h, hc])

variable {Θ : Space → Space}

/-- A homogeneous map which fixes a tip of the tripod is a local diffeomorphism there if its
composite with the corner map is conformal. -/
private theorem isDiffeoAt_tip (hc : Continuous Θ) (hi : Injective Θ) (hn : ∀ x, ‖Θ x‖ = ‖x‖)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ x, Θ (t • x) = t • Θ x)
    (h : ∀ x, IsFree (Finset.univ : Finset (Fin 3)) x → IsDiffeoAt (Θ ∘ vertexMap) x ∧
      ∃ c : ℝ, ∀ w, ⟪x, w⟫ = 0 → ‖fderiv ℝ (Θ ∘ vertexMap) x w‖ = c * ‖w‖)
    (h0 : Θ (tip 0) = tip 0) : IsDiffeoAt Θ (tip 0) := by
  have e1 : 0 < ‖tip 0‖ + tip 0 0 := by
    rw [norm_tip]
    simp [tip]
  have e2 : toPlane (tip 0) = 0 := by
    simpa [ofPlane_zero] using toPlane_smul_ofPlane one_pos 0
  have hcont : Continuous fun z => Θ (ofPlane z) := hc.comp contDiff_ofPlane.continuous
  let M : ℂ → ℂ := fun z => toPlane (Θ (ofPlane z))
  let U : Set ℂ := {z | 0 < ‖Θ (ofPlane z)‖ + Θ (ofPlane z) 0}
  have hUo : IsOpen U := isOpen_lt continuous_const
    ((show Continuous fun x : Space => ‖x‖ + x 0 by fun_prop).comp hcont)
  have h0U : (0 : ℂ) ∈ U := by
    change 0 < ‖Θ (ofPlane 0)‖ + Θ (ofPlane 0) 0
    rwa [ofPlane_zero, h0]
  have hM (z : ℂ) (hz : z ∈ U) : ofPlane (M z) = Θ (ofPlane z) := by
    have h1 := norm_smul_ofPlane_toPlane hz
    rwa [hn, norm_ofPlane, one_smul] at h1
  have hM0 : M 0 = 0 := by
    rw [show M 0 = toPlane (Θ (ofPlane 0)) from rfl, ofPlane_zero, h0, e2]
  -- the map of the coordinate is conformal off the origin
  have hconf : ∀ᶠ z in 𝓝 0, vertexFun z ≠ 0 →
      ContDiffAt ℝ 1 M (vertexFun z) ∧ ConformalAt M (vertexFun z) := by
    filter_upwards [continuous_norm.continuousAt.eventually_lt_const (by simp : ‖(0 : ℂ)‖ < 1),
      (hasDerivAt_vertexFun (by simp)).continuousAt.preimage_mem_nhds
        (vertexFun_zero.symm ▸ hUo.mem_nhds h0U)] with z hz hzU hRz
    have hz0 : z ≠ 0 := fun h => hRz (h ▸ vertexFun_zero)
    have hz1 := add_pow_four_ne_zero (u := 1) hz (by simp)
    have hx := isFree_ofPlane hz0 hz
    obtain ⟨hd, c, hcf⟩ := h _ hx
    have hΘ : IsDiffeoAt Θ (ofPlane (vertexFun z)) := vertexMap_ofPlane hz1 ▸ isDiffeoAt_iff.2
      (Manifold.isLocalDiffeomorphAt_of_comp_right (isLocalDiffeomorphAt_vertexMap hx)
        (isDiffeoAt_iff.1 hd))
    have hMs : ContDiffAt ℝ ∞ M (vertexFun z) :=
      ContDiffAt.comp (f := fun z => Θ (ofPlane z)) _ (contDiffAt_toPlane hzU)
        (hΘ.smooth.contDiffAt.comp _ contDiff_ofPlane.contDiffAt)
    refine ⟨hMs.of_le (by simp), conformalAt_iff_isConformalMap_fderiv.2 ?_⟩
    have hσ (y : ℂ) := (contDiff_ofPlane.differentiable (by simp) y).hasFDerivAt
    have hR := hasDerivAt_vertexFun hz1
    set r := 4 * √3 * z * (1 - z ^ 4) / (1 + z ^ 4) ^ 2
    have hr : r ≠ 0 := by
      have h1 : 1 - z ^ 4 ≠ 0 := fun h =>
        add_pow_four_ne_zero (u := -1) hz (by simp) (by linear_combination -h)
      simp [r, h1, hz1, hz0]
    have h1 := (hσ (M (vertexFun z))).comp z ((hMs.differentiableAt (by simp)).hasFDerivAt.comp z
      (hR.hasFDerivAt.restrictScalars ℝ))
    have h2 := h1.unique <|
        (hd.differentiableAt.hasFDerivAt.comp z (hσ z)).congr_of_eventuallyEq <| by
      filter_upwards [hR.continuousAt.preimage_mem_nhds (hUo.mem_nhds hzU),
        (isOpen_lt continuous_norm continuous_const).mem_nhds hz] with y hyU hy
      exact (hM _ hyU).trans
        (congrArg Θ (vertexMap_ofPlane (add_pow_four_ne_zero hy (by simp))).symm)
    have h3 (u : ℂ) : 2 / (1 + Complex.normSq (M (vertexFun z))) *
        ‖fderiv ℝ M (vertexFun z) (u * r)‖ = c * (2 / (1 + Complex.normSq z) * ‖u‖) := by
      rw [← norm_fderiv_ofPlane, ← norm_fderiv_ofPlane z, ← hcf _ (inner_fderiv_ofPlane z u)]
      exact congrArg norm (DFunLike.congr_fun h2 u)
    have h4 := one_add_normSq_pos (M (vertexFun z))
    have h5 := one_add_normSq_pos z
    have hc0 : c ≠ 0 := by
      rintro rfl
      have h6 := hcf _ (inner_fderiv_ofPlane z 1)
      rw [zero_mul, norm_eq_zero] at h6
      have h7 := norm_fderiv_ofPlane z 1
      rw [hd.bij.1 (h6.trans (map_zero _).symm), norm_zero, norm_one, mul_one] at h7
      exact (div_pos two_pos h5).ne h7
    let k := c * (1 + Complex.normSq (M (vertexFun z))) / ((1 + Complex.normSq z) * ‖r‖)
    have hk (w : ℂ) : ‖fderiv ℝ M (vertexFun z) w‖ = k * ‖w‖ := by
      have h6 := h3 (w / r)
      rw [div_mul_cancel₀ w hr, norm_div] at h6
      have := norm_pos_iff.2 hr
      simp only [k]
      field_simp at h6 ⊢
      linear_combination h6
    have hk0 : 0 < k := lt_of_le_of_ne (by simpa using (norm_nonneg _).trans_eq (hk 1))
      (by positivity : k ≠ 0).symm
    refine ⟨k, hk0.ne', ⟨k⁻¹ • (fderiv ℝ M (vertexFun z)).toLinearMap, fun w => ?_⟩, ?_⟩
    · simp [hk, abs_of_pos hk0, hk0.ne']
    · ext
      simp [hk0.ne']
  have hMd : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ M 0 :=
    Complex.isLocalDiffeomorphAt_of_conformalAt (hUo.mem_nhds h0U)
      (ContinuousAt.comp (f := fun z => Θ (ofPlane z)) (contDiffAt_toPlane h0U).continuousAt
        hcont.continuousAt)
      (fun z hz w hw e => ofPlane_injective (hi (by rw [← hM z hz, ← hM w hw, e])))
      (eventually_nhdsWithin_iff.2 (nhds_le_map_vertexFun hconf))
  -- the homogeneous map and its inverse
  have hp : ∀ᶠ x in 𝓝 (tip 0), 0 < ‖x‖ + x 0 :=
    (show Continuous fun x : Space => ‖x‖ + x 0 by fun_prop).continuousAt.eventually_const_lt e1
  have ht : Tendsto toPlane (𝓝 (tip 0)) (𝓝 0) := e2 ▸ (contDiffAt_toPlane e1).continuousAt
  have he : Θ =ᶠ[𝓝 (tip 0)] fun x => ‖x‖ • ofPlane (M (toPlane x)) := by
    filter_upwards [hp, ht (hUo.mem_nhds h0U)] with x hx hxU
    rw [hM _ hxU, ← hs _ (norm_nonneg x), norm_smul_ofPlane_toPlane hx]
  refine (IsDiffeoAt.of_leftInverse (g := fun x => ‖x‖ • ofPlane (hMd.localInverse (toPlane x)))
    ?_ ?_ ?_).congr he
  · have h1 : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ M z := by
      obtain ⟨Φ, h2, h3⟩ := hMd
      filter_upwards [Φ.open_source.mem_nhds h2] with z hz
      exact (IsLocalDiffeomorphAt.contMDiffAt ⟨Φ, hz, h3⟩).contDiffAt
    filter_upwards [hp, ht h1] with x hx hx1 using contDiffAt_norm_smul_ofPlane hx hx1
  · rw [norm_tip, one_smul, e2, hM0, ofPlane_zero]
    refine (contDiffAt_norm_smul_ofPlane e1 ?_).differentiableAt (by simp)
    have h1 := hMd.localInverse_contMDiffAt.contDiffAt
    rw [e2]
    rwa [hM0] at h1
  · filter_upwards [hp, ht hMd.localInverse_eventuallyEq_left] with x hx hx1
    have h1 : 0 < ‖x‖ := norm_pos_iff.2 fun h => by simp [h] at hx
    rw [toPlane_smul_ofPlane h1, norm_smul, norm_norm, norm_ofPlane, mul_one,
      show hMd.localInverse (M (toPlane x)) = toPlane x from hx1, norm_smul_ofPlane_toPlane hx]

/-- **Smoothness at the tripod.**  A homogeneous map of space is a local diffeomorphism off the
origin if its composite with the corner map is conformal on the unit sphere off the axes. -/
theorem isDiffeoAt_of_vertexMap (hc : Continuous Θ) (hi : Injective Θ) (hn : ∀ x, ‖Θ x‖ = ‖x‖)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ x, Θ (t • x) = t • Θ x)
    (h : ∀ x, IsFree (Finset.univ : Finset (Fin 3)) x → IsDiffeoAt (Θ ∘ vertexMap) x ∧
      ∃ c : ℝ, ∀ w, ⟪x, w⟫ = 0 → ‖fderiv ℝ (Θ ∘ vertexMap) x w‖ = c * ‖w‖)
    {x : Space} (hx : x ≠ 0) : IsDiffeoAt Θ x := by
  obtain ⟨y, rfl⟩ := surjective_vertexMap x
  by_cases hy : IsFree (Finset.univ : Finset (Fin 3)) y
  · exact isDiffeoAt_iff.2 (Manifold.isLocalDiffeomorphAt_of_comp_right
      (isLocalDiffeomorphAt_vertexMap hy) (isDiffeoAt_iff.1 (h y hy).1))
  obtain ⟨k, t, ht, e⟩ := mem_tripod_iff_exists.1 ((vertexMap_mem_tripod_iff y).2 hy)
  have ht0 : t ≠ 0 := fun h => hx (by rw [e, h, zero_smul])
  rw [e]
  refine isDiffeoAt_of_smul (inv_ne_zero ht0) (inv_ne_zero ht0) (hs _ (inv_nonneg.2 ht)) ?_
  rw [inv_smul_smul₀ ht0]
  -- move the tip to the first one and its image back
  obtain ⟨A, hA, -⟩ := exists_isometry_tip (Equiv.swap 0 k)
  obtain ⟨B, hB⟩ := exists_vertexMap_comp_eq (image_tripod_eq hA)
  let C := (ℝ ∙ (Θ (tip k) - tip 0))ᗮ.reflection
  have hA0 : A (tip 0) = tip k := by rw [hA, Equiv.swap_apply_left]
  have hC : C (Θ (tip k)) = tip 0 := Submodule.reflection_sub (by rw [hn, norm_tip, norm_tip])
  have key : IsDiffeoAt (fun x => C (Θ (A x))) (tip 0) := by
    refine isDiffeoAt_tip (C.continuous.comp (hc.comp A.continuous))
      (C.injective.comp (hi.comp A.injective)) (fun x => by simp [hn])
      (fun t ht x => by simp [hs t ht]) (fun x hx => ?_) (by rw [hA0, hC])
    have h1 : (fun x => C (Θ (A x))) ∘ vertexMap = fun x => C ((Θ ∘ vertexMap) (B x)) :=
      funext fun x => by simp [hB]
    have h2 : IsFree (Finset.univ : Finset (Fin 3)) (B x) := by
      rwa [← not_not (a := IsFree _ _), ← vertexMap_mem_tripod_iff, hB, ← image_tripod_eq hA,
        A.injective.mem_set_image, vertexMap_mem_tripod_iff, not_not]
    obtain ⟨h3, c, h4⟩ := h _ h2
    rw [h1]
    refine ⟨(IsDiffeoAt.of_linear C.toContinuousLinearEquiv).comp
      (h3.comp (IsDiffeoAt.of_linear B.toContinuousLinearEquiv)), c, fun w hw => ?_⟩
    have h5 := C.toContinuousLinearEquiv.hasFDerivAt.comp x
      (h3.differentiableAt.hasFDerivAt.comp x B.toContinuousLinearEquiv.hasFDerivAt)
    rw [← B.norm_map w, ← h4 _ ((B.inner_map_map x w).trans hw)]
    exact (congrArg (fun L : Space →L[ℝ] Space => ‖L w‖) h5.fderiv).trans (C.norm_map _)
  have h6 := (IsDiffeoAt.of_linear C.symm.toContinuousLinearEquiv).comp
    (IsDiffeoAt.comp (x := tip k) (f := A.symm) (by rwa [← hA0, A.symm_apply_apply])
      (IsDiffeoAt.of_linear A.symm.toContinuousLinearEquiv))
  exact h6.congr (.of_forall fun x => by simp)

end FurtherProofs.WebHomology
