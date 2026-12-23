/-
Orbifold forms of finite Sobolev class on the two spheres.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Canon.InstantonFloer.SobolevConnections
import Canon.Lemmas.InstantonFloer.ConeSpheres

/-!
# Rough orbifold forms on the two spheres

A function `h` of one variable gives on the product of the two spheres the exact orbifold
`1`-form `d (h (Re a) ψ)` along the axis of the half turn, for a cut-off `ψ` away from the
surface.  Its covariant derivatives of order `l` are bounded by the derivatives of `h` of order
at most `l + 1`, so the form is of class `Ľ²_k` if `h` has `k + 1` continuous derivatives: smooth
approximations of the highest derivative, integrated, give smooth forms that converge to it.

## Main results

* `InstantonFloer.SobolevRough.field_iterate_primitive_mem`: the exact form whose profile is an
  iterated primitive of order `k + 1` is of class `Ľ²_k`.
-/

open Matrix Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal

noncomputable section

namespace InstantonFloer.SobolevRough

open ConeBundleSanity

/-! ### Iterated integrals -/

/-- The primitive that vanishes at `2`. -/
def primitive (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (2 : ℝ)..t, f s

theorem hasDerivAt_primitive {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (primitive f) (f t) t :=
  hf.integral_hasStrictDerivAt 2 t |>.hasDerivAt

theorem continuous_primitive {f : ℝ → ℝ} (hf : Continuous f) : Continuous (primitive f) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_primitive hf t).continuousAt

theorem continuous_iterate_primitive {f : ℝ → ℝ} (hf : Continuous f) (j : ℕ) :
    Continuous (primitive^[j] f) := by
  induction j with
  | zero => exact hf
  | succ j ih => rw [Function.iterate_succ_apply']; exact continuous_primitive ih

theorem iteratedDeriv_iterate_primitive {f : ℝ → ℝ} (hf : Continuous f) :
    ∀ {j m : ℕ}, m ≤ j → iteratedDeriv m (primitive^[j] f) = primitive^[j - m] f
  | _, 0, _ => by simp
  | j + 1, m + 1, h => by
    rw [iteratedDeriv_succ', Function.iterate_succ_apply',
      show deriv (primitive (primitive^[j] f)) = primitive^[j] f from
        funext fun t => (hasDerivAt_primitive (continuous_iterate_primitive hf j) t).deriv,
      iteratedDeriv_iterate_primitive hf (Nat.le_of_succ_le_succ h), Nat.succ_sub_succ]

theorem contDiff_iterate_primitive {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    ContDiff ℝ ∞ (primitive^[j] f) := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    rw [Function.iterate_succ_apply', contDiff_infty_iff_deriv,
      show deriv (primitive (primitive^[j] f)) = primitive^[j] f from
        funext fun t => (hasDerivAt_primitive ih.continuous t).deriv]
    exact ⟨fun t => (hasDerivAt_primitive ih.continuous t).differentiableAt, ih⟩

theorem abs_iterate_primitive_sub_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {e : ℝ} (he : ∀ t, |f t - g t| ≤ e) (j : ℕ) {t : ℝ} (ht : |t| ≤ 6) :
    |primitive^[j] f t - primitive^[j] g t| ≤ 8 ^ j * e := by
  induction j generalizing t with
  | zero => simpa using he t
  | succ j ih =>
    have he0 : 0 ≤ 8 ^ j * e := mul_nonneg (by positivity) ((abs_nonneg _).trans (he 0))
    simp only [Function.iterate_succ_apply', primitive]
    rw [← intervalIntegral.integral_sub
      ((continuous_iterate_primitive hf j).intervalIntegrable _ _)
      ((continuous_iterate_primitive hg j).intervalIntegrable _ _), ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 8 ^ j * e) fun s hs => ?_)
      |>.trans ?_
    · refine ih (abs_le.2 ?_)
      obtain ⟨h1, h2⟩ := Set.uIoc_subset_uIcc hs
      rw [abs_le] at ht
      constructor
      · exact le_trans (le_min (by norm_num) ht.1) h1
      · exact le_trans h2 (max_le (by norm_num) ht.2)
    · rw [pow_succ]
      have : |t - 2| ≤ 8 := abs_le.2 ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩
      nlinarith

/-- A continuous function is a uniform limit of smooth functions. -/
theorem exists_smooth_approx {f : ℝ → ℝ} (hf : Continuous f) :
    ∃ g : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ∞ (g n)) ∧ ∀ n t, |g n t - f t| ≤ 1 / (n + 1) := by
  choose g hg hgf _ using fun n : ℕ => hf.exists_contDiff_approx ⊤
    (continuous_const (y := (1 / (n + 1) : ℝ))) fun _ => Nat.one_div_pos_of_nat
  exact ⟨g, hg, fun n t => (hgf n t).le⟩

/-! ### Cut-offs in the charts -/

/-- The cut-off in the first coordinate. -/
def bumpA : ContDiffBump (2 : ℂ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The cut-off under which the real part of the first coordinate is kept. -/
def bumpL : ContDiffBump (2 : ℂ) := ⟨1, 3 / 2, by norm_num, by norm_num⟩

/-- The cut-off in the second coordinate. -/
def bumpW : ContDiffBump (1 : ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The function vanishes off an annulus around the origin. -/
def IsAnnular (f : ℂ → ℝ) : Prop := ∀ z, f z ≠ 0 → 1 / 4 < ‖z‖ ∧ ‖z‖ < 4

theorem isAnnular_of_bump {c : ℂ} (f : ContDiffBump c) (h1 : f.rOut + 1 / 4 ≤ ‖c‖)
    (h2 : ‖c‖ + f.rOut ≤ 4) : IsAnnular f := by
  intro z hz
  have hd : z ∈ ball c f.rOut := f.support_eq ▸ hz
  rw [mem_ball, dist_eq_norm] at hd
  constructor
  · linarith [norm_sub_norm_le c z, norm_sub_rev c z]
  · linarith [norm_sub_norm_le z c]

theorem norm_change'_bounds {b b' : Bool} {z : ℂ}
    (h : 1 / 4 < ‖change' b b' z‖ ∧ ‖change' b b' z‖ < 4) : 1 / 4 < ‖z‖ ∧ ‖z‖ < 4 := by
  unfold change' at h
  split_ifs at h with hb
  · exact h
  · rw [norm_inv] at h
    have hz : 0 < ‖z‖ := by
      rcases (norm_nonneg z).eq_or_lt with e | e
      · rw [← e, _root_.inv_zero] at h; linarith [h.1]
      · exact e
    have e := mul_inv_cancel₀ hz.ne'
    constructor <;> nlinarith [h.1, h.2]

theorem contDiff_comp_change' {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (ha : IsAnnular f) (b b' : Bool) :
    ContDiff ℝ ∞ fun z => f (change' b b' z) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  rcases le_or_gt ‖z‖ (1 / 8) with hz | hz
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_lt continuous_norm continuous_const |>.mem_nhds
      (hz.trans_lt (by norm_num : (1 / 8 : ℝ) < 1 / 4))] with w hw
    by_contra h
    exact (norm_change'_bounds (ha _ h)).1.not_gt hw
  · refine hf.contDiffAt.comp z ?_
    unfold change'
    split_ifs
    · exact contDiffAt_id
    · exact contDiffAt_inv ℝ fun e => by simp [e] at hz; linarith

theorem change'_trans (b b' c : Bool) (z : ℂ) :
    change' b' c (change' b b' z) = change' b c z := by
  cases b <;> cases b' <;> cases c <;> simp [change']

/-- The real part of the first coordinate, cut off. -/
def cutRe (z : ℂ) : ℝ := z.re * bumpL z

/-- The variable that the profile is read at, in the chart `i`. -/
def variableAt (i : spheres.Index) (x : Coord) : ℝ := cutRe (change' i.1 false (complexA x))

/-- The cut-off in the chart `i`. -/
def cutoff (i : spheres.Index) (x : Coord) : ℝ :=
  bumpA (change' i.1 false (complexA x)) * bumpW (change' i.2 false (complexW x ^ 2))

theorem contDiff_cutRe : ContDiff ℝ ∞ cutRe := Complex.reCLM.contDiff.mul bumpL.contDiff

theorem isAnnular_cutRe : IsAnnular cutRe := fun z hz =>
  isAnnular_of_bump bumpL (by norm_num [bumpL]) (by norm_num [bumpL]) z (right_ne_zero_of_mul hz)

theorem abs_variableAt_le (i : spheres.Index) (x : Coord) : |variableAt i x| ≤ 6 := by
  rw [variableAt]
  generalize change' i.1 false (complexA x) = z
  rcases eq_or_ne (cutRe z) 0 with h | h
  · rw [h]; norm_num
  · rw [cutRe, abs_mul, abs_of_nonneg bumpL.nonneg]
    nlinarith [(isAnnular_cutRe z h).2, Complex.abs_re_le_norm z, bumpL.le_one (x := z),
      bumpL.nonneg (x := z), abs_nonneg z.re]

theorem contDiff_variableAt (i : spheres.Index) : ContDiff ℝ ∞ (variableAt i) :=
  (contDiff_comp_change' contDiff_cutRe isAnnular_cutRe _ _).comp (coe_clmA ▸ clmA.contDiff)

theorem contDiff_cutoff (i : spheres.Index) : ContDiff ℝ ∞ (cutoff i) :=
  ((contDiff_comp_change' bumpA.contDiff
      (isAnnular_of_bump bumpA (by norm_num [bumpA]) (by norm_num [bumpA])) _ _).comp
        (coe_clmA ▸ clmA.contDiff)).mul
    ((contDiff_comp_change' bumpW.contDiff
      (isAnnular_of_bump bumpW (by norm_num [bumpW]) (by norm_num [bumpW])) _ _).comp
        ((coe_clmW ▸ clmW.contDiff).pow 2))

theorem cutoff_eq_zero (i : spheres.Index) {x : Coord} (hx : x ∉ closedBall (0 : Coord) 4) :
    cutoff i x = 0 := by
  by_contra h
  refine hx (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun s => ?_))
  have hA := (norm_change'_bounds (isAnnular_of_bump bumpA (by norm_num [bumpA])
    (by norm_num [bumpA]) _ (left_ne_zero_of_mul h))).2
  have hW := (norm_change'_bounds (isAnnular_of_bump bumpW (by norm_num [bumpW])
    (by norm_num [bumpW]) _ (right_ne_zero_of_mul h))).2
  rw [norm_pow] at hW
  have hW' : ‖complexW x‖ < 4 := by nlinarith [norm_nonneg (complexW x)]
  rw [Real.norm_eq_abs]
  fin_cases s
  · exact ((Complex.abs_re_le_norm (complexA x)).trans hA.le)
  · exact ((Complex.abs_im_le_norm (complexA x)).trans hA.le)
  · exact ((Complex.abs_re_le_norm (complexW x)).trans hW'.le)
  · exact ((Complex.abs_im_le_norm (complexW x)).trans hW'.le)

/-- The function with the profile `h`, in the chart `i`. -/
def potential (h : ℝ → ℝ) (i : spheres.Index) (x : Coord) : ℝ := h (variableAt i x) * cutoff i x

theorem potential_eq_of_coverChart_eq (h : ℝ → ℝ) {i j : spheres.Index} {x y : Coord}
    (e : spheres.coverChart j y = spheres.coverChart i x) : potential h j y = potential h i x := by
  obtain ⟨hA, hW⟩ := Prod.ext_iff.1 e
  simp only [ConeBundle.coverChart, spheres, chart, complexA_cover, complexW_cover] at hA hW
  simp only [potential, variableAt, cutoff]
  rw [(eq_change hA).1, (eq_change hW).1, change'_trans, change'_trans]

/-- The axis of the half turn. -/
def axisVec : Fin 3 → ℝ := ![0, 0, 1]

theorem frames_mulVec_axisVec (i j : Bool × Bool) (x y : Coord) :
    frames i j x y *ᵥ axisVec = axisVec := by
  unfold frames
  split_ifs
  · rw [one_mulVec]
  · funext s; fin_cases s <;> simp [halfTurn, axisVec, mulVec_diagonal]

/-- The exact `1`-form with the profile `h`, along the axis. -/
def field (h : ℝ → ℝ) : spheres.Index → TensorField 1 := fun i x idx =>
  partialDeriv (idx 0) (potential h i) x • axisVec

theorem field_apply {h : ℝ → ℝ} (hh : Differentiable ℝ h) (i : spheres.Index) (x : Coord)
    (idx : Fin 1 → Fin 4) :
    field h i x idx = (deriv h (variableAt i x) *
        (partialDeriv (idx 0) (variableAt i) x * cutoff i x) +
      h (variableAt i x) * partialDeriv (idx 0) (cutoff i) x) • axisVec := by
  have hd : HasFDerivAt (potential h i)
      (h (variableAt i x) • fderiv ℝ (cutoff i) x +
        cutoff i x • (deriv h (variableAt i x) • fderiv ℝ (variableAt i) x)) x :=
    ((hh _).hasDerivAt.comp_hasFDerivAt x
      ((contDiff_variableAt i).differentiable (by simp) x).hasFDerivAt).mul
      ((contDiff_cutoff i).differentiable (by simp) x).hasFDerivAt
  simp only [field, partialDeriv, hd.fderiv, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul]
  congr 1
  ring

theorem field_sub {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    field f - field g = field (f - g) := by
  funext i x idx
  simp only [Pi.sub_apply, field_apply hf, field_apply hg, field_apply (hf.sub hg),
    deriv_sub (hf _) (hg _), ← sub_smul]
  congr 1
  ring

theorem field_mem_forms {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) : field h ∈ spheres.forms 1 := by
  have hp : ∀ i, ContDiff ℝ ∞ (potential h i) := fun i =>
    (hh.comp (contDiff_variableAt i)).mul (contDiff_cutoff i)
  refine ⟨fun i idx b => ?_, fun i x hx => absurd trivial hx, fun i x idx σ => ?_,
    fun i j U φ hU _ _ hφ hl r hr _ idx => ?_⟩
  · exact (((hp i).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).mul contDiff_const
      |>.contDiffOn
  · rw [Subsingleton.elim σ 1]; simp
  · rw [← (Equiv.funUnique (Fin 1) (Fin 4)).symm.sum_comp]
    change _ = frames i j r (φ r) *ᵥ _
    simp only [Finset.univ_unique, Finset.prod_singleton, field, mulVec_smul, smul_smul,
      ← Finset.sum_smul, Equiv.funUnique_symm_apply,
      uniqueElim_const, Fin.default_eq_zero]
    rw [show frames i j r (φ r) *ᵥ axisVec = axisVec from frames_mulVec_axisVec _ _ _ _]
    congr 1
    have hev : potential h j ∘ φ =ᶠ[𝓝 r] potential h i := by
      filter_upwards [hU.mem_nhds hr] with q hq using potential_eq_of_coverChart_eq h (hl q hq)
    have hφr := (hφ.contDiffAt (hU.mem_nhds hr)).differentiableAt (by simp)
    rw [partialDeriv, ← hev.fderiv_eq, fderiv_comp r ((hp j).differentiable (by simp) _) hφr,
      ContinuousLinearMap.comp_apply]
    conv_rhs => rw [pi_eq_sum_univ' (fderiv ℝ φ r (Pi.single (idx 0) 1))]
    simp [map_sum, map_smul, jacobian, partialDeriv]

/-! ### Covariant derivatives -/

theorem contDiff_gram (μ ν : Fin 4) : ContDiff ℝ ∞ fun x => gram x μ ν := by
  simpa [ConeBundle.coverDomain, spheres, contDiffOn_univ] using
    spheres.contDiffOn_metric (false, false) μ ν

theorem gram_pos (x : Coord) (s : Fin 4) : 0 < gram x s s := by
  fin_cases s <;> simp [gram, factor_pos]

theorem inv_gram (x : Coord) : (gram x)⁻¹ = diagonal fun s => (gram x s s)⁻¹ :=
  inv_eq_right_inv (by
    conv_lhs => arg 1; rw [gram]
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext s
    have := (gram_pos x s).ne'
    simp only [gram, diagonal_apply_eq] at this ⊢
    rw [mul_inv_cancel₀ this])

theorem contDiff_gram_inv (μ ν : Fin 4) : ContDiff ℝ ∞ fun x => (gram x)⁻¹ μ ν := by
  simp only [inv_gram, diagonal_apply]
  split_ifs
  · exact (contDiff_gram μ μ).inv fun x => (gram_pos x μ).ne'
  · exact contDiff_const

theorem contDiff_christoffel (μ ν ρ : Fin 4) :
    ContDiff ℝ ∞ fun x => christoffel gram x μ ν ρ := by
  have hp : ∀ a b c, ContDiff ℝ ∞ fun x => partialDeriv a (fun y => gram y b c) x := fun a b c =>
    ((contDiff_gram b c).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact contDiff_const.mul (ContDiff.sum fun σ _ =>
    (contDiff_gram_inv ρ σ).mul (((hp μ ν σ).add (hp ν μ σ)).sub (hp σ μ ν)))

/-- The field with coefficients `P` on the derivatives of order below `N` of the profile. -/
def jet {q : ℕ} (N : ℕ) (P : ℕ → TensorField q) (h : ℝ → ℝ) (i : spheres.Index) : TensorField q :=
  fun x idx => ∑ m ∈ Finset.range N, iteratedDeriv m h (variableAt i x) • P m x idx

/-- The covariant derivatives of order `l` of the exact forms are combinations, with smooth
coefficients of compact support, of the derivatives of the profile of order at most `l + 1`. -/
theorem exists_coefficients (i : spheres.Index) (l : ℕ) :
    ∃ P : ℕ → TensorField (1 + l), (∀ m idx, ContDiff ℝ ∞ fun x => P m x idx) ∧
      (∀ m, ∀ x ∉ closedBall (0 : Coord) 4, P m x = 0) ∧
      ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h →
        iterCovDeriv gram (fun _ => 0) (field h i) l = jet (l + 2) P h i := by
  have hL : ∀ μ, ContDiff ℝ ∞ fun x => partialDeriv μ (variableAt i) x := fun μ =>
    ((contDiff_variableAt i).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  induction l with
  | zero =>
    refine ⟨fun m x idx => match m with
      | 0 => partialDeriv (idx 0) (cutoff i) x • axisVec
      | 1 => (partialDeriv (idx 0) (variableAt i) x * cutoff i x) • axisVec
      | _ + 2 => 0, fun m idx => ?_, fun m x hx => ?_, fun h hh => ?_⟩
    · rcases m with - | - | m
      · exact (((contDiff_cutoff i).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).smul
          contDiff_const
      · exact ((hL _).mul (contDiff_cutoff i)).smul contDiff_const
      · exact contDiff_const
    · have hev : cutoff i =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy using
          cutoff_eq_zero i hy
      funext idx
      rcases m with - | - | m <;>
        simp [partialDeriv, hev.fderiv_eq, cutoff_eq_zero i hx]
    · funext x idx
      simp only [iterCovDeriv, jet, field_apply (hh.differentiable (by simp)),
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, iteratedDeriv_zero,
        iteratedDeriv_one, smul_smul, ← add_smul, zero_add]
      congr 1
      ring
  | succ l ih =>
    obtain ⟨P, hP, hP0, hPh⟩ := ih
    let Q : ℕ → TensorField (1 + l + 1) := fun m x idx =>
      (if m < l + 2 then partialDeriv (idx 0) (fun y => P m y (Fin.tail idx)) x -
        ∑ s, ∑ ρ, christoffel gram x (idx 0) (idx s.succ) ρ •
          P m x (Function.update (Fin.tail idx) s ρ) else 0) +
      if 0 < m then partialDeriv (idx 0) (variableAt i) x • P (m - 1) x (Fin.tail idx) else 0
    refine ⟨Q, fun m idx => ?_, fun m x hx => ?_, fun h hh => ?_⟩
    · refine ContDiff.add ?_ ?_
      · split_ifs
        · exact (((hP m _).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).sub
            (ContDiff.sum fun s _ => ContDiff.sum fun ρ _ =>
              (contDiff_christoffel _ _ _).smul (hP m _))
        · exact contDiff_const
      · split_ifs
        · exact (hL _).smul (hP _ _)
        · exact contDiff_const
    · funext idx
      have hev : (fun y => P m y (Fin.tail idx)) =ᶠ[𝓝 x] fun _ => (0 : Fin 3 → ℝ) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
        simp [hP0 m y hy]
      simp [Q, partialDeriv, hev.fderiv_eq, hP0 _ x hx]
    · funext x idx
      rw [iterCovDeriv, hPh h hh]
      have hd : HasFDerivAt (fun y => jet (l + 2) P h i y (Fin.tail idx))
          (∑ m ∈ Finset.range (l + 2), (iteratedDeriv m h (variableAt i x) •
              fderiv ℝ (fun y => P m y (Fin.tail idx)) x +
            ((iteratedDeriv (m + 1) h (variableAt i x) •
                fderiv ℝ (variableAt i) x : Coord →L[ℝ] ℝ)).smulRight
              (P m x (Fin.tail idx)))) x := by
        refine HasFDerivAt.fun_sum fun m _ => ?_
        have hc : HasFDerivAt (fun y => iteratedDeriv m h (variableAt i y))
            (iteratedDeriv (m + 1) h (variableAt i x) • fderiv ℝ (variableAt i) x) x := by
          rw [iteratedDeriv_succ]
          exact ((hh.differentiable_iteratedDeriv m (by exact_mod_cast ENat.natCast_lt_top m))
            _).hasDerivAt.comp_hasFDerivAt x
              ((contDiff_variableAt i).differentiable (by simp) x).hasFDerivAt
        exact hc.smul ((hP m _).differentiable (by simp) x).hasFDerivAt
      simp only [covDeriv, partialDeriv, hd.fderiv, map_zero, LinearMap.zero_apply, add_zero,
        Pi.zero_apply]
      have e₁ : ∀ A : ℕ → Fin 3 → ℝ, ∑ m ∈ Finset.range (l + 2 + 1),
          iteratedDeriv m h (variableAt i x) • (if m < l + 2 then A m else 0) =
            ∑ m ∈ Finset.range (l + 2), iteratedDeriv m h (variableAt i x) • A m := fun A => by
        rw [Finset.sum_range_succ, if_neg (lt_irrefl _), smul_zero, add_zero]
        exact Finset.sum_congr rfl fun m hm => by rw [if_pos (Finset.mem_range.1 hm)]
      have e₂ : ∀ B : ℕ → Fin 3 → ℝ, ∑ m ∈ Finset.range (l + 2 + 1),
          iteratedDeriv m h (variableAt i x) • (if 0 < m then B (m - 1) else 0) =
            ∑ m ∈ Finset.range (l + 2), iteratedDeriv (m + 1) h (variableAt i x) • B m :=
        fun B => by simp [Finset.sum_range_succ' _ (l + 2)]
      rw [show l + 1 + 2 = l + 2 + 1 from rfl]
      simp only [jet, Q, smul_add, Finset.sum_add_distrib, e₁,
        e₂ fun m => fderiv ℝ (variableAt i) x (Pi.single (idx 0) 1) • P m x (Fin.tail idx),
        _root_.sum_apply, _root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.smulRight_apply, partialDeriv, smul_sub, Finset.sum_sub_distrib,
        Finset.smul_sum, smul_eq_mul, smul_smul]
      rw [show ∀ a b c : Fin 3 → ℝ, a + b - c = a - c + b from fun a b c => by abel]
      congr 2
      refine Eq.symm ?_
      rw [Finset.sum_comm]
      refine Eq.symm ?_
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
      simp only [mul_comm]

/-- The Sobolev bound: the energy of order `l` of an exact form is at most a constant times the
square of a bound on the derivatives of order at most `l + 1` of the profile. -/
theorem exists_energyDensity_le (l : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h →
    ∀ δ : ℝ, (∀ m ≤ l + 1, ∀ t : ℝ, |t| ≤ 6 → |iteratedDeriv m h t| ≤ δ) →
      ∀ x, spheres.energyDensity l (field h) x ≤ ENNReal.ofReal (δ ^ 2 * C) := by
  choose P hP hP0 hPh using fun i : spheres.Index => exists_coefficients i l
  let S : spheres.Index → Coord → (Fin (1 + l) → Fin 4) → Fin 3 → ℝ := fun i r idx s =>
    ∑ m ∈ Finset.range (l + 2), |P i m r idx s|
  let M : spheres.Index → Coord → ℝ := fun i r => ∑ idx, ∑ idx',
    |∏ s, (gram r)⁻¹ (idx s) (idx' s)| * ∑ s, S i r idx s * S i r idx' s
  have hS : ∀ i idx s, Continuous fun r => S i r idx s := fun i idx s =>
    continuous_finsetSum _ fun m _ => ((continuous_apply s).comp (hP i m idx).continuous).abs
  have hM : ∀ i, Continuous (M i) := fun i =>
    continuous_finsetSum _ fun idx _ => continuous_finsetSum _ fun idx' _ =>
      (continuous_finsetProd _ fun s _ => (contDiff_gram_inv _ _).continuous).abs.mul
        (continuous_finsetSum _ fun s _ => (hS i idx s).mul (hS i idx' s))
  choose D hD using fun i => (isCompact_closedBall (0 : Coord) 4).exists_bound_of_continuousOn
    (hM i).continuousOn
  have : Fintype spheres.Index := inferInstanceAs (Fintype (Bool × Bool))
  refine ⟨∑ i, |D i|, by positivity, fun h hh δ hδ x => ?_⟩
  refine iSup_le fun i => iSup_le fun r => iSup_le fun _ => iSup_le fun _ =>
    ENNReal.ofReal_le_ofReal ?_
  change tensorLengthSq (gram r) (iterCovDeriv gram (fun _ => 0) (field h i) l r) / _ ≤ _
  rw [hPh i h hh, Nat.factorial_one, Nat.cast_one, div_one]
  have hv : ∀ idx s, |jet (l + 2) (P i) h i r idx s| ≤ δ * S i r idx s := fun idx s => by
    simp only [jet, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, S, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hδ m (Nat.le_of_lt_succ (Finset.mem_range.1 hm)) _
      (abs_variableAt_le i r)) (abs_nonneg _)
  calc tensorLengthSq (gram r) (jet (l + 2) (P i) h i r) ≤ δ ^ 2 * M i r := by
        simp only [tensorLengthSq, M, Finset.mul_sum, dotProduct]
        refine Finset.sum_le_sum fun idx _ => Finset.sum_le_sum fun idx' _ =>
          Finset.sum_le_sum fun s _ => (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul, mul_comm (δ ^ 2), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc _ ≤ δ * S i r idx s * (δ * S i r idx' s) :=
              mul_le_mul (hv idx s) (hv idx' s) (abs_nonneg _) ((abs_nonneg _).trans (hv idx s))
          _ = _ := by ring
    _ ≤ δ ^ 2 * ∑ j, |D j| := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg δ)
        by_cases hr : r ∈ closedBall (0 : Coord) 4
        · exact ((le_abs_self _).trans ((hD i r hr).trans (le_abs_self _))).trans
            (Finset.single_le_sum (fun j _ => abs_nonneg (D j)) (Finset.mem_univ i))
        · refine le_of_eq_of_le ?_ (Finset.sum_nonneg fun j _ => abs_nonneg (D j))
          simp [M, S, hP0 i _ r hr]

theorem volume_ne_top :
    letI : MeasurableSpace (OnePoint ℂ × OnePoint ℂ) := borel _
    spheres.volume surfaceᶜ ≠ ⊤ := by
  let _ : MeasurableSpace (OnePoint ℂ × OnePoint ℂ) := borel _
  have : BorelSpace (OnePoint ℂ × OnePoint ℂ) := ⟨rfl⟩
  have : Fintype spheres.Index := inferInstanceAs (Fintype (Bool × Bool))
  refine ne_top_of_le_ne_top ?_ (iSup_le (a := Measure.sum fun i =>
    chartMeasure (spheres.coverChart i) (spheres.coverDomain i) (spheres.metric i))
    (fun i => Measure.le_sum _ i) surfaceᶜ)
  rw [Measure.sum_fintype, Measure.finsetSum_apply]
  refine ENNReal.sum_ne_top.2 fun i _ => ?_
  have hm : Measurable (spheres.coverChart i) := by
    refine (Continuous.prodMk ?_ ?_).measurable
    · simp only [complexA_cover]
      exact (isOpenEmbedding_affine i.1).continuous.comp (coe_clmA ▸ clmA.continuous)
    · simp only [complexW_cover]
      exact (isOpenEmbedding_affine i.2).continuous.comp ((coe_clmW ▸ clmW.continuous).pow 2)
  have hS : MeasurableSet surfaceᶜ :=
    ((isClosed_singleton.union isClosed_singleton).preimage continuous_snd).measurableSet.compl
  rw [chartMeasure, Measure.map_apply hm hS, withDensity_apply _ (hm hS)]
  have hint : Integrable (fun r : Coord => ∏ s, 4 * (1 + r s ^ 2)⁻¹) :=
    Integrable.fintype_prod fun _ => integrable_inv_one_add_sq.const_mul 4
  refine ne_top_of_le_ne_top hint.lintegral_lt_top.ne ((setLIntegral_le_lintegral _ _).trans
    ((lintegral_mono' Measure.restrict_le_self le_rfl).trans (lintegral_mono fun r =>
      ENNReal.ofReal_le_ofReal ?_)))
  have key : ∀ z : ℂ, factor z ≤ 4 * (1 + z.re ^ 2)⁻¹ * (4 * (1 + z.im ^ 2)⁻¹) := fun z => by
    rw [factor, Complex.normSq_apply, show 4 * (1 + z.re ^ 2)⁻¹ * (4 * (1 + z.im ^ 2)⁻¹) =
      16 / ((1 + z.re ^ 2) * (1 + z.im ^ 2)) by field_simp; norm_num]
    refine div_le_div₀ (by norm_num) (by norm_num) (by positivity) ?_
    nlinarith [sq_nonneg z.re, sq_nonneg z.im, sq_nonneg (z.re * z.im), sq_nonneg (z.re * z.re),
      sq_nonneg (z.im * z.im)]
  change Real.sqrt (gram r).det / 2 ≤ _
  rw [gram, det_diagonal, Fin.prod_univ_four, Fin.prod_univ_four]
  simp only [Matrix.cons_val]
  rw [show factor (complexA r) * factor (complexA r) * factor (complexW r) * factor (complexW r) =
      (factor (complexA r) * factor (complexW r)) ^ 2 by ring,
    Real.sqrt_sq (mul_nonneg (factor_pos _).le (factor_pos _).le)]
  have hA := key (complexA r)
  have hW := key (complexW r)
  have := mul_le_mul hA hW (factor_pos _).le ((factor_pos _).le.trans hA)
  have hpos := mul_pos (factor_pos (complexA r)) (factor_pos (complexW r))
  simp only [complexA, complexW] at this hpos ⊢
  nlinarith

theorem exists_sobolevNormSq_le (k : ℕ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h →
    ∀ δ : ℝ, (∀ m ≤ k + 1, ∀ t : ℝ, |t| ≤ 6 → |iteratedDeriv m h t| ≤ δ) →
      spheres.sobolevNormSq k (field h) ≤ ENNReal.ofReal (δ ^ 2) * C := by
  let _ : MeasurableSpace (OnePoint ℂ × OnePoint ℂ) := borel _
  choose C hC0 hC using exists_energyDensity_le
  refine ⟨∑ l ∈ Finset.range (k + 1), ENNReal.ofReal (C l) * spheres.volume surfaceᶜ,
    ENNReal.sum_ne_top.2 fun l _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top volume_ne_top,
    fun h hh δ hδ => ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]
  refine le_trans (lintegral_mono fun x => hC l h hh δ (fun m hm => hδ m
    (hm.trans (Nat.succ_le_succ (Nat.le_of_lt_succ (Finset.mem_range.1 hl))))) x) ?_
  rw [setLIntegral_const]

/-! ### Rough forms -/

theorem differentiable_iterate_primitive {f : ℝ → ℝ} (hf : Continuous f) (k : ℕ) :
    Differentiable ℝ (primitive^[k + 1] f) := fun t => by
  rw [Function.iterate_succ_apply']
  exact (hasDerivAt_primitive (continuous_iterate_primitive hf k) t).differentiableAt

/-- The exact form whose profile has `k + 1` continuous derivatives is of class `Ľ²_k`. -/
theorem field_iterate_primitive_mem {f : ℝ → ℝ} (hf : Continuous f) (k : ℕ) :
    field (primitive^[k + 1] f) ∈ spheres.sobolevForms 1 k := by
  obtain ⟨g, hg, hgf⟩ := exists_smooth_approx hf
  let e : ℕ → ℝ := fun n => 1 / (n + 1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hsmooth : ∀ n, ContDiff ℝ ∞ (primitive^[k + 1] (g n)) := fun n =>
    contDiff_iterate_primitive (hg n) _
  refine Submodule.subset_span ⟨fun i x hx => absurd trivial hx,
    fun n => ⟨field (primitive^[k + 1] (g n)), field_mem_forms (hsmooth n)⟩, ?_, fun i idx => ?_⟩
  · obtain ⟨C, hC, hbound⟩ := exists_sobolevNormSq_le k
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun mn : ℕ × ℕ => ENNReal.ofReal ((8 ^ (k + 1) * (e mn.1 + e mn.2)) ^ 2) * C)
      ?_ (fun _ => zero_le) fun mn => ?_
    · have h1 : Tendsto (fun mn : ℕ × ℕ => (8 ^ (k + 1) * (e mn.1 + e mn.2)) ^ 2) atTop (𝓝 0) := by
        rw [← prod_atTop_atTop_eq]
        simpa using (((he.comp tendsto_fst).add
          (he.comp tendsto_snd)).const_mul ((8 : ℝ) ^ (k + 1))).pow 2
      simpa using ENNReal.Tendsto.mul_const ((ENNReal.tendsto_ofReal h1)) (Or.inr hC)
    · simp only
      rw [field_sub ((hsmooth _).differentiable (by simp)) ((hsmooth _).differentiable (by simp))]
      refine hbound _ ((hsmooth _).sub (hsmooth _)) _ fun m hm t ht => ?_
      rw [iteratedDeriv_fun_sub ((hsmooth _).of_le (by exact_mod_cast le_top)).contDiffAt
          ((hsmooth _).of_le (by exact_mod_cast le_top)).contDiffAt,
        iteratedDeriv_iterate_primitive (hg _).continuous hm,
        iteratedDeriv_iterate_primitive (hg _).continuous hm]
      have hk : ∀ s, |g mn.1 s - g mn.2 s| ≤ e mn.1 + e mn.2 := fun s =>
        (abs_sub_le _ (f s) _).trans (add_le_add (hgf _ _)
          (by rw [abs_sub_comm]; exact hgf _ _))
      refine (abs_iterate_primitive_sub_le (hg _).continuous (hg _).continuous hk _ ht).trans ?_
      refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) ?_
      exact (abs_nonneg _).trans (hk 0)
  · refine TendstoUniformlyOn.tendstoLocallyUniformlyOn (Metric.tendstoUniformlyOn_iff.2
      fun ε hε => ?_)
    have hcont : Continuous fun x : Coord =>
        |partialDeriv (idx 0) (variableAt i) x * cutoff i x| +
          |partialDeriv (idx 0) (cutoff i) x| :=
      (((((contDiff_variableAt i).fderiv_right (m := ∞) (by simp)).clm_apply
        contDiff_const).continuous).mul (contDiff_cutoff i).continuous).abs.add
      ((((contDiff_cutoff i).fderiv_right (m := ∞) (by simp)).clm_apply
        contDiff_const).continuous).abs
    obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : Coord) 4).exists_bound_of_continuousOn
      hcont.continuousOn
    have h0 : Tendsto (fun n : ℕ => 8 ^ (k + 1) * e n * |D|) atTop (𝓝 0) := by
      simpa using (he.const_mul ((8 : ℝ) ^ (k + 1))).mul_const |D|
    have hdf := differentiable_iterate_primitive hf k
    filter_upwards [h0.eventually (gt_mem_nhds hε)] with n hn x _
    have hdiff := congrFun (congrFun (congrFun (field_sub
      ((hsmooth n).differentiable (by simp)) hdf) i) x) idx
    rw [dist_comm, dist_eq_norm]
    refine lt_of_le_of_lt ?_ hn
    change ‖(field (primitive^[k + 1] (g n)) - field (primitive^[k + 1] f)) i x idx‖ ≤ _
    rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply] at hdiff
    simp only [Pi.sub_apply, hdiff, field_apply (((hsmooth n).differentiable (by simp)).sub hdf)]
    have hax : ‖axisVec‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun s => by
      fin_cases s <;> simp [axisVec]
    have hb : ∀ m ≤ 1, |iteratedDeriv m (primitive^[k + 1] (g n)) (variableAt i x) -
        iteratedDeriv m (primitive^[k + 1] f) (variableAt i x)| ≤ 8 ^ (k + 1) * e n := by
      intro m hm
      have hm' : m ≤ k + 1 := hm.trans (Nat.succ_le_succ (Nat.zero_le _))
      rw [iteratedDeriv_iterate_primitive (hg n).continuous hm',
        iteratedDeriv_iterate_primitive hf hm']
      exact (abs_iterate_primitive_sub_le (hg n).continuous hf (hgf n) _
        (abs_variableAt_le i x)).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) ((abs_nonneg _).trans (hgf n 0)))
    have hb0 := hb 0 zero_le_one
    have hb1 := hb 1 le_rfl
    have hpos : 0 ≤ 8 ^ (k + 1) * e n := (abs_nonneg _).trans hb0
    simp only [iteratedDeriv_zero, iteratedDeriv_one] at hb0 hb1
    rw [norm_smul, deriv_sub ((hsmooth n).differentiable (by simp) _) (hdf _), Real.norm_eq_abs]
    refine (mul_le_mul (abs_add_le _ _) hax (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_one, abs_mul, abs_mul (primitive^[k + 1] (g n) (variableAt i x) -
      primitive^[k + 1] f (variableAt i x))]
    refine (add_le_add (mul_le_mul_of_nonneg_right hb1 (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hb0 (abs_nonneg _))).trans ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hpos
    by_cases hx : x ∈ closedBall (0 : Coord) 4
    · exact ((le_abs_self _).trans (hD x hx)).trans (le_abs_self _)
    · have hev : cutoff i =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy using
          cutoff_eq_zero i hy
      simp [partialDeriv, hev.fderiv_eq, cutoff_eq_zero i hx]

/-- Near the point `(2, 0, 1, 0)` of the first chart the potential is the profile. -/
theorem potential_eventuallyEq (h : ℝ → ℝ) :
    potential h ((false, false) : Bool × Bool) =ᶠ[𝓝 ![2, 0, 1, 0]] fun x => h (x 0) := by
  have hA : Tendsto complexA (𝓝 ![2, 0, 1, 0]) (𝓝 (2 : ℂ)) := by
    have h := clmA.continuous.tendsto ![2, 0, 1, 0]
    rw [coe_clmA] at h
    convert h
    apply Complex.ext <;> simp [complexA]
  have hW : Tendsto (fun x => complexW x ^ 2) (𝓝 ![2, 0, 1, 0]) (𝓝 (1 : ℂ)) := by
    have h := (clmW.continuous.pow 2).tendsto ![2, 0, 1, 0]
    rw [coe_clmW] at h
    convert h using 2
    rw [Pi.pow_apply]
    apply Complex.ext <;> simp [complexW, sq]
  filter_upwards [hA.eventually bumpA.eventuallyEq_one, hA.eventually bumpL.eventuallyEq_one,
    hW.eventually bumpW.eventuallyEq_one] with x h1 h2 h3
  simp only [Pi.one_apply] at h1 h2 h3
  have hre : (complexA x).re = x 0 := rfl
  simp [potential, variableAt, cutoff, cutRe, change', h1, h2, h3, hre]

end InstantonFloer.SobolevRough

end
