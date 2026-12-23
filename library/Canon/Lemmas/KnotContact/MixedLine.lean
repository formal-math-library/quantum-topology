/-
The map of a strip that runs along a segment with the covector growing at both ends.
-/
import Canon.KnotContact.LinkChord
import Canon.KnotContact.PuncturedDisc
import Canon.Lemmas.KnotContact.HalfPlane.StripBound
import Canon.Lemmas.KnotContact.Oval
import Canon.Lemmas.KnotContact.StandardStructure
import Canon.Lemmas.KnotContact.StripMap
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# The map of a strip with two positive ends

The point `(0, 2, 0)` has a chord to the vertex `(0, 1, 0)` of the ellipse and one back.  In strip
coordinates `w` the map below runs along the segment between them with the covector
`h(re w) e₁ + 2 e₂`, `h s = exp (-s/π) - exp (s/π)`, so it grows at both ends in opposite
directions.  As its norm is `exp (-s/π) + exp (s/π)`, it is holomorphic for the standard structure.

* `KnotContact.mixedMap`: the map on the half plane.
* `KnotContact.norm_covector`, `KnotContact.isExpDecaying_exp`: its norm and its ends.
-/

noncomputable section

namespace KnotContact

open scoped RealInnerProductSpace ContDiff Topology
open Complex (I)
open Filter

/-- The vertex of the ellipse. -/
def vertex : Space := !₂[0, 1, 0]

/-- The third unit vector. -/
def upward : Space := !₂[0, 0, 1]

/-- The point on the axis through the vertex, at distance one. -/
def axisPoint : Space := !₂[0, 2, 0]

theorem vertex_eq : ellipse 0 (Real.pi / 2) = vertex := by simp [ellipse_apply, vertex]

/-- The chord to the ellipse from the point. -/
def toVertex : LinkChord ellipse axisPoint where
  start := (axisPoint, -vertex)
  length := 1
  length_pos := one_pos
  start_mem := Or.inr ⟨rfl, by rw [norm_neg]; exact norm_vec_eq_one (by ring)⟩
  finish_mem := Or.inl ⟨Real.pi / 2, by
      rw [vertex_eq]
      ext i
      fin_cases i <;> norm_num [reebFlow, axisPoint, vertex],
    by rw [reebFlow, norm_neg]; exact norm_vec_eq_one (by ring),
    by rw [reebFlow, deriv_ellipse, inner_neg_left, vertex, inner_vec]; simp⟩

/-- The chord to the point from the ellipse. -/
def fromVertex : LinkChord ellipse axisPoint where
  start := (vertex, vertex)
  length := 1
  length_pos := one_pos
  start_mem := Or.inl ⟨Real.pi / 2, vertex_eq, norm_vec_eq_one (by ring),
    by rw [deriv_ellipse, vertex, inner_vec]; simp⟩
  finish_mem := Or.inr ⟨by
      ext i
      fin_cases i <;> norm_num [reebFlow, axisPoint, vertex],
    norm_vec_eq_one (by ring)⟩

theorem ellipse_ne_axisPoint (s : ℝ) : ellipse 0 s ≠ axisPoint := fun h => by
  have := congrArg (fun v : Space => v 1) h
  simp [ellipse_apply, axisPoint] at this
  linarith [Real.sin_le_one s]

theorem notMem_unitConormal_of_eq {x : Phase} (h : x.1 = axisPoint) : x ∉ unitConormal ellipse := by
  rintro ⟨s, hs, -⟩
  exact ellipse_ne_axisPoint s (hs.trans h)

theorem isToKnot_toVertex : toVertex.IsToKnot :=
  ⟨⟨rfl, by simpa [toVertex, vertex] using norm_vec_eq_one (a := 0) (b := 1) (c := 0) (by ring)⟩,
    toVertex.finish_mem.resolve_right fun h => by
      have := congrArg (fun v : Space => v 1) h.1
      simp [reebFlow, toVertex, axisPoint, vertex] at this⟩

theorem isFromKnot_fromVertex : fromVertex.IsFromKnot :=
  ⟨fromVertex.start_mem.resolve_right fun h => by
      have := congrArg (fun v : Space => v 1) h.1
      simp [fromVertex, axisPoint, vertex] at this,
    fromVertex.finish_mem.resolve_left fun h => notMem_unitConormal_of_eq (by
      ext i
      fin_cases i <;> norm_num [reebFlow, fromVertex, axisPoint, vertex]) h⟩

theorem footHessian_vertex : 0 < footHessian ellipse axisPoint vertex := by
  have h : ellipse 0 (parameter ellipse vertex) = vertex :=
    Function.invFun_eq (f := fun s => ellipse 0 s) ⟨Real.pi / 2, vertex_eq⟩
  have h0 := congrArg (fun v : Space => v 0) h
  have h1 := congrArg (fun v : Space => v 1) h
  simp [ellipse_apply, vertex] at h0 h1
  rw [footHessian, deriv_deriv_ellipse, deriv_ellipse, axisPoint, vertex, inner_sub_left,
    inner_vec, inner_vec, inner_vec, h0, h1]
  norm_num

theorem degree_toVertex : toVertex.degree = 0 := by
  rw [LinkChord.degree, dif_neg fun g => notMem_unitConormal_of_eq rfl g.1,
    if_neg fun g => notMem_unitConormal_of_eq rfl g.1,
    if_neg]
  have : toVertex.finish.1 = vertex := by
    ext i
    fin_cases i <;> norm_num [LinkChord.finish, reebFlow, toVertex, axisPoint, vertex]
  rw [this]
  exact footHessian_vertex.le.not_gt

theorem degree_fromVertex : fromVertex.degree = 1 := by
  rw [LinkChord.degree, dif_neg fun g => notMem_unitConormal_of_eq (by
    ext i
    fin_cases i <;> norm_num [LinkChord.finish, reebFlow, fromVertex, axisPoint, vertex]) g.2, if_pos isFromKnot_fromVertex, if_neg]
  exact footHessian_vertex.le.not_gt

/-- The multiple of the vertex in the covector. -/
def height (s : ℝ) : ℝ := Real.exp (-s / Real.pi) - Real.exp (s / Real.pi)

/-- The map in strip coordinates. -/
def mixedLine (w : ℂ) : Phase :=
  (axisPoint + (-(w.im / Real.pi)) • vertex, height w.re • vertex + (2 : ℝ) • upward)

/-- The speed of the covector. -/
def slope (s : ℝ) : ℝ := (Real.exp (-s / Real.pi) + Real.exp (s / Real.pi)) / Real.pi

theorem norm_covector (s : ℝ) :
    ‖height s • vertex + (2 : ℝ) • upward‖ = Real.pi * slope s := by
  have e : Real.exp (-s / Real.pi) * Real.exp (s / Real.pi) = 1 := by
    rw [← Real.exp_add, ← add_div, neg_add_cancel, zero_div, Real.exp_zero]
  rw [EuclideanSpace.norm_eq, slope, mul_div_cancel₀ _ Real.pi_pos.ne', ← Real.sqrt_sq
    (show 0 ≤ Real.exp (-s / Real.pi) + Real.exp (s / Real.pi) by positivity)]
  congr 1
  simp [vertex, upward, Fin.sum_univ_three, height]
  linear_combination (-4 : ℝ) * e

/-- The derivative of the map in strip coordinates. -/
def mixedLineDeriv (w : ℂ) : ℂ →L[ℝ] Phase :=
  ((-1 / Real.pi) • Complex.imCLM).smulRight ((vertex, 0) : Phase) +
    ((-slope w.re) • Complex.reCLM).smulRight ((0, vertex) : Phase)

theorem hasFDerivAt_mixedLine (w : ℂ) : HasFDerivAt mixedLine (mixedLineDeriv w) w := by
  have h1 : HasFDerivAt (fun v : ℂ => -(v.im / Real.pi))
      ((-1 / Real.pi) • Complex.imCLM) w := by
    have h := (Complex.imCLM.hasFDerivAt (x := w)).const_smul (-1 / Real.pi)
    rw [show (fun v : ℂ => -(v.im / Real.pi)) =
      fun v => (-1 / Real.pi) • Complex.imCLM v from funext fun v => by simp; ring]
    exact h
  have hh : HasDerivAt height (-slope w.re) w.re := by
    have := ((hasDerivAt_neg w.re).div_const Real.pi).exp.sub
      (((hasDerivAt_id w.re).div_const Real.pi).exp)
    exact this.congr_deriv (by rw [slope]; simp; ring)
  have h2 : HasFDerivAt (fun v : ℂ => height v.re) ((-slope w.re) • Complex.reCLM) w :=
    hh.comp_hasFDerivAt w Complex.reCLM.hasFDerivAt
  refine (((h1.smul_const vertex).const_add axisPoint).prodMk
    ((h2.smul_const vertex).add_const ((2 : ℝ) • upward))).congr_fderiv ?_
  ext v <;> simp [mixedLineDeriv]

theorem contDiff_mixedLine : ContDiff ℝ ∞ mixedLine := by
  unfold mixedLine height
  have := Complex.reCLM.contDiff (n := ∞)
  have := Complex.imCLM.contDiff (n := ∞)
  refine ContDiff.prodMk ?_ ?_
  · exact contDiff_const.add (((Complex.imCLM.contDiff.div_const _).neg).smul contDiff_const)
  · exact (((Real.contDiff_exp.comp ((Complex.reCLM.contDiff.neg).div_const _)).sub
      (Real.contDiff_exp.comp (Complex.reCLM.contDiff.div_const _))).smul contDiff_const).add
      contDiff_const

theorem mixedLine_snd_ne_zero (w : ℂ) : (mixedLine w).2 ≠ 0 := fun h => by
  have := congrArg (fun v : Space => v 2) h
  simp [mixedLine, vertex, upward] at this

/-- The map on the half plane. -/
def mixedMap (z : ℂ) : Phase := mixedLine (halfLog z)

theorem contDiffAt_mixedMap {z : ℂ} (h : 0 ≤ z.im) (h0 : z ≠ 0) :
    ContDiffAt ℝ ∞ mixedMap z :=
  contDiff_mixedLine.contDiffAt.comp z
    ((((analyticAt_clog (mem_slitPlane h h0)).contDiffAt.comp z
      (contDiffAt_const.mul contDiffAt_id)).add contDiffAt_const).restrict_scalars ℝ)

theorem fderivWithin_mixedMap {z : ℂ} (h : 0 ≤ z.im) (h0 : z ≠ 0) :
    fderivWithin ℝ mixedMap upperHalf z 1 +
      StructureModels.standard (mixedMap z) (fderivWithin ℝ mixedMap upperHalf z I) = 0 := by
  rw [show upperHalf = {w : ℂ | 0 ≤ w.im} from rfl,
    fderivWithin_eq_fderiv (uniqueDiffWithinAt_upper h)
      ((contDiffAt_mixedMap h h0).differentiableAt (by simp))]
  have hd : HasFDerivAt mixedMap ((mixedLineDeriv (halfLog z)).comp
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) z⁻¹).restrictScalars ℝ)) z :=
    (hasFDerivAt_mixedLine _).comp z ((hasDerivAt_halfLog h h0).hasFDerivAt.restrictScalars ℝ)
  rw [hd.fderiv]
  have hS : slope (halfLog z).re ≠ 0 := by unfold slope; positivity
  have hπ := Real.pi_pos.ne'
  simp only [StructureModels.standard_apply, mixedMap, mixedLine, norm_covector]
  refine Prod.ext ?_ ?_ <;>
  · ext i
    fin_cases i <;> simp [mixedLineDeriv, vertex]
    all_goals
      field_simp
      ring

/-- Two exponentials of `k re w` and `2 k re w` decay at the end where they tend to zero. -/
theorem isExpDecaying_exp {σ k : ℝ} (hσ : σ * σ = 1) (hk : σ * k < 0) (A B : Phase) :
    IsExpDecaying σ fun w : ℂ =>
      Real.exp (2 * k * w.re) • A + Real.exp (k * w.re) • B := by
  intro n
  refine ⟨-(σ * k), neg_pos.2 hk, (2 * |k|) ^ n * ‖A‖ + |k| ^ n * ‖B‖, 0, fun w hw hr => ?_⟩
  have key : ∀ (a : ℝ) (V : Phase), ContDiff ℝ ∞ (fun v : ℂ => Real.exp (a * v.re) • V) ∧
      ‖iteratedFDeriv ℝ n (fun v : ℂ => Real.exp (a * v.re) • V) w‖ ≤
        |a| ^ n * Real.exp (a * w.re) * ‖V‖ := by
    intro a V
    set L : ℝ →L[ℝ] Phase := (1 : ℝ →L[ℝ] ℝ).smulRight V
    set P : ℂ →L[ℝ] ℝ := a • Complex.reCLM
    have e : (fun v : ℂ => Real.exp (a * v.re) • V) = L ∘ (Real.exp ∘ P) := by
      funext v
      simp [L, P]
    have hP : ‖P‖ ≤ |a| := P.opNorm_le_bound (abs_nonneg a) fun v => by
      simpa [P] using mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm v) (abs_nonneg a)
    rw [e]
    refine ⟨L.contDiff.comp (Real.contDiff_exp.comp P.contDiff), ?_⟩
    refine (L.norm_iteratedFDeriv_comp_left
      (Real.contDiff_exp.comp P.contDiff).contDiffAt (by exact_mod_cast le_top)).trans ?_
    rw [ContinuousLinearMap.iteratedFDeriv_comp_right P (Real.contDiff_exp (n := ∞)) w
      (by exact_mod_cast le_top)]
    have hL : ‖L‖ ≤ ‖V‖ := by simp [L]
    calc ‖L‖ * ‖(iteratedFDeriv ℝ n Real.exp (P w)).compContinuousLinearMap fun _ => P‖
        ≤ ‖V‖ * (‖iteratedFDeriv ℝ n Real.exp (P w)‖ * ∏ _i : Fin n, ‖P‖) :=
          mul_le_mul hL (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
            (norm_nonneg _) (norm_nonneg _)
      _ ≤ ‖V‖ * (Real.exp (a * w.re) * |a| ^ n) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (by positivity) (Real.exp_pos _).le)
            (norm_nonneg _)
          · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
              Real.iter_deriv_exp]
            simp [P, abs_of_pos (Real.exp_pos _)]
          · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            gcongr
      _ = _ := by ring
  obtain ⟨cA, hA⟩ := key (2 * k) A
  obtain ⟨cB, hB⟩ := key k B
  have hn : (n : ℕ∞) ≤ ⊤ := le_top
  rw [iteratedFDerivWithin_eq_iteratedFDeriv uniqueDiffOn_endStrip
    ((cA.add cB).contDiffAt.of_le (by exact_mod_cast hn)) hw]
  rw [show (fun w : ℂ => Real.exp (2 * k * w.re) • A + Real.exp (k * w.re) • B) =
    (fun w : ℂ => Real.exp (2 * k * w.re) • A) + fun w : ℂ => Real.exp (k * w.re) • B from rfl,
    iteratedFDeriv_add_apply (cA.contDiffAt.of_le (by exact_mod_cast hn))
      (cB.contDiffAt.of_le (by exact_mod_cast hn))]
  have hx : k * w.re ≤ 0 := by
    have : k * w.re = (σ * k) * (σ * w.re) := by linear_combination (-(k * w.re)) * hσ
    rw [this]
    exact mul_nonpos_of_nonpos_of_nonneg hk.le hr
  have he : -(-(σ * k)) * (σ * w.re) = k * w.re := by linear_combination (k * w.re) * hσ
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add hA hB).trans ?_)
  rw [abs_mul, abs_two, add_mul]
  refine add_le_add ?_ (le_of_eq (by ring))
  calc (2 * |k|) ^ n * Real.exp (2 * k * w.re) * ‖A‖
      ≤ (2 * |k|) ^ n * Real.exp (k * w.re) * ‖A‖ := by gcongr ?_ * Real.exp ?_ * _; linarith
    _ = _ := by ring

/-- The ratio at an end. -/
theorem exp_smul_height (a b x : ℝ) (u : Space) :
    Real.exp (a * x) • (Real.exp (b * x) • vertex + u) =
      Real.exp ((a + b) * x) • vertex + Real.exp (a * x) • u := by
  rw [smul_add, smul_smul, ← Real.exp_add, ← add_mul]

theorem norm_exp_smul_vertex (r : ℝ) : ‖Real.exp r • vertex‖⁻¹ = Real.exp (-r) := by
  rw [norm_smul, show ‖vertex‖ = 1 from norm_vec_eq_one (by ring), mul_one, Real.norm_eq_abs,
    Real.abs_exp, ← Real.exp_neg]

end KnotContact

end
