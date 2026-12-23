/-
A non-degenerate flat connection on the three-torus.
-/
import Canon.Lemmas.InstantonFloer.Admissible.TorusPeriodic
import Canon.Lemmas.InstantonFloer.Webs.NoPerturbation

/-!
# A non-degenerate flat connection on the three-torus

The bundle on `ℝ³ / ℤ³` whose changes of frames along the first two periods are the half turns
about two orthogonal axes carries the connection with zero components.  It is flat, and a pair in
the kernel of its extended Hessian consists, for each of the three directions of `so(3)`, of four
functions that change sign along some period and satisfy `div v = 0`, `curl v = ∇f`.  Integration
over a period shows that these vanish.

## Main results

* `GaugeAnalysis.TwistedTorus.bundle`, `GaugeAnalysis.TwistedTorus.markedConnection`: the bundle, and the
  connection with no marked region.
* `GaugeAnalysis.TwistedTorus.zero_mem_criticalSet`: the connection is critical without perturbation.
* `GaugeAnalysis.TwistedTorus.isNondegenerate_zero`: it is non-degenerate.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
open InstantonWeb InstantonWeb.FlatModel InstantonFloer.Admissible.TorusModel

noncomputable section

namespace GaugeAnalysis.TwistedTorus

/-- The sign `(-1) ^ n`, for `n` the integer nearest to `t`. -/
def parity (t : ℝ) : ℝ := (-1 : ℝ) ^ round t

theorem parity_intCast (n : ℤ) : parity (n : ℝ) = (-1 : ℝ) ^ n := by
  rw [parity, round_intCast]

theorem parity_add {s t : ℝ} (hs : ∃ n : ℤ, s = n) (ht : ∃ n : ℤ, t = n) :
    parity (s + t) = parity s * parity t := by
  obtain ⟨m, rfl⟩ := hs
  obtain ⟨n, rfl⟩ := ht
  rw [← Int.cast_add, parity_intCast, parity_intCast, parity_intCast, zpow_add₀ (by norm_num)]

theorem parity_sq (t : ℝ) : parity t * parity t = 1 := by
  rw [parity, ← mul_zpow]
  simp

/-- The diagonal endomorphism. -/
def diag (d : Fin 3 → ℝ) : End3 := ofMatrix (Matrix.diagonal d)

theorem diag_mul (d d' : Fin 3 → ℝ) : diag d * diag d' = diag (d * d') := by
  rw [diag, diag, diag, ofMatrix, ofMatrix, ofMatrix, ← map_mul, Matrix.diagonal_mul_diagonal]
  rfl

theorem diag_one : diag 1 = 1 := by
  rw [diag, ofMatrix, Matrix.diagonal_one', map_one]

theorem entry_diag_mul (d : Fin 3 → ℝ) (a : End3) (k l : Fin 3) :
    entry k l (diag d * a) = d k * entry k l a := by
  simp [entry, diag, ofMatrix_apply, Matrix.diagonal_apply]

theorem entry_mul_diag (d : Fin 3 → ℝ) (a : End3) (k l : Fin 3) :
    entry k l (a * diag d) = entry k l a * d l := by
  have h : diag d (EuclideanSpace.single l 1) = d l • EuclideanSpace.single l (1 : ℝ) := by
    ext i
    simp [diag, ofMatrix_apply, Matrix.diagonal_apply]
    fin_cases l <;> fin_cases i <;> simp
  simp [entry, h, mul_comm]

/-- The signs of the change of frames along the translation by `v`. -/
def signs (v : Coord 3) : Fin 3 → ℝ := ![parity (v 1), parity (v 0), parity (v 0) * parity (v 1)]

/-- The change of frames along the translation by `v`: half turns about two axes for the first two
periods. -/
def twist (v : Coord 3) : End3 := diag (signs v)

theorem twist_zero : twist 0 = 1 := by
  rw [twist, show signs 0 = 1 from ?_, diag_one]
  funext k
  fin_cases k <;> simp [signs, parity]

theorem isRotation_twist (v : Coord 3) : IsRotation (twist v) := by
  refine ⟨?_, ?_⟩
  · rw [twist, diag, ofMatrix, ← map_star, ← map_mul, ← map_one (Matrix.toEuclideanCLM (𝕜 := ℝ)
      (n := Fin 3))]
    congr 1
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1
    funext k
    fin_cases k <;> simp [signs, parity_sq]
    linear_combination parity_sq (v 1) * (parity (v 0) * parity (v 0)) + parity_sq (v 0)
  · show LinearMap.det (Matrix.toEuclideanLin (Matrix.diagonal (signs v))) = 1
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin, Matrix.det_diagonal,
      Fin.prod_univ_three]
    simp [signs]
    linear_combination parity_sq (v 1) * (parity (v 0) * parity (v 0)) + parity_sq (v 0)

theorem twist_mul {v w : Coord 3} (hv : ∀ k, ∃ n : ℤ, v k = n) (hw : ∀ k, ∃ n : ℤ, w k = n) :
    twist (v + w) = twist v * twist w := by
  rw [twist, twist, twist, diag_mul]
  congr 1
  funext k
  fin_cases k <;> simp [signs, parity_add (hv _) (hw _)]
  ring

/-- Two points of the charts over one point differ by integers. -/
theorem int_sub {i j : atlas.Index} {x y : Coord 3} (h : atlas.chart i x = atlas.chart j y)
    (k : Fin 3) : ∃ n : ℤ, (y - x) k = n := by
  simpa using Manifold.FlatTorus.proj_eq_proj_iff.1 h k

/-- A change of charts is a translation near each of its points. -/
theorem lift_eventuallyEq {i j : atlas.Index} {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3}
    (hl : atlas.IsLift i j U ψ) {r : Coord 3} (hr : r ∈ U) :
    (fun t => ψ t - t) =ᶠ[𝓝 r] fun _ => ψ r - r := by
  obtain ⟨hU, -, -, hs, hc⟩ := hl
  have hca : ContinuousAt (fun t => ψ t - t) r :=
    ((hs.contDiffAt (hU.mem_nhds hr)).continuousAt).sub continuousAt_id
  filter_upwards [hca.eventually_mem (Metric.ball_mem_nhds _ one_pos), hU.mem_nhds hr] with t ht htU
  refine coord_ext fun k => ?_
  obtain ⟨m, hm⟩ := int_sub (i := i) (j := j) (hc t htU).symm k
  obtain ⟨n, hn⟩ := int_sub (i := i) (j := j) (hc r hr).symm k
  have hd : ‖(ψ t - t - (ψ r - r)) k‖ < 1 :=
    lt_of_le_of_lt (PiLp.norm_apply_le _ k) (mem_ball_iff_norm.1 ht)
  have he : (ψ t - t - (ψ r - r)) k = ((m - n : ℤ) : ℝ) := by
    rw [Int.cast_sub, ← hm, ← hn]
    rfl
  rw [he, Real.norm_eq_abs, ← Int.cast_abs] at hd
  have : m - n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hd)
  rw [hm, hn, sub_eq_zero.1 this]

/-- The bundle with half turns about two orthogonal axes along the first two periods. -/
def bundle : BifoldBundle atlas where
  transition _ _ x y := twist (y - x)
  isRotation _ _ _ _ _ _ _ := isRotation_twist _
  transition_self _ _ _ := by rw [sub_self, twist_zero]
  transition_comp _ _ _ x y z _ _ _ hxy hyz := by
    rw [← twist_mul (int_sub hyz) (int_sub hxy), sub_add_sub_cancel]
  exists_extension _ _ U ψ hl := ⟨fun r => twist (ψ r - r), fun r hr =>
      (contDiffAt_const.congr_of_eventuallyEq
        ((lift_eventuallyEq hl hr).fun_comp twist)).contDiffWithinAt, fun _ _ _ => rfl⟩
  nontrivial_action _ _ _ _ hs hs' := absurd (mem_signGroup_empty.1 hs) hs'

/-- The connection with zero components is a connection on the bundle. -/
theorem isConnection_zero : bundle.IsConnection (0 : FrameOneForm atlas) := by
  refine ⟨fun _ _ => contDiffOn_const, fun _ _ _ => rfl, fun _ _ _ => ?_, ?_⟩
  · show star (0 : End3) = -0
    rw [star_zero_end, neg_zero]
  · intro i j U ψ hl r hr _ μ
    have h : pderiv μ (fun t => bundle.transition i j t (ψ t)) r = 0 := by
      have e : (fun t => bundle.transition i j t (ψ t)) =ᶠ[𝓝 r] fun _ => twist (ψ r - r) :=
        (lift_eventuallyEq hl hr).fun_comp twist
      simp [pderiv, e.fderiv_eq]
    rw [h]
    simp [smul_zero_end]

/-- The connection has no curvature. -/
theorem curvature_zero (i : atlas.Index) (x : Coord 3) (μ ν : Fin 3) :
    curvature (0 : FrameOneForm atlas) i x μ ν = 0 := by
  simp [curvature, pderiv]

/-- The connection with zero components is critical without perturbation. -/
theorem zero_mem_criticalSet {U w : Set Torus} (L : SpinLift bundle (U \ (∅ ∪ w))) :
    (0 : FrameOneForm atlas) ∈ criticalForms metric ([] : Perturbation atlas U w) L :=
  ⟨isConnection_zero, fun i x _ => funext fun μ => by
    simp [vectorField, gradient_nil_eq, starTwo, curvature_zero, smul_zero_end]⟩

/-- A function with the signs `s` along the periods. -/
def IsSignPeriodic (s : Fin 3 → ℝ) (f : Coord 3 → ℝ) : Prop :=
  ∀ z j, f (z + EuclideanSpace.single j (1 : ℝ)) = s j * f z

theorem IsSignPeriodic.pderiv {s : Fin 3 → ℝ} {f : Coord 3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (h : IsSignPeriodic s f) (μ : Fin 3) : IsSignPeriodic s (InstantonWeb.pderiv μ f) := by
  intro z j
  have e : (fun w => f (w + EuclideanSpace.single j (1 : ℝ))) = fun w => s j * f w :=
    funext fun w => h w j
  unfold InstantonWeb.pderiv
  rw [← fderiv_comp_add_right, e, fderiv_const_mul (hf.differentiable (by simp) z)]
  rfl

/-- A non-negative sum of divergences of periodic fields vanishes. -/
theorem eq_zero_of_divergence {P : Fin 3 → Coord 3 → ℝ} {S : Coord 3 → ℝ}
    (hP : ∀ μ, ContDiff ℝ ∞ (P μ)) (hp : ∀ μ, IsPeriodic (P μ)) (hn : ∀ z, 0 ≤ S z)
    (hS : ∀ z, S z = ∑ μ, pderiv μ (P μ) z) (z : Coord 3) : S z = 0 := by
  have hc : Continuous S := by
    rw [funext hS]
    exact continuous_finsetSum _ fun μ _ => (contDiff_pderiv (hP μ) μ).continuous
  refine eq_zero_of_integral_cube hc hn (fun v => ?_) z
  simp only [hS]
  rw [integral_finsetSum (f := fun μ z => pderiv μ (P μ) (z + v)) _ fun μ _ =>
    Manifold.integrableOn_unitCube ((contDiff_pderiv (hP μ) μ).continuous.comp (by fun_prop))]
  exact Finset.sum_eq_zero fun μ _ => integral_pderiv_comp_add (hP μ) (hp μ) μ v

theorem pderiv_comm {f : Coord 3 → ℝ} (hf : ContDiff ℝ ∞ f) (μ ν : Fin 3) (z : Coord 3) :
    pderiv μ (pderiv ν f) z = pderiv ν (pderiv μ f) z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
  unfold pderiv
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using hf.contDiffAt.isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top) _ _

theorem pderiv_sub' {f g : Coord 3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (μ : Fin 3)
    (z : Coord 3) : pderiv μ (fun w => f w - g w) z = pderiv μ f z - pderiv μ g z := by
  simp [pderiv, fderiv_fun_sub (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)]

/-- A function with zero gradient that changes sign along a period vanishes. -/
theorem eq_zero_of_gradient {s : Fin 3 → ℝ} {j : Fin 3} (hj : s j = -1) {f : Coord 3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : IsSignPeriodic s f) (h : ∀ μ z, pderiv μ f z = 0) (z : Coord 3) :
    f z = 0 := by
  have hd : ∀ w, fderiv ℝ f w = 0 := fun w => by
    have hv : (fderiv ℝ f w).toLinearMap = 0 :=
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun μ => by simpa [pderiv] using h μ w
    exact ContinuousLinearMap.coe_injective hv
  have := is_const_of_fderiv_eq_zero (hf.differentiable (by simp)) hd
    (z + EuclideanSpace.single j (1 : ℝ)) z
  rw [hp z j, hj] at this
  linarith

variable {s : Fin 3 → ℝ} (hs : ∀ k, s k * s k = 1) {j : Fin 3} (hj : s j = -1)
  {g : Coord 3 → ℝ} {v : Fin 3 → Coord 3 → ℝ} (hg : ContDiff ℝ ∞ g)
  (hv : ∀ μ, ContDiff ℝ ∞ (v μ)) (pg : IsSignPeriodic s g) (pv : ∀ μ, IsSignPeriodic s (v μ))
  (hdiv : ∀ z, pderiv 0 (v 0) z + pderiv 1 (v 1) z + pderiv 2 (v 2) z = 0)
  (hcurl : ∀ μ z, pderiv (μ + 1) (v (μ + 2)) z - pderiv (μ + 2) (v (μ + 1)) z = pderiv μ g z)

include hs in
/-- The product of two functions with the same signs is periodic. -/
theorem mul_signPeriodic {a b : Coord 3 → ℝ} (pa : IsSignPeriodic s a) (pb : IsSignPeriodic s b)
    (z : Coord 3) (k : Fin 3) :
    a (z + EuclideanSpace.single k (1 : ℝ)) * b (z + EuclideanSpace.single k (1 : ℝ)) =
      a z * b z := by
  rw [pa z k, pb z k]
  linear_combination hs k * (a z * b z)

include hs hj hg hv pg pv hcurl in
/-- The function of a solution of `curl v = ∇g` with the signs `s` is zero. -/
theorem eq_zero_of_curl (z : Coord 3) : g z = 0 := by
  refine eq_zero_of_gradient hj hg pg ?_ z
  have G := fun μ => contDiff_pderiv hg μ
  set P : Fin 3 → Coord 3 → ℝ := fun μ w =>
    v (μ + 1) w * pderiv (μ + 2) g w - v (μ + 2) w * pderiv (μ + 1) g w with hP
  have key : ∀ w, ∑ κ, pderiv κ g w ^ 2 = 0 := by
    refine eq_zero_of_divergence (P := P) (fun μ => ((hv _).mul (G _)).sub ((hv _).mul (G _)))
      (fun μ w k => ?_) (fun w => Finset.sum_nonneg fun _ _ => sq_nonneg _) fun w => ?_
    · simp [hP, mul_signPeriodic hs (pv _) (pg.pderiv hg _) w k]
    · simp (disch := fun_prop) only [hP, Fin.sum_univ_three, pderiv_sub', pderiv_mul']
      simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
        show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
        show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
      have c0 : pderiv 1 (v 2) w - pderiv 2 (v 1) w = pderiv 0 g w := hcurl 0 w
      have c1 : pderiv 2 (v 0) w - pderiv 0 (v 2) w = pderiv 1 g w := hcurl 1 w
      have c2 : pderiv 0 (v 1) w - pderiv 1 (v 0) w = pderiv 2 g w := hcurl 2 w
      linear_combination -(pderiv 0 g w) * c0 - pderiv 1 g w * c1 - pderiv 2 g w * c2 -
        v 1 w * pderiv_comm hg 0 2 w - v 2 w * pderiv_comm hg 1 0 w - v 0 w * pderiv_comm hg 2 1 w
  intro μ w
  exact pow_eq_zero_iff two_ne_zero |>.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun κ _ => sq_nonneg _).1 (key w) μ (Finset.mem_univ μ))

include hs hj hg hv pg pv hdiv hcurl in
/-- Four functions with the signs `s`, one of them `-1`, with `div v = 0` and `curl v = ∇g`
vanish. -/
theorem eq_zero_of_div_curl (z : Coord 3) (ν : Fin 3) : v ν z = 0 := by
  have hg0 : g = fun _ => (0 : ℝ) := funext (eq_zero_of_curl hs hj hg hv pg pv hcurl)
  have hc : ∀ μ w, pderiv (μ + 1) (v (μ + 2)) w = pderiv (μ + 2) (v (μ + 1)) w := fun μ w => by
    have := hcurl μ w
    rw [hg0] at this
    simpa [pderiv, sub_eq_zero] using this
  have V := fun α β => contDiff_pderiv (hv α) β
  have hdiv' : ∀ α w, pderiv α (pderiv 0 (v 0)) w + pderiv α (pderiv 1 (v 1)) w +
      pderiv α (pderiv 2 (v 2)) w = 0 := fun α w => by
    rw [← pderiv_add' (V 0 0) (V 1 1), ← pderiv_add' ((V 0 0).add (V 1 1)) (V 2 2),
      show (fun u => pderiv 0 (v 0) u + pderiv 1 (v 1) u + pderiv 2 (v 2) u) = fun _ => (0 : ℝ)
        from funext hdiv]
    simp [pderiv]
  set P : Fin 3 → Coord 3 → ℝ := fun μ w =>
    v 0 w * pderiv 0 (v μ) w + v 1 w * pderiv 1 (v μ) w + v 2 w * pderiv 2 (v μ) w with hP
  have key : ∀ w, ∑ α, ∑ β, pderiv β (v α) w ^ 2 = 0 := by
    refine eq_zero_of_divergence (P := P)
      (fun μ => (((hv 0).mul (V μ 0)).add ((hv 1).mul (V μ 1))).add ((hv 2).mul (V μ 2)))
      (fun μ w k => ?_) (fun w => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        sq_nonneg _) fun w => ?_
    · simp [hP, mul_signPeriodic hs (pv _) ((pv μ).pderiv (hv μ) _) w k]
    · simp (disch := fun_prop) only [hP, Fin.sum_univ_three, pderiv_add', pderiv_mul']
      have c0 : pderiv 1 (v 2) w = pderiv 2 (v 1) w := hc 0 w
      have c1 : pderiv 2 (v 0) w = pderiv 0 (v 2) w := hc 1 w
      have c2 : pderiv 0 (v 1) w = pderiv 1 (v 0) w := hc 2 w
      linear_combination (pderiv 0 (v 1) w - pderiv 1 (v 0) w) * c2 +
        (pderiv 2 (v 0) w - pderiv 0 (v 2) w) * c1 +
        (pderiv 1 (v 2) w - pderiv 2 (v 1) w) * c0 -
        v 0 w * hdiv' 0 w - v 1 w * hdiv' 1 w - v 2 w * hdiv' 2 w -
        v 1 w * pderiv_comm (hv 0) 0 1 w - v 2 w * pderiv_comm (hv 0) 0 2 w -
        v 0 w * pderiv_comm (hv 1) 1 0 w - v 2 w * pderiv_comm (hv 1) 1 2 w -
        v 0 w * pderiv_comm (hv 2) 2 0 w - v 1 w * pderiv_comm (hv 2) 2 1 w
  refine eq_zero_of_gradient hj (hv ν) (pv ν) (fun μ w => ?_) z
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun α _ => Finset.sum_nonneg fun β _ =>
    sq_nonneg (pderiv β (v α) w)).1 (key w) ν (Finset.mem_univ ν)
  exact pow_eq_zero_iff two_ne_zero |>.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun β _ => sq_nonneg _).1 h μ (Finset.mem_univ μ))

/-- The translation by a period is a change of charts. -/
theorem isLift_period (z : Coord 3) (k : Fin 3) :
    atlas.IsLift z (z + EuclideanSpace.single k (1 : ℝ) : Coord 3) (Metric.ball z (1 / 2))
      fun w => w + EuclideanSpace.single k (1 : ℝ) :=
  ⟨Metric.isOpen_ball, subset_rfl, fun w hw => by
    show w + _ ∈ Metric.ball (z + _) (1 / 2)
    simpa using hw,
    by fun_prop, fun w _ => Manifold.FlatTorus.proj_add_single_one w k⟩

/-- The identity between the chart at `i` and the chart centred at `x`. -/
theorem isLift_id (i : atlas.Index) (x : Coord 3) :
    atlas.IsLift i x (atlas.domain i ∩ atlas.domain x) id :=
  ⟨(atlas.isOpen_domain i).inter (atlas.isOpen_domain x), inter_subset_left, fun _ h => h.2,
    contDiffOn_id, fun _ _ => rfl⟩

/-- The signs of the three directions of `so(3)` along the periods. -/
def componentSign : Fin 3 → Fin 3 → ℝ := ![![1, -1, 1], ![-1, 1, 1], ![-1, -1, 1]]

/-- The three coordinates of an element of `so(3)`. -/
def coordinate : Fin 3 → End3 →L[ℝ] ℝ := ![entry 2 1, entry 0 2, entry 1 0]

/-- The coordinates determine an element of `so(3)`. -/
theorem eq_zero_of_coordinate {a : End3} (ha : star a = -a) (h : ∀ c, coordinate c a = 0) :
    a = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [coordinate, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  rw [eq_so3_of_star ha, h0, h1, h2, so3_zero]

/-- A field that the twist carries along a period has the signs in its coordinates. -/
theorem coordinate_period {k : Fin 3} {a b : End3}
    (h : a * twist (EuclideanSpace.single k 1) = twist (EuclideanSpace.single k 1) * b)
    (c : Fin 3) : coordinate c a = componentSign c k * coordinate c b := by
  have e : ∀ p q, entry p q a * signs (EuclideanSpace.single k (1 : ℝ)) q =
      signs (EuclideanSpace.single k (1 : ℝ)) p * entry p q b := fun p q => by
    simpa [twist, entry_mul_diag, entry_diag_mul] using congrArg (entry p q) h
  have h21 := e 2 1
  have h02 := e 0 2
  have h10 := e 1 0
  fin_cases k <;> fin_cases c <;>
    simp_all [coordinate, componentSign, signs, parity] <;> linarith

/-- A section or a component of a 1-form, read at each point of space in the chart centred
there, with the properties used below. -/
structure IsUnfolded (θ : FrameZeroForm atlas) : Prop where
  /-- It is smooth. -/
  smooth : ∀ i, ContDiffOn ℝ ∞ (θ i) (atlas.domain i)
  /-- Outside the charts it is zero. -/
  outside : ∀ i, ∀ x ∉ atlas.domain i, θ i x = 0
  /-- Its values are skew. -/
  skew : ∀ i x, star (θ i x) = -θ i x
  /-- The changes of charts carry it to itself. -/
  carried : ∀ i j U ψ, atlas.IsLift i j U ψ → ∀ r ∈ U,
    θ j (ψ r) * twist (ψ r - r) = twist (ψ r - r) * θ i r

theorem isUnfolded_zeroForm {θ : FrameZeroForm atlas} (h : bundle.IsZeroForm θ) : IsUnfolded θ :=
  ⟨h.1, h.2.1, h.2.2.1, fun i j U ψ hl r hr => h.2.2.2 i j U ψ hl r hr (FlatModel.isFree_empty r)⟩

theorem isUnfolded_oneForm {b : FrameOneForm atlas} (h : bundle.IsOneForm b) (μ : Fin 3) :
    IsUnfolded fun i x => b i x μ := by
  refine ⟨fun i => h.1 i μ, fun i x hx => by rw [h.2.1 i x hx]; rfl, fun i x => h.2.2.1 i x μ,
    fun i j U ψ hl r hr => ?_⟩
  have := h.2.2.2 i j U ψ hl r hr (FlatModel.isFree_empty r) μ
  simpa [bundle, jacobian_lift hl hr, Matrix.one_apply, ite_smul, zero_smul_end] using this

variable {θ : FrameZeroForm atlas}

/-- In every chart such a field is its reading in the centred charts. -/
theorem IsUnfolded.eq_unfold (h : IsUnfolded θ) {i : atlas.Index} {x : Coord 3}
    (hx : x ∈ atlas.domain i) : θ i x = unfold₀ θ x := by
  have := h.carried i x _ id (isLift_id i x) x ⟨hx, self_mem_domain x⟩
  rw [id, sub_self, twist_zero, mul_one, one_mul] at this
  exact this.symm

/-- The reading is smooth. -/
theorem IsUnfolded.contDiff (h : IsUnfolded θ) : ContDiff ℝ ∞ (unfold₀ θ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  have hn := (atlas.isOpen_domain z).mem_nhds (self_mem_domain z)
  refine ((h.smooth z).contDiffAt hn).congr_of_eventuallyEq ?_
  filter_upwards [hn] with w hw
  exact (h.eq_unfold hw).symm

/-- Its coordinates have the signs along the periods. -/
theorem IsUnfolded.signPeriodic (h : IsUnfolded θ) (c : Fin 3) :
    IsSignPeriodic (componentSign c) fun z => coordinate c (unfold₀ θ z) := by
  intro z k
  refine coordinate_period ?_ c
  have := h.carried z (z + EuclideanSpace.single k (1 : ℝ) : Coord 3) _ _ (isLift_period z k) z
    (self_mem_domain z)
  simpa [unfold₀] using this

theorem IsUnfolded.eventuallyEq (h : IsUnfolded θ) (z : Coord 3) : θ z =ᶠ[𝓝 z] unfold₀ θ := by
  filter_upwards [(atlas.isOpen_domain z).mem_nhds (self_mem_domain z)] with w hw
  exact h.eq_unfold hw

theorem pderiv_coordinate {f : Coord 3 → End3} (hf : ContDiff ℝ ∞ f) (c μ : Fin 3) (z : Coord 3) :
    pderiv μ (fun w => coordinate c (f w)) z = coordinate c (pderiv μ f z) := by
  rw [pderiv, pderiv, show (fun w => coordinate c (f w)) = coordinate c ∘ f from rfl,
    (((coordinate c).hasFDerivAt).comp z (hf.differentiable (by simp) z).hasFDerivAt).fderiv]
  rfl

/-- The zero connection of the twisted torus is non-degenerate without perturbation. -/
theorem isNondegenerate_zero {U w : Set Torus} (L : SpinLift bundle (U \ (∅ ∪ w))) :
    IsNondegenerate metric ([] : Perturbation atlas U w) L (0 : FrameOneForm atlas) := by
  intro u hu₁ hu₂ hker
  have hθ := isUnfolded_zeroForm hu₁
  have hb := fun μ => isUnfolded_oneForm hu₂ μ
  set T := unfold₀ u.1 with hT
  set W : Fin 3 → Coord 3 → End3 := fun μ => unfold₀ fun i x => u.2 i x μ with hW
  have dT : ∀ μ z, pderiv μ (u.1 z) z = pderiv μ T z := fun μ z => by
    simp [pderiv, (hθ.eventuallyEq z).fderiv_eq, hT]
  have dW : ∀ μ ν z, pderiv μ (fun y => u.2 z y ν) z = pderiv μ (W ν) z := fun μ ν z => by
    simp [pderiv, ((hb ν).eventuallyEq z).fderiv_eq, hW]
  have hgd : ∀ i x μ, Perturbation.gradientDeriv ([] : Perturbation atlas U w) metric L
      (0 : FrameOneForm atlas) u.2 i x μ = 0 := fun i x μ => by
    simp [Perturbation.gradientDeriv, gradient_nil_eq]
  have heq : ∀ z, ∑ μ, pderiv μ (W μ) z = 0 ∧ ∀ μ,
      pderiv (μ + 1) (W (μ + 2)) z - pderiv (μ + 2) (W (μ + 1)) z = pderiv μ T z := by
    intro z
    obtain ⟨h₁, h₂⟩ := hker z z (self_mem_domain z)
    have hg : metric.gram z z = 1 := rfl
    have h0 : ∀ μ, (0 : FrameOneForm atlas) z z μ = 0 := fun _ => rfl
    refine ⟨?_, fun μ => ?_⟩
    · have hr : ∀ μ, raised metric u.2 z μ = fun y => u.2 z y μ :=
        fun μ => funext fun y => raised_metric _ z μ y
      change -covAdjoint metric (0 : FrameOneForm atlas) u.2 z z = 0 at h₁
      simp [covAdjoint, hg, h0, hr] at h₁
      exact (Finset.sum_congr rfl fun μ _ => (dW μ μ z).symm).trans h₁
    · have := congrFun h₂ μ
      change starTwo metric (covCurl (0 : FrameOneForm atlas) u.2) z z μ +
        Perturbation.gradientDeriv ([] : Perturbation atlas U w) metric L
          (0 : FrameOneForm atlas) u.2 z z μ -
        covDeriv (0 : FrameOneForm atlas) u.1 z z μ = 0 at this
      simp [starTwo, covCurl, covDeriv, hg, h0, Matrix.one_apply, ite_smul, zero_smul_end,
        sub_eq_zero] at this
      exact (congrArg₂ (· - ·) (dW _ _ z).symm (dW _ _ z).symm).trans
        (((add_zero _).symm.trans ((congrArg₂ (· + ·) rfl (hgd z z μ)).symm.trans this)).trans
          (dT μ z))
  have hall : ∀ z c, coordinate c (T z) = 0 ∧ ∀ μ, coordinate c (W μ z) = 0 := by
    intro z c
    have hsq : ∀ k, componentSign c k * componentSign c k = 1 := fun k => by
      fin_cases c <;> fin_cases k <;> simp [componentSign]
    obtain ⟨k, hk⟩ : ∃ k, componentSign c k = -1 := by
      fin_cases c
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨0, rfl⟩
    have sT : ContDiff ℝ ∞ fun w => coordinate c (T w) := (coordinate c).contDiff.comp hθ.contDiff
    have sW : ∀ μ, ContDiff ℝ ∞ fun w => coordinate c (W μ w) :=
      fun μ => (coordinate c).contDiff.comp (hb μ).contDiff
    have pT := hθ.signPeriodic c
    have pW := fun μ => (hb μ).signPeriodic c
    have hcurl : ∀ μ w, pderiv (μ + 1) (fun y => coordinate c (W (μ + 2) y)) w -
        pderiv (μ + 2) (fun y => coordinate c (W (μ + 1) y)) w =
          pderiv μ (fun y => coordinate c (T y)) w := fun μ w => by
      rw [pderiv_coordinate (hb _).contDiff, pderiv_coordinate (hb _).contDiff,
        pderiv_coordinate hθ.contDiff, ← map_sub]
      exact congrArg (coordinate c) ((heq w).2 μ)
    refine ⟨eq_zero_of_curl hsq hk sT sW pT pW hcurl z,
      eq_zero_of_div_curl hsq hk sT sW pT pW (fun w => ?_) hcurl z⟩
    have h := congrArg (coordinate c) (heq w).1
    rw [map_zero, Fin.sum_univ_three, map_add, map_add] at h
    rw [pderiv_coordinate (hb _).contDiff, pderiv_coordinate (hb _).contDiff,
      pderiv_coordinate (hb _).contDiff]
    exact h
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_)
  · by_cases hx : x ∈ atlas.domain i
    · rw [hθ.eq_unfold hx]
      exact eq_zero_of_coordinate (hθ.skew x x) fun c => (hall x c).1
    · exact hθ.outside i x hx
  · by_cases hx : x ∈ atlas.domain i
    · show u.2 i x μ = 0
      rw [(hb μ).eq_unfold hx]
      exact eq_zero_of_coordinate ((hb μ).skew x x) fun c => (hall x c).2 μ
    · exact (hb μ).outside i x hx

/-- The lift over the empty marked region. -/
def emptyLift : SpinLift bundle ((∅ : Set Torus) \ (∅ ∪ ∅)) where
  pieces := ∅
  isOpen_piece _ h := h.elim
  exists_piece _ h := h.1.elim
  lift _ _ _ _ := 1
  liftsRotation _ h := h.elim
  lift_comp _ h := h.elim
  continuousOn_lift _ h := h.elim

/-- The zero connection as a marked connection with empty marked region. -/
def markedConnection : MarkedConnection atlas (∅ : Set Torus) (∅ : Set Torus) where
  bundle := bundle
  form := 0
  isConnection := isConnection_zero
  spin := emptyLift
  isMarking := ⟨rfl, fun _ h => h.1.1.elim⟩

/-- It is critical and non-degenerate without perturbation. -/
theorem markedConnection_nondegenerate :
    markedConnection.form ∈
        criticalForms metric ([] : Perturbation atlas ∅ ∅) markedConnection.spin ∧
      IsNondegenerate metric ([] : Perturbation atlas ∅ ∅) markedConnection.spin
        markedConnection.form :=
  ⟨zero_mem_criticalSet _, isNondegenerate_zero _⟩

end GaugeAnalysis.TwistedTorus

end
