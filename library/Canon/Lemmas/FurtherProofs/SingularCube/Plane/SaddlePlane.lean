/-
A plane in which a saddle with the way back is a tube.
-/
import Canon.Lemmas.Port.Analysis.SmoothTransition
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.PlaneSaddle
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.SaddleGrowth
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Tubes
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.Picture
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The plane of a saddle

The saddle at a crossing lies over a disc in a plane.  The plane is mapped to this disc so that the
two curves from which the saddle begins become lines.  Then a path of functions with simple zeros
leads from those of a tube between the lines to those of the saddle with the way back.

## Main definitions

* `FurtherProofs.SingularCube.tubeFamily`: the path of functions.
* `FurtherProofs.SingularCube.IsSaddlePlane`: the maps with these properties.

## Main result

* `FurtherProofs.SingularCube.exists_isSaddlePlane`: there is such a map.
-/

open Set Filter Function Manifold Metric
open InstantonFloer.CubeExample
open OpenPartialHomeomorph (contDiff_univUnitBall contDiffOn_univUnitBall_symm univUnitBall
  univUnitBall_apply)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

/-- A family of functions of the time and of a point of the plane.  For `s = 0` they are those of a
tube, for `s = 1` those of a saddle and of the way back, read by `e`. -/
def tubeFamily (e : ℂ → ℝ × ℝ) (s : ℝ) (x : ℝ × ℂ) : ℝ :=
  (1 - s) * bandEquation (Real.smoothTransition (4 - x.1 ^ 2)) x.2 +
    s * chartLevel (saddleTime (1 / 8 + 3 / 4 * (4 - x.1 ^ 2))) (e x.2)

/-- The map `e` embeds the plane so that the lines `re = 0` and `re = 1` become the two curves from
which a saddle begins, and a tube is as good as the saddle with the way back.  The other lines
`re = x` become multiples of these curves. -/
structure IsSaddlePlane (e : ℂ → ℝ × ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ e
  injective : Injective e
  bijective_fderiv (z : ℂ) : Bijective (fderiv ℝ e z)
  sq_add_sq_lt (z : ℂ) : (e z).1 ^ 2 + (e z).2 ^ 2 < 4
  mem_range {p : ℝ × ℝ} : 3 * (p.1 ^ 2 + p.2 ^ 2) ≤ 7 / 4 → p ∈ range e
  chartLevel_eq_zero_iff (z : ℂ) : chartLevel (-1) (e z) = 0 ↔ z.re = 0 ∨ z.re = 1
  nonneg (z : ℂ) : 0 ≤ z.re * (z.re - 1) * chartLevel (-1) (e z)
  exists_time : ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ x, 0 < deriv τ x) ∧ τ 0 = 0 ∧ τ 1 = 1 ∧
    (∀ x, -1 / 3 < τ x) ∧ ∀ z, (e z).2 = (2 * τ z.re - 1) * pictureHeight (e z).1
  fderiv_ne_zero {s : ℝ} {x : ℝ × ℂ} : s ∈ Icc (0 : ℝ) 1 → tubeFamily e s x = 0 →
    fderiv ℝ (tubeFamily e s) x ≠ 0

/-- The bend grows. -/
private theorem monotone_bend : Monotone bend :=
  monotone_of_deriv_nonneg (contDiff_bend.differentiable (by simp)) deriv_bend_nonneg

/-- The height of the picture and the bend. -/
private theorem bend_pictureHeight (u : ℝ) :
    bend (2 - 3 * (u ^ 2 + pictureHeight u ^ 2)) = 3 * pictureHeight u ^ 2 - 3 * u ^ 2 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : (!₂[pictureHeight u, u, u] : EuclideanSpace ℝ (Fin 3)) ∈ longArcs :=
    (mem_longArcs_iff _).2 (.inl ⟨rfl, rfl⟩)
  rw [longArcs, mem_ofPred_eq, ballEquation, saddleEquation_eq_zero_iff_first (by norm_num)] at h1
  have h2 := h1.1
  simp [radSq, mul_pow, h3] at h2
  rw [h2]
  congr 1
  ring

/-- The plane as an open disc. -/
private def planeMap (z : ℂ) : ℝ × ℝ :=
  (univUnitBall z.im,
    5 / 3 * univUnitBall (3 / 4 * (2 * z.re - 1)) * pictureHeight (univUnitBall z.im))

private theorem sq_univUnitBall (y : ℝ) : (univUnitBall y : ℝ) ^ 2 = 1 - 1 / (1 + y ^ 2) := by
  have h0 : 0 < 1 + y ^ 2 := by positivity
  rw [univUnitBall_apply, smul_eq_mul, mul_pow, inv_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt h0.le]
  field_simp
  ring

private theorem sq_planeMap (z : ℂ) : (planeMap z).2 ^ 2 =
    (1 + 16 * ((2 * z.re - 1) ^ 2 - 1) / (16 + 9 * (2 * z.re - 1) ^ 2)) *
      pictureHeight (planeMap z).1 ^ 2 := by
  have h0 : 0 < 16 + 9 * (2 * z.re - 1) ^ 2 := by positivity
  have h1 : 0 < 1 + (3 / 4 * (2 * z.re - 1)) ^ 2 := by positivity
  simp only [planeMap]
  rw [mul_pow, mul_pow, sq_univUnitBall]
  congr 1
  field_simp
  ring

private theorem deriv_univUnitBall_pos (x : ℝ) :
    0 < deriv (fun x : ℝ => (univUnitBall x : ℝ)) x := by
  have h0 : 0 < 1 + x ^ 2 := by positivity
  have h1 : HasDerivAt (fun x : ℝ => √(1 + x ^ 2)) (x / √(1 + x ^ 2)) x :=
    (((hasDerivAt_pow 2 x).const_add 1).sqrt h0.ne').congr_deriv (by field_simp; simp)
  have h2 : HasDerivAt (fun x : ℝ => (univUnitBall x : ℝ))
      ((√(1 + x ^ 2) - x * (x / √(1 + x ^ 2))) / √(1 + x ^ 2) ^ 2) x := by
    refine (((hasDerivAt_id x).div h1 (Real.sqrt_pos.2 h0).ne').congr_deriv
      (by simp)).congr_of_eventuallyEq (.of_forall fun y => ?_)
    simp [univUnitBall_apply, div_eq_inv_mul]
  rw [h2.deriv]
  have h3 := Real.sqrt_pos.2 h0
  refine div_pos ?_ (by positivity)
  rw [sub_pos, mul_div_assoc', div_lt_iff₀ h3, Real.mul_self_sqrt h0.le]
  nlinarith

private theorem contDiff_planeMap : ContDiff ℝ ∞ planeMap := by
  have h1 : ContDiff ℝ ∞ fun z : ℂ => (univUnitBall z.im : ℝ) :=
    contDiff_univUnitBall.comp Complex.imCLM.contDiff
  have h2 : ContDiff ℝ ∞ fun z : ℂ => (univUnitBall (3 / 4 * (2 * z.re - 1)) : ℝ) :=
    contDiff_univUnitBall.comp (contDiff_const.mul
      ((contDiff_const.mul Complex.reCLM.contDiff).sub contDiff_const))
  exact h1.prodMk ((contDiff_const.mul h2).mul (contDiff_pictureHeight.comp h1))

/-- The two lines are below. -/
private theorem le_chartLevel {p : ℝ × ℝ} (h : pictureHeight p.1 ^ 2 ≤ p.2 ^ 2) {l : ℝ}
    (hl : -1 ≤ l) : 3 * (p.2 ^ 2 - pictureHeight p.1 ^ 2) ≤ chartLevel l p := by
  have h1 := bend_pictureHeight p.1
  have h2 := monotone_bend (a := 2 - 3 * (p.1 ^ 2 + p.2 ^ 2))
    (b := 2 - 3 * (p.1 ^ 2 + pictureHeight p.1 ^ 2)) (by linarith)
  have h3 := bend_nonneg (2 - 3 * (p.1 ^ 2 + p.2 ^ 2))
  rw [chartLevel]
  nlinarith

private theorem chartLevel_le {p : ℝ × ℝ} (h : p.2 ^ 2 ≤ pictureHeight p.1 ^ 2) :
    chartLevel (-1) p ≤ 3 * (p.2 ^ 2 - pictureHeight p.1 ^ 2) := by
  have h1 := bend_pictureHeight p.1
  have h2 := monotone_bend (a := 2 - 3 * (p.1 ^ 2 + pictureHeight p.1 ^ 2))
    (b := 2 - 3 * (p.1 ^ 2 + p.2 ^ 2)) (by linarith)
  rw [chartLevel]
  linarith

/-- The functions are positive beyond the two lines. -/
private theorem le_tubeFamily {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {x : ℝ × ℂ}
    (hx : 1 ≤ (2 * x.2.re - 1) ^ 2) : 12 * ((2 * x.2.re - 1) ^ 2 - 1) /
      (16 + 9 * (2 * x.2.re - 1) ^ 2) ≤ tubeFamily planeMap s x := by
  set a := (2 * x.2.re - 1) ^ 2 with ha
  set k := 12 * (a - 1) / (16 + 9 * a) with hk
  have h1 : 0 ≤ k := div_nonneg (by linarith) (by linarith)
  have h2 := sq_planeMap x.2
  have h3 := one_le_four_mul_sq_pictureHeight (planeMap x.2).1
  rw [← ha, show 16 * (a - 1) / (16 + 9 * a) = 4 / 3 * k by rw [hk]; ring] at h2
  have h4 := le_chartLevel (p := planeMap x.2) (l := saddleTime (1 / 8 + 3 / 4 * (4 - x.1 ^ 2)))
    (by rw [h2]; nlinarith) (neg_le_of_abs_le (abs_saddleTime_le _))
  have h5 : k ≤ a - 1 := (div_le_iff₀ (by linarith)).2 (by nlinarith)
  have h6 : k ≤ bandEquation (Real.smoothTransition (4 - x.1 ^ 2)) x.2 := by
    have h7 : 4 * x.2.re * (x.2.re - 1) = a - 1 := by rw [ha]; ring
    rw [bandEquation, h7]
    have h8 := mul_nonneg (Real.smoothTransition.nonneg (4 - x.1 ^ 2)) (mul_nonneg
      (Real.smoothTransition.nonneg (2 - (2 * x.2.re - 1) ^ 2 * (1 + x.2.im ^ 2)))
        (Real.smoothTransition.nonneg (9 - x.2.im ^ 2)))
    nlinarith [mul_nonneg (sub_nonneg.2 hx) (sq_nonneg x.2.im)]
  have h7 : k ≤ chartLevel (saddleTime (1 / 8 + 3 / 4 * (4 - x.1 ^ 2))) (planeMap x.2) := by
    refine le_trans ?_ h4
    rw [h2]
    nlinarith
  rw [tubeFamily]
  nlinarith [mul_le_mul_of_nonneg_left h6 (sub_nonneg.2 hs.2), mul_le_mul_of_nonneg_left h7 hs.1]

/-- Between the two lines the functions fall away from the middle of the band. -/
private theorem tubeFamily_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {t : ℝ} {z z' : ℂ}
    (hre : z'.re = z.re) (him : z.im ^ 2 ≤ z'.im ^ 2) (hx : (2 * z.re - 1) ^ 2 ≤ 1)
    (hl : s = 0 ∨ bend (2 - 3 * ((planeMap z).1 ^ 2 + (planeMap z).2 ^ 2)) = 0 ∨
      saddleTime (1 / 8 + 3 / 4 * (4 - t ^ 2)) = 1) :
    tubeFamily planeMap s (t, z') + (1 - (2 * z.re - 1) ^ 2) * (z'.im ^ 2 - z.im ^ 2) /
      ((1 + z.im ^ 2) * (1 + z'.im ^ 2)) ≤ tubeFamily planeMap s (t, z) := by
  set a := (2 * z.re - 1) ^ 2 with ha
  set b := z.im ^ 2 with hb
  set b' := z'.im ^ 2 with hb'
  have ha0 : 0 ≤ a := sq_nonneg _
  have hb0 : 0 ≤ b := sq_nonneg _
  have hb0' : 0 ≤ b' := sq_nonneg _
  have hP : (planeMap z').1 ^ 2 - (planeMap z).1 ^ 2 = (b' - b) / ((1 + b) * (1 + b')) := by
    simp only [planeMap]
    rw [sq_univUnitBall, sq_univUnitBall, ← hb, ← hb']
    field_simp
    ring
  set k := (b' - b) / ((1 + b) * (1 + b')) with hk
  have hk0 : 0 ≤ k := div_nonneg (sub_nonneg.2 him) (by positivity)
  have hkb : k ≤ b' - b := div_le_self (sub_nonneg.2 him) (by nlinarith)
  rw [mul_div_assoc, ← hk]
  -- the band
  have h1 : bandEquation (Real.smoothTransition (4 - t ^ 2)) z' + (1 - a) * k ≤
      bandEquation (Real.smoothTransition (4 - t ^ 2)) z := by
    have h2 : 4 * z.re * (z.re - 1) = a - 1 := by rw [ha]; ring
    rw [bandEquation, bandEquation, hre, h2, ← ha, ← hb, ← hb']
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul
      (Real.smoothTransition.monotone (by nlinarith : 2 - a * (1 + b') ≤ 2 - a * (1 + b)))
      (Real.smoothTransition.monotone (by linarith : 9 - b' ≤ 9 - b))
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
      (Real.smoothTransition.nonneg (4 - t ^ 2))
    nlinarith [mul_le_mul_of_nonneg_left hkb (sub_nonneg.2 hx)]
  -- the saddle
  have h2 : s = 0 ∨ chartLevel (saddleTime (1 / 8 + 3 / 4 * (4 - t ^ 2))) (planeMap z') +
      (1 - a) * k ≤ chartLevel (saddleTime (1 / 8 + 3 / 4 * (4 - t ^ 2))) (planeMap z) := by
    refine hl.imp_right fun hl => ?_
    have h3 := sq_planeMap z
    have h4 := sq_planeMap z'
    rw [hre, ← ha] at h4
    rw [← ha] at h3
    set c := 16 * (a - 1) / (16 + 9 * a) with hc
    have h5 : c ≤ -(16 / 25 * (1 - a)) := (div_le_iff₀ (by linarith)).2 (by nlinarith)
    have h6 : -1 ≤ c := (le_div_iff₀ (by linarith)).2 (by nlinarith)
    have h7 := abs_le.1 (abs_sq_pictureHeight_sub_le (planeMap z').1 (planeMap z).1)
    rw [hP, abs_of_nonneg hk0] at h7
    have h8 := mul_le_mul_of_nonneg_left h7.2 (by linarith : 0 ≤ 1 + c)
    have h9 := mul_le_mul_of_nonneg_left h7.1 (by linarith : 0 ≤ 1 + c)
    have h10 := monotone_bend (a := 2 - 3 * ((planeMap z').1 ^ 2 + (planeMap z').2 ^ 2))
      (b := 2 - 3 * ((planeMap z).1 ^ 2 + (planeMap z).2 ^ 2)) (by nlinarith)
    have h11 := bend_nonneg (2 - 3 * ((planeMap z').1 ^ 2 + (planeMap z').2 ^ 2))
    have h12 : 3 * (planeMap z').2 ^ 2 - 3 * (planeMap z').1 ^ 2 + (1 - a) * k ≤
        3 * (planeMap z).2 ^ 2 - 3 * (planeMap z).1 ^ 2 := by nlinarith
    rw [chartLevel, chartLevel]
    rcases hl with hl | hl
    · rw [hl, (h10.trans_eq hl).antisymm h11]
      linarith
    · rw [hl]
      linarith
  have h3 : s * (chartLevel (saddleTime (1 / 8 + 3 / 4 * (4 - t ^ 2))) (planeMap z') +
      (1 - a) * k) ≤ s * chartLevel (saddleTime (1 / 8 + 3 / 4 * (4 - t ^ 2))) (planeMap z) := by
    rcases h2 with rfl | h2
    · simp
    · exact mul_le_mul_of_nonneg_left h2 hs.1
  simp only [tubeFamily]
  nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hs.2)]

/-- The functions are smooth. -/
theorem contDiff_tubeFamily {e : ℂ → ℝ × ℝ} (he : ContDiff ℝ ∞ e) :
    ContDiff ℝ ∞ (uncurry (tubeFamily e)) := by
  have ht : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ => 4 - x.2.1 ^ 2 := by fun_prop
  have hre : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ => x.2.2.re :=
    Complex.reCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)
  have him : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ => x.2.2.im :=
    Complex.imCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)
  have hS := Real.smoothTransition.contDiff (n := ⊤)
  have he' : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ => e x.2.2 := he.comp (contDiff_snd.comp contDiff_snd)
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ =>
      bandEquation (Real.smoothTransition (4 - x.2.1 ^ 2)) x.2.2 := by
    unfold bandEquation
    have h2 := hS.comp ht
    have h3 := hS.comp (contDiff_const.sub ((((contDiff_const.mul hre).sub
      contDiff_const).pow 2).mul (contDiff_const.add (him.pow 2))) : ContDiff ℝ ∞
        fun x : ℝ × ℝ × ℂ => 2 - (2 * x.2.2.re - 1) ^ 2 * (1 + x.2.2.im ^ 2))
    have h4 := hS.comp (contDiff_const.sub (him.pow 2) : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ =>
        9 - x.2.2.im ^ 2)
    exact (((contDiff_const.mul hre).mul (hre.sub contDiff_const)).mul
      (contDiff_const.add (him.pow 2))).add ((contDiff_const.mul h2).mul (h3.mul h4))
  have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ =>
      chartLevel (saddleTime (1 / 8 + 3 / 4 * (4 - x.2.1 ^ 2))) (e x.2.2) := by
    unfold chartLevel
    have h3 := contDiff_saddleTime.comp (contDiff_const.add (contDiff_const.mul ht) :
      ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ => 1 / 8 + 3 / 4 * (4 - x.2.1 ^ 2))
    have h4 := contDiff_bend.comp (contDiff_const.sub (contDiff_const.mul
      ((he'.fst.pow 2).add (he'.snd.pow 2))) : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ =>
        2 - 3 * ((e x.2.2).1 ^ 2 + (e x.2.2).2 ^ 2))
    exact ((contDiff_const.mul (he'.snd.pow 2)).sub (contDiff_const.mul (he'.fst.pow 2))).add
      (h3.mul h4)
  exact ((contDiff_const.sub contDiff_fst).mul h1).add (contDiff_fst.mul h2)

/-- A function which grows has a derivative. -/
private theorem fderiv_ne_zero_of_forall_le {F : ℝ × ℂ → ℝ} {x v : ℝ × ℂ}
    (hF : DifferentiableAt ℝ F x) (h0 : F x = 0) {κ : ℝ} (hκ : 0 < κ)
    (h : ∀ δ ∈ Ioc (0 : ℝ) 1, κ * δ ≤ |F (x + δ • v)|) : fderiv ℝ F x ≠ 0 := fun hd => by
  have h1 : HasDerivAt (fun δ : ℝ => F (x + δ • v)) 0 0 := by
    have h2 : HasDerivAt (fun δ : ℝ => x + δ • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    exact (hd ▸ hF.hasFDerivAt).comp_hasDerivAt_of_eq 0 h2 (by simp)
  obtain ⟨δ, h2, h3⟩ := ((h1.isLittleO.def (half_pos hκ)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))).and (Ioc_mem_nhdsGT one_pos) |>.exists
  have h4 := h δ h3
  simp [h0, abs_of_pos h3.1] at h2
  nlinarith [mul_pos hκ h3.1]

/-- Where the functions do not change with the time, they add nothing or everything. -/
private theorem eq_or_eq_of_fderiv_eq_zero {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {t : ℝ} {z : ℂ}
    (h : HasFDerivAt (tubeFamily planeMap s) (0 : ℝ × ℂ →L[ℝ] ℝ) (t, z)) :
    ((1 - s) * (Real.smoothTransition (2 - (2 * z.re - 1) ^ 2 * (1 + z.im ^ 2)) *
        Real.smoothTransition (9 - z.im ^ 2)) = 0 ∨ Real.smoothTransition (4 - t ^ 2) = 0 ∨
          1 ≤ 4 - t ^ 2) ∧
      (s * bend (2 - 3 * ((planeMap z).1 ^ 2 + (planeMap z).2 ^ 2)) = 0 ∨
        saddleTime (1 / 8 + 3 / 4 * (4 - t ^ 2)) = -1 ∨
          saddleTime (1 / 8 + 3 / 4 * (4 - t ^ 2)) = 1) := by
  set r₀ := Real.smoothTransition (2 - (2 * z.re - 1) ^ 2 * (1 + z.im ^ 2)) *
    Real.smoothTransition (9 - z.im ^ 2) with hr₀
  set r₁ := bend (2 - 3 * ((planeMap z).1 ^ 2 + (planeMap z).2 ^ 2)) with hr₁
  have hu : HasDerivAt (fun r : ℝ => 4 - r ^ 2) (-(2 * t)) t := by
    simpa using (hasDerivAt_pow 2 t).const_sub 4
  have hc := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
    (4 - t ^ 2)).hasDerivAt.comp t hu
  have hl := (contDiff_saddleTime.differentiable (by simp)
    (1 / 8 + 3 / 4 * (4 - t ^ 2))).hasDerivAt.comp t ((hu.const_mul (3 / 4)).const_add (1 / 8))
  have h1 := ((((hc.const_mul 2).mul_const r₀).const_add
    (4 * z.re * (z.re - 1) * (1 + z.im ^ 2))).const_mul (1 - s)).add (((hl.mul_const r₁).const_add
      (3 * (planeMap z).2 ^ 2 - 3 * (planeMap z).1 ^ 2)).const_mul s)
  have h2 : HasDerivAt (fun r : ℝ => tubeFamily planeMap s (r, z)) 0 t :=
    h.comp_hasDerivAt t (f := fun r => (r, z)) ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z))
  have h3 := h1.unique (h2.congr_of_eventuallyEq (.of_forall fun r => rfl))
  rcases eq_or_ne t 0 with rfl | ht
  · exact ⟨.inr (.inr (by norm_num)), .inr (.inr (saddleTime_of_ge (by norm_num)))⟩
  have h4 : 0 ≤ (1 - s) * r₀ * deriv Real.smoothTransition (4 - t ^ 2) :=
    mul_nonneg (mul_nonneg (sub_nonneg.2 hs.2) (mul_nonneg (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.nonneg _))) Real.smoothTransition.monotone.deriv_nonneg
  have h5 : 0 ≤ s * r₁ * deriv saddleTime (1 / 8 + 3 / 4 * (4 - t ^ 2)) :=
    mul_nonneg (mul_nonneg hs.1 (bend_nonneg _)) monotone_saddleTime.deriv_nonneg
  have h6 : (1 - s) * r₀ * deriv Real.smoothTransition (4 - t ^ 2) * 2 +
      s * r₁ * deriv saddleTime (1 / 8 + 3 / 4 * (4 - t ^ 2)) * (3 / 4) = 0 := by
    refine (mul_eq_zero.1 (?_ : -(2 * t) * _ = 0)).resolve_left (by simpa using ht)
    rw [← h3]
    ring
  refine ⟨(mul_eq_zero.1 (by linarith :
    (1 - s) * r₀ * deriv Real.smoothTransition (4 - t ^ 2) = 0)).imp_right fun h7 => ?_,
    (mul_eq_zero.1 (by linarith : s * r₁ *
      deriv saddleTime (1 / 8 + 3 / 4 * (4 - t ^ 2)) = 0)).imp_right saddleTime_eq_neg_one_or_one⟩
  by_contra! h8
  exact (FloerTheory.BorderedUniqueness.Lower.deriv_smoothTransition_pos (not_le.1 fun h9 =>
    h8.1 (Real.smoothTransition.zero_of_nonpos h9)) h8.2).ne' h7

/-- The zeros of the functions are simple. -/
private theorem fderiv_tubeFamily_ne_zero {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {x : ℝ × ℂ}
    (hx : tubeFamily planeMap s x = 0) : fderiv ℝ (tubeFamily planeMap s) x ≠ 0 := by
  obtain ⟨t, z⟩ := x
  have hd : DifferentiableAt ℝ (tubeFamily planeMap s) (t, z) :=
    ((contDiff_tubeFamily contDiff_planeMap).comp (contDiff_prodMk_right s)).differentiable
      (by simp) _
  rcases lt_trichotomy 1 ((2 * z.re - 1) ^ 2) with ha | ha | ha
  · have h1 := le_tubeFamily hs (x := (t, z)) ha.le
    have h2 : 0 < 12 * ((2 * z.re - 1) ^ 2 - 1) / (16 + 9 * (2 * z.re - 1) ^ 2) :=
      div_pos (by linarith) (by linarith)
    exact absurd hx (h2.trans_le h1).ne'
  · refine fderiv_ne_zero_of_forall_le (v := (0, ((2 * z.re - 1 : ℝ) : ℂ))) hd hx (κ := 1 / 3)
      (by norm_num) fun δ hδ => ?_
    obtain ⟨h0, h1⟩ := hδ
    have h2 : (2 * ((t, z) + δ • ((0 : ℝ), ((2 * z.re - 1 : ℝ) : ℂ))).2.re - 1) ^ 2 =
        (1 + 2 * δ) ^ 2 := by
      simp only [Prod.snd_add, Prod.smul_snd, Complex.add_re, Complex.real_smul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      linear_combination -(1 + 2 * δ) ^ 2 * ha
    have h3 := le_tubeFamily hs (x := (t, z) + δ • ((0 : ℝ), ((2 * z.re - 1 : ℝ) : ℂ)))
      (by rw [h2]; nlinarith)
    rw [h2] at h3
    refine (h3.trans' ((le_div_iff₀ (by positivity)).2 ?_)).trans (le_abs_self _)
    nlinarith [mul_pos h0 h0, mul_pos (mul_pos h0 h0) h0, mul_le_mul_of_nonneg_left h1 h0.le]
  intro hf
  obtain ⟨hc, hl⟩ := eq_or_eq_of_fderiv_eq_zero hs (hf ▸ hd.hasFDerivAt)
  have hre : 4 * z.re * (z.re - 1) = (2 * z.re - 1) ^ 2 - 1 := by ring
  set a := (2 * z.re - 1) ^ 2 with ha'
  have ha0 : 0 ≤ a := sq_nonneg _
  set c' := 16 * (a - 1) / (16 + 9 * a) with hc'
  have hc'0 : c' < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hq : (planeMap z).2 ^ 2 = (1 + c') * pictureHeight (planeMap z).1 ^ 2 := sq_planeMap z
  have hh := one_le_four_mul_sq_pictureHeight (planeMap z).1
  have hqh : (planeMap z).2 ^ 2 < pictureHeight (planeMap z).1 ^ 2 := by
    rw [hq]
    nlinarith
  -- the time is not that of the first arcs
  have hl1 : saddleTime (1 / 8 + 3 / 4 * (4 - t ^ 2)) ≠ -1 := fun h1 => by
    have h2 : ¬1 ≤ 4 - t ^ 2 := fun h2 => by
      rw [saddleTime_of_ge (by linarith)] at h1
      norm_num at h1
    have h3 := chartLevel_le hqh.le
    rw [tubeFamily, h1, bandEquation, hre] at hx
    have h4 : (1 - s) * (2 * Real.smoothTransition (4 - t ^ 2) *
        (Real.smoothTransition (2 - a * (1 + z.im ^ 2)) *
          Real.smoothTransition (9 - z.im ^ 2))) = 0 := by
      rcases hc with h4 | h4 | h4
      · linear_combination 2 * Real.smoothTransition (4 - t ^ 2) * h4
      · rw [h4]
        ring
      · exact absurd h4 h2
    have h5 : (a - 1) * (1 + z.im ^ 2) < 0 := mul_neg_of_neg_of_pos (by linarith) (by positivity)
    have h6 := convex_Iio (0 : ℝ) (mem_Iio.2 h5) (mem_Iio.2 (h3.trans_lt (by linarith)))
      (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel _ _)
    simp only [smul_eq_mul, mem_Iio] at h6
    linarith
  have hl2 := hl.imp_right fun h => h.resolve_left hl1
  rcases eq_or_ne z.im 0 with hy | hy
  · have hp : (planeMap z).1 = 0 := by simp [planeMap, hy]
    have hr : 0 < bend (2 - 3 * ((planeMap z).1 ^ 2 + (planeMap z).2 ^ 2)) := by
      refine lt_of_lt_of_le ?_ (monotone_bend (a := 2 - 3 * ((planeMap z).1 ^ 2 +
        pictureHeight (planeMap z).1 ^ 2)) (by linarith))
      rw [bend_pictureHeight, hp]
      rw [hp] at hh
      linarith
    have h1 : (1 - s) * bandEquation (Real.smoothTransition (4 - t ^ 2)) z = (1 - s) * (a + 1) := by
      rw [bandEquation, hre, ← ha', hy]
      have h2 : Real.smoothTransition (2 - a * (1 + 0 ^ 2)) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith)
      have h3 : Real.smoothTransition (9 - 0 ^ 2) = 1 :=
        Real.smoothTransition.one_of_one_le (by norm_num)
      rw [hy, h2, h3, mul_one, mul_one] at hc
      rw [h2, h3]
      rcases hc with h4 | h4 | h4
      · rw [h4]
        ring
      · have h5 : 4 - t ^ 2 ≤ 0 := not_lt.1 fun h5 => (Real.smoothTransition.pos_of_pos h5).ne' h4
        exact absurd (saddleTime_of_le (by linarith)) hl1
      · rw [Real.smoothTransition.one_of_one_le h4]
        ring
    have h2 : s * chartLevel (saddleTime (1 / 8 + 3 / 4 * (4 - t ^ 2))) (planeMap z) = s *
        (3 * (planeMap z).2 ^ 2 + bend (2 - 3 * ((planeMap z).1 ^ 2 + (planeMap z).2 ^ 2))) := by
      rcases hl2 with h3 | h3
      · rw [(mul_eq_zero.1 h3).resolve_right hr.ne', zero_mul, zero_mul]
      · rw [chartLevel, h3, hp]
        ring
    have h3 := convex_Ioi (0 : ℝ) (mem_Ioi.2 (by linarith : 0 < a + 1)) (mem_Ioi.2 (by positivity :
      0 < 3 * (planeMap z).2 ^ 2 + bend (2 - 3 * ((planeMap z).1 ^ 2 + (planeMap z).2 ^ 2))))
      (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel _ _)
    simp only [smul_eq_mul, mem_Ioi] at h3
    rw [tubeFamily] at hx
    linarith
  · refine fderiv_ne_zero_of_forall_le (v := (0, ((z.im : ℝ) : ℂ) * Complex.I)) hd hx
      (κ := (1 - a) * (2 * z.im ^ 2) / ((1 + z.im ^ 2) * (1 + 4 * z.im ^ 2))) ?_ (fun δ hδ => ?_) hf
    · have h1 : 0 < 1 - a := sub_pos.2 ha
      positivity
    · obtain ⟨h0, h1⟩ := hδ
      have h2 : (t, z) + δ • ((0 : ℝ), (z.im : ℂ) * Complex.I) =
          (t, z + δ • ((z.im : ℂ) * Complex.I)) := by simp
      have h3 : (z + δ • ((z.im : ℂ) * Complex.I)).im = (1 + δ) * z.im := by
        simp
        ring
      have h4 := tubeFamily_le hs (t := t) (z := z) (z' := z + δ • ((z.im : ℂ) * Complex.I))
        (by simp) (by rw [h3, mul_pow]; exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith))
        ha.le (hl2.elim (fun h5 => (mul_eq_zero.1 h5).imp_right .inl) fun h5 => .inr (.inr h5))
      rw [h2, ← abs_neg]
      refine le_trans ?_ (le_abs_self _)
      rw [hx, h3, ← ha'] at h4
      refine le_trans ?_ (le_neg_iff_add_nonpos_left.2 h4)
      have h5 : 0 ≤ δ ^ 2 * z.im ^ 2 := by positivity
      have h6 : (1 + δ) ^ 2 ≤ 4 := by nlinarith
      have h7 : 2 * z.im ^ 2 * δ ≤ ((1 + δ) * z.im) ^ 2 - z.im ^ 2 := by linarith
      rw [div_mul_eq_mul_div, mul_assoc]
      exact div_le_div₀ (mul_nonneg (sub_pos.2 ha).le (h7.trans' (by positivity)))
        (mul_le_mul_of_nonneg_left h7 (sub_pos.2 ha).le) (by positivity)
        (mul_le_mul_of_nonneg_left (by rw [mul_pow]; nlinarith [sq_nonneg z.im]) (by positivity))


private theorem injective_univUnitBall : Injective fun x : ℝ => (univUnitBall x : ℝ) :=
  injOn_univ.1 (univUnitBall (E := ℝ)).injOn

private theorem univUnitBall_mem (x : ℝ) : (univUnitBall x : ℝ) ∈ ball (0 : ℝ) 1 :=
  (univUnitBall (E := ℝ)).map_source (mem_univ x)

private theorem injective_planeMap : Injective planeMap := fun z z' h => by
  have h1 := injective_univUnitBall (congrArg Prod.fst h)
  have h2 := congrArg Prod.snd h
  simp only [planeMap, h1] at h2
  have h3 := injective_univUnitBall (mul_left_cancel₀ (by norm_num) (mul_right_cancel₀
    (pictureHeight_pos _).ne' h2))
  exact Complex.ext (by linarith) h1

private theorem univUnitBall_symm_apply (x : ℝ) :
    (univUnitBall (E := ℝ)).symm (univUnitBall x) = x :=
  univUnitBall.left_inv (mem_univ x)

private theorem bijective_fderiv_planeMap (z : ℂ) : Bijective (fderiv ℝ planeMap z) := by
  let f (p : ℝ × ℝ) : ℝ := p.2 / (5 / 3 * pictureHeight p.1)
  let g (p : ℝ × ℝ) : ℝ × ℝ :=
    ((univUnitBall (E := ℝ)).symm p.1, (univUnitBall (E := ℝ)).symm (f p))
  have hp (u : ℝ) : 5 / 3 * pictureHeight u ≠ 0 := (mul_pos (by norm_num) (pictureHeight_pos u)).ne'
  have hf : ContDiff ℝ ∞ f :=
    contDiff_snd.div (contDiff_const.mul (contDiff_pictureHeight.comp contDiff_fst)) fun p => hp p.1
  have hfz (z : ℂ) : f (planeMap z) = univUnitBall (3 / 4 * (2 * z.re - 1)) := by
    simp only [f, planeMap, mul_right_comm (5 / 3 : ℝ) _ (pictureHeight _)]
    exact mul_div_cancel_left₀ _ (hp _)
  have hg (z : ℂ) : g (planeMap z) = (z.im, 3 / 4 * (2 * z.re - 1)) := by
    simp only [g, hfz, univUnitBall_symm_apply]
    rw [planeMap, univUnitBall_symm_apply]
  have hU {x : ℝ} (hx : x ∈ ball (0 : ℝ) 1) : ContDiffAt ℝ ∞ (univUnitBall (E := ℝ)).symm x :=
    contDiffOn_univUnitBall_symm.contDiffAt (isOpen_ball.mem_nhds hx)
  have h1 : ContDiffAt ℝ ∞ g (planeMap z) :=
    (ContDiffAt.comp (f := Prod.fst) _ (hU (univUnitBall_mem _)) contDiffAt_fst).prodMk
      (ContDiffAt.comp (f := f) _ (hU (hfz z ▸ univUnitBall_mem _)) hf.contDiffAt)
  have h2 := (h1.differentiableAt (by simp)).hasFDerivAt.comp z
    (contDiff_planeMap.differentiable (by simp) z).hasFDerivAt
  have h3 : HasFDerivAt (g ∘ planeMap)
      (Complex.imCLM.prod ((3 / 4 : ℝ) • (2 : ℝ) • Complex.reCLM)) z := by
    rw [show g ∘ planeMap = _ from funext hg]
    exact Complex.imCLM.hasFDerivAt.prodMk
      (((Complex.reCLM.hasFDerivAt.const_mul 2).sub_const 1).const_mul (3 / 4))
  have h4 : Injective (fderiv ℝ planeMap z) := (injective_iff_map_eq_zero _).2 fun w hw => by
    have h5 := congr($(h3.unique h2) w)
    simp [hw] at h5
    exact Complex.ext h5.2 h5.1
  exact ⟨h4, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ planeMap z).toLinearMap) (by simp)).1 h4⟩

private theorem sq_pictureHeight_lt {u : ℝ} (hu : u ^ 2 < 1) : pictureHeight u ^ 2 < 1 := by
  rcases le_or_gt (√3)⁻¹ |u| with h | h
  · rwa [pictureHeight_eq_abs h, sq_abs]
  · have h1 : ((√3)⁻¹) ^ 2 = 1 / 3 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have h2 := pow_lt_pow_left₀ h (abs_nonneg u) two_ne_zero
    have h3 := abs_le.1 (abs_sq_pictureHeight_sub_le u (√3)⁻¹)
    rw [pictureHeight_eq_abs (le_abs_self _), sq_abs, h1] at h3
    rw [sq_abs, h1] at h2
    rw [abs_of_neg (by linarith)] at h3
    nlinarith [sq_nonneg u]

/-- **The plane of a saddle.** -/
theorem exists_isSaddlePlane : ∃ e : ℂ → ℝ × ℝ, IsSaddlePlane e := by
  have hp (x : ℝ) : (univUnitBall x : ℝ) ^ 2 < 1 := by
    rw [sq_univUnitBall, sub_lt_self_iff]
    positivity
  have hq {x : ℝ} (hx : x ^ 2 = (3 / 4) ^ 2) : (univUnitBall x : ℝ) = 4 / 5 * x := by
    rw [univUnitBall_apply, Real.norm_eq_abs, sq_abs, hx,
      show (1 + (3 / 4) ^ 2 : ℝ) = (5 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num), smul_eq_mul]
    norm_num
  refine ⟨planeMap, contDiff_planeMap, injective_planeMap, bijective_fderiv_planeMap, fun z => ?_,
    fun {p} h => ?_, fun z => ?_, fun z => ?_,
    ⟨fun x => (5 / 3 * univUnitBall (3 / 4 * (2 * x - 1)) + 1) / 2, ?_, fun x => ?_, ?_, ?_,
      fun x => ?_, fun z => ?_⟩, fun hs hx => fderiv_tubeFamily_ne_zero hs hx⟩
  · have h1 := hp z.im
    have h2 := sq_pictureHeight_lt h1
    have h3 := hp (3 / 4 * (2 * z.re - 1))
    simp only [planeMap, mul_pow]
    nlinarith [mul_nonneg (sub_pos.2 h2).le (sub_pos.2 h3).le,
      sq_nonneg (pictureHeight (univUnitBall z.im))]
  · have h1 : p.1 ∈ ball (0 : ℝ) 1 := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, ← sq_lt_one_iff_abs_lt_one]
      nlinarith [sq_nonneg p.2]
    have h2 : p.2 / (5 / 3 * pictureHeight p.1) ∈ ball (0 : ℝ) 1 := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, ← sq_lt_one_iff_abs_lt_one, div_pow, div_lt_one
        (pow_pos (mul_pos (by norm_num) (pictureHeight_pos _)) 2), mul_pow]
      nlinarith [sq_nonneg p.1, one_le_four_mul_sq_pictureHeight p.1]
    set y := (univUnitBall (E := ℝ)).symm p.1
    set x := (univUnitBall (E := ℝ)).symm (p.2 / (5 / 3 * pictureHeight p.1))
    have h3 : (univUnitBall y : ℝ) = p.1 := univUnitBall.right_inv h1
    have h4 : (univUnitBall x : ℝ) = p.2 / (5 / 3 * pictureHeight p.1) := univUnitBall.right_inv h2
    refine ⟨⟨(4 / 3 * x + 1) / 2, y⟩, ?_⟩
    rw [planeMap, h3, show 3 / 4 * (2 * ((4 / 3 * x + 1) / 2) - 1) = x by ring, h4]
    refine Prod.ext rfl ?_
    have h5 := (pictureHeight_pos p.1).ne'
    field_simp
  · have h1 := sq_planeMap z
    have h2 := one_le_four_mul_sq_pictureHeight (planeMap z).1
    have h3 : (z.re = 0 ∨ z.re = 1) ↔ (2 * z.re - 1) ^ 2 = 1 := by
      rw [← sub_eq_zero (b := (1 : ℝ)), ← mul_eq_zero, ← sub_eq_zero (b := (1 : ℝ))]
      constructor <;> intro h <;> linarith
    rw [h3]
    rcases lt_trichotomy 1 ((2 * z.re - 1) ^ 2) with h4 | h4 | h4
    · have h5 : 0 < 16 * ((2 * z.re - 1) ^ 2 - 1) / (16 + 9 * (2 * z.re - 1) ^ 2) :=
        div_pos (by linarith) (by linarith)
      have h6 := le_chartLevel (p := planeMap z) (l := -1) (by rw [h1]; nlinarith) le_rfl
      refine iff_of_false (ne_of_gt (h6.trans_lt' ?_)) h4.ne'
      rw [h1]
      nlinarith
    · rw [← h4] at h1
      norm_num at h1
      have h5 := le_chartLevel (p := planeMap z) (l := -1) h1.ge le_rfl
      have h6 := chartLevel_le (p := planeMap z) h1.le
      exact iff_of_true (by linarith) h4.symm
    · have h5 : 16 * ((2 * z.re - 1) ^ 2 - 1) / (16 + 9 * (2 * z.re - 1) ^ 2) < 0 :=
        div_neg_of_neg_of_pos (by linarith) (by positivity)
      have h6 := chartLevel_le (p := planeMap z) (by rw [h1]; nlinarith)
      refine iff_of_false (ne_of_lt (h6.trans_lt ?_)) h4.ne
      rw [h1]
      nlinarith
  · have h1 := sq_planeMap z
    have h2 : z.re * (z.re - 1) = ((2 * z.re - 1) ^ 2 - 1) / 4 := by ring
    rw [h2]
    rcases le_total 1 ((2 * z.re - 1) ^ 2) with h3 | h3
    · have h4 : 0 ≤ 16 * ((2 * z.re - 1) ^ 2 - 1) / (16 + 9 * (2 * z.re - 1) ^ 2) :=
        div_nonneg (by linarith) (by linarith)
      have h5 : pictureHeight (planeMap z).1 ^ 2 ≤ (planeMap z).2 ^ 2 :=
        h1 ▸ le_mul_of_one_le_left (sq_nonneg _) (by linarith)
      exact mul_nonneg (by linarith) ((le_chartLevel h5 le_rfl).trans' (by linarith))
    · have h4 : 16 * ((2 * z.re - 1) ^ 2 - 1) / (16 + 9 * (2 * z.re - 1) ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      have h5 : (planeMap z).2 ^ 2 ≤ pictureHeight (planeMap z).1 ^ 2 :=
        h1 ▸ mul_le_of_le_one_left (sq_nonneg _) (by linarith)
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) ((chartLevel_le h5).trans (by linarith))
  · exact (((contDiff_const.mul (contDiff_univUnitBall.comp (contDiff_const.mul
      ((contDiff_const.mul contDiff_id).sub contDiff_const)))).add contDiff_const).div_const 2)
  · have h1 : HasDerivAt (fun x : ℝ => (univUnitBall x : ℝ)) _ (3 / 4 * (2 * x - 1)) :=
      (contDiff_univUnitBall.differentiable (n := ∞) (by simp) _).hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => 3 / 4 * (2 * x - 1)) (3 / 4 * 2) x := by
      simpa using (((hasDerivAt_id x).const_mul 2).sub_const 1).const_mul (3 / 4)
    have h3 := deriv_univUnitBall_pos (3 / 4 * (2 * x - 1))
    refine lt_of_lt_of_eq ?_
      ((((h1.comp x h2).const_mul (5 / 3)).add_const 1).div_const 2).deriv.symm
    positivity
  · beta_reduce
    rw [hq (by norm_num)]
    norm_num
  · beta_reduce
    rw [hq (by norm_num)]
    norm_num
  · have h1 := (abs_lt.1 (sq_lt_one_iff_abs_lt_one _ |>.1 (hp (3 / 4 * (2 * x - 1))))).1
    linarith
  · simp only [planeMap]
    ring

end FurtherProofs.SingularCube
