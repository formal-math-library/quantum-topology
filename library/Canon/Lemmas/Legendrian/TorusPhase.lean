/-
An obstruction to Legendrian isotopy of tori in the unit cotangent bundle of the three-sphere.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.ImmersionFactor
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic
import Mathlib.Topology.Homotopy.Lifting

/-!
# The phase of a Legendrian torus

Along a Legendrian torus `(q, p)` in the bundle of orthonormal pairs of `ℝ⁴` the determinant of
`q`, `p`, `∂₁q + i ∂₁p`, `∂₂q + i ∂₂p` vanishes nowhere, and a change of parameters multiplies it
by a real number.  So the winding of its square along a loop does not change in a family of such
tori.  It is `0` for `(z, w) ↦ ((z, 0), (0, w))` and not for the torus `twistedTorus`, hence no
family joins the two.

## Main statements

* `Legendrian.TorusPhase.phase_ne_zero`: the determinant vanishes nowhere.
* `Legendrian.TorusPhase.false_of_family`: no family joins `greatTorus` to `twistedTorus`.
-/

open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Legendrian.TorusPhase

/-- Euclidean four-space. -/
abbrev V := EuclideanSpace ℝ (Fin 4)

attribute [local instance] finrank_real_complex_fact'

/-- The vector with the complex coordinates `x.1`, `x.2`. -/
def emb : ℂ × ℂ →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 ![x.1.re, x.1.im, x.2.re, x.2.im]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }

theorem emb_apply (x : ℂ × ℂ) :
    emb x = WithLp.toLp 2 ![x.1.re, x.1.im, x.2.re, x.2.im] := rfl

theorem inner_emb (x y : ℂ × ℂ) :
    ⟪emb x, emb y⟫ = x.1.re * y.1.re + x.1.im * y.1.im + x.2.re * y.2.re + x.2.im * y.2.im := by
  simp [emb_apply, PiLp.inner_apply, Fin.sum_univ_four, mul_comm]

/-- The first coordinate of the twisted torus over `1`. -/
def xCoord (w : ℂ) : ℂ :=
  ⟨(4 * w.re + (w ^ 4).re) / 5, 2 * ((w ^ 4).im + w.im) / 5⟩

/-- The second coordinate of the twisted torus over `1`. -/
def yCoord (w : ℂ) : ℂ :=
  ⟨((w ^ 4).im - 4 * w.im) / 5, 2 * ((w ^ 4).re - w.re) / 5⟩

/-- The point of the twisted torus at `(z, w)`, for any complex numbers `z`, `w`. -/
def twistedPoint (x : ℂ × ℂ) : V × V :=
  (emb (x.1 * xCoord x.2, x.1 * yCoord x.2),
    emb (-(x.1 * (starRingEnd ℂ) (yCoord x.2)), x.1 * (starRingEnd ℂ) (xCoord x.2)))

/-- The inclusion of the torus in `ℂ²`. -/
def incl : Circle × Circle → ℂ × ℂ := fun x => ((x.1 : ℂ), (x.2 : ℂ))

/-- The torus `(z, w) ↦ ((z, 0), (0, w))`. -/
def greatTorus (x : Circle × Circle) : V × V := (emb ((x.1 : ℂ), 0), emb (0, (x.2 : ℂ)))

/-- The twisted torus: at `(z, w)` the position `z (X, Y)` and the covector `z (-conj Y, conj X)`,
with `5 X = 4 Re w + Re w⁴ + 2 i Im (w⁴ + w)` and `5 Y = Im w⁴ - 4 Im w + 2 i Re (w⁴ - w)`. -/
def twistedTorus (x : Circle × Circle) : V × V := twistedPoint (incl x)

/-- The real parameters of the torus. -/
def eT (x : ℝ × ℝ) : Circle × Circle := (Circle.exp x.1, Circle.exp x.2)

theorem sq_circle (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have := Circle.normSq_coe z
  rw [Complex.normSq_apply] at this
  linarith

theorem sq_pow_four (w : Circle) : ((w : ℂ) ^ 4).re ^ 2 + ((w : ℂ) ^ 4).im ^ 2 = 1 := by
  rw [← Circle.coe_pow]
  exact sq_circle _

theorem sum_sq_coord (w : Circle) :
    (xCoord w).re ^ 2 + (xCoord w).im ^ 2 + (yCoord w).re ^ 2 + (yCoord w).im ^ 2 = 1 := by
  simp only [xCoord, yCoord]
  linear_combination (4 / 5 : ℝ) * sq_circle w + (1 / 5 : ℝ) * sq_pow_four w

theorem contMDiff_incl : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) ∞ incl := by
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) :=
    contMDiff_coe_sphere (E := ℂ) (n := 1)
  exact (hc.comp (contMDiff_fst (I := 𝓡 1) (J := 𝓡 1))).prodMk_space
    (hc.comp (contMDiff_snd (I := 𝓡 1) (J := 𝓡 1)))

theorem contMDiff_eT : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) ∞ eT :=
  (contMDiff_circleExp.comp contDiff_fst.contMDiff).prodMk
    (contMDiff_circleExp.comp contDiff_snd.contMDiff)

theorem contDiff_twistedPoint : ContDiff ℝ ∞ twistedPoint := by
  have hre : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  have hconj : ContDiff ℝ ∞ (starRingEnd ℂ) := Complex.conjCLE.contDiff
  have hX : ContDiff ℝ ∞ xCoord := by
    have : xCoord = fun w => ((((4 * w.re + (w ^ 4).re) / 5 : ℝ)) : ℂ) +
        ((2 * ((w ^ 4).im + w.im) / 5 : ℝ) : ℂ) * Complex.I := funext fun w => by
      apply Complex.ext <;> simp [xCoord]
    rw [this]
    exact (Complex.ofRealCLM.contDiff.comp
        (((contDiff_const.mul hre).add (hre.comp (contDiff_id.pow 4))).div_const 5)).add
      ((Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul
        ((him.comp (contDiff_id.pow 4)).add him)).div_const 5)).mul contDiff_const)
  have hY : ContDiff ℝ ∞ yCoord := by
    have : yCoord = fun w => (((((w ^ 4).im - 4 * w.im) / 5 : ℝ)) : ℂ) +
        ((2 * ((w ^ 4).re - w.re) / 5 : ℝ) : ℂ) * Complex.I := funext fun w => by
      apply Complex.ext <;> simp [yCoord]
    rw [this]
    exact (Complex.ofRealCLM.contDiff.comp
        (((him.comp (contDiff_id.pow 4)).sub (contDiff_const.mul him)).div_const 5)).add
      ((Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul
        ((hre.comp (contDiff_id.pow 4)).sub hre)).div_const 5)).mul contDiff_const)
  exact (emb.contDiff.comp ((contDiff_fst.mul (hX.comp contDiff_snd)).prodMk
      (contDiff_fst.mul (hY.comp contDiff_snd)))).prodMk
    (emb.contDiff.comp ((contDiff_fst.mul (hconj.comp (hY.comp contDiff_snd))).neg.prodMk
      (contDiff_fst.mul (hconj.comp (hX.comp contDiff_snd)))))

theorem contMDiff_twistedTorus : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, V × V) ∞ twistedTorus :=
  contDiff_twistedPoint.contMDiff.comp contMDiff_incl

theorem contMDiff_greatTorus : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, V × V) ∞ greatTorus :=
  ((emb.comp ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod 0)).prod
    (emb.comp ((0 : ℂ × ℂ →L[ℝ] ℂ).prod (ContinuousLinearMap.snd ℝ ℂ ℂ)))).contMDiff.comp
      contMDiff_incl

/-- The twisted torus consists of orthonormal pairs. -/
theorem twistedTorus_mem (x : Circle × Circle) :
    ‖(twistedTorus x).1‖ = 1 ∧ ‖(twistedTorus x).2‖ = 1 ∧
      ⟪(twistedTorus x).1, (twistedTorus x).2⟫ = 0 := by
  have h1 := sq_circle x.1
  have h2 := sum_sq_coord x.2
  refine ⟨?_, ?_, ?_⟩
  · rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, one_pow,
      ← real_inner_self_eq_norm_sq, twistedTorus, twistedPoint, inner_emb]
    simp only [incl, Complex.mul_re, Complex.mul_im]
    linear_combination ((xCoord x.2).re ^ 2 + (xCoord x.2).im ^ 2 + (yCoord x.2).re ^ 2 +
      (yCoord x.2).im ^ 2) * h1 + h2
  · rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, one_pow,
      ← real_inner_self_eq_norm_sq, twistedTorus, twistedPoint, inner_emb]
    simp only [incl, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.conj_re, Complex.conj_im]
    linear_combination ((xCoord x.2).re ^ 2 + (xCoord x.2).im ^ 2 + (yCoord x.2).re ^ 2 +
      (yCoord x.2).im ^ 2) * h1 + h2
  · rw [twistedTorus, twistedPoint, inner_emb]
    simp only [incl, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.conj_re, Complex.conj_im]
    ring

theorem injective_emb : Function.Injective emb := fun u v e => by
  have e0 := congrArg (fun v : V => v 0) e
  have e1 := congrArg (fun v : V => v 1) e
  have e2 := congrArg (fun v : V => v 2) e
  have e3 := congrArg (fun v : V => v 3) e
  simp [emb_apply] at e0 e1 e2 e3
  exact Prod.ext (Complex.ext e0 e1) (Complex.ext e2 e3)

theorem injective_twistedTorus : Function.Injective twistedTorus := by
  rintro ⟨z, w⟩ ⟨z', w'⟩ h
  simp only [twistedTorus, twistedPoint, incl, Prod.ext_iff] at h
  have hq : ((z : ℂ) * xCoord w, (z : ℂ) * yCoord w) = ((z' : ℂ) * xCoord w', (z' : ℂ) * yCoord w') :=
    injective_emb h.1
  have hp : (-((z : ℂ) * (starRingEnd ℂ) (yCoord w)), (z : ℂ) * (starRingEnd ℂ) (xCoord w)) =
      (-((z' : ℂ) * (starRingEnd ℂ) (yCoord w')), (z' : ℂ) * (starRingEnd ℂ) (xCoord w')) :=
    injective_emb h.2
  simp only [Prod.ext_iff, neg_inj] at hq hp
  have hN : xCoord w * (starRingEnd ℂ) (xCoord w) + yCoord w * (starRingEnd ℂ) (yCoord w) = 1 := by
    rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, Complex.normSq_apply,
      Complex.normSq_apply, ← Complex.ofReal_one]
    exact congrArg _ (by linarith [sum_sq_coord w])
  have hN' : xCoord w' * (starRingEnd ℂ) (xCoord w') + yCoord w' * (starRingEnd ℂ) (yCoord w') =
      1 := by
    rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, Complex.normSq_apply,
      Complex.normSq_apply, ← Complex.ofReal_one]
    exact congrArg _ (by linarith [sum_sq_coord w'])
  -- the products of position and covector coordinates give the square of the first parameter
  have hz : (z : ℂ) ^ 2 = (z' : ℂ) ^ 2 := by
    calc (z : ℂ) ^ 2 = ((z : ℂ) * xCoord w) * ((z : ℂ) * (starRingEnd ℂ) (xCoord w)) +
          ((z : ℂ) * yCoord w) * ((z : ℂ) * (starRingEnd ℂ) (yCoord w)) := by
            linear_combination -(z : ℂ) ^ 2 * hN
      _ = ((z' : ℂ) * xCoord w') * ((z' : ℂ) * (starRingEnd ℂ) (xCoord w')) +
          ((z' : ℂ) * yCoord w') * ((z' : ℂ) * (starRingEnd ℂ) (yCoord w')) := by
            rw [hq.1, hq.2, hp.1, hp.2]
      _ = (z' : ℂ) ^ 2 := by linear_combination (z' : ℂ) ^ 2 * hN'
  have hz0 : (z' : ℂ) ≠ 0 := Circle.coe_ne_zero z'
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hz with e | e
  · rw [e] at hq
    have hX := mul_left_cancel₀ hz0 hq.1
    have hY := mul_left_cancel₀ hz0 hq.2
    refine Prod.ext (Subtype.ext e) (Subtype.ext (Complex.ext ?_ ?_))
    · have := congrArg Complex.re hX
      have := congrArg Complex.im hY
      simp only [xCoord, yCoord] at *
      linarith
    · have := congrArg Complex.im hX
      have := congrArg Complex.re hY
      simp only [xCoord, yCoord] at *
      linarith
  · exfalso
    rw [e] at hq
    have hX : -xCoord w = xCoord w' := mul_left_cancel₀ hz0 (by linear_combination hq.1)
    have hY : -yCoord w = yCoord w' := mul_left_cancel₀ hz0 (by linear_combination hq.2)
    have h1 := congrArg Complex.re hX
    have h2 := congrArg Complex.im hX
    have h3 := congrArg Complex.re hY
    have h4 := congrArg Complex.im hY
    simp only [xCoord, yCoord, Complex.neg_re, Complex.neg_im] at h1 h2 h3 h4
    have hw : (w' : ℂ) = -(w : ℂ) := Complex.ext
      (by rw [Complex.neg_re]; linarith) (by rw [Complex.neg_im]; linarith)
    rw [hw, neg_pow, show ((-1 : ℂ) ^ 4) = 1 by norm_num, one_mul] at h1 h2
    simp only [Complex.neg_re, Complex.neg_im] at h1 h2
    have hU : ((w : ℂ) ^ 4).re = 0 := by linarith
    have hW : ((w : ℂ) ^ 4).im = 0 := by linarith
    have := sq_pow_four w
    rw [hU, hW] at this
    norm_num at this

/-! ### The phase -/

/-- The row `∂q + i ∂p` of a map in a direction. -/
def complexRow (F : ℝ × ℝ → V × V) (x v : ℝ × ℝ) : Fin 4 → ℂ :=
  fun i => ((fderiv ℝ F x v).1 i : ℂ) + Complex.I * ((fderiv ℝ F x v).2 i)

/-- The phase of a torus in real parameters. -/
def phase (F : ℝ × ℝ → V × V) (x : ℝ × ℝ) : ℂ :=
  (Matrix.of ![fun i => ((F x).1 i : ℂ), fun i => ((F x).2 i : ℂ), complexRow F x (1, 0),
    complexRow F x (0, 1)]).det

theorem det_fin_four (M : Matrix (Fin 4) (Fin 4) ℂ) : M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1)
        + M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1))
      - M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0)
        + M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0))
      + M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) - M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0)
        + M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0))
      - M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) - M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)
        + M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- A change of real parameters multiplies the phase by a real number. -/
theorem exists_phase_eq {F G : ℝ × ℝ → V × V} {x y : ℝ × ℝ} (h : F x = G y)
    (hd : ∀ v, ∃ w, fderiv ℝ F x v = fderiv ℝ G y w) :
    ∃ r : ℝ, phase F x = r * phase G y := by
  obtain ⟨⟨a, b⟩, h1⟩ := hd (1, 0)
  obtain ⟨⟨c, d⟩, h2⟩ := hd (0, 1)
  have hG : ∀ s t : ℝ, fderiv ℝ G y (s, t) = s • fderiv ℝ G y (1, 0) + t • fderiv ℝ G y (0, 1) :=
    fun s t => by rw [← map_smul, ← map_smul, ← map_add]; simp
  rw [hG] at h1 h2
  refine ⟨a * d - b * c, ?_⟩
  simp only [phase, det_fin_four, complexRow, h, h1, h2, Matrix.of_apply, Matrix.cons_val,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  push_cast
  ring

/-- The phase of a Legendrian immersion vanishes nowhere. -/
theorem phase_ne_zero {F : ℝ × ℝ → V × V} (hF : ContDiff ℝ ∞ F)
    (hn : ∀ x, ‖(F x).1‖ = 1 ∧ ‖(F x).2‖ = 1 ∧ ⟪(F x).1, (F x).2⟫ = 0)
    (hi : ∀ x, Function.Injective (fderiv ℝ F x))
    (hL : ∀ x v, ⟪(F x).2, (fderiv ℝ F x v).1⟫ = 0) (x : ℝ × ℝ) : phase F x ≠ 0 := by
  intro h0
  have hQ : ∀ y, HasFDerivAt (fun y => (F y).1)
      ((ContinuousLinearMap.fst ℝ V V).comp (fderiv ℝ F y)) y := fun y =>
    (ContinuousLinearMap.fst ℝ V V).hasFDerivAt.comp y
      (hF.differentiable (by simp) y).hasFDerivAt
  have hP : ∀ y, HasFDerivAt (fun y => (F y).2)
      ((ContinuousLinearMap.snd ℝ V V).comp (fderiv ℝ F y)) y := fun y =>
    (ContinuousLinearMap.snd ℝ V V).hasFDerivAt.comp y
      (hF.differentiable (by simp) y).hasFDerivAt
  have qa : ∀ v, ⟪(F x).1, (fderiv ℝ F x v).1⟫ = 0 := fun v => by
    have h := ((hQ x).inner ℝ (hQ x)).unique
      ((hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
        simp [(hn y).1]))
    have := DFunLike.congr_fun h v
    simp [fderivInnerCLM_apply, real_inner_comm (F x).1] at this
    linarith
  have pb : ∀ v, ⟪(F x).2, (fderiv ℝ F x v).2⟫ = 0 := fun v => by
    have h := ((hP x).inner ℝ (hP x)).unique
      ((hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
        simp [(hn y).2.1]))
    have := DFunLike.congr_fun h v
    simp [fderivInnerCLM_apply, real_inner_comm (F x).2] at this
    linarith
  have qb : ∀ v, ⟪(F x).1, (fderiv ℝ F x v).2⟫ = 0 := fun v => by
    have h := ((hQ x).inner ℝ (hP x)).unique
      ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y =>
        (hn y).2.2))
    have := DFunLike.congr_fun h v
    simpa [fderivInnerCLM_apply, real_inner_comm (F x).2, hL x v] using this
  have sym : ∀ u v, ⟪(fderiv ℝ F x u).2, (fderiv ℝ F x v).1⟫ =
      ⟪(fderiv ℝ F x v).2, (fderiv ℝ F x u).1⟫ := fun u v => by
    have h2 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) x) x :=
      ((hF.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiable (by simp) x).hasFDerivAt
    have key : ∀ s t, ⟪(fderiv ℝ F x s).2, (fderiv ℝ F x t).1⟫ +
        ⟪(F x).2, (fderiv ℝ (fderiv ℝ F) x s t).1⟫ = 0 := fun s t => by
      have hA := (ContinuousLinearMap.fst ℝ V V).hasFDerivAt.comp x
        ((ContinuousLinearMap.apply ℝ (V × V) t).hasFDerivAt.comp x h2)
      have h := ((hP x).inner ℝ hA).unique
        ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y => hL y t))
      have := DFunLike.congr_fun h s
      simp [fderivInnerCLM_apply] at this
      linarith
    have hs : fderiv ℝ (fderiv ℝ F) x u v = fderiv ℝ (fderiv ℝ F) x v u :=
      second_derivative_symmetric (fun y => (hF.differentiable (by simp) y).hasFDerivAt) h2 u v
    have h3 := key u v
    rw [hs] at h3
    linarith [key v u]
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  let u : ℝ × ℝ := ((c 2).re, (c 3).re)
  let v : ℝ × ℝ := ((c 2).im, (c 3).im)
  have hlin : ∀ s t : ℝ, fderiv ℝ F x (s, t) =
      s • fderiv ℝ F x (1, 0) + t • fderiv ℝ F x (0, 1) := fun s t => by
    rw [← map_smul, ← map_smul, ← map_add]; simp
  have hre : (c 0).re • (F x).1 + (c 1).re • (F x).2 +
      ((fderiv ℝ F x u).1 - (fderiv ℝ F x v).2) = 0 := by
    ext i
    have := congrArg Complex.re (congrFun hc i)
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four, complexRow] at this
    simp [u, v, hlin (c 2).re, hlin (c 2).im]
    linarith
  have him : (c 0).im • (F x).1 + (c 1).im • (F x).2 +
      ((fderiv ℝ F x v).1 + (fderiv ℝ F x u).2) = 0 := by
    ext i
    have := congrArg Complex.im (congrFun hc i)
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four, complexRow] at this
    simp [u, v, hlin (c 2).re, hlin (c 2).im]
    linarith
  have hzero : ∀ (l m : ℝ) (A : V), ⟪(F x).1, A⟫ = 0 → ⟪(F x).2, A⟫ = 0 →
      l • (F x).1 + m • (F x).2 + A = 0 → l = 0 ∧ m = 0 ∧ A = 0 := fun l m A h1 h2 h => by
    have e1 := congrArg (fun w => ⟪(F x).1, w⟫) h
    have e2 := congrArg (fun w => ⟪(F x).2, w⟫) h
    simp [inner_add_right, inner_smul_right, h1, h2, (hn x).1, (hn x).2.1, (hn x).2.2,
      real_inner_comm (F x).1 (F x).2] at e1 e2
    subst e1 e2
    simpa using h
  obtain ⟨hc0r, hc1r, eA⟩ := hzero _ _ _ (by simp [inner_sub_right, qa, qb])
    (by simp [inner_sub_right, hL, pb]) hre
  obtain ⟨hc0i, hc1i, eB⟩ := hzero _ _ _ (by simp [inner_add_right, qa, qb])
    (by simp [inner_add_right, hL, pb]) him
  rw [sub_eq_zero] at eA
  have eB' : (fderiv ℝ F x u).2 = -(fderiv ℝ F x v).1 := eq_neg_of_add_eq_zero_right eB
  have hsum : ⟪(fderiv ℝ F x u).1, (fderiv ℝ F x u).1⟫ +
      ⟪(fderiv ℝ F x v).1, (fderiv ℝ F x v).1⟫ = 0 := by
    nth_rw 1 [eA]
    rw [← sym, eB', inner_neg_left]
    ring
  have hu1 : (fderiv ℝ F x u).1 = 0 := by
    rw [← @inner_self_eq_zero ℝ]
    have := real_inner_self_nonneg (x := (fderiv ℝ F x v).1)
    have := real_inner_self_nonneg (x := (fderiv ℝ F x u).1)
    linarith
  have hv1 : (fderiv ℝ F x v).1 = 0 := by
    rw [← @inner_self_eq_zero ℝ]
    have := real_inner_self_nonneg (x := (fderiv ℝ F x v).1)
    have := real_inner_self_nonneg (x := (fderiv ℝ F x u).1)
    linarith
  have hu : u = 0 := hi x <| by
    rw [map_zero]; exact Prod.ext hu1 (by rw [eB', hv1, neg_zero]; rfl)
  have hv : v = 0 := hi x <| by
    rw [map_zero]; exact Prod.ext hv1 (by rw [← eA, hu1]; rfl)
  simp only [u, v, Prod.mk_eq_zero] at hu hv
  exact hc0 <| funext fun i => by fin_cases i <;> apply Complex.ext <;> simp [*]

/-! ### Derivatives in real parameters -/

/-- The derivative in real parameters is the differential after that of the parametrisation,
which is bijective. -/
theorem exists_bijective_fderiv_comp_eT {φ : Circle × Circle → V × V}
    (hφ : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, V × V) ∞ φ) (x : ℝ × ℝ) :
    ∃ L : ℝ × ℝ → TangentSpace ((𝓡 1).prod (𝓡 1)) (eT x), Function.Bijective L ∧
      ∀ v, fderiv ℝ (φ ∘ eT) x v =
        (show V × V from mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, V × V) φ (eT x) (L v)) := by
  obtain ⟨a, b⟩ := x
  have he : ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t := fun t =>
    ((contMDiff_circleExp (m := ∞)) t).mdifferentiableAt (by simp)
  have hD : ∀ t, Function.Bijective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t) := fun t =>
    ((Manifold.isLocalDiffeomorph_circleExp (n := ∞) t).mfderivToContinuousLinearEquiv
      (by simp)).bijective
  refine ⟨fun v => (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp a v.1,
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp b v.2), (hD a).prodMap (hD b), fun v => ?_⟩
  have hc := mfderiv_comp (a, b) (hφ.mdifferentiable (by simp) (Prod.map Circle.exp
    Circle.exp (a, b))) ((he a).prodMap (he b))
  rw [mfderiv_prodMap (he a) (he b)] at hc
  simp only [Prod.map_apply] at hc
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv] at hc
  exact DFunLike.congr_fun hc v

theorem contDiff_comp_eT {φ : Circle × Circle → V × V}
    (hφ : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, V × V) ∞ φ) : ContDiff ℝ ∞ (φ ∘ eT) :=
  contMDiff_iff_contDiff.1 (hφ.comp contMDiff_eT)

theorem phase_comp_eT_ne_zero {φ : Circle × Circle → V × V}
    (hφ : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, V × V) ∞ φ)
    (hn : ∀ x, ‖(φ x).1‖ = 1 ∧ ‖(φ x).2‖ = 1 ∧ ⟪(φ x).1, (φ x).2⟫ = 0)
    (hi : ∀ x, Function.Injective (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, V × V) φ x))
    (hL : ∀ x v, ⟪(φ x).2,
      (show V × V from mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, V × V) φ x v).1⟫ = 0) (x : ℝ × ℝ) :
    phase (φ ∘ eT) x ≠ 0 := by
  refine phase_ne_zero (contDiff_comp_eT hφ) (fun y => hn _) (fun y => ?_) (fun y v => ?_) x
  · obtain ⟨L, hL, e⟩ := exists_bijective_fderiv_comp_eT hφ y
    intro v w h
    rw [e, e] at h
    exact hL.1 (hi _ h)
  · obtain ⟨L, -, e⟩ := exists_bijective_fderiv_comp_eT hφ y
    rw [e]
    exact hL _ _

/-- Where the phase does not vanish the derivative is injective. -/
theorem injective_fderiv_of_phase_ne_zero {F : ℝ × ℝ → V × V} {x : ℝ × ℝ} (h : phase F x ≠ 0) :
    Function.Injective (fderiv ℝ F x) := by
  refine (injective_iff_map_eq_zero _).2 fun ⟨a, b⟩ hv => ?_
  by_contra hne
  refine h (Matrix.exists_vecMul_eq_zero_iff.1 ⟨![0, 0, (a : ℂ), (b : ℂ)], fun e => hne ?_, ?_⟩)
  · have e2 := congrFun e 2
    have e3 := congrFun e 3
    simp at e2 e3
    simp [e2, e3]
  · have hl : a • fderiv ℝ F x (1, 0) + b • fderiv ℝ F x (0, 1) = 0 := by
      rw [← map_smul, ← map_smul, ← map_add, ← hv]; simp
    funext i
    have e1 := congrArg (fun w : V × V => w.1 i) hl
    have e2 := congrArg (fun w : V × V => w.2 i) hl
    simp at e1 e2
    apply Complex.ext <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four, complexRow] <;>
      linarith

/-- A torus with nonvanishing phase on which `p dq` vanishes in real parameters is a Legendrian
immersion. -/
theorem injective_mfderiv_and_inner_eq_zero {φ : Circle × Circle → V × V}
    (hφ : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, V × V) ∞ φ)
    (hp : ∀ a b : ℝ, phase (φ ∘ eT) (a, b) ≠ 0)
    (hL : ∀ a b : ℝ, ⟪(φ (eT (a, b))).2, (fderiv ℝ (φ ∘ eT) (a, b) (1, 0)).1⟫ = 0 ∧
      ⟪(φ (eT (a, b))).2, (fderiv ℝ (φ ∘ eT) (a, b) (0, 1)).1⟫ = 0) :
    (∀ x, Function.Injective (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, V × V) φ x)) ∧
      ∀ x v, ⟪(φ x).2,
        (show V × V from mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, V × V) φ x v).1⟫ = 0 := by
  have hx : ∀ x, ∃ y : ℝ × ℝ, eT y = x := fun x =>
    ⟨(_, _), Prod.ext (Circle.exp_arg x.1) (Circle.exp_arg x.2)⟩
  refine ⟨fun x => ?_, fun x v => ?_⟩
  · obtain ⟨⟨a, b⟩, rfl⟩ := hx x
    obtain ⟨L, hb, e⟩ := exists_bijective_fderiv_comp_eT hφ (a, b)
    intro v w h
    obtain ⟨v', rfl⟩ := hb.2 v
    obtain ⟨w', rfl⟩ := hb.2 w
    exact congrArg L (injective_fderiv_of_phase_ne_zero (hp a b)
      ((e v').trans (h.trans (e w').symm)))
  · obtain ⟨⟨a, b⟩, rfl⟩ := hx x
    obtain ⟨L, hb, e⟩ := exists_bijective_fderiv_comp_eT hφ (a, b)
    obtain ⟨⟨s, t⟩, rfl⟩ := hb.2 v
    rw [← e, show ((s, t) : ℝ × ℝ) = s • ((1 : ℝ), (0 : ℝ)) + t • ((0 : ℝ), (1 : ℝ)) by simp,
      map_add, map_smul, map_smul, Prod.fst_add, Prod.smul_fst, Prod.smul_fst, inner_add_right,
      inner_smul_right, inner_smul_right, (hL a b).1, (hL a b).2]
    simp

theorem fderiv_apply_fst_dir {F : ℝ × ℝ → V × V} (hF : ContDiff ℝ ∞ F) {a b : ℝ} {d : V × V}
    (h : HasDerivAt (fun s => F (s, b)) d a) : fderiv ℝ F (a, b) (1, 0) = d :=
  ((hF.differentiable (by simp) (a, b)).hasFDerivAt.comp_hasDerivAt a
    (HasDerivAt.prodMk (hasDerivAt_id a) (hasDerivAt_const a b))).unique h

theorem fderiv_apply_snd_dir {F : ℝ × ℝ → V × V} (hF : ContDiff ℝ ∞ F) {a b : ℝ} {d : V × V}
    (h : HasDerivAt (fun t => F (a, t)) d b) : fderiv ℝ F (a, b) (0, 1) = d :=
  ((hF.differentiable (by simp) (a, b)).hasFDerivAt.comp_hasDerivAt b
    (HasDerivAt.prodMk (hasDerivAt_const b a) (hasDerivAt_id b))).unique h

theorem coe_exp_pow_four (b : ℝ) : (Circle.exp b : ℂ) ^ 4 = (Circle.exp (4 * b) : ℂ) := by
  rw [Circle.coe_exp, Circle.coe_exp, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Multiplication by a unit complex number in both coordinates leaves the determinant, which is
then a multiple of the complex velocity of the frame. -/
theorem det_frame (e X Y dX dY : ℂ) :
    (Matrix.of ![fun i => (emb (e * X, e * Y) i : ℂ),
        fun i => (emb (-(e * (starRingEnd ℂ) Y), e * (starRingEnd ℂ) X) i : ℂ),
        fun i => (emb (Complex.I * e * X, Complex.I * e * Y) i : ℂ) + Complex.I *
          (emb (-(Complex.I * e * (starRingEnd ℂ) Y), Complex.I * e * (starRingEnd ℂ) X) i : ℂ),
        fun i => (emb (e * dX, e * dY) i : ℂ) + Complex.I *
          (emb (-(e * (starRingEnd ℂ) dY), e * (starRingEnd ℂ) dX) i : ℂ)]).det =
      2 * ((e.re ^ 2 + e.im ^ 2 : ℝ) : ℂ) ^ 2 *
        ((X.re ^ 2 + X.im ^ 2 + Y.re ^ 2 + Y.im ^ 2 : ℝ) : ℂ) *
        (Complex.I * ((-(X.im * dX.re) + X.re * dX.im - Y.im * dY.re + Y.re * dY.im : ℝ) : ℂ) -
          ((-(Y.im * dX.re) - Y.re * dX.im + X.im * dY.re + X.re * dY.im : ℝ) : ℂ)) := by
  simp only [det_fin_four, emb_apply, Matrix.of_apply, Matrix.cons_val, Complex.mul_re,
    Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im,
    Complex.I_re, Complex.I_im, PiLp.toLp_apply]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The twisted torus in real parameters: its phase and the vanishing of `p dq`. -/
theorem twistedTorus_spec (a b : ℝ) :
    phase (twistedTorus ∘ eT) (a, b) =
        4 * Complex.I * Complex.exp (-((3 * b : ℝ) * Complex.I)) ∧
      ⟪(twistedTorus (eT (a, b))).2, (fderiv ℝ (twistedTorus ∘ eT) (a, b) (1, 0)).1⟫ = 0 ∧
      ⟪(twistedTorus (eT (a, b))).2, (fderiv ℝ (twistedTorus ∘ eT) (a, b) (0, 1)).1⟫ = 0 := by
  set F := twistedTorus ∘ eT with hFdef
  have hF : ContDiff ℝ ∞ F := contDiff_comp_eT contMDiff_twistedTorus
  let X : ℝ → ℂ := fun t => (((4 * Real.cos t + Real.cos (4 * t)) / 5 : ℝ) : ℂ) +
    ((2 * (Real.sin (4 * t) + Real.sin t) / 5 : ℝ) : ℂ) * Complex.I
  let Y : ℝ → ℂ := fun t => (((Real.sin (4 * t) - 4 * Real.sin t) / 5 : ℝ) : ℂ) +
    ((2 * (Real.cos (4 * t) - Real.cos t) / 5 : ℝ) : ℂ) * Complex.I
  set dX : ℂ := (((4 * -Real.sin b + -Real.sin (4 * b) * 4) / 5 : ℝ) : ℂ) +
    ((2 * (Real.cos (4 * b) * 4 + Real.cos b) / 5 : ℝ) : ℂ) * Complex.I
  set dY : ℂ := (((Real.cos (4 * b) * 4 - 4 * Real.cos b) / 5 : ℝ) : ℂ) +
    ((2 * (-Real.sin (4 * b) * 4 - -Real.sin b) / 5 : ℝ) : ℂ) * Complex.I
  have hX : ∀ t, xCoord (Circle.exp t : ℂ) = X t := fun t => by
    apply Complex.ext <;> simp only [X, xCoord, coe_exp_pow_four] <;>
      simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring
  have hY : ∀ t, yCoord (Circle.exp t : ℂ) = Y t := fun t => by
    apply Complex.ext <;> simp only [Y, yCoord, coe_exp_pow_four] <;>
      simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring
  have hval : ∀ s t, F (s, t) =
      (emb ((Circle.exp s : ℂ) * X t, (Circle.exp s : ℂ) * Y t),
        emb (-((Circle.exp s : ℂ) * (starRingEnd ℂ) (Y t)),
          (Circle.exp s : ℂ) * (starRingEnd ℂ) (X t))) := fun s t => by
    simp only [hFdef, Function.comp_apply, twistedTorus, twistedPoint, incl, eT, hX, hY]
  have h4 : HasDerivAt (fun t : ℝ => 4 * t) 4 b := by simpa using (hasDerivAt_id b).const_mul 4
  have hdX : HasDerivAt X dX b :=
    ((((Real.hasDerivAt_cos b).const_mul 4).add (HasDerivAt.cos h4)).div_const 5).ofReal_comp.add
      (((((HasDerivAt.sin h4).add (Real.hasDerivAt_sin b)).const_mul 2).div_const 5).ofReal_comp.mul_const _)
  have hdY : HasDerivAt Y dY b :=
    (((HasDerivAt.sin h4).sub ((Real.hasDerivAt_sin b).const_mul 4)).div_const 5).ofReal_comp.add
      (((((HasDerivAt.cos h4).sub (Real.hasDerivAt_cos b)).const_mul 2).div_const 5).ofReal_comp.mul_const _)
  have he : HasDerivAt (fun s : ℝ => (Circle.exp s : ℂ)) (Complex.I * (Circle.exp a : ℂ)) a := by
    simp only [Circle.coe_exp]
    simpa [mul_comm] using (((hasDerivAt_id a).ofReal_comp).mul_const Complex.I).cexp
  set e : ℂ := (Circle.exp a : ℂ) with hedef
  have hcj : ∀ {f : ℝ → ℂ} {d : ℂ}, HasDerivAt f d b →
      HasDerivAt (fun t => (starRingEnd ℂ) (f t)) ((starRingEnd ℂ) d) b := fun h =>
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt b h :)
  have d1 : fderiv ℝ F (a, b) (1, 0) = (emb (Complex.I * e * X b, Complex.I * e * Y b),
      emb (-(Complex.I * e * (starRingEnd ℂ) (Y b)), Complex.I * e * (starRingEnd ℂ) (X b))) := by
    refine fderiv_apply_fst_dir hF ?_
    rw [show (fun s => F (s, b)) = _ from funext fun s => hval s b]
    exact HasDerivAt.prodMk
      (emb.hasFDerivAt.comp_hasDerivAt a
        (HasDerivAt.prodMk (he.mul_const (X b)) (he.mul_const (Y b))))
      (emb.hasFDerivAt.comp_hasDerivAt a (HasDerivAt.prodMk
        (he.mul_const ((starRingEnd ℂ) (Y b))).neg (he.mul_const ((starRingEnd ℂ) (X b)))))
  have d2 : fderiv ℝ F (a, b) (0, 1) = (emb (e * dX, e * dY),
      emb (-(e * (starRingEnd ℂ) dY), e * (starRingEnd ℂ) dX)) := by
    refine fderiv_apply_snd_dir hF ?_
    rw [show (fun t => F (a, t)) = _ from funext fun t => hval a t]
    exact HasDerivAt.prodMk
      (emb.hasFDerivAt.comp_hasDerivAt b
        (HasDerivAt.prodMk (hdX.const_mul e) (hdY.const_mul e)))
      (emb.hasFDerivAt.comp_hasDerivAt b (HasDerivAt.prodMk ((hcj hdY).const_mul e).neg
        ((hcj hdX).const_mul e)))
  have h3 : 3 * b = 4 * b - b := by ring
  have hs1 := Real.sin_sq_add_cos_sq b
  have hs4 := Real.sin_sq_add_cos_sq (4 * b)
  refine ⟨?_, ?_, ?_⟩
  · have hphase : phase F (a, b) =
        2 * ((e.re ^ 2 + e.im ^ 2 : ℝ) : ℂ) ^ 2 *
          (((X b).re ^ 2 + (X b).im ^ 2 + (Y b).re ^ 2 + (Y b).im ^ 2 : ℝ) : ℂ) *
          (Complex.I * ((-((X b).im * dX.re) + (X b).re * dX.im - (Y b).im * dY.re +
              (Y b).re * dY.im : ℝ) : ℂ) -
            ((-((Y b).im * dX.re) - (Y b).re * dX.im + (X b).im * dY.re +
              (X b).re * dY.im : ℝ) : ℂ)) := by
      rw [phase, ← det_frame]
      unfold complexRow
      simp only [d1, d2, hval a b]
      rfl
    have hN : (X b).re ^ 2 + (X b).im ^ 2 + (Y b).re ^ 2 + (Y b).im ^ 2 = 1 := by
      rw [← hX, ← hY]; exact sum_sq_coord _
    have hwi : -((X b).im * dX.re) + (X b).re * dX.im - (Y b).im * dY.re + (Y b).re * dY.im =
        2 * Real.cos (3 * b) := by
      rw [h3, Real.cos_sub]
      simp only [X, Y, dX, dY, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hwk : -((Y b).im * dX.re) - (Y b).re * dX.im + (X b).im * dY.re + (X b).re * dY.im =
        -2 * Real.sin (3 * b) := by
      rw [h3, Real.sin_sub]
      simp only [X, Y, dX, dY, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hphase, hwi, hwk, hN, sq_circle,
      show -(((3 * b : ℝ) : ℂ) * Complex.I) = ((-(3 * b) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.ofReal_one, Complex.one_re, Complex.one_im, Complex.I_re,
        Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Real.cos_neg, Real.sin_neg, one_pow] <;>
      ring
  · rw [d1, show twistedTorus (eT (a, b)) = F (a, b) from rfl, hval, inner_emb]
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.conj_re,
      Complex.conj_im, Complex.I_re, Complex.I_im]
    ring
  · rw [d2, show twistedTorus (eT (a, b)) = F (a, b) from rfl, hval, inner_emb]
    have h1 := sq_circle (Circle.exp a)
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.conj_re,
      Complex.conj_im]
    have key : -(Y b).re * dX.re + (Y b).im * dX.im + (X b).re * dY.re - (X b).im * dY.im = 0 := by
      simp only [X, Y, dX, dY, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      linear_combination (4 / 5 : ℝ) * hs4 - (4 / 5 : ℝ) * hs1
    linear_combination ((Circle.exp a : ℂ).re ^ 2 + (Circle.exp a : ℂ).im ^ 2) * key

/-- The great torus in real parameters: its phase and the vanishing of `p dq`. -/
theorem greatTorus_spec (a b : ℝ) :
    phase (greatTorus ∘ eT) (a, b) = -Complex.I ∧
      ⟪(greatTorus (eT (a, b))).2, (fderiv ℝ (greatTorus ∘ eT) (a, b) (1, 0)).1⟫ = 0 ∧
      ⟪(greatTorus (eT (a, b))).2, (fderiv ℝ (greatTorus ∘ eT) (a, b) (0, 1)).1⟫ = 0 := by
  have hF : ContDiff ℝ ∞ (greatTorus ∘ eT) := contDiff_comp_eT contMDiff_greatTorus
  have he : ∀ c, HasDerivAt (fun s : ℝ => (Circle.exp s : ℂ)) (Complex.I * (Circle.exp c : ℂ)) c :=
    fun c => by
      simp only [Circle.coe_exp]
      simpa [mul_comm] using (((hasDerivAt_id c).ofReal_comp).mul_const Complex.I).cexp
  have d1 : fderiv ℝ (greatTorus ∘ eT) (a, b) (1, 0) =
      (emb (Complex.I * (Circle.exp a : ℂ), 0), 0) :=
    fderiv_apply_fst_dir hF (HasDerivAt.prodMk (emb.hasFDerivAt.comp_hasDerivAt a
      (HasDerivAt.prodMk (he a) (hasDerivAt_const a 0))) (hasDerivAt_const a (emb (0, (Circle.exp b : ℂ)))))
  have d2 : fderiv ℝ (greatTorus ∘ eT) (a, b) (0, 1) =
      (0, emb (0, Complex.I * (Circle.exp b : ℂ))) :=
    fderiv_apply_snd_dir hF (HasDerivAt.prodMk
      (hasDerivAt_const b (emb ((Circle.exp a : ℂ), 0)))
      (emb.hasFDerivAt.comp_hasDerivAt b (HasDerivAt.prodMk (hasDerivAt_const b 0) (he b))))
  refine ⟨?_, ?_, ?_⟩
  · have h1 := congrArg (fun r : ℝ => (r : ℂ)) (sq_circle (Circle.exp a))
    have h2 := congrArg (fun r : ℝ => (r : ℂ)) (sq_circle (Circle.exp b))
    simp only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one] at h1 h2
    simp only [phase, det_fin_four, complexRow, d1, d2, Function.comp_apply, greatTorus, eT,
      emb_apply, Matrix.of_apply, Matrix.cons_val, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.zero_re, Complex.zero_im, PiLp.toLp_apply, PiLp.zero_apply]
    push_cast
    simp only [Circle.coe_exp] at h1 h2 ⊢
    linear_combination (-Complex.I * (((Complex.exp (b * Complex.I)).re : ℂ) ^ 2 +
      ((Complex.exp (b * Complex.I)).im : ℂ) ^ 2)) * h1 - Complex.I * h2
  · rw [d1]; simp [greatTorus, eT, inner_emb]
  · rw [d2]; simp

theorem greatTorus_mem (x : Circle × Circle) :
    ‖(greatTorus x).1‖ = 1 ∧ ‖(greatTorus x).2‖ = 1 ∧
      ⟪(greatTorus x).1, (greatTorus x).2⟫ = 0 := by
  refine ⟨?_, ?_, by simp [greatTorus, inner_emb]⟩ <;>
    rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, one_pow,
      ← real_inner_self_eq_norm_sq, greatTorus, inner_emb]
  · simp only [Complex.zero_re, Complex.zero_im]
    linear_combination sq_circle x.1
  · simp only [Complex.zero_re, Complex.zero_im]
    linear_combination sq_circle x.2

theorem injective_greatTorus : Function.Injective greatTorus := fun x y h => by
  simp only [greatTorus, Prod.ext_iff] at h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst (injective_emb h.1)))
    (Subtype.ext (congrArg Prod.snd (injective_emb h.2)))

/-- The great torus is a Legendrian immersion. -/
theorem greatTorus_legendrian :
    (∀ x, Function.Injective (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, V × V) greatTorus x)) ∧
      ∀ x v, ⟪(greatTorus x).2,
        (show V × V from mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, V × V) greatTorus x v).1⟫ = 0 :=
  injective_mfderiv_and_inner_eq_zero contMDiff_greatTorus
    (fun a b => by simp [(greatTorus_spec a b).1]) fun a b => (greatTorus_spec a b).2

/-- The twisted torus is a Legendrian immersion. -/
theorem twistedTorus_legendrian :
    (∀ x, Function.Injective (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, V × V) twistedTorus x)) ∧
      ∀ x v, ⟪(twistedTorus x).2,
        (show V × V from mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, V × V) twistedTorus x v).1⟫ = 0 :=
  injective_mfderiv_and_inner_eq_zero contMDiff_twistedTorus
    (fun a b => by simp [(twistedTorus_spec a b).1, Complex.exp_ne_zero])
    fun a b => (twistedTorus_spec a b).2

/-! ### The obstruction -/

/-- A continuous function whose cosine vanishes identically is constant. -/
theorem eq_of_cos_eq_zero {θ : ℝ → ℝ} (hc : Continuous θ) (h : ∀ s, Real.cos (θ s) = 0)
    (s t : ℝ) : θ s = θ t := by
  by_contra hne
  wlog hlt : θ s < θ t generalizing s t
  · exact this t s (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  obtain ⟨m, hm⟩ := Real.cos_eq_zero_iff.1 (h s)
  obtain ⟨n, hn⟩ := Real.cos_eq_zero_iff.1 (h t)
  have hmn : (m : ℝ) < n := by nlinarith [Real.pi_pos]
  have hmn' : (m : ℝ) + 1 ≤ n := by exact_mod_cast Int.add_one_le_iff.2 (Int.cast_lt.1 hmn)
  obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge hc (c := ((m : ℝ) + 1) * Real.pi)
    ⟨s, by nlinarith [Real.pi_pos]⟩ ⟨t, by nlinarith [Real.pi_pos]⟩
  have := h r
  rw [hr, show ((m : ℝ) + 1) * Real.pi = ((m + 1 : ℤ) : ℝ) * Real.pi by push_cast; ring,
    Real.cos_int_mul_pi] at this
  exact zpow_ne_zero _ (by norm_num) this

/-- A continuous periodic lift of a loop in the torus has a periodic phase. -/
theorem phase_eq_of_eT_eq {φ : Circle × Circle → V × V} {x y : ℝ × ℝ} (h : eT x = eT y) :
    phase (φ ∘ eT) x = phase (φ ∘ eT) y := by
  have hper : ∀ z, eT (z + (y - x)) = eT z := fun z => by
    simp only [eT, Prod.ext_iff] at h ⊢
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Circle.exp_add,
      Circle.exp_sub, h, div_self', mul_one, and_self]
  have hf : fderiv ℝ (φ ∘ eT) y = fderiv ℝ (φ ∘ eT) x := by
    have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := φ ∘ eT) (x := x) (y - x)
    rw [add_sub_cancel, show (fun z => (φ ∘ eT) (z + (y - x))) = φ ∘ eT from
      funext fun z => congrArg φ (hper z)] at h1
    exact h1.symm
  unfold phase complexRow
  simp only [hf, Function.comp_apply, h]

/-- Two tori with the same points at two times have proportional phases there. -/
theorem exists_phase_eq_of_range_subset {φ χ : Circle × Circle → V × V}
    (hφ : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, V × V) ∞ φ)
    (hχ : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, V × V) ∞ χ) (hinj : Function.Injective χ)
    (hd : ∀ x, Function.Injective (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, V × V) χ x))
    (hsub : Set.range φ ⊆ Set.range χ) {x y : ℝ × ℝ} (h : φ (eT x) = χ (eT y)) :
    ∃ r : ℝ, phase (φ ∘ eT) x = r * phase (χ ∘ eT) y := by
  choose ψ hψ using fun z => hsub (Set.mem_range_self z)
  have hs : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ ψ :=
    Manifold.contMDiff_of_comp_eq_of_injective_mfderiv hχ hinj hd hφ hψ
  have hy : eT y = ψ (eT x) := hinj (h.symm.trans (hψ _).symm)
  obtain ⟨L, -, eL⟩ := exists_bijective_fderiv_comp_eT hφ x
  obtain ⟨M, hM, eM⟩ := exists_bijective_fderiv_comp_eT hχ y
  refine exists_phase_eq h fun v => ?_
  have hc := mfderiv_comp (eT x) (hχ.mdifferentiable (by simp) (ψ (eT x)))
    (hs.mdifferentiable (by simp) (eT x))
  rw [show χ ∘ ψ = φ from funext hψ] at hc
  obtain ⟨w, hw⟩ := hM.2 (mfderiv ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ψ (eT x) (L v))
  refine ⟨w, (eL v).trans ((DFunLike.congr_fun hc (L v)).trans ?_)⟩
  rw [eM, hw, ← hy]
  rfl

/-- A family of Legendrian tori in the bundle of orthonormal pairs cannot lead from `greatTorus`
to `twistedTorus`, whatever the parametrisations at the ends. -/
theorem false_of_family {Φ : ℝ → Circle × Circle → V × V}
    (hs : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) 𝓘(ℝ, V × V) ∞
      fun p : ℝ × (Circle × Circle) => Φ p.1 p.2)
    (hn : ∀ t x, ‖(Φ t x).1‖ = 1 ∧ ‖(Φ t x).2‖ = 1 ∧ ⟪(Φ t x).1, (Φ t x).2⟫ = 0)
    (hd : ∀ t x, Function.Injective (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, V × V) (Φ t) x))
    (hL : ∀ t x v, ⟪(Φ t x).2,
      (show V × V from mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, V × V) (Φ t) x v).1⟫ = 0)
    (hi : Function.Injective (Φ 1)) (h0 : Set.range (Φ 0) = Set.range greatTorus)
    (h1 : Set.range (Φ 1) = Set.range twistedTorus) : False := by
  have hst : ∀ t, ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, V × V) ∞ (Φ t) := fun t =>
    hs.comp (contMDiff_const.prodMk contMDiff_id)
  -- a loop in the torus that the last map sends to the meridian of the twisted torus
  have hmem : ∀ s, ∃ x, Φ 1 x = twistedTorus (eT (0, s)) := fun s =>
    h1.symm.subset (Set.mem_range_self _)
  choose c hc using hmem
  have hcs : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ c :=
    Manifold.contMDiff_of_comp_eq_of_injective_mfderiv (hst 1) hi (hd 1)
      (contMDiff_twistedTorus.comp (contMDiff_eT.comp
        ((contDiff_const.prodMk contDiff_id).contMDiff))) hc
  have hc2 : c (2 * Real.pi) = c 0 := hi <| by
    rw [hc, hc]
    simp [eT]
  obtain ⟨ξ₁, ⟨-, hξ₁⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun s => (c s).1, continuous_fst.comp hcs.continuous⟩ : C(ℝ, Circle)) 0
    (Complex.arg ((c 0).1 : ℂ)) (Circle.exp_arg _)
  obtain ⟨ξ₂, ⟨-, hξ₂⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun s => (c s).2, continuous_snd.comp hcs.continuous⟩ : C(ℝ, Circle)) 0
    (Complex.arg ((c 0).2 : ℂ)) (Circle.exp_arg _)
  let ξ : ℝ → ℝ × ℝ := fun s => (ξ₁ s, ξ₂ s)
  have hξ : ∀ s, eT (ξ s) = c s := fun s => Prod.ext (congrFun hξ₁ s) (congrFun hξ₂ s)
  -- the phase of the family along that loop
  let F : ℝ × (ℝ × ℝ) → V × V := fun p => Φ p.1 (eT p.2)
  have hF : ContDiff ℝ ∞ F := contMDiff_iff_contDiff.1
    (hs.comp (contDiff_fst.contMDiff.prodMk (contMDiff_eT.comp contDiff_snd.contMDiff)))
  have hslice : ∀ t x v, fderiv ℝ (Φ t ∘ eT) x v = fderiv ℝ F (t, x) (0, v) := fun t x v => by
    have h := ((hF.differentiable (by simp) (t, x)).hasFDerivAt).comp x
      ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
    rw [show Φ t ∘ eT = F ∘ fun y : ℝ × ℝ => (t, y) from rfl]
    exact (DFunLike.congr_fun h.fderiv v).trans (by simp)
  let D : ℝ × ℝ → {z : ℂ // z ≠ 0} := fun p =>
    ⟨phase (Φ p.1 ∘ eT) (ξ p.2),
      phase_comp_eT_ne_zero (hst p.1) (hn p.1) (hd p.1) (hL p.1) _⟩
  have hDc : Continuous D := by
    refine Continuous.subtype_mk ?_ _
    have hG : Continuous fun p : ℝ × ℝ => (p.1, ξ p.2) :=
      continuous_fst.prodMk ((ξ₁.continuous.prodMk ξ₂.continuous).comp continuous_snd)
    have hv : Continuous fun p : ℝ × ℝ => F (p.1, ξ p.2) := hF.continuous.comp hG
    have hf : ∀ v, Continuous fun p : ℝ × ℝ => fderiv ℝ F (p.1, ξ p.2) v := fun v =>
      ((hF.continuous_fderiv (by simp)).comp hG).clm_apply continuous_const
    unfold phase complexRow
    simp only [hslice]
    have hk : ∀ {g : ℝ × ℝ → V}, Continuous g → ∀ k, Continuous fun p => (g p k : ℂ) :=
      fun hg k => Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ k).comp hg)
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    fin_cases i
    · exact hk hv.fst j
    · exact hk hv.snd j
    · exact (hk (hf (0, (1, 0))).fst j).add (continuous_const.mul (hk (hf (0, (1, 0))).snd j))
    · exact (hk (hf (0, (0, 1))).fst j).add (continuous_const.mul (hk (hf (0, (0, 1))).snd j))
  obtain ⟨ℓ, ⟨-, hℓ⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨D, hDc⟩ (0, 0) (Complex.log (D (0, 0) : ℂ))
    (Subtype.ext (Complex.exp_log (D (0, 0)).2))
  have hexp : ∀ t s, Complex.exp (ℓ (t, s)) = phase (Φ t ∘ eT) (ξ s) := fun t s =>
    congrArg Subtype.val (congrFun hℓ (t, s))
  have him : Continuous fun p => (ℓ p).im := Complex.continuous_im.comp ℓ.continuous
  have hx : ∀ z : Circle × Circle, ∃ y : ℝ × ℝ, eT y = z := fun z =>
    ⟨(_, _), Prod.ext (Circle.exp_arg z.1) (Circle.exp_arg z.2)⟩
  -- at time zero the phase stays imaginary
  have hzero : ∀ s, Real.cos (ℓ (0, s)).im = 0 := fun s => by
    obtain ⟨z, hz⟩ := h0.subset (Set.mem_range_self (eT (ξ s)))
    obtain ⟨y, rfl⟩ := hx z
    obtain ⟨r, hr⟩ := exists_phase_eq_of_range_subset (hst 0) contMDiff_greatTorus
      injective_greatTorus greatTorus_legendrian.1 h0.subset hz.symm
    have h := congrArg Complex.re ((hexp 0 s).trans hr)
    obtain ⟨a, b⟩ := y
    rw [(greatTorus_spec a b).1, Complex.exp_re] at h
    simpa [Real.exp_ne_zero] using h
  -- at time one it turns three times
  have hone : ∀ s, Real.cos ((ℓ (1, s)).im + 3 * s) = 0 := fun s => by
    obtain ⟨r, hr⟩ := exists_phase_eq_of_range_subset (hst 1) contMDiff_twistedTorus
      injective_twistedTorus twistedTorus_legendrian.1 h1.subset
      (show Φ 1 (eT (ξ s)) = twistedTorus (eT (0, s)) by rw [hξ, hc])
    have h : Complex.exp (ℓ (1, s) + (3 * s : ℝ) * Complex.I) = r * (4 * Complex.I) := by
      rw [Complex.exp_add, hexp, hr, (twistedTorus_spec 0 s).1, mul_assoc, mul_assoc,
        ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    have h' := congrArg Complex.re h
    rw [Complex.exp_re] at h'
    simpa [Real.exp_ne_zero] using h'
  -- the turning over a period is a continuous function of the time
  have hdiff : ∀ t, Real.cos ((ℓ (t, 2 * Real.pi)).im / 2 - (ℓ (t, 0)).im / 2 + Real.pi / 2) = 0 :=
    fun t => by
      have h : Complex.exp (ℓ (t, 2 * Real.pi)) = Complex.exp (ℓ (t, 0)) := by
        rw [hexp, hexp]
        exact phase_eq_of_eT_eq (by rw [hξ, hξ, hc2])
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
      have := congrArg Complex.im hn
      simp at this
      rw [this, show ((ℓ (t, 0)).im + n * (2 * Real.pi)) / 2 - (ℓ (t, 0)).im / 2 + Real.pi / 2 =
        n * Real.pi + Real.pi / 2 by ring, Real.cos_add_pi_div_two, Real.sin_int_mul_pi, neg_zero]
  have e0 := eq_of_cos_eq_zero (him.comp (continuous_const.prodMk continuous_id)) hzero
    (2 * Real.pi) 0
  have e1 := eq_of_cos_eq_zero
    ((him.comp (continuous_const.prodMk continuous_id)).add (continuous_const.mul continuous_id))
    hone (2 * Real.pi) 0
  have e := eq_of_cos_eq_zero
    (((him.comp (continuous_id.prodMk continuous_const)).div_const 2).sub
      ((him.comp (continuous_id.prodMk continuous_const)).div_const 2) |>.add continuous_const)
    hdiff 1 0
  simp at e0 e1 e
  linarith [Real.pi_pos]

end Legendrian.TorusPhase
