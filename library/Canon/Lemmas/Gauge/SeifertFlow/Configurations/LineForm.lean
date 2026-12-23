/-
Invariant connection forms of two lines over the chart of a small Seifert manifold.
-/
import Canon.Lemmas.Gauge.SeifertFlow.Configurations.Frames
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Configurations of two lines

The connection of two lines with the fibre components `c` and the integers `n` is, on the chart,
`I (c η + ν)` in each slot, where `η = dφ + connectionForm α β` extends to the manifold and
`ν = connectionForm n β` sits at the cusps. Brought to `M` by a frame of the lines `n` it extends
over the cores: in a solid torus it is a constant multiple of `dt` in the frame of the torus. It
depends affinely on `c`, and `(n - α, c + 1)` differs from `(n, c)` by the exact form `I dφ`.

## Main definitions and results

* `Gauge.SeifertFlow.lineForm`: the form of a configuration.
* `Gauge.SeifertFlow.gaugeForm`: a form in another frame.
* `Gauge.SeifertFlow.lineForm_torusToChart`: the form near a cusp.
-/

open Set Metric Manifold3.SeifertBlocks
open scoped ContDiff Matrix Matrix.Norms.L2Operator

noncomputable section

namespace Gauge.SeifertFlow

/-- The diagonal matrix with the imaginary entries `x`. -/
def imagDiag : (Fin 2 → ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  (LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap (Fin 2) ℝ ℂ)).comp
    (ContinuousLinearMap.pi fun j =>
      (ContinuousLinearMap.proj j : (Fin 2 → ℝ) →L[ℝ] ℝ).smulRight Complex.I)

/-- The values of `imagDiag`. -/
theorem imagDiag_apply (x : Fin 2 → ℝ) :
    imagDiag x = Matrix.diagonal fun j => (x j : ℂ) * Complex.I := by
  simp [imagDiag, Complex.real_smul]

/-- The diagonal matrices with imaginary entries are skew-Hermitian. -/
theorem star_imagDiag (x : Fin 2 → ℝ) : star (imagDiag x) = -imagDiag x := by
  rw [imagDiag_apply, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_neg]
  congr 1
  funext j
  simp

/-- The phases commute with the diagonal matrices. -/
theorem phase_mul_imagDiag (x y : Fin 2 → ℝ) : phase x * imagDiag y = imagDiag y * phase x := by
  simp [phase, imagDiag_apply, Matrix.diagonal_mul_diagonal, mul_comm]

/-- The derivative of the phase. -/
theorem hasFDerivAt_phase (x : Fin 2 → ℝ) :
    HasFDerivAt phase ((ContinuousLinearMap.mul ℝ _ (phase x)).comp imagDiag) x := by
  have h : ∀ j, HasFDerivAt (fun y : Fin 2 → ℝ => Complex.exp ((y j : ℂ) * Complex.I))
      (Complex.exp ((x j : ℂ) * Complex.I) •
        (ContinuousLinearMap.proj j : (Fin 2 → ℝ) →L[ℝ] ℝ).smulRight Complex.I) x := fun j => by
    refine (((Complex.ofRealCLM.hasFDerivAt.comp x (hasFDerivAt_apply j x)).mul_const
      Complex.I).cexp).congr_fderiv ?_
    ext v
    simp [mul_comm]
  refine ((LinearMap.toContinuousLinearMap
    (Matrix.diagonalLinearMap (Fin 2) ℝ ℂ)).hasFDerivAt.comp x
      (hasFDerivAt_pi.2 h)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp [phase, imagDiag_apply, Matrix.diagonal_mul_diagonal, Complex.real_smul]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The form `D` in the frame moved by `g`: `g D g* - dg g*`. -/
def gaugeForm (g : V → Matrix (Fin 2) (Fin 2) ℂ) (D : V → V →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (p : V) : V →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  (((ContinuousLinearMap.mul ℝ _).flip (star (g p))).comp (ContinuousLinearMap.mul ℝ _ (g p))).comp
      (D p) -
    ((ContinuousLinearMap.mul ℝ _).flip (star (g p))).comp (fderiv ℝ g p)

/-- The values of a moved form. -/
theorem gaugeForm_apply (g : V → Matrix (Fin 2) (Fin 2) ℂ)
    (D : V → V →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) (p v : V) :
    gaugeForm g D p v = g p * D p v * star (g p) - fderiv ℝ g p v * star (g p) :=
  rfl

/-- Moving by a product is moving twice. -/
theorem gaugeForm_mul {g h : V → Matrix (Fin 2) (Fin 2) ℂ} {p : V}
    (hg : DifferentiableAt ℝ g p) (hh : DifferentiableAt ℝ h p)
    (D : V → V →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) (hu : h p * star (h p) = 1) :
    gaugeForm (fun q => g q * h q) D p = gaugeForm g (gaugeForm h D) p := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [gaugeForm_apply, gaugeForm_apply, gaugeForm_apply, fderiv_fun_mul' hg hh]
  simp only [_root_.add_apply, _root_.smul_apply, star_mul, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_sub, sub_mul, add_mul, mul_assoc]
  rw [← mul_assoc (h p) (star (h p)), hu, one_mul]
  abel

/-- Moving by a phase adds its exact form and keeps diagonal values. -/
theorem gaugeForm_phase {x : V → Fin 2 → ℝ} {p : V} (hx : DifferentiableAt ℝ x p)
    {D : V → V →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ} {y : V →L[ℝ] (Fin 2 → ℝ)}
    (hD : D p = imagDiag.comp y) :
    gaugeForm (fun q => phase (x q)) D p = imagDiag.comp (y - fderiv ℝ x p) := by
  have hu : phase (x p) * star (phase (x p)) = 1 :=
    Matrix.mem_unitaryGroup_iff.1 (phase_mem_unitaryGroup _)
  refine ContinuousLinearMap.ext fun v => ?_
  have hd : HasFDerivAt (fun q => phase (x q)) _ p :=
    (hasFDerivAt_phase (x p)).comp p hx.hasFDerivAt
  rw [gaugeForm_apply, hd.fderiv]
  simp only [hD, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', map_sub,
    _root_.sub_apply, phase_mul_imagDiag, mul_assoc, hu, mul_one]

/-- The moved form of a form with skew-Hermitian values by a unitary frame is skew-Hermitian. -/
theorem star_gaugeForm {g : V → Matrix (Fin 2) (Fin 2) ℂ}
    {D : V → V →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ} {p : V} (hg : DifferentiableAt ℝ g p)
    (hu : ∀ᶠ q in nhds p, g q * star (g q) = 1) (v : V) (hD : star (D p v) = -D p v) :
    star (gaugeForm g D p v) = -gaugeForm g D p v := by
  have h1 : fderiv ℝ (fun q => g q * star (g q)) p v = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq hu]
    simp
  rw [fderiv_fun_mul' hg hg.star, fderiv_star] at h1
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, ContinuousLinearMap.comp_apply] at h1
  change g p * star (fderiv ℝ g p v) + fderiv ℝ g p v * star (g p) = 0 at h1
  simp only [gaugeForm_apply, star_sub, star_mul, star_star, hD, mul_neg, neg_mul, mul_assoc,
    eq_neg_of_add_eq_zero_left h1]
  abel

/-- The horizontal parts of the connections of lines with the integers `n`. -/
def linePart (β : Fin 3 → ℤ) (n : Fin 3 → Fin 2 → ℤ) (z : ℂ) : ℂ →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun j => connectionForm (fun i => n i j) β z

/-- **The configuration** of two lines with the integers `n` and the fibre components `c`, on the
chart. -/
def lineForm (α β : Fin 3 → ℤ) (n : Fin 3 → Fin 2 → ℤ) (c : Fin 2 → ℝ) (p : ℝ × ℂ) :
    ℝ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  imagDiag.comp
    (((ContinuousLinearMap.fst ℝ ℝ ℂ) +
        (connectionForm α β p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight c +
      (linePart β n p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))

variable {α β a b : Fin 3 → ℤ} {n : Fin 3 → Fin 2 → ℤ} {c : Fin 2 → ℝ}

/-- The values of a configuration. -/
theorem lineForm_apply (p v : ℝ × ℂ) :
    lineForm α β n c p v = imagDiag fun j =>
      c j * (v.1 + connectionForm α β p.2 v.2) + connectionForm (fun i => n i j) β p.2 v.2 := by
  simp only [lineForm, linePart, ContinuousLinearMap.comp_apply, _root_.add_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd']
  congr 1
  funext j
  simp [mul_comm]

/-- The values of a configuration are skew-Hermitian. -/
theorem star_lineForm (p v : ℝ × ℂ) :
    star (lineForm α β n c p v) = -lineForm α β n c p v := by
  rw [lineForm_apply, star_imagDiag]

/-- The fibre components of a configuration. -/
theorem lineForm_fibre (p : ℝ × ℂ) : lineForm α β n c p (1, 0) = imagDiag c := by
  rw [lineForm_apply]
  simp

/-- **Affinity in the fibre components.** -/
theorem lineForm_add (d : Fin 2 → ℝ) (p v : ℝ × ℂ) :
    lineForm α β n (c + d) p v =
      lineForm α β n c p v + imagDiag ((v.1 + connectionForm α β p.2 v.2) • d) := by
  simp only [lineForm_apply, ← map_add]
  congr 1
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Shifts.** Changing the frame by whole turns along the fibre. -/
theorem lineForm_shift (k : Fin 2 → ℤ) (p v : ℝ × ℂ) :
    lineForm α β (fun i j => n i j - k j * α i) (c + fun j => (k j : ℝ)) p v =
      lineForm α β n c p v + imagDiag fun j => k j * v.1 := by
  simp only [lineForm_apply, ← map_add]
  congr 1
  funext j
  simp only [Pi.add_apply, connectionForm, sum_apply, Finset.mul_sum, mul_add,
    _root_.smul_apply, smul_eq_mul, add_mul, Int.cast_sub, Int.cast_mul,
    ← Finset.sum_add_distrib, add_assoc]
  rw [add_comm (∑ _, _) (k j * v.1 : ℝ)]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- A configuration is smooth on the chart. -/
theorem contDiffOn_lineForm : ContDiffOn ℝ ∞ (lineForm α β n c) (univ ×ˢ {0, 1}ᶜ) := by
  refine (contDiffOn_clm_apply).2 fun v => ?_
  have h : ∀ γ : Fin 3 → ℤ, ContDiffOn ℝ ∞
      (fun p : ℝ × ℂ => connectionForm γ β p.2 v.2) (univ ×ˢ {0, 1}ᶜ) := fun γ =>
    (ContDiffOn.comp (g := connectionForm γ β) (s := univ ×ˢ {0, 1}ᶜ) (t := {0, 1}ᶜ)
      (fun z hz => by
        simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz
        exact (contDiffAt_connectionForm hz.1 hz.2).contDiffWithinAt)
      contDiff_snd.contDiffOn fun _ hp => hp.2).clm_apply contDiffOn_const
  refine (imagDiag.contDiff.comp_contDiffOn (contDiffOn_pi.2 fun j =>
    (contDiffOn_const.mul (contDiffOn_const.add (h α))).add (h fun i => n i j))).congr
    fun p _ => lineForm_apply p v

/-- The point of the chart with the parameters `(t, u + θ I)` of the `i`-th solid torus. -/
def torusToChart (α β a b : Fin 3 → ℤ) (i : Fin 3) (p : ℝ × ℂ) : ℝ × ℂ :=
  ((α i : ℝ) * p.2.im + (a i : ℝ) * p.1, cusp i (torusCusp β b i p.1 p.2.re p.2.im))

/-- The derivative of the cusp coordinate in the parameters of a solid torus. -/
def torusRate (β b : Fin 3 → ℤ) (i : Fin 3) : ℝ × ℂ →L[ℝ] ℂ :=
  ((β i : ℝ) • (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))).smulRight (1 : ℂ) -
    ((β i : ℝ) • (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) +
      (b i : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight Complex.I

/-- The derivative of the passage from a solid torus to the chart. -/
theorem hasFDerivAt_torusToChart (i : Fin 3) (p : ℝ × ℂ) :
    HasFDerivAt (torusToChart α β a b i)
      (((α i : ℝ) • Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ) +
          (a i : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        ((((torusToChart α β a b i p).2 - puncture i) * cuspSign i) •
          torusRate β b i)) p := by
  refine HasFDerivAt.prodMk (((Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt
    (x := p)).const_smul (α i : ℝ) |>.add ((hasFDerivAt_fst (p := p)).const_smul (a i : ℝ))) ?_
  have he : HasFDerivAt (fun q : ℝ × ℂ => torusCusp β b i q.1 q.2.re q.2.im)
      (torusCusp β b i p.1 p.2.re p.2.im • torusRate β b i) p := by
    have h : HasFDerivAt (fun q : ℝ × ℂ => torusRate β b i q) (torusRate β b i) p :=
      (torusRate β b i).hasFDerivAt
    have e : ∀ q : ℝ × ℂ, torusRate β b i q =
        (((β i : ℝ) * q.2.re : ℝ) : ℂ) -
          (((β i : ℝ) * q.2.im + (b i : ℝ) * q.1 : ℝ) : ℂ) * Complex.I := fun q => by
      simp [torusRate]
    simpa [torusCusp, e] using h.cexp
  have key : ∀ ξ : ℂ, ξ ≠ 0 → HasFDerivAt (cusp i)
      (((cusp i ξ - puncture i) * cuspSign i / ξ) • ContinuousLinearMap.id ℝ ℂ) ξ :=
    fun ξ h0 => by
    fin_cases i
    · refine ((((hasDerivAt_const ξ (4 : ℂ)).div (hasDerivAt_id ξ) h0).hasFDerivAt).restrictScalars
        ℝ).congr_fderiv ?_
      ext v
      simp [cusp, puncture, cuspSign]
      field_simp
    · refine ((((hasDerivAt_id ξ).div_const 4).hasFDerivAt).restrictScalars ℝ).congr_fderiv ?_
      ext v
      simp [cusp, puncture, cuspSign]
      field_simp
    · refine (((((hasDerivAt_id ξ).div_const 4).const_add 1).hasFDerivAt).restrictScalars
        ℝ).congr_fderiv ?_
      ext v
      simp [cusp, puncture, cuspSign]
      field_simp
  refine ((key _ (Complex.exp_ne_zero _)).comp p he).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  have h0 : torusCusp β b i p.1 p.2.re p.2.im ≠ 0 := Complex.exp_ne_zero _
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul]
  simp only [torusToChart]
  field_simp
  simp only [torusCusp]
  ring

/-- **A configuration near a cusp.** In the parameters of a solid torus it is a multiple of `dt`
and the exact form of the phases of the lines. -/
theorem lineForm_torusToChart (hβ : ∀ i, 1 ≤ β i) (i : Fin 3) {p : ℝ × ℂ}
    (hp : Real.exp p.2.re ≤ 1 / 2) :
    (lineForm α β n c (torusToChart α β a b i p)).comp
        (fderiv ℝ (torusToChart α β a b i) p) =
      imagDiag.comp
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight
            (fun j => (c j * (a i * β i - α i * b i) - n i j * b i) / β i) -
          (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight
            fun j => (n i j : ℝ)) := by
  have hβ0 : (β i : ℝ) ≠ 0 := by exact_mod_cast (by linarith [hβ i] : (0 : ℤ) < β i).ne'
  set z := (torusToChart α β a b i p).2 with hz
  have hu : Real.exp p.2.re < 1 := by linarith
  have hn := norm_torusCusp_lt hβ b i p.1 p.2.im le_rfl hu
  obtain ⟨h0, h1⟩ : z ≠ 0 ∧ z ≠ 1 := cusp_ne (ξ := torusCusp β b i p.1 p.2.re p.2.im)
    (Complex.exp_ne_zero _) hn i
  have hr : cuspRadius i z ≤ 1 / 2 := by
    rw [hz, torusToChart, cuspRadius_cusp, norm_torusCusp]
    refine le_trans (Real.exp_le_exp.2 ?_) hp
    have h1' : (1 : ℝ) ≤ β i := by exact_mod_cast hβ i
    have hu0 : p.2.re < 0 := Real.exp_lt_one_iff.1 hu
    nlinarith
  refine ContinuousLinearMap.ext fun v => ?_
  rw [ContinuousLinearMap.comp_apply, (hasFDerivAt_torusToChart i p).fderiv, lineForm_apply]
  simp only [ContinuousLinearMap.prod_apply, _root_.smul_apply, _root_.add_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ← hz, connectionForm_cusp h0 h1 hr]
  congr 1
  funext j
  simp [torusRate]
  field_simp
  ring

end Gauge.SeifertFlow

end
