/-
A two-parameter family of hyperbolic surfaces of genus two.
-/
import Canon.Lemmas.FurtherNotions.HexagonFamily.Marking

/-!
# A plane of right-angled hexagons

The right-angled hexagons in which the distances of a side from two others are free form a family
with two parameters, and the surface groups in their reflection groups are points of Teichmüller
space that depend smoothly on the parameters.  Either parameter is read off the squared trace of an
element of the surface group.

## Main definitions and results

* `FurtherNotions.HexagonFamily.family`: the markings.
* `FurtherNotions.HexagonFamily.isTeichmullerPoint_family`: they are points of Teichmüller space.
* `FurtherNotions.HexagonFamily.contDiff_family`: their matrices are smooth in the parameters.
* `FurtherNotions.HexagonFamily.trace_family`: the two squared traces.
-/

open FlatConnection QuantumRep.SUn
open QuantumRep.SUn.Hexagon (centrePoint genWord)
open scoped ContDiff MatrixGroups

noncomputable section

namespace FurtherNotions.HexagonFamily

/-- The lines of a hexagon whose sides `0` and `2`, and `0` and `4`, have distances with the
hyperbolic cosines `p` and `p'` and sines `q` and `q'`; the line `3` comes with its norm `m`. -/
def coeff (p q p' q' m : ℝ) : Fin 6 → ℝ × ℝ × ℝ
  | 0 => (-1, 0, 0)
  | 1 => (0, 1, 1)
  | 2 => (p, -q, q)
  | 3 => (4209 / 520 * q * q' / m, (q * p' - 65 / 4 * p * q') / m, (q * p' - 4 / 65 * p * q') / m)
  | 4 => (p', -(65 / 4) * q', 4 / 65 * q')
  | 5 => (0, -(65 / 4), -(4 / 65))

/-- The lines bound a right-angled hexagon. -/
theorem isHexagon_coeff {p q p' q' m : ℝ} (hp : p * p = q * q + 1) (hp' : p' * p' = q' * q' + 1)
    (hpq : 4 * p ≤ 5 * q) (hpq' : 4 * p' ≤ 5 * q') (hp0 : 0 < p) (hp0' : 0 < p') (hm : 0 < m)
    (hmm : m * m = (4241 / 520 * q * q' - p * p') * (4241 / 520 * q * q' - p * p') - 1) :
    IsHexagon (coeff p q p' q' m) centrePoint := by
  have hq : 4 / 3 ≤ q := by nlinarith
  have hq' : 4 / 3 ≤ q' := by nlinarith
  have hqp : q ≤ p := by nlinarith
  have hqp' : q' ≤ p' := by nlinarith
  have hx : q * p' ≤ p * (5 / 4 * q') := mul_le_mul hqp (by linarith) hp0'.le hp0.le
  have hy : q' * p ≤ p' * (5 / 4 * q) := mul_le_mul hqp' (by linarith) hp0.le hp0'.le
  have hz : q * q' ≤ q * p' := mul_le_mul_of_nonneg_left hqp' (by linarith)
  have hw : 0 < p * q' := mul_pos hp0 (by linarith)
  have hN : 4209 / 520 * q * q' * (4209 / 520 * q * q') +
      (q * p' - 65 / 4 * p * q') * (q * p' - 4 / 65 * p * q') = m * m := by
    linear_combination -(p' * p' - q' * q') * hp - hp' - hmm
  refine ⟨fun i => ?_, fun i => ?_, fun i j hne hadj => ?_, fun i => ?_⟩
  · match i with
    | 0 => norm_num [kappa, coeff]
    | 1 => norm_num [kappa, coeff]
    | 2 => simp only [kappa, coeff]; linear_combination hp
    | 3 =>
      refine Eq.trans ?_ ((congrArg (· / (m * m)) hN).trans (div_self (mul_pos hm hm).ne'))
      simp only [kappa, coeff]
      ring
    | 4 => simp only [kappa, coeff]; linear_combination hp'
    | 5 => norm_num [kappa, coeff]
  · match i with
    | 0 => show kappa (coeff p q p' q' m 1) (coeff p q p' q' m 0) = 0; norm_num [kappa, coeff]
    | 1 => show kappa (coeff p q p' q' m 2) (coeff p q p' q' m 1) = 0; norm_num [kappa, coeff]
    | 2 =>
      show kappa (coeff p q p' q' m 3) (coeff p q p' q' m 2) = 0
      simp only [kappa, coeff]
      ring
    | 3 =>
      show kappa (coeff p q p' q' m 4) (coeff p q p' q' m 3) = 0
      simp only [kappa, coeff]
      ring
    | 4 =>
      show kappa (coeff p q p' q' m 5) (coeff p q p' q' m 4) = 0
      simp only [kappa, coeff]
      ring
    | 5 => show kappa (coeff p q p' q' m 0) (coeff p q p' q' m 5) = 0; norm_num [kappa, coeff]
  · have hdiv : ∀ a : ℝ, 0 ≤ a → m * m ≤ a * a → -(a / m) ≤ -1 := fun a ha h =>
      neg_le_neg ((one_le_div hm).2 ((mul_self_le_mul_self_iff hm.le ha).2 h))
    have h02 : kappa (coeff p q p' q' m 0) (coeff p q p' q' m 2) ≤ -1 := by
      simp only [kappa, coeff]
      linarith
    have h03 : kappa (coeff p q p' q' m 0) (coeff p q p' q' m 3) ≤ -1 := by
      have h : (q * p' - 65 / 4 * p * q') * (q * p' - 4 / 65 * p * q') ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      refine le_trans (le_of_eq ?_) (hdiv (4209 / 520 * q * q') (by positivity) (by linarith))
      simp only [kappa, coeff]
      ring
    have h04 : kappa (coeff p q p' q' m 0) (coeff p q p' q' m 4) ≤ -1 := by
      simp only [kappa, coeff]
      linarith
    have h13 : kappa (coeff p q p' q' m 1) (coeff p q p' q' m 3) ≤ -1 := by
      have h : m * m + 4209 / 520 * q' * (4209 / 520 * q') =
          (4241 / 520 * (p * q') - q * p') * (4241 / 520 * (p * q') - q * p') := by
        linear_combination hmm - (4241 / 520 * (4241 / 520) * q' * q' - p' * p') * hp + hp'
      refine le_trans (le_of_eq ?_) (hdiv (4241 / 520 * (p * q') - q * p') (by linarith)
        (h ▸ le_add_of_nonneg_right (mul_self_nonneg _)))
      simp only [kappa, coeff]
      ring
    have h14 : kappa (coeff p q p' q' m 1) (coeff p q p' q' m 4) ≤ -1 := by
      simp only [kappa, coeff]
      linarith
    have h15 : kappa (coeff p q p' q' m 1) (coeff p q p' q' m 5) ≤ -1 := by
      norm_num [kappa, coeff]
    have h24 : kappa (coeff p q p' q' m 2) (coeff p q p' q' m 4) ≤ -1 := by
      simp only [kappa, coeff]
      nlinarith
    have h25 : kappa (coeff p q p' q' m 2) (coeff p q p' q' m 5) ≤ -1 := by
      simp only [kappa, coeff]
      linarith
    have h35 : kappa (coeff p q p' q' m 3) (coeff p q p' q' m 5) ≤ -1 := by
      have h : m * m + 4209 / 520 * q * (4209 / 520 * q) =
          (4241 / 520 * (q * p') - p * q') * (4241 / 520 * (q * p') - p * q') := by
        linear_combination hmm - (4241 / 520 * (4241 / 520) * q * q - p * p) * hp' + hp
      refine le_trans (le_of_eq ?_) (hdiv (4241 / 520 * (q * p') - p * q') (by linarith)
        (h ▸ le_add_of_nonneg_right (mul_self_nonneg _)))
      simp only [kappa, coeff]
      ring
    have hsymm : ∀ x y, kappa x y = kappa y x := fun x y => by simp only [kappa]; ring
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hne
      | exact absurd (by decide) hadj
      | assumption
      | (rw [hsymm]; assumption)
  · have hre : centrePoint.re = 1 := by simp [centrePoint, UpperHalfPlane.re]
    have him : centrePoint.im = 5 := by simp [centrePoint, UpperHalfPlane.im]
    simp only [side, hre, him]
    match i with
    | 0 => norm_num [coeff]
    | 1 => norm_num [coeff]
    | 2 => simp only [coeff]; linarith
    | 3 =>
      have h := div_pos (show 0 < 26 * (q * p' - 4 / 65 * p * q') - 4209 / 260 * (q * q') -
        (q * p' - 65 / 4 * p * q') by linarith) hm
      refine h.trans_eq ?_
      simp only [coeff]
      ring
    | 4 => simp only [coeff]; linarith
    | 5 => norm_num [coeff]

/-- The hyperbolic cosine of a distance, in terms of the parameter. -/
def ch (s : ℝ) : ℝ := √(25 / 9 + s ^ 2)

/-- The hyperbolic sine of a distance, in terms of the parameter. -/
def sh (s : ℝ) : ℝ := √(16 / 9 + s ^ 2)

/-- The norm of the third line, in terms of the parameters. -/
def lineNorm (x : ℝ × ℝ) : ℝ :=
  √((4241 / 520 * sh x.1 * sh x.2 - ch x.1 * ch x.2) ^ 2 - 1)

/-- The square of the hyperbolic cosine. -/
theorem ch_mul_self (s : ℝ) : ch s * ch s = 25 / 9 + s ^ 2 :=
  Real.mul_self_sqrt (by positivity)

/-- The square of the hyperbolic sine. -/
theorem sh_mul_self (s : ℝ) : sh s * sh s = 16 / 9 + s ^ 2 :=
  Real.mul_self_sqrt (by positivity)

/-- Bounds for the hyperbolic functions. -/
theorem ch_sh_bounds (s : ℝ) : 4 / 3 ≤ sh s ∧ 0 < ch s ∧ 4 * ch s ≤ 5 * sh s := by
  have h1 : 0 < sh s := Real.sqrt_pos.2 (by positivity)
  have h2 : 0 < ch s := Real.sqrt_pos.2 (by positivity)
  have h3 := ch_mul_self s
  have h4 := sh_mul_self s
  refine ⟨?_, h2, ?_⟩
  · nlinarith [sq_nonneg s]
  · nlinarith [sq_nonneg s]

/-- The line has positive norm. -/
theorem lineNorm_arg_pos (x : ℝ × ℝ) :
    0 < (4241 / 520 * sh x.1 * sh x.2 - ch x.1 * ch x.2) ^ 2 - 1 := by
  obtain ⟨h1, h2, h3⟩ := ch_sh_bounds x.1
  obtain ⟨h4, h5, h6⟩ := ch_sh_bounds x.2
  have h7 : ch x.1 * ch x.2 ≤ 5 / 4 * sh x.1 * (5 / 4 * sh x.2) :=
    mul_le_mul (by linarith) (by linarith) h5.le (by linarith)
  have h8 : 4 / 3 * (4 / 3) ≤ sh x.1 * sh x.2 := mul_le_mul h1 h4 (by norm_num) (by linarith)
  nlinarith

/-- The hexagons of the family. -/
theorem isHexagon (x : ℝ × ℝ) :
    IsHexagon (coeff (ch x.1) (sh x.1) (ch x.2) (sh x.2) (lineNorm x)) centrePoint :=
  isHexagon_coeff (by rw [ch_mul_self, sh_mul_self]; ring) (by rw [ch_mul_self, sh_mul_self]; ring)
    (ch_sh_bounds _).2.2 (ch_sh_bounds _).2.2 (ch_sh_bounds _).2.1 (ch_sh_bounds _).2.1
    (Real.sqrt_pos.2 (lineNorm_arg_pos x))
    (by rw [lineNorm, Real.mul_self_sqrt (lineNorm_arg_pos x).le, pow_two])

/-- The markings by the surface groups in the reflection groups of the hexagons. -/
def family (x : ℝ × ℝ) : SurfaceGroupExtension 2 →* SL(2, ℝ) :=
  (isHexagon x).marking

/-- The marking with both parameters zero is that of the hexagon with rational coefficients. -/
theorem family_zero : family 0 = Hexagon.extensionRep := by
  have h1 : ch 0 = 5 / 3 := by
    rw [ch, show (25 / 9 + 0 ^ 2 : ℝ) = (5 / 3) * (5 / 3) by norm_num]
    exact Real.sqrt_mul_self (by norm_num)
  have h2 : sh 0 = 4 / 3 := by
    rw [sh, show (16 / 9 + 0 ^ 2 : ℝ) = (4 / 3) * (4 / 3) by norm_num]
    exact Real.sqrt_mul_self (by norm_num)
  have h3 : lineNorm 0 = 6832 / 585 := by
    rw [lineNorm, Prod.fst_zero, Prod.snd_zero, h1, h2, show ((4241 / 520 * (4 / 3) * (4 / 3) -
      5 / 3 * (5 / 3)) ^ 2 - 1 : ℝ) = 6832 / 585 * (6832 / 585) by norm_num]
    exact Real.sqrt_mul_self (by norm_num)
  have h4 : ∀ i, (isHexagon 0).refl i = Hexagon.refl i := fun i => by
    refine Units.ext ?_
    rw [Hexagon.coe_refl]
    change reflMatrix (coeff (ch 0) (sh 0) (ch 0) (sh 0) (lineNorm 0) i) = _
    rw [h1, h2, h3]
    fin_cases i <;> norm_num [reflMatrix, coeff, Hexagon.coeff]
  have h5 : ∀ y, (isHexagon 0).genMatrix y = Hexagon.genMatrix y := fun y =>
    Matrix.SpecialLinearGroup.toGL_injective (by
      rw [IsHexagon.toGL_genMatrix, Hexagon.toGL_genMatrix, funext h4])
  refine PresentedGroup.ext fun o => ?_
  rcases o with _ | y
  · exact (isHexagon 0).marking_centre.trans Hexagon.extensionRep_centre.symm
  · exact ((isHexagon 0).markedGenerator_marking y).trans
      ((h5 y).trans (Hexagon.extensionRep_of y).symm)

/-- The coefficients of the lines are smooth in the parameters. -/
theorem contDiff_coeff (i : Fin 6) : ContDiff ℝ ∞ fun x : ℝ × ℝ =>
    coeff (ch x.1) (sh x.1) (ch x.2) (sh x.2) (lineNorm x) i := by
  have hch : ContDiff ℝ ∞ ch :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt fun s => (by positivity : 25 / 9 + s ^ 2 ≠ 0)
  have hsh : ContDiff ℝ ∞ sh :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt fun s => (by positivity : 16 / 9 + s ^ 2 ≠ 0)
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ => ch x.1 := hch.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ => sh x.1 := hsh.comp contDiff_fst
  have h3 : ContDiff ℝ ∞ fun x : ℝ × ℝ => ch x.2 := hch.comp contDiff_snd
  have h4 : ContDiff ℝ ∞ fun x : ℝ × ℝ => sh x.2 := hsh.comp contDiff_snd
  have h5 : ContDiff ℝ ∞ lineNorm :=
    (((((contDiff_const.mul h2).mul h4).sub (h1.mul h3)).pow 2).sub contDiff_const).sqrt
      fun x => (lineNorm_arg_pos x).ne'
  have h6 : ∀ x, lineNorm x ≠ 0 := fun x => (Real.sqrt_pos.2 (lineNorm_arg_pos x)).ne'
  match i with
  | 0 => exact contDiff_const
  | 1 => exact contDiff_const
  | 2 => exact h1.prodMk (h2.neg.prodMk h2)
  | 3 =>
    exact (((contDiff_const.mul h2).mul h4).div h5 h6).prodMk
      ((((h2.mul h3).sub ((contDiff_const.mul h1).mul h4)).div h5 h6).prodMk
        (((h2.mul h3).sub ((contDiff_const.mul h1).mul h4)).div h5 h6))
  | 4 => exact h3.prodMk ((contDiff_const.mul h4).prodMk (contDiff_const.mul h4))
  | 5 => exact contDiff_const

/-- The markings of the family are points of Teichmüller space. -/
theorem isTeichmullerPoint_family (x : ℝ × ℝ) : IsTeichmullerPoint (family x) :=
  isTeichmullerPoint_marking (fun i => (contDiff_coeff i).continuous) isHexagon (x₀ := 0)
    (show IsTeichmullerPoint (family 0) by
      rw [family_zero]
      exact ⟨Hexagon.extensionRep_centre, Hexagon.extensionRep_comap_center,
        Hexagon.discreteTopology_range_extensionRep,
        (mul_pos two_pos Real.pi_pos).trans Hexagon.extensionArea_bounds.1⟩) x

/-- The matrices of the generators are smooth in the parameters. -/
theorem contDiff_family (y : Fin 2 × Fin 2) (i j : Fin 2) :
    ContDiff ℝ ∞ fun x => (markedGenerator (family x) y).1 i j := by
  have key : ∀ (L : List (Fin 6)) (i j : Fin 2), ContDiff ℝ ∞ fun x : ℝ × ℝ => (L.map fun l =>
      reflMatrix (coeff (ch x.1) (sh x.1) (ch x.2) (sh x.2) (lineNorm x) l)).prod i j := by
    intro L
    induction L with
    | nil => exact fun i j => contDiff_const
    | cons l L ih =>
      intro i j
      simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, Fin.sum_univ_two]
      have hl := contDiff_coeff l
      have h : ∀ i j, ContDiff ℝ ∞ fun x : ℝ × ℝ =>
          reflMatrix (coeff (ch x.1) (sh x.1) (ch x.2) (sh x.2) (lineNorm x) l) i j := fun i j => by
        fin_cases i <;> fin_cases j
        exacts [hl.fst, hl.snd.fst, hl.snd.snd, hl.fst.neg]
      exact ((h i 0).mul (ih 0 j)).add ((h i 1).mul (ih 1 j))
  simp only [family, IsHexagon.markedGenerator_marking]
  exact key (genWord y) i j

/-- One parameter is read off the trace of a generator, the other off that of a product. -/
theorem trace_family (x : ℝ × ℝ) :
    (markedGenerator (family x) (1, 1)).1.trace ^ 2 = 4 * (25 / 9 + x.2 ^ 2) ∧
      (markedGenerator (family x) (1, 1) * markedGenerator (family x) (0, 1) *
        markedGenerator (family x) (0, 0)).1.trace ^ 2 = 4 * (25 / 9 + x.1 ^ 2) := by
  have H := isHexagon x
  set v := coeff (ch x.1) (sh x.1) (ch x.2) (sh x.2) (lineNorm x) with hv
  have s : ∀ i M, reflMatrix (v i) * (reflMatrix (v i) * M) = M := fun i M => by
    rw [← mul_assoc, H.reflMatrix_mul_self, one_mul]
  have a : ∀ M, reflMatrix (v 3) * (reflMatrix (v 2) * M) =
      -(reflMatrix (v 2) * (reflMatrix (v 3) * M)) := fun M => by
    have h : reflMatrix (v 3) * reflMatrix (v 2) = -(reflMatrix (v 2) * reflMatrix (v 3)) :=
      H.reflMatrix_mul_succ 2
    rw [← mul_assoc, h, neg_mul, mul_assoc]
  have e1 : (H.genMatrix (1, 1)).1 =
      reflMatrix (v 2) * (reflMatrix (v 0) * (reflMatrix (v 4) * reflMatrix (v 2))) := by
    simp [IsHexagon.genMatrix, genWord]
  have e2 : (H.genMatrix (1, 1) * H.genMatrix (0, 1) * H.genMatrix (0, 0)).1 =
      -(reflMatrix (v 2) * reflMatrix (v 0)) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    simp [IsHexagon.genMatrix, genWord, mul_assoc, s, a, H.reflMatrix_mul_self]
  simp only [family, IsHexagon.markedGenerator_marking]
  constructor
  · rw [e1, Matrix.trace_mul_comm, mul_assoc, mul_assoc, H.reflMatrix_mul_self, mul_one,
      trace_reflMatrix_mul, ← ch_mul_self, hv]
    simp only [kappa, coeff]
    ring
  · rw [e2, Matrix.trace_neg, trace_reflMatrix_mul, ← ch_mul_self, hv]
    simp only [kappa, coeff]
    ring

end FurtherNotions.HexagonFamily

end
