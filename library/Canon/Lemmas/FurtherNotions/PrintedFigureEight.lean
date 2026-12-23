/-
Dimofte and Garoufalidis's datum of the figure-eight knot and its complex conjugate.
-/
import Canon.Lemmas.Supplements.KnotResurgence.FigureEightConjugates

/-!
# The printed datum of the figure-eight knot

Dimofte and Garoufalidis give the figure-eight knot the matrices `(2 2; 1 1)` and `(1 1; 1 0)` and
the flattening `(0, 1, 0; 1, 0, 0)`.  With these their formula for the leading exponent has the
values `∓ i Vol` at the shapes `e^(± π i / 3)`, modulo `4 π²`, and their series begins
`1 ∓ 11 ħ / (72 √-3)`, with no further constants.

* `AdditionalLemmas.printedPair`: the datum.
* `AdditionalLemmas.isLeadingValue_printedPair`: the leading exponents.
* `AdditionalLemmas.exists_conjugates_printedPair`: the values, listed at the complex conjugate shapes.
-/

noncomputable section

open Complex NeumannZagierDatum NeumannZagierDatum.ConjugateSeries
  NeumannZagierDatum.RegularPairCriticalPoints FurtherNotions.FigureEightSeries

open scoped Real Nat

namespace AdditionalLemmas

/-- The expansions without a further factor are the perturbative series. -/
theorem normalisedSeries_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (D : NeumannZagierDatum ι) :
    D.normalisedSeries 0 = D.perturbativeSeries := by
  have : PowerSeries.rescale (((0 : ℤ) : ℂ) / 24) (PowerSeries.exp ℂ) = 1 := by
    simp [PowerSeries.rescale_zero]
  rw [normalisedSeries, this, one_mul]

/-- The leading coefficient of a multiple of the series at a solution is the factor. -/
theorem constantCoeff_smul_perturbativeSeries {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : NeumannZagierDatum ι) (c x : ℂ) :
    PowerSeries.constantCoeff (c • PowerSeries.rescale x D.perturbativeSeries) = c := by
  rw [← normalisedSeries_zero, Supplements.constantCoeff_smul_expansion]

/-- The datum of the figure-eight knot as printed: `A = (2 2; 1 1)`, `B = (1 1; 1 0)`, `η = (2, 1)`
and the flattening `(0, 1, 0; 1, 0, 0)`, at the shapes `e^(π i / 3)`. -/
def printedPair : NeumannZagierDatum (Fin 2) where
  A := !![2, 2; 1, 1]
  B := !![1, 1; 1, 0]
  ν := ![2, 1]
  z _ := regularShape
  f := ![0, 1]
  f'' := ![0, 0]
  attached := TuraevViro.GluedTetrahedra.FigureEightQuads.attached_dg
  z_ne _ := ⟨exp_ne_zero _, regularShape_ne_one⟩
  equation i := by
    have h3 := regularShape_pow_three
    fin_cases i <;> simp only [Fin.prod_univ_two, one_sub_one_div_regularShape] <;>
      simp [zpow_ofNat]
    · linear_combination (regularShape ^ 3 - 1) * h3
    · linear_combination h3
  flattening := by decide

/-- Its one-loop invariant is `√-3 / 2`. -/
theorem oneLoop_printedPair : printedPair.oneLoop = I * Real.sqrt 3 / 2 := by
  rw [← oneLoop_regularPair]
  have hw : regularShape⁻¹ = 1 - regularShape := by rw [← one_div, one_div_regularShape']
  simp only [oneLoop, printedPair, regularPair, Fin.prod_univ_two, one_sub_one_div_regularShape]
  simp [Matrix.det_fin_two, Matrix.add_apply, Matrix.map_apply, hw]
  linear_combination (regularShape ^ 2 - 1) * regularShape_sq

/-- **The first coefficient of its series** is the printed one. -/
theorem coeff_one_printedPair :
    PowerSeries.coeff 1 printedPair.perturbativeSeries = -(11 / (72 * (I * Real.sqrt 3))) := by
  have hB : (printedPair.B.map (Int.cast : ℤ → ℂ))⁻¹ = !![0, 1; 1, -1] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [printedPair, Matrix.mul_apply, Fin.sum_univ_two]
  have hB' : (regularPair.B.map (Int.cast : ℤ → ℂ))⁻¹ = !![0, -1; 1, 1] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [regularPair, Matrix.mul_apply, Fin.sum_univ_two]
  have hQ : printedPair.quadraticMatrix = regularPair.quadraticMatrix := by
    rw [quadraticMatrix_regularPair, quadraticMatrix, hB]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [printedPair, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]
  have hz (i) : printedPair.z i = regularPair.z i := rfl
  have hP : printedPair.propagator = regularPair.propagator := by simp only [propagator, hQ, hz]
  have hν (i) : printedPair.ν i = ![2, 1] i ∧ regularPair.ν i = ![2, -1] i := ⟨rfl, rfl⟩
  have hf (i) : printedPair.f i = ![0, 1] i ∧ regularPair.f i = 0 := ⟨rfl, by fin_cases i <;> rfl⟩
  have h1 : PowerSeries.coeff 1 printedPair.exponentSeries =
      PowerSeries.coeff 1 regularPair.exponentSeries := by
    refine MvPolynomial.funext fun x => ?_
    simp [Finset.sum_range_succ, exponentSeries, hz, hB, hB', hν, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
  have h2 : PowerSeries.coeff 2 printedPair.exponentSeries =
      PowerSeries.coeff 2 regularPair.exponentSeries + MvPolynomial.C (1 / 8 : ℂ) := by
    refine MvPolynomial.funext fun x => ?_
    simp [Finset.sum_range_succ, exponentSeries, hz, hQ, hf, quadraticMatrix_regularPair,
      Fin.sum_univ_two]
  have hsum (D : NeumannZagierDatum (Fin 2)) : (∑ j ∈ Finset.range (2 * 1 + 1),
      (1 / (j ! : ℚ)) • PowerSeries.coeff (2 * 1) (D.exponentSeries ^ j)) =
      PowerSeries.coeff 2 D.exponentSeries + MvPolynomial.C (1 / 2 : ℂ) *
        (PowerSeries.coeff 1 D.exponentSeries * PowerSeries.coeff 1 D.exponentSeries) := by
    have h0 := constantCoeff_exponentSeries D
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0
    simp [Finset.sum_range_succ, pow_two D.exponentSeries, PowerSeries.coeff_mul,
      Finset.Nat.antidiagonal_succ, h0, Algebra.smul_def]
  have hd : PowerSeries.coeff 1 printedPair.perturbativeSeries =
      PowerSeries.coeff 1 regularPair.perturbativeSeries + 1 / 8 := by
    simp only [perturbativeSeries, PowerSeries.coeff_mk]
    rw [coeff_exp_subst _ (constantCoeff_exponentSeries printedPair),
      coeff_exp_subst _ (constantCoeff_exponentSeries regularPair), hsum, hsum, hP, h1, h2,
      add_right_comm, gaussianAverage_add,
      show MvPolynomial.C (1 / 8 : ℂ) = MvPolynomial.C (1 / 8 : ℂ) * mono 0 0 by simp [mono_eq],
      gaussianAverage_C_mul, moment_0_0, mul_one]
  rw [hd, coeff_one_regularPair]

/-- The flattening of the printed datum moves the leading exponents by `-π² / 2`. -/
theorem isLeadingValue_printedPair_iff (σ : ℂ →+* ℂ) (m : ℤ) (V : ℂ) :
    (printedPair.conjugate σ).IsLeadingValue m V ↔
      (regularPair.conjugate σ).IsLeadingValue (m - 3) V := by
  have hz (j : Fin 2) : (printedPair.conjugate σ).z j = (regularPair.conjugate σ).z j :=
    rfl
  have heq (Z Z'' : Fin 2 → ℂ) :
      (∀ i, ∑ j, (((printedPair.conjugate σ).A i j : ℂ) * Z j +
        ((printedPair.conjugate σ).B i j : ℂ) * Z'' j) =
          π * I * (printedPair.conjugate σ).ν i) ↔
      ∀ i, ∑ j, (((regularPair.conjugate σ).A i j : ℂ) * Z j +
        ((regularPair.conjugate σ).B i j : ℂ) * Z'' j) = π * I * (regularPair.conjugate σ).ν i := by
    simp only [Fin.forall_fin_two, Fin.sum_univ_two]
    simp only [conjugate, printedPair, regularPair, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
    push_cast
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩ <;> linear_combination -h
  refine exists_congr fun Z => exists_congr fun Z'' => ?_
  rw [heq]
  simp only [hz]
  refine and_congr_right fun _ => and_congr_right fun h => ?_
  have h0 := h 0
  have h1 := h 1
  simp only [Fin.sum_univ_two, conjugate, printedPair, regularPair, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
    at h0 h1 ⊢
  push_cast at h0 h1 ⊢
  refine Eq.congr_right ?_
  linear_combination (π * I / 2) * (h0 + h1) + (π : ℂ) ^ 2 / 2 * I_sq

/-- **The leading exponents of the printed datum** are `-i Vol` at the shapes `e^(π i / 3)` and
`i Vol` at their complex conjugates. -/
theorem isLeadingValue_printedPair :
    printedPair.IsLeadingValue 0 (-(I * (Hyperbolic.figureEightVolume 0 : ℂ))) ∧
      (printedPair.conjugate (starRingEnd ℂ)).IsLeadingValue 0
        (I * (Hyperbolic.figureEightVolume 0 : ℂ)) :=
  ⟨(isLeadingValue_printedPair_iff (RingHom.id ℂ) 0 _).2 isLeadingValue_regularPair_two.1,
    (isLeadingValue_printedPair_iff _ 0 _).2 isLeadingValue_regularPair_two.2⟩

/-- They are determined up to multiples of `4 π²`. -/
theorem exists_eq_of_isLeadingValue_printedPair (V : ℂ) :
    (printedPair.IsLeadingValue 0 V →
        ∃ μ : ℤ, V = -(I * (Hyperbolic.figureEightVolume 0 : ℂ)) + 4 * π ^ 2 * μ) ∧
      ((printedPair.conjugate (starRingEnd ℂ)).IsLeadingValue 0 V →
        ∃ μ : ℤ, V = I * (Hyperbolic.figureEightVolume 0 : ℂ) + 4 * π ^ 2 * μ) := by
  obtain ⟨h₁, h₂⟩ := exists_eq_of_isLeadingValue_regularPair (0 - 3) V
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨μ, hμ⟩ := h₁ ((isLeadingValue_printedPair_iff (RingHom.id ℂ) 0 V).1 h)
    exact ⟨μ, by simpa using hμ⟩
  · obtain ⟨μ, hμ⟩ := h₂ ((isLeadingValue_printedPair_iff _ 0 V).1 h)
    exact ⟨μ, by simpa using hμ⟩

/-- **The two conjugates of the printed datum**: the geometric shapes `p = e^(π i / 3)` and their
complex conjugates `q`, with the data `E` at the complex conjugate shapes, the leading exponents `V`
of these, their one-loop invariants and the first two coefficients of their series. -/
theorem exists_conjugates_printedPair :
    ∃ (p q : printedPair.galoisOrbit)
      (E : printedPair.galoisOrbit → NeumannZagierDatum (Fin 2))
      (V : printedPair.galoisOrbit → ℂ), p ≠ q ∧ (∀ r, r = p ∨ r = q) ∧
      (∀ (r : printedPair.galoisOrbit) (σ : ℂ →+* ℂ),
        (∀ t, starRingEnd ℂ ((r : Fin 2 → ℂ) t) = σ (printedPair.z t)) →
          printedPair.conjugate σ = E r) ∧
      (∀ r, (E r).IsLeadingValue 0 (V r) ∧ (E r).oneLoop ≠ 0 ∧
        PowerSeries.coeff 0 (E r).perturbativeSeries = 1) ∧
      ((p : Fin 2 → ℂ) = (fun _ => regularShape) ∧
        V p = I * (Hyperbolic.figureEightVolume 0 : ℂ) ∧ 2 * I * (E p).oneLoop = Real.sqrt 3 ∧
        PowerSeries.coeff 1 (E p).perturbativeSeries = 11 / (72 * (I * Real.sqrt 3))) ∧
      (q : Fin 2 → ℂ) = (fun _ => starRingEnd ℂ regularShape) ∧
        V q = -(I * (Hyperbolic.figureEightVolume 0 : ℂ)) ∧ 2 * I * (E q).oneLoop = -Real.sqrt 3 ∧
        PowerSeries.coeff 1 (E q).perturbativeSeries = -(11 / (72 * (I * Real.sqrt 3))) := by
  classical
  have hz (t : Fin 2) : printedPair.z t = regularShape := rfl
  let p : printedPair.galoisOrbit := ⟨fun _ => regularShape, RingHom.id ℂ, fun t => (hz t).symm⟩
  let q : printedPair.galoisOrbit :=
    ⟨fun _ => starRingEnd ℂ regularShape, starRingEnd ℂ, fun t => by rw [hz]⟩
  have hpq : p ≠ q := fun h => conj_regularShape_ne (congrArg Subtype.val h)
  have hall (r : printedPair.galoisOrbit) : r = p ∨ r = q := by
    obtain ⟨σ, hσ⟩ := r.2
    rcases map_regularShape σ with h | h
    · exact Or.inl (Subtype.ext (funext fun t => (hσ t).trans ((congrArg σ (hz t)).trans h)))
    · exact Or.inr (Subtype.ext (funext fun t => (hσ t).trans ((congrArg σ (hz t)).trans h)))
  let E (r : printedPair.galoisOrbit) : NeumannZagierDatum (Fin 2) :=
    if r = p then printedPair.conjugate (starRingEnd ℂ) else printedPair
  let V (r : printedPair.galoisOrbit) : ℂ := if r = p then
    I * (Hyperbolic.figureEightVolume 0 : ℂ) else -(I * (Hyperbolic.figureEightVolume 0 : ℂ))
  have hEp : E p = printedPair.conjugate (starRingEnd ℂ) := if_pos rfl
  have hEq : E q = printedPair := if_neg hpq.symm
  have hVp : V p = I * (Hyperbolic.figureEightVolume 0 : ℂ) := if_pos rfl
  have hVq : V q = -(I * (Hyperbolic.figureEightVolume 0 : ℂ)) := if_neg hpq.symm
  have hconj : starRingEnd ℂ (I * (Real.sqrt 3 : ℂ)) = -(I * Real.sqrt 3) := by simp
  have hτp : (E p).oneLoop = -(I * Real.sqrt 3 / 2) := by
    rw [hEp, oneLoop_conjugate, oneLoop_printedPair, map_div₀, hconj,
      map_ofNat, neg_div]
  have hτq : (E q).oneLoop = I * Real.sqrt 3 / 2 := by
    rw [hEq, oneLoop_printedPair]
  have h₀ (D : NeumannZagierDatum (Fin 2)) : PowerSeries.coeff 0 D.perturbativeSeries = 1 := by
    simpa only [normalisedSeries_zero] using (coeff_normalisedSeries D 0).1
  refine ⟨p, q, E, V, hpq, hall, fun r σ hσ => ?_, fun r => ?_, ⟨rfl, hVp, ?_, ?_⟩, rfl, hVq, ?_,
    ?_⟩
  · rcases hall r with rfl | rfl
    · rw [hEp]
      exact conjugate_congr _ fun t => (hσ t).symm.trans (congrArg _ (hz t).symm)
    · rw [hEq]
      exact conjugate_congr _ (σ' := RingHom.id ℂ) fun t =>
        (hσ t).symm.trans ((Complex.conj_conj _).trans (hz t).symm)
  · rcases hall r with rfl | rfl
    · exact ⟨by rw [hEp, hVp]; exact isLeadingValue_printedPair.2, by rw [hτp]; simp, h₀ _⟩
    · exact ⟨by rw [hEq, hVq]; exact isLeadingValue_printedPair.1, by rw [hτq]; simp, h₀ _⟩
  · rw [hτp]
    linear_combination -(Real.sqrt 3 : ℂ) * I_sq
  · rw [hEp, coeff_perturbativeSeries_conjugate,
      coeff_one_printedPair, map_neg, map_div₀, map_mul, hconj,
      map_ofNat, map_ofNat]
    ring
  · rw [hτq]
    linear_combination (Real.sqrt 3 : ℂ) * I_sq
  · rw [hEq, coeff_one_printedPair]

end AdditionalLemmas

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
