/-
The critical points of the regular pair of the figure-eight knot.
-/
import Canon.KnotResurgence.CriticalPoint
import Canon.Lemmas.KnotResurgence.ConjugateSeries
import Canon.Lemmas.KnotResurgence.VolumeData
import Canon.Lemmas.StateIntegral.Volume

/-!
# The critical points of the regular pair

* `criticalShapes_regularPair`: their shapes are the two conjugate pairs `e^(± π i / 3)`.
* `nondegenerateCriticalPoints_regularPair`: both have non-zero torsion.
* `oneLoop_regularPair`, `oneLoop_regularPair_conj`: twice the torsion is `± √-3`.
* `not_isComplexVolume_regularPair`: `i Vol` is not a complex volume of the pair.
* `map_regularShape`: an embedding fixes or conjugates the shape.
-/

noncomputable section

open Complex Finset

open scoped Real

namespace NeumannZagierDatum.RegularPairCriticalPoints

open ConjugateSeries

/-- The conjugate of the regular shape is not the shape. -/
theorem conj_regularShape_ne :
    (fun _ : Fin 2 => regularShape) ≠ fun _ => starRingEnd ℂ regularShape := fun h => by
  have := congrArg Complex.im (congrFun h 0)
  rw [conj_im, im_regularShape] at this
  linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)]

/-- The two roots of `x ^ 2 = x - 1` sum to one. -/
theorem conj_regularShape_eq : starRingEnd ℂ regularShape = 1 - regularShape := by
  rw [← one_div_regularShape', conj_regularShape, one_div_regularShape]

/-- An embedding fixes the regular shape or conjugates it. -/
theorem map_regularShape (σ : ℂ →+* ℂ) :
    σ regularShape = regularShape ∨ σ regularShape = starRingEnd ℂ regularShape := by
  obtain ⟨j, hj, -⟩ := existsUnique_embedding σ
  fin_cases j
  · exact Or.inl (by simpa [regularPair, embeddings] using (hj 0).symm)
  · exact Or.inr (by simpa [regularPair, embeddings] using (hj 0).symm)

/-- The logarithms of the two pairs are stationary. -/
theorem mem_criticalShapes_regularPair :
    (fun _ => regularShape) ∈ regularPair.criticalShapes ∧
      (fun _ => starRingEnd ℂ regularShape) ∈ regularPair.criticalShapes := by
  simp only [mem_criticalShapes_iff]
  refine ⟨⟨regularPair.z_ne, fun _ => π * I / 3, fun _ => π * I / 3, fun j => ⟨rfl, ?_⟩,
    fun i => ?_⟩,
    ⟨(regularPair.conjugate (starRingEnd ℂ)).z_ne,
      ![-π * I / 3, -π * I / 3 + 2 * π * I], fun _ => -π * I / 3, fun j => ⟨?_, ?_⟩,
      fun i => ?_⟩⟩
  · exact one_sub_one_div_regularShape.symm
  · fin_cases i <;> simp [regularPair, Fin.sum_univ_two] <;> ring
  · rw [conj_regularShape]
    fin_cases j
    · simp
    · simp [exp_add, exp_two_pi_mul_I]
  · rw [one_sub_one_div_conj_regularShape, conj_regularShape]
  · fin_cases i <;> simp [regularPair, Fin.sum_univ_two] <;> ring

/-- **The shapes of the critical points of the regular pair** are the two conjugate pairs. -/
theorem criticalShapes_regularPair :
    regularPair.criticalShapes =
      {fun _ => regularShape, fun _ => starRingEnd ℂ regularShape} := by
  refine Set.ext fun z => ⟨fun hmem => ?_, ?_⟩
  · have hz := (regularPair.mem_criticalShapes_iff.1 hmem).1
    have h0 := regularPair.equation_of_mem_criticalShapes hmem 0
    have h1 := regularPair.equation_of_mem_criticalShapes hmem 1
    simp [regularPair, Fin.prod_univ_two, zpow_ofNat] at h0 h1
    have hz0 := (hz 0).1
    have hz1 := (hz 1).1
    have hm0 : z 0 - 1 ≠ 0 := sub_ne_zero.mpr (hz 0).2
    field_simp at h1
    have hu : z 1 * (z 0 - 1) = -1 := by linear_combination h1
    have hu' : z 0 * (z 0 - 1) * (z 1 * (z 1 - 1)) = 1 := by
      refine Eq.trans ?_ h0
      field_simp
    have hq : z 0 ^ 2 - z 0 + 1 = 0 := by
      linear_combination (z 0 - 1) * hu' + (-(z 0) * (z 0 - 1) * (z 1 - 1) + z 0) * hu
    have hz' : z 1 = z 0 := by
      linear_combination (-(z 0)) * hu + (z 1) * hq
    have hroot : z 0 = regularShape ∨ z 0 = starRingEnd ℂ regularShape := by
      rw [conj_regularShape_eq]
      rcases mul_eq_zero.mp (show (z 0 - regularShape) * (z 0 - (1 - regularShape)) = 0 by
        linear_combination hq - regularShape_sq) with h | h
      exacts [Or.inl (sub_eq_zero.mp h), Or.inr (sub_eq_zero.mp h)]
    rcases hroot with h | h
    · exact Or.inl (funext fun j => by fin_cases j <;> simp [h, hz'])
    · exact Or.inr (funext fun j => by fin_cases j <;> simp [h, hz'])
  · rintro (rfl | rfl)
    exacts [mem_criticalShapes_regularPair.1, mem_criticalShapes_regularPair.2]

/-- The torsion of the regular pair is `√-3 / 2`. -/
theorem oneLoop_regularPair : regularPair.oneLoop = I * Real.sqrt 3 / 2 := by
  have hI : I * (Real.sqrt 3 : ℂ) = 2 * regularShape - 1 := by
    apply Complex.ext
    · have : regularShape.re = 1 / 2 := by
        rw [regularShape_eq, exp_ofReal_mul_I_re, Real.cos_pi_div_three]
      simp [this]
    · simp [im_regularShape]; ring
  rw [hI]
  simp only [oneLoop, regularPair, Fin.prod_univ_two, one_sub_one_div_regularShape]
  rw [show regularShape⁻¹ = 1 - regularShape by
    rw [← one_div]; exact one_div_regularShape']
  simp [Matrix.det_fin_two, Matrix.add_apply, Matrix.map_apply]
  linear_combination (-regularShape ^ 2 - regularShape + 1) * regularShape_sq

/-- The torsion of the conjugate pair is `-√-3 / 2`. -/
theorem oneLoop_regularPair_conj :
    (regularPair.conjugate (starRingEnd ℂ)).oneLoop = -(I * Real.sqrt 3 / 2) := by
  rw [oneLoop_conjugate, oneLoop_regularPair]
  simp [map_div₀, map_ofNat]
  ring

/-- **Both critical points of the regular pair are non-degenerate.** -/
theorem nondegenerateCriticalPoints_regularPair :
    regularPair.nondegenerateCriticalPoints =
      {fun _ => regularShape, fun _ => starRingEnd ℂ regularShape} := by
  rw [← criticalShapes_regularPair]
  refine Set.Subset.antisymm (fun z hz => hz.1) fun z hz => ⟨hz, fun h h0 => ?_⟩
  rw [criticalShapes_regularPair] at hz
  rcases hz with rfl | rfl
  · rw [show regularPair.atCriticalPoint h = regularPair from rfl, oneLoop_regularPair] at h0
    simp at h0
  · rw [show regularPair.atCriticalPoint h = regularPair.conjugate (starRingEnd ℂ) from rfl,
      oneLoop_regularPair_conj] at h0
    simp at h0

/-- The complex volumes of the two pairs are `-i Vol` and `i Vol`. -/
theorem isComplexVolume_regularPair_two :
    regularPair.IsComplexVolume (-(I * (Hyperbolic.figureEightVolume 0 : ℂ))) ∧
      (regularPair.conjugate (starRingEnd ℂ)).IsComplexVolume
        (I * (Hyperbolic.figureEightVolume 0 : ℂ)) :=
  ⟨isComplexVolume_volumes 0, isComplexVolume_volumes 1⟩

/-- With one shift `-π² / 2` the leading exponents of the two pairs are `∓ i Vol`. -/
theorem isLeadingValue_regularPair_two :
    regularPair.IsLeadingValue (-3) (-(I * (Hyperbolic.figureEightVolume 0 : ℂ))) ∧
      (regularPair.conjugate (starRingEnd ℂ)).IsLeadingValue (-3)
        (I * (Hyperbolic.figureEightVolume 0 : ℂ)) :=
  ⟨isLeadingValue_volumes 0, isLeadingValue_volumes 1⟩

/-- Every leading exponent of the pairs is `∓ i Vol` up to the shift and `4 π²`: the critical
values are exact up to the translations by powers of `q̃`. -/
theorem exists_eq_of_isLeadingValue_regularPair (m : ℤ) (V : ℂ) :
    (regularPair.IsLeadingValue m V → ∃ μ : ℤ,
        V = ((m + 3 : ℤ) : ℂ) * (π ^ 2 / 6 : ℝ) - I * (Hyperbolic.figureEightVolume 0 : ℂ) +
          4 * π ^ 2 * μ) ∧
      ((regularPair.conjugate (starRingEnd ℂ)).IsLeadingValue m V → ∃ μ : ℤ,
        V = ((m + 3 : ℤ) : ℂ) * (π ^ 2 / 6 : ℝ) + I * (Hyperbolic.figureEightVolume 0 : ℂ) +
          4 * π ^ 2 * μ) := by
  constructor
  · rintro ⟨Z, Z'', hexp, heq, rfl⟩
    have hz : ∀ j, regularPair.z j = regularShape := fun _ => rfl
    choose a ha using fun j => exp_eq_exp_iff_exists_int.1 ((hexp j).1.trans (hz j))
    choose b hb using fun j => exp_eq_exp_iff_exists_int.1
      ((hexp j).2.trans (by rw [hz, one_sub_one_div_regularShape]; rfl))
    have e0 := congrArg Complex.im (heq 0)
    have e1 := congrArg Complex.im (heq 1)
    simp [regularPair, Fin.sum_univ_two, ha, hb] at e0 e1
    have hπ := Real.pi_pos
    have h0 : b 0 = -(a 0 + a 1) := by
      have : (b 0 : ℝ) = -((a 0 : ℝ) + a 1) :=
        mul_left_cancel₀ hπ.ne' (by linear_combination (-(1 : ℝ) / 2) * e1)
      exact_mod_cast this
    have h1 : b 1 = -(a 0 + a 1) := by
      have : (b 0 : ℝ) + b 1 = -2 * ((a 0 : ℝ) + a 1) :=
        mul_left_cancel₀ hπ.ne' (by linear_combination ((1 : ℝ) / 2) * e0)
      have h2 : b 0 + b 1 = -2 * (a 0 + a 1) := by exact_mod_cast this
      omega
    obtain ⟨t, ht⟩ := Int.even_mul_succ_self (a 0 + a 1)
    refine ⟨t, ?_⟩
    have htc : ((a 0 : ℂ) + a 1) * ((a 0 : ℂ) + a 1 + 1) = t + t := by exact_mod_cast ht
    simp only [hz, ha, hb, h0, h1, one_sub_one_div_regularShape, log_regularShape,
      dilog_one_div_regularShape, Fin.sum_univ_two]
    simp [regularPair]
    linear_combination (-(π : ℂ) ^ 2 * ((4 : ℂ) / 9 + 4 * ((a 0 : ℂ) + a 1) / 3 +
      2 * ((a 0 : ℂ) + a 1) / 3 + 2 * ((a 0 : ℂ) + a 1) ^ 2)) * I_sq + 2 * (π : ℂ) ^ 2 * htc
  · rintro ⟨Z, Z'', hexp, heq, rfl⟩
    have hz : ∀ j, (regularPair.conjugate (starRingEnd ℂ)).z j = starRingEnd ℂ regularShape :=
      fun _ => rfl
    choose a ha using fun j => exp_eq_exp_iff_exists_int.1
      (show exp (Z j) = exp (-π * I / 3) by rw [(hexp j).1, hz, conj_regularShape])
    choose b hb using fun j => exp_eq_exp_iff_exists_int.1
      (show exp (Z'' j) = exp (-π * I / 3) by
        rw [(hexp j).2, hz, one_sub_one_div_conj_regularShape, conj_regularShape])
    have e0 := congrArg Complex.im (heq 0)
    have e1 := congrArg Complex.im (heq 1)
    simp [regularPair, conjugate, Fin.sum_univ_two, ha, hb] at e0 e1
    have hπ := Real.pi_pos
    have h0 : b 0 = 1 - (a 0 + a 1) := by
      have : (b 0 : ℝ) = 1 - ((a 0 : ℝ) + a 1) :=
        mul_left_cancel₀ hπ.ne' (by linear_combination (-(1 : ℝ) / 2) * e1)
      exact_mod_cast this
    have h1 : b 1 = 1 - (a 0 + a 1) := by
      have : (b 0 : ℝ) + b 1 = 2 - 2 * ((a 0 : ℝ) + a 1) :=
        mul_left_cancel₀ hπ.ne' (by linear_combination ((1 : ℝ) / 2) * e0)
      have h2 : b 0 + b 1 = 2 - 2 * (a 0 + a 1) := by exact_mod_cast this
      omega
    obtain ⟨t, ht⟩ := Int.even_mul_pred_self (a 0 + a 1)
    refine ⟨t, ?_⟩
    have htc : ((a 0 : ℂ) + a 1) * ((a 0 : ℂ) + a 1 - 1) = t + t := by exact_mod_cast ht
    have h2 : 1 - regularShape = starRingEnd ℂ regularShape := by
      simpa only [one_div_conj_regularShape] using one_sub_one_div_conj_regularShape
    simp only [hz, ha, hb, h0, h1, one_div_conj_regularShape, h2, log_conj_regularShape,
      dilog_regularShape, Fin.sum_univ_two]
    simp [regularPair, conjugate]
    linear_combination (-(π : ℂ) ^ 2 * (-(2 : ℂ) / 9 + 2 * ((a 0 : ℂ) + a 1) / 3 +
      (2 - 2 * ((a 0 : ℂ) + a 1)) / 3 - 2 * ((a 0 : ℂ) + a 1) * (1 - ((a 0 : ℂ) + a 1)))) * I_sq +
      2 * (π : ℂ) ^ 2 * htc

/-- The first coefficient of the series of the regular pair and of its conjugate. -/
theorem coeff_one_regularPair_two :
    PowerSeries.coeff 1 regularPair.perturbativeSeries =
        -(11 / (72 * (I * Real.sqrt 3))) - 1 / 8 ∧
      PowerSeries.coeff 1 (regularPair.conjugate (starRingEnd ℂ)).perturbativeSeries =
        11 / (72 * (I * Real.sqrt 3)) - 1 / 8 := by
  have h := eq_sub_of_add_eq coeff_one_regularPair
  refine ⟨h, ?_⟩
  rw [coeff_perturbativeSeries_conjugate, h]
  simp [map_div₀, map_ofNat]
  ring

/-- `i Vol` is no complex volume of the regular pair: all of them have imaginary part `-Vol`. -/
theorem not_isComplexVolume_regularPair :
    ¬ regularPair.IsComplexVolume (I * (Hyperbolic.figureEightVolume 0 : ℂ)) := by
  rintro ⟨m, Z, Z'', hexp, -, hm⟩
  have hz : ∀ j, regularPair.z j = regularShape := fun _ => rfl
  choose a ha using fun j => exp_eq_exp_iff_exists_int.1 ((hexp j).1.trans (hz j))
  choose b hb using fun j => exp_eq_exp_iff_exists_int.1
    ((hexp j).2.trans (by rw [hz, one_sub_one_div_regularShape]; rfl))
  simp only [hz, ha, hb, one_sub_one_div_regularShape, log_regularShape,
    dilog_one_div_regularShape, Fin.sum_univ_two] at hm
  simp [regularPair] at hm
  have hi := congrArg Complex.im hm
  simp [pow_two] at hi
  linarith [Hyperbolic.figureEightVolume_zero_bounds.1]

end NeumannZagierDatum.RegularPairCriticalPoints

end
