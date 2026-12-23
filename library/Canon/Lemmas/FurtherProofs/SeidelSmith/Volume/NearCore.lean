import Canon.Lemmas.FurtherProofs.SeidelSmith.Volume.Phase

/-!
# Squared phases near a double locus

In coordinates near a double locus the squared phases of the submanifolds that are bundles over
submanifolds of the smaller fibres are nearly those of the latter, multiplied by a constant.
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Matrix Module Polynomial SymplecticKhovanov
open scoped ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace FurtherProofs.SeidelSmith

variable {k : ℕ} {e : ℂ}

/-- The determinant of the images of vectors of the smaller slice in the base, with those of two
others. -/
def baseDet (Φ : Slice (k + 1) × Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Slice (k + 2)) (y : Slice (k + 2))
    (w : Fin (2 * (k + 1) - 1) → Slice (k + 1)) (g : Fin 2 → Fin (2 * (k + 1) - 1 + 2) → ℂ) : ℂ :=
  (Pi.basisFun ℂ (Fin (2 * (k + 1) - 1 + 2))).det
    (Fin.append (fun i => fderiv ℂ (adjointQuotient (k + 2)) y (Φ (w i, 0))) g)

/-- The factor between the volume forms of two fibres in coordinates. -/
def chartRatio (Φ : Slice (k + 1) × Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Slice (k + 2))
    (y : Slice (k + 2)) (Q : Slice (k + 1)) (w : Fin (2 * (k + 1) - 1) → Slice (k + 1))
    (g : Fin 2 → Fin (2 * (k + 1) - 1 + 2) → ℂ) : ℂ :=
  sliceDet Φ * (Pi.basisFun ℂ _).det (fderiv ℂ (adjointQuotient (k + 1)) Q ∘ w) / baseDet Φ y w g

/-- **The squared phase of a bundle in coordinates.** -/
theorem exists_phase_of_chart {Φ : Slice (k + 1) × Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Slice (k + 2)}
    {y : Slice (k + 2)} (hy : Function.Surjective (fderiv ℂ (adjointQuotient (k + 2)) y))
    {Q : Slice (k + 1)} (hQ : Function.Surjective (fderiv ℂ (adjointQuotient (k + 1)) Q))
    {A : Set (Slice (k + 1))} (hA : ∀ v ∈ tangent A Q, fderiv ℂ (adjointQuotient (k + 1)) Q v = 0)
    {u : Circle} (hu : HasSquaredPhase (fibreVolume (k + 1) Q) (tangent A Q) u)
    {S : Set (Slice (k + 2))} (hS : finrank ℝ (tangent S y) = 2 * (k + 2))
    (hS0 : ∀ v ∈ tangent S y, fderiv ℂ (adjointQuotient (k + 2)) y v = 0)
    (hS1 : ∀ v ∈ tangent A Q, ∃ l, Φ (v, l) ∈ tangent S y)
    {m : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ} (hm : ∀ i, Φ (0, m i) ∈ tangent S y)
    {M B : Matrix (Fin 2) (Fin 2) ℂ} {r c : ℝ} (hr : r ≠ 0)
    (hmr : matrixBasis.det (Sum.elim m ![M, B]) = r) {g : Fin (2 * (k + 1) - 1 + 2) → ℂ}
    (hM : fderiv ℂ (adjointQuotient (k + 2)) y (Φ (0, M)) = (c : ℂ) • g)
    {w : Fin (2 * (k + 1) - 1) → Slice (k + 1)} (hw : chartRatio Φ y Q w
      ![g, fderiv ℂ (adjointQuotient (k + 2)) y (Φ (0, B))] ≠ 0) :
    ∃ z : Circle, HasSquaredPhase (fibreVolume (k + 2) y) (tangent S y) z ∧ (z : ℂ) =
      chartRatio Φ y Q w ![g, fderiv ℂ (adjointQuotient (k + 2)) y (Φ (0, B))] ^ 2 /
        (‖chartRatio Φ y Q w ![g, fderiv ℂ (adjointQuotient (k + 2)) y (Φ (0, B))]‖ : ℂ) ^ 2 *
          u := by
  obtain ⟨b, hb, hub⟩ := hu
  choose l hl using fun i => hS1 (b i) (b i).2
  let G : Fin 2 → Fin (2 * (k + 1) - 1 + 2) → ℂ :=
    ![g, fderiv ℂ (adjointQuotient (k + 2)) y (Φ (0, B))]
  have h1 := det_mul_fibreVolume (Φ := Φ) hy hQ (v := fun i => b i) (l := l) (m := m)
    (fun i => hA _ (b i).2) (fun i => hS0 _ (hl i)) (fun i => hS0 _ (hm i)) w ![M, B]
  have h2 : (Pi.basisFun ℂ (Fin (2 * (k + 1) - 1 + 2))).det (Fin.append
      (fun i => fderiv ℂ (adjointQuotient (k + 2)) y (Φ (w i, 0)))
      fun i => fderiv ℂ (adjointQuotient (k + 2)) y (Φ (0, ![M, B] i))) = c * baseDet Φ y w G := by
    have h3 := (Pi.basisFun ℂ (Fin (2 * (k + 1) - 1 + 2))).det.map_smul_univ
      (Fin.append (fun _ => 1) ![(c : ℂ), 1])
      (Fin.append (fun i => fderiv ℂ (adjointQuotient (k + 2)) y (Φ (w i, 0))) G)
    rw [Fin.prod_univ_add] at h3
    simp only [Fin.append_left, Fin.append_right, Finset.prod_const_one, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_one, smul_eq_mul] at h3
    refine Eq.trans (congrArg _ (funext fun i => ?_)) h3
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, Fin.append_left, Fin.append_left, one_smul]
    · rw [Fin.append_right, Fin.append_right, Fin.append_right]
      fin_cases i
      · exact hM
      · exact (one_smul ℂ _).symm
  have h3 : sliceDet Φ * (Pi.basisFun ℂ _).det (fderiv ℂ (adjointQuotient (k + 1)) Q ∘ w) ≠ 0 ∧
      baseDet Φ y w G ≠ 0 := div_ne_zero_iff.1 hw
  let v : Fin (2 * (k + 2)) → Slice (k + 2) :=
    Fin.append (n := 2) (fun i => Φ (b i, l i)) fun i => Φ (0, m i)
  rw [h2, hmr] at h1
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
  have h4 : (c : ℂ) * baseDet Φ y w G * fibreVolume (k + 2) y v ≠ 0 := by
    rw [h1]
    exact mul_ne_zero (left_ne_zero_of_mul h3.1)
      (mul_ne_zero (mul_ne_zero (right_ne_zero_of_mul h3.1) hb) hr')
  have hc : (c : ℂ) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul h4)
  have h5 : fibreVolume (k + 2) y v = chartRatio Φ y Q w G * (r / c : ℝ) *
      fibreVolume (k + 1) Q fun i => b i := by
    refine mul_left_cancel₀ (mul_ne_zero hc h3.2) (h1.trans ?_)
    have h6 := h3.2
    rw [chartRatio]
    push_cast
    field_simp
  obtain ⟨z, hz, hz'⟩ := exists_phase_of_mem hS (v := v) (fun i => by
    refine Fin.addCases (m := 2 * (k + 1)) (n := 2) (fun i => ?_) (fun i => ?_) i
    · rw [show v (Fin.castAdd 2 i) = _ from Fin.append_left _ _ i]
      exact hl i
    · rw [show v (Fin.natAdd (2 * (k + 1)) i) = _ from Fin.append_right _ _ i]
      exact hm i) (right_ne_zero_of_mul h4)
  refine ⟨z, hz, ?_⟩
  have h6 : ((r / c : ℝ) : ℂ) ≠ 0 := by
    push_cast
    exact div_ne_zero hr' hc
  have h7 : (‖((r / c : ℝ) : ℂ)‖ : ℂ) ^ 2 = ((r / c : ℝ) : ℂ) ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
  change _ = chartRatio Φ y Q w G ^ 2 / (‖chartRatio Φ y Q w G‖ : ℂ) ^ 2 * _
  rw [hz', h5, hub, norm_mul, norm_mul, Complex.ofReal_mul, Complex.ofReal_mul, mul_pow, mul_pow,
    mul_pow, mul_pow, h7]
  field_simp

/-- The remainder of the division by `(x - e) ^ 2`, by the value and the derivative at `e`. -/
def doubleRemainder (n : ℕ) (e : ℂ) : (Fin (n + 2) → ℂ) →ₗ[ℂ] Fin 2 → ℂ :=
  LinearMap.pi ![leval e - e • leval e ∘ₗ derivative, leval e ∘ₗ derivative] ∘ₗ ofFn (n + 2)

theorem doubleRemainder_quadraticDivision {n : ℕ} (s : ℂ) (z : (Fin n → ℂ) × (Fin 2 → ℂ)) :
    doubleRemainder n e (quadraticDivision n s ((X - C e) ^ 2) z) = z.2 := by
  have hd : ((X - C e) ^ 2).natDegree = 2 := by rw [natDegree_pow, natDegree_X_sub_C]
  have h1 : ofFn 2 z.2 = C (z.2 0) + C (z.2 1) * X := by
    rw [ofFn_eq_sum_monomial, Fin.sum_univ_two]
    simp [← C_mul_X_pow_eq_monomial]
  have h2 : (ofFn (n + 2) (quadraticDivision n s ((X - C e) ^ 2) z)).eval e = z.2 0 + z.2 1 * e ∧
      (derivative (ofFn (n + 2) (quadraticDivision n s ((X - C e) ^ 2) z))).eval e = z.2 1 := by
    rw [ofFn_quadraticDivision hd, h1]
    constructor <;> simp [derivative_pow]
  funext i
  fin_cases i
  · change eval e _ - e * eval e (derivative _) = z.2 0
    rw [h2.1, h2.2]
    ring
  · exact h2.2

/-- **The factor on the double locus.** -/
theorem chartRatio_core {Φ : Slice (k + 1) × Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Slice (k + 2)}
    {y : Slice (k + 2)} {Q : Slice (k + 1)}
    (hΦ : ∀ v, Φ (v, 0) = linearDivision (k + 1) e 0 (v, 0))
    (hy : blockPolynomial y = shifted e Q * ((X - C e) • 1 - C.mapMatrix 0))
    {w : Fin (2 * (k + 1) - 1) → Slice (k + 1)}
    (hw : (Pi.basisFun ℂ _).det (fderiv ℂ (adjointQuotient (k + 1)) Q ∘ w) ≠ 0)
    (g : Fin 2 → Fin (2 * (k + 1) - 1 + 2) → ℂ) :
    chartRatio Φ y Q w g = 2 * productConstant k *
      (LinearMap.det ((leval e).mapMatrix ∘ₗ tail ∘ₗ Φ ∘ₗ .inr ℂ _ _) /
        (Pi.basisFun ℂ (Fin 2)).det (doubleRemainder _ e ∘ g)) := by
  have h1 : ((X - C e) • 1 - C.mapMatrix 0 : Matrix (Fin 2) (Fin 2) ℂ[X]) = (X - C e) • 1 := by
    rw [map_zero, sub_zero]
  have h2 : ((X - C e) • 1 : Matrix (Fin 2) (Fin 2) ℂ[X]).det = (X - C e) ^ 2 := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have h3 := sliceDet_eq_det_mul (Φ := Φ) (e := e) (μ := 0) (ρ := (leval e).mapMatrix ∘ₗ tail)
    (fun z => by
      change value e (tail (linearDivision (k + 1) e 0 z)) = z.2
      have h3 : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ[X], value e (A + B) = value e A + value e B :=
        map_add _
      have h4 : value e ((X - C e) • 1) = 0 := by
        ext i j
        by_cases h : i = j <;> simp [value, h]
      rw [tail_linearDivision (by omega), h1, h3, value_mul, h4, Matrix.mul_zero, zero_add,
        value_mapMatrix_C]) hΦ
  have h4 := det_append_quadraticDivision (N := 2 * (k + 1) - 1) (q := (X - C e) ^ 2)
    (s := e / (k + 1 : ℕ)) ((monic_X_sub_C e).pow 2) (by rw [natDegree_pow, natDegree_X_sub_C])
    (doubleRemainder_quadraticDivision _) (fderiv ℂ (adjointQuotient (k + 1)) Q ∘ w) g
  have h5 : ∀ i, fderiv ℂ (adjointQuotient (k + 2)) y (Φ (w i, 0)) = quadraticDivision
      (2 * (k + 1) - 1) (e / (k + 1 : ℕ)) ((X - C e) ^ 2)
        ((fderiv ℂ (adjointQuotient (k + 1)) Q ∘ w) i, 0) := fun i => by
    rw [hΦ, fderiv_adjointQuotient_linearDivision hy, h1, h2]
    rfl
  simp only [chartRatio, baseDet, h5]
  rw [h4, h3, productConstant]
  have h6 := quadraticDet_ne_zero (2 * (k + 1) - 1)
  change LinearMap.det ((leval e).mapMatrix ∘ₗ tail ∘ₗ Φ ∘ₗ .inr ℂ _ _) * _ * _ / _ = _
  field_simp

/-- **Near the double locus** the factor has nearly the squared phase of the constant for
products. -/
theorem eventually_dist_chartRatio_lt {T : Type*} [TopologicalSpace T] {x₀ : T}
    {D : T → Slice (k + 1) × Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Slice (k + 2)} (hD : ContinuousAt D x₀)
    {y : T → Slice (k + 2)} (hy : ContinuousAt y x₀) {q : T → Slice (k + 1)}
    (hq : ContinuousAt q x₀) {g : T → Fin (2 * (k + 1) - 1 + 2) → ℂ} (hg : ContinuousAt g x₀)
    {B : T → Matrix (Fin 2) (Fin 2) ℂ} (hB : ContinuousAt B x₀)
    (hQ : Function.Surjective (fderiv ℂ (adjointQuotient (k + 1)) (q x₀)))
    (hD0 : ∀ v, D x₀ (v, 0) = linearDivision (k + 1) e 0 (v, 0))
    (hy0 : blockPolynomial (y x₀) = shifted e (q x₀) * ((X - C e) • 1 - C.mapMatrix 0)) {r : ℝ}
    (hr : LinearMap.det ((leval e).mapMatrix ∘ₗ tail ∘ₗ (D x₀).toLinearMap ∘ₗ .inr ℂ _ _) /
      (Pi.basisFun ℂ (Fin 2)).det (doubleRemainder _ e ∘
        ![g x₀, fderiv ℂ (adjointQuotient (k + 2)) (y x₀) (D x₀ (0, B x₀))]) = r) (hr0 : r ≠ 0)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x in nhds x₀, ∃ w, ∃ κ ≠ 0,
      κ = chartRatio (D x).toLinearMap (y x) (q x) w
        ![g x, fderiv ℂ (adjointQuotient (k + 2)) (y x) (D x (0, B x))] ∧
      dist (κ ^ 2 / (‖κ‖ : ℂ) ^ 2) (productPhase (k + 1)) < ε := by
  choose w hw using fun i => hQ (Pi.single i 1)
  let F : T → ℂ := fun x => chartRatio (D x).toLinearMap (y x) (q x) w
    ![g x, fderiv ℂ (adjointQuotient (k + 2)) (y x) (D x (0, B x))]
  have hw1 : (Pi.basisFun ℂ _).det (fderiv ℂ (adjointQuotient (k + 1)) (q x₀) ∘ w) = 1 := by
    rw [← (Pi.basisFun ℂ (Fin (2 * (k + 1) - 1))).det_self]
    exact congrArg _ (funext fun i => (hw i).trans (Pi.basisFun_apply _ _ _).symm)
  obtain ⟨s, hs, hF0⟩ : ∃ s : ℝ, s ≠ 0 ∧ F x₀ = s * productConstant k := by
    refine ⟨2 * r, mul_ne_zero two_ne_zero hr0,
      (chartRatio_core hD0 hy0 (hw1 ▸ one_ne_zero) _).trans ?_⟩
    rw [hr]
    push_cast
    ring
  have h1 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
  have hF1 : F x₀ ≠ 0 := by
    rw [hF0]
    exact mul_ne_zero h1 (productConstant_ne_zero k)
  have hdet : ∀ {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (b : Basis (Fin n) ℂ V)
      {f : T → Fin n → V}, (∀ i, ContinuousAt (fun x => f x i) x₀) →
        ContinuousAt (fun x => b.det (f x)) x₀ := fun b f hf =>
    b.continuous_toMatrix.matrix_det.continuousAt.comp (continuousAt_pi.2 hf)
  have hχ : ∀ {n : ℕ} {z v : T → Slice n}, ContinuousAt z x₀ → ContinuousAt v x₀ →
      ContinuousAt (fun x => fderiv ℂ (adjointQuotient n) (z x) (v x)) x₀ := fun hz hv =>
    (((contDiff_adjointQuotient _).continuous_fderiv (by simp)).continuousAt.comp hz).clm_apply hv
  have hF : ContinuousAt F x₀ := by
    refine ((hdet _ fun i => hD.clm_apply continuousAt_const).mul
      (hdet _ fun i => hχ hq continuousAt_const)).div (hdet _ fun i => ?_) (div_ne_zero_iff.1 hF1).2
    refine Fin.addCases (m := 2 * (k + 1) - 1) (n := 2) (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]
      exact hχ hy (hD.clm_apply continuousAt_const)
    · simp only [Fin.append_right]
      fin_cases i
      exacts [hg, hχ hy (hD.clm_apply (continuousAt_const.prodMk hB))]
  have h2 : (productPhase (k + 1) : ℂ) = F x₀ ^ 2 / (‖F x₀‖ : ℂ) ^ 2 := by
    have h3 : (‖(s : ℂ)‖ : ℂ) ^ 2 = (s : ℂ) ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
    rw [coe_productPhase, hF0, norm_mul, Complex.ofReal_mul, mul_pow, mul_pow, h3,
      mul_div_mul_left _ _ (pow_ne_zero 2 h1)]
  have h3 : ContinuousAt (fun x => F x ^ 2 / (‖F x‖ : ℂ) ^ 2) x₀ :=
    (hF.pow 2).div ((Complex.continuous_ofReal.continuousAt.comp hF.norm).pow 2)
      (by simpa using hF1)
  filter_upwards [hF.eventually_ne hF1, Metric.tendsto_nhds.1 h3 ε hε] with x hx hx'
  exact ⟨w, F x, hx, rfl, by rwa [h2]⟩

end FurtherProofs.SeidelSmith
