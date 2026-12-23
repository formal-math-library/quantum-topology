import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.NormalCoordinates
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.CoreMap
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.RootValues

/-!
# The values at the roots as markings

The values of a point of a fibre at its roots are singular matrices that are not zero, and depend
smoothly on the point.  Three close points have the fibre of the smaller slice as their core; there
the values can be moved to those of the point beneath.

## Main results

* `SeidelSmith.contDiff_rootValue`, `SeidelSmith.rootValue_mem`
* `SeidelSmith.contDiff_snakeValue`, `SeidelSmith.snakeValue_mem`
* `SeidelSmith.exists_coreHomotopy_insertPair`: the values on the core.
* `SeidelSmith.exists_coreHomotopy`: they are those along a snake.
-/

open Set Function Matrix Polynomial SymplecticKhovanov FurtherProofs.SeidelSmith
open scoped ContDiff Matrix.Norms.Frobenius

namespace SeidelSmith

section Matrices

/-- Multiples with a factor that is not zero. -/
theorem smul_mem_singularMatrices {a : ℂ} (ha : a ≠ 0) {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ singularMatrices) : a • A ∈ singularMatrices :=
  ⟨smul_ne_zero ha hA.1, by rw [det_smul, hA.2, mul_zero]⟩

/-- A product of singular matrices. -/
theorem mul_mul_mem_singularMatrices {M D : Matrix (Fin 2) (Fin 2) ℂ} (hM : M ∈ singularMatrices)
    (h : (M * D).trace ≠ 0) : D * M * D ∈ singularMatrices := by
  refine ⟨fun h0 => hM.1 ?_, by rw [det_mul, det_mul, hM.2, mul_zero, zero_mul]⟩
  have h1 := mul_mul_of_det_eq_zero hM.2 D
  have h2 : M * (D * M * D) * M = ((M * D).trace * (M * D).trace) • M := by
    rw [mul_smul, ← h1, ← smul_mul, ← smul_mul, ← h1]
    simp only [Matrix.mul_assoc]
  rw [h0, Matrix.mul_zero, Matrix.zero_mul] at h2
  exact (smul_eq_zero.1 h2.symm).resolve_left (mul_ne_zero h h)

open scoped ComplexOrder in
/-- The square of the norm of a matrix that is not zero. -/
theorem exists_trace_eq {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ (Mᴴ * M).trace = a := by
  have h := (posSemidef_conjTranspose_mul_self M).trace_nonneg
  have h1 : (Mᴴ * M).trace ≠ 0 := fun h => hM (trace_conjTranspose_mul_self_eq_zero_iff.1 h)
  obtain ⟨h2, h3⟩ := Complex.pos_iff.1 (h.lt_of_ne h1.symm)
  exact ⟨_, h2, Complex.ext rfl h3.symm⟩

/-- Adjoint matrices. -/
theorem conjTranspose_mem_singularMatrices {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M ∈ singularMatrices) : Mᴴ ∈ singularMatrices :=
  ⟨fun h => hM.1 (conjTranspose_eq_zero.1 h), by rw [det_conjTranspose, hM.2, star_zero]⟩

/-- Adjugate matrices. -/
theorem adjugate_mem_singularMatrices {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M ∈ singularMatrices) : M.adjugate ∈ singularMatrices := by
  refine ⟨fun h => hM.1 ?_, by simp [det_adjugate, hM.2]⟩
  have h1 := adjugate_adjugate M (by simp)
  rw [h, adjugate_zero] at h1
  simpa using h1.symm

/-- A way from `C M C` to a multiple of `Mᴴ` through singular matrices. -/
theorem turn_mem_singularMatrices {M C : Matrix (Fin 2) (Fin 2) ℂ} {κ : ℂ}
    (hM : M ∈ singularMatrices) (h : κ * (M * C).trace = 1) {s u : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) (hsu : s = 1 ∨ u = 0) :
    ((1 - s : ℂ) • C + (s * κ⁻¹) • Mᴴ) * M * ((1 - s : ℂ) • C + (s * κ⁻¹) • Mᴴ) +
      (u * (κ⁻¹ ^ 2 * (1 - (Mᴴ * M).trace))) • Mᴴ ∈ singularMatrices := by
  obtain ⟨a, ha, ha'⟩ := exists_trace_eq hM.1
  have hκ : κ ≠ 0 := fun h0 => by simp [h0] at h
  rcases hsu with rfl | rfl
  · have h1 := mul_mul_of_det_eq_zero (conjTranspose_mem_singularMatrices hM).2 M
    have h2 : κ⁻¹ ^ 2 * ((a + u * (1 - a) : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hκ)) (Complex.ofReal_ne_zero.2 (by
        rcases hu.2.eq_or_lt with rfl | hu'
        · norm_num
        · nlinarith [hu.1, mul_pos ha (sub_pos.2 hu')]))
    convert smul_mem_singularMatrices h2 (conjTranspose_mem_singularMatrices hM) using 1
    rw [Complex.ofReal_one, sub_self, zero_smul, zero_add, one_mul, smul_mul, smul_mul,
      Matrix.mul_smul, h1, ha', smul_smul, smul_smul, ← add_smul]
    congr 1
    push_cast
    ring
  · rw [Complex.ofReal_zero, zero_mul, zero_smul, add_zero]
    refine mul_mul_mem_singularMatrices hM ?_
    rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, trace_add, trace_smul, trace_smul,
      trace_mul_comm M Mᴴ, ha', eq_inv_of_mul_eq_one_right h]
    have h1 : κ⁻¹ * ((1 - s + s * a : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero (inv_ne_zero hκ) (Complex.ofReal_ne_zero.2 (by
        rcases hs.2.eq_or_lt with rfl | hs'
        · linarith
        · nlinarith [mul_nonneg hs.1 ha.le]))
    convert h1 using 1
    push_cast
    rw [smul_eq_mul, smul_eq_mul]
    ring

end Matrices

variable {n : ℕ}

/-- **The values at the roots are smooth.** -/
theorem contDiff_rootValue (n : ℕ) :
    ContDiff ℝ ∞ fun p : (Fin (2 * n) → ℂ) × Slice n => rootValue p.1 p.2 :=
  contDiff_pi.2 fun k => by
    have h : ContDiff ℂ ω fun p : (Fin (2 * n) → ℂ) × Slice n =>
        value (centred p.1 k) (blockPolynomial p.2) :=
      contDiff_iff_contDiffAt.2 fun _ => contDiffAt_matrix fun a b =>
        ((isSmoothFamily_blockPolynomial contDiff_snd a b).eval
          ((contDiff_centred k).comp contDiff_fst)).contDiffAt
    exact (h.restrict_scalars ℝ).of_le le_top

theorem _root_.ContDiff.rootValue {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {c : X → Fin (2 * n) → ℂ} {f : X → Slice n} (hc : ContDiff ℝ ∞ c) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun x => rootValue (c x) (f x) :=
  ContDiff.comp (f := fun x => (c x, f x)) (contDiff_rootValue n) (hc.prodMk hf)

/-- The values along a snake depend smoothly on those at the points beneath. -/
theorem contDiff_snakeValue (i : Fin (2 * n)) : ContDiff ℝ ∞ (snakeValue i) := by
  refine contDiff_pi.2 fun k => ?_
  unfold snakeValue
  have h : ∀ j, ContDiff ℝ ∞ fun v : Fin (2 * n) → Matrix (Fin 2) (Fin 2) ℂ => v j :=
    contDiff_pi.1 contDiff_id
  split_ifs
  · exact h _
  · have h1 : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M.adjugate = M.trace • 1 - M := fun M => by
      rw [adjugate_fin_two, trace_fin_two]
      ext a b
      fin_cases a <;> fin_cases b <;> simp
    simp only [h1]
    exact (starL' ℝ : Matrix (Fin 2) (Fin 2) ℂ ≃L[ℝ] _).contDiff.comp
      (((traceLinearMap (Fin 2) ℝ ℂ).toContinuousLinearMap.contDiff.comp (h i)).smul
        contDiff_const |>.sub (h i))
  · exact h _
  · exact h _

/-- **They are singular and not zero** over distinct points. -/
theorem rootValue_mem {c : Fin (2 * n) → ℂ} (hc : Injective c) {Q : Slice n}
    (hQ : Q ∈ fibre n c) (k : Fin (2 * n)) : rootValue c Q k ∈ singularMatrices := by
  have h : (blockPolynomial Q).det = ∏ k, (X - C (centred c k)) :=
    (charpoly_sliceMatrix Q).symm.trans hQ
  refine ⟨fun h0 => ?_, ?_⟩
  · obtain ⟨a, b, hab⟩ := exists_eval_ne_zero h
      (fun i j hij => hc (sub_left_injective hij)) (centred c k)
    exact hab (congrFun (congrFun h0 a) b)
  · rw [rootValue, det_value, h, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)

/-- So are the values along a snake. -/
theorem snakeValue_mem {i : Fin (2 * n)} {v : Fin (2 * n) → Matrix (Fin 2) (Fin 2) ℂ}
    (hv : ∀ k, v k ∈ singularMatrices) (k : Fin (2 * (n + 1))) :
    snakeValue i v k ∈ singularMatrices := by
  unfold snakeValue
  split_ifs
  · exact hv _
  · exact conjTranspose_mem_singularMatrices (adjugate_mem_singularMatrices (hv i))
  · exact hv _
  · exact hv _

variable {i : Fin n}

/-- The values of the shifted polynomial. -/
theorem rootValue_eq (hn : 1 ≤ n) (c : Fin (2 * n) → ℂ) (Q : Slice n) (k : Fin (2 * n)) :
    rootValue c Q k = value (c k + place c) (shifted (place c) Q) := by
  have h : c k + place c + place c / n = centred c k := by
    have h3 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have h4 : (2 * (n : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : 2 * n + 2 ≠ 0)
    rw [place, centred]
    field_simp
    ring
  ext a b
  rw [rootValue, ← h]
  exact (taylor_eval _ _ _).symm

/-- They are smooth. -/
theorem contDiff_value_shifted (e : ℂ) :
    ContDiff ℝ ∞ fun p : ℂ × Slice n => value p.1 (shifted e p.2) := by
  have h : ContDiff ℂ ω fun p : ℂ × Slice n => value p.1 (shifted e p.2) :=
    contDiff_iff_contDiffAt.2 fun _ => contDiffAt_matrix fun a b =>
      ((isSmoothFamily_shifted contDiff_const contDiff_snd a b).eval contDiff_fst).contDiffAt
  exact (h.restrict_scalars ℝ).of_le le_top

/-- The projection at the double point, for the value there. -/
theorem value_mul_coreProjection {Q : Slice n} (hQ : Q ∈ fibre n (withPoint i 0)) :
    value (place (withPoint i 0)) (shifted (place (withPoint i 0)) Q) * coreProjection i Q = 0 := by
  have h1 := det_shifted_eq_mul (by have := i.2; omega) hQ ⟨i.val, by omega⟩
  rw [withPoint_self, zero_add] at h1
  exact value_mul_kernelProjection h1

/-- Near the double point the values are invertible elsewhere. -/
theorem det_value_ne_zero {Q : Slice n} (hQ : Q ∈ fibre n (withPoint i 0)) {x : ℂ}
    (hx : ∀ k, withPoint i 0 k ≠ x) : (value (x + place (withPoint i 0))
      (shifted (place (withPoint i 0)) Q)).det ≠ 0 := by
  rw [det_value, det_shifted (by have := i.2; omega) hQ, eval_prod]
  refine Finset.prod_ne_zero_iff.2 fun k _ => ?_
  rw [eval_sub, eval_X, eval_C, add_sub_add_right_eq_sub]
  exact sub_ne_zero.2 (hx k).symm

/-- **The values at two points that meet** in the double point. -/
theorem exists_meetingValue (hi : Injective (withPoint i 0)) {s : ℂ} (hs : s ≠ 0)
    (hs' : ∀ k, withPoint i 0 k ≠ 0 → ‖s‖ < ‖withPoint i 0 k‖) :
    ∃ w : ℝ × Slice n → Matrix (Fin 2) (Fin 2) ℂ, ContDiff ℝ ∞ w ∧
      ∀ Q ∈ fibre n (withPoint i 0), (∀ r ∈ Icc (0 : ℝ) 1, w (r, Q) ∈ singularMatrices) ∧
        w (0, Q) = s • (value (s + place (withPoint i 0)) (shifted (place (withPoint i 0)) Q) *
          (1 - coreProjection i Q)) ∧
        w (1, Q) = value (place (withPoint i 0)) (shifted (place (withPoint i 0)) Q) := by
  have hn : 1 ≤ n := by have := i.2; omega
  refine ⟨fun p => Complex.exp ((1 - p.1) * Complex.log s) •
    (value ((1 - p.1) * s + place (withPoint i 0)) (shifted (place (withPoint i 0)) p.2) *
      (1 - coreProjection i p.2)), ?_, fun Q hQ => ⟨fun r hr => ?_, ?_, ?_⟩⟩
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × Slice n => (1 - (p.1 : ℂ)) :=
      contDiff_const.sub (Complex.ofRealCLM.contDiff.comp contDiff_fst)
    refine (h1.mul contDiff_const).cexp.smul (((contDiff_value_shifted _).comp
      (((h1.mul contDiff_const).add contDiff_const).prodMk contDiff_snd)).mul
        (contDiff_const.sub ?_))
    exact (((contDiff_coreProjection i).restrict_scalars ℝ).of_le le_top).comp contDiff_snd
  · obtain ⟨h1, h2⟩ := coreProjection_spec hi hQ
    refine smul_mem_singularMatrices (Complex.exp_ne_zero _) ⟨fun h => ?_, ?_⟩
    · rcases hr.2.eq_or_lt with rfl | hr'
      · simp only [Complex.ofReal_one, sub_self, zero_mul, zero_add, mul_sub, mul_one,
          value_mul_coreProjection hQ, sub_zero] at h
        have h3 := (rootValue_mem hi hQ ⟨i.val, by omega⟩).1
        rw [rootValue_eq hn, withPoint_self, zero_add] at h3
        exact h3 h
      · have h3 : (1 - r : ℂ) * s ≠ 0 :=
          mul_ne_zero (sub_ne_zero.2 (by exact_mod_cast hr'.ne')) hs
        have h4 : ‖(1 - r : ℂ) * s‖ ≤ ‖s‖ := by
          rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
          refine mul_le_of_le_one_left (norm_nonneg s) ?_
          rw [Real.norm_of_nonneg (by linarith)]
          linarith [hr.1]
        have h5 := det_value_ne_zero hQ (x := (1 - r) * s) fun k hk => by
          have h6 := hs' k (hk ▸ h3)
          rw [hk] at h6
          exact h6.not_ge h4
        have h6 := ((isUnit_iff_isUnit_det _).2 h5.isUnit).mul_right_eq_zero.1 h
        have h7 := congrArg Matrix.trace h6
        rw [trace_sub, h1] at h7
        norm_num at h7
    · rw [det_mul, det_one_sub h1 h2, mul_zero]
  · simp [Complex.exp_log hs]
  · simp [mul_sub, value_mul_coreProjection hQ]

/-- **The values at the other points.** -/
theorem exists_otherValue (hi : Injective (withPoint i 0)) (η : ℝ) {k : Fin (2 * n)}
    (hk : withPoint i 0 k ≠ 0) (hη : |η| < ‖withPoint i 0 k‖) :
    ∃ w : ℝ × Slice n → Matrix (Fin 2) (Fin 2) ℂ, ContDiff ℝ ∞ w ∧
      ∀ Q ∈ fibre n (withPoint i 0), (∀ r ∈ Icc (0 : ℝ) 1, w (r, Q) ∈ singularMatrices) ∧
        w (0, Q) = rootValue (withPoint i 0) Q k * (withPoint i 0 k • 1 -
          ((η : ℂ) ^ 2 * (withPoint i 0 k)⁻¹) • coreProjection i Q) ∧
        w (1, Q) = rootValue (withPoint i 0) Q k := by
  obtain ⟨z, hz⟩ : ∃ z, withPoint i 0 k = z := ⟨_, rfl⟩
  rw [hz] at hk hη ⊢
  refine ⟨fun p => Complex.exp (-p.1 * Complex.log z) • (rootValue (withPoint i 0) p.2 k *
    (z • 1 - ((1 - p.1) * ((η : ℂ) ^ 2 * z⁻¹)) • coreProjection i p.2)), ?_,
    fun Q hQ => ⟨fun r hr => ?_, ?_, ?_⟩⟩
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × Slice n => (p.1 : ℂ) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    have h2 := (contDiff_pi.1 (contDiff_rootValue n) k).comp
      ((contDiff_prodMk_right (withPoint i 0)).comp (contDiff_snd (E := ℝ) (F := Slice n)))
    have h3 : ContDiff ℝ ∞ fun p : ℝ × Slice n => coreProjection i p.2 :=
      (((contDiff_coreProjection i).restrict_scalars ℝ).of_le le_top).comp contDiff_snd
    have h4 : ContDiff ℝ ∞ fun p : ℝ × Slice n => (1 - (p.1 : ℂ)) * ((η : ℂ) ^ 2 * z⁻¹) :=
      (contDiff_const.sub h1).mul contDiff_const
    have h5 : ContDiff ℝ ∞ fun p : ℝ × Slice n => z • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        ((1 - (p.1 : ℂ)) * ((η : ℂ) ^ 2 * z⁻¹)) • coreProjection i p.2 :=
      contDiff_const.sub (h4.smul h3)
    exact (h1.neg.mul contDiff_const).cexp.smul (h2.mul h5)
  · obtain ⟨h1, h2⟩ := coreProjection_spec hi hQ
    have h3 := rootValue_mem hi hQ k
    refine smul_mem_singularMatrices (Complex.exp_ne_zero _) ⟨fun h => h3.1 ?_, ?_⟩
    · refine ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 ?_)).mul_left_eq_zero.1 h
      rw [sub_eq_add_neg, ← neg_smul, det_smul_one_add, trace_smul, det_smul, h1, h2]
      have h4 : z ^ 2 - ((1 - r : ℝ) * η ^ 2 : ℝ) ≠ 0 := fun h4 => by
        have h5 := congrArg norm (sub_eq_zero.1 h4)
        have h6 := pow_lt_pow_left₀ hη (abs_nonneg η) two_ne_zero
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg
          (mul_nonneg (by linarith [hr.2]) (sq_nonneg η))] at h5
        rw [sq_abs, h5] at h6
        nlinarith [hr.1, sq_nonneg η]
      convert h4 using 1
      push_cast
      rw [smul_eq_mul]
      field_simp
      ring
    · rw [det_mul, h3.2, zero_mul]
  · simp
  · simp [Complex.exp_neg, Complex.exp_log hk, smul_smul, hk]

/-- The derivative at a point is smooth. -/
theorem contDiff_value_derivative (e : ℂ) :
    ContDiff ℝ ∞ fun Q : Slice n => value e ((shifted e Q).map derivative) := by
  have h : ContDiff ℂ ω fun Q : Slice n => value e ((shifted e Q).map derivative) :=
    contDiff_iff_contDiffAt.2 fun _ => contDiffAt_matrix fun a b =>
      ((isSmoothFamily_shifted contDiff_const contDiff_id a b).derivative.eval
        contDiff_const).contDiffAt
  exact (h.restrict_scalars ℝ).of_le le_top

/-- The adjugate of the value at a point is smooth. -/
theorem contDiff_adjugate_value (e : ℂ) :
    ContDiff ℝ ∞ fun Q : Slice n => (value e (shifted e Q)).adjugate := by
  have h : ∀ a b, ContDiff ℂ ω fun Q : Slice n => value e (shifted e Q) a b := fun a b =>
    (isSmoothFamily_shifted contDiff_const contDiff_id a b).eval contDiff_const
  have h1 : ContDiff ℂ ω fun Q : Slice n => (value e (shifted e Q)).adjugate :=
    contDiff_iff_contDiffAt.2 fun _ => contDiffAt_matrix fun a b => by
      simp only [adjugate_fin_two]
      match a, b with
      | 0, 0 => exact (h 1 1).contDiffAt
      | 0, 1 => exact (h 0 1).neg.contDiffAt
      | 1, 0 => exact (h 1 0).neg.contDiffAt
      | 1, 1 => exact (h 0 0).contDiffAt
  exact (h1.restrict_scalars ℝ).of_le le_top

/-- **The values at the middle point.** -/
theorem exists_turningValue (hi : Injective (withPoint i 0)) {η : ℝ} (hη : η ≠ 0) :
    ∃ w : ℝ × Slice n → Matrix (Fin 2) (Fin 2) ℂ, ContDiff ℝ ∞ w ∧
      ∀ Q ∈ fibre n (withPoint i 0), (∀ r ∈ Icc (0 : ℝ) 1, w (r, Q) ∈ singularMatrices) ∧
        w (0, Q) = (-(η : ℂ) ^ 2) • (value (place (withPoint i 0))
          ((shifted (place (withPoint i 0)) Q).map derivative) * coreProjection i Q) ∧
        w (1, Q) = (value (place (withPoint i 0))
          (shifted (place (withPoint i 0)) Q)).adjugateᴴ := by
  have hn : 1 ≤ n := by have := i.2; omega
  obtain ⟨e, he⟩ : ∃ e, place (withPoint i 0) = e := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, rootWeight (withPoint i 0) ⟨i.val, by omega⟩ = κ := ⟨_, rfl⟩
  have hκ0 : κ ≠ 0 := fun h => by
    have h1 := rootWeight_mul_eval hi (k₀ := ⟨i.val, by omega⟩)
    rw [hκ, h, zero_mul] at h1
    exact zero_ne_one h1
  obtain ⟨M, hM⟩ : ∃ M : Slice n → Matrix (Fin 2) (Fin 2) ℂ,
      ∀ Q, (value e (shifted e Q)).adjugate = M Q := ⟨_, fun _ => rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : Slice n → Matrix (Fin 2) (Fin 2) ℂ,
      ∀ Q, value e ((shifted e Q).map derivative) = C Q := ⟨_, fun _ => rfl⟩
  have hπ : ∀ Q, coreProjection i Q = κ • (M Q * C Q) := fun Q => by
    rw [← hM, ← hC, ← he, ← hκ]
    rfl
  have hM' := contDiff_adjugate_value (n := n) e
  have hC' := contDiff_value_derivative (n := n) e
  simp only [hM, hC] at hM' hC'
  simp only [he, hM, hC]
  have hs : ContDiff ℝ ∞ fun p : ℝ × Slice n => (Real.smoothTransition (2 * p.1) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst))
  have hu : ContDiff ℝ ∞ fun p : ℝ × Slice n => (Real.smoothTransition (2 * p.1 - 1) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const))
  refine ⟨fun p => Complex.exp ((1 - p.1) * Complex.log (-(η : ℂ) ^ 2 * κ) +
    p.1 * Complex.log (κ ^ 2)) • (((1 - Real.smoothTransition (2 * p.1) : ℂ) • C p.2 +
      (Real.smoothTransition (2 * p.1) * κ⁻¹) • (M p.2)ᴴ) * M p.2 *
        ((1 - Real.smoothTransition (2 * p.1) : ℂ) • C p.2 +
          (Real.smoothTransition (2 * p.1) * κ⁻¹) • (M p.2)ᴴ) +
      (Real.smoothTransition (2 * p.1 - 1) * (κ⁻¹ ^ 2 * (1 - ((M p.2)ᴴ * M p.2).trace))) •
        (M p.2)ᴴ), ?_, fun Q hQ => ⟨fun r hr => ?_, ?_, ?_⟩⟩
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × Slice n => (p.1 : ℂ) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    have h2 : ContDiff ℝ ∞ fun p : ℝ × Slice n => M p.2 := hM'.comp contDiff_snd
    have h3 : ContDiff ℝ ∞ fun p : ℝ × Slice n => C p.2 := hC'.comp contDiff_snd
    have h4 : ContDiff ℝ ∞ fun p : ℝ × Slice n => (M p.2)ᴴ :=
      (starL' ℝ : Matrix (Fin 2) (Fin 2) ℂ ≃L[ℝ] _).contDiff.comp h2
    have h5 : ContDiff ℝ ∞ fun p : ℝ × Slice n => ((M p.2)ᴴ * M p.2).trace :=
      (traceLinearMap (Fin 2) ℝ ℂ).toContinuousLinearMap.contDiff.comp (h4.mul h2)
    have h6 := ((contDiff_const (c := (1 : ℂ))).sub hs).smul h3 |>.add
      ((hs.mul (contDiff_const (c := κ⁻¹))).smul h4)
    exact (((contDiff_const.sub h1).mul contDiff_const).add (h1.mul contDiff_const)).cexp.smul
      (((h6.mul h2).mul h6).add
        ((hu.mul (contDiff_const.mul (contDiff_const.sub h5))).smul h4))
  · refine smul_mem_singularMatrices (Complex.exp_ne_zero _) (turn_mem_singularMatrices ?_ ?_
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ ?_)
    · have h1 := rootValue_mem hi hQ ⟨i.val, by omega⟩
      rw [rootValue_eq hn, withPoint_self, zero_add, he] at h1
      exact hM Q ▸ adjugate_mem_singularMatrices h1
    · have h1 := (coreProjection_spec hi hQ).1
      rwa [hπ, trace_smul] at h1
    · rcases le_total r (1 / 2) with h | h
      · exact Or.inr (Real.smoothTransition.zero_of_nonpos (by linarith))
      · exact Or.inl (Real.smoothTransition.one_of_one_le (by linarith))
  · have h1 : -(η : ℂ) ^ 2 * κ ≠ 0 :=
      mul_ne_zero (neg_ne_zero.2 (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hη))) hκ0
    have h2 : Real.smoothTransition (-1) = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    simp only [mul_zero, Real.smoothTransition.zero, zero_sub, h2, Complex.ofReal_zero, sub_zero,
      one_mul, zero_mul, add_zero, Complex.exp_log h1, one_smul, zero_smul, hπ, Matrix.mul_smul,
      smul_smul, Matrix.mul_assoc]
  · have h1 : Real.smoothTransition (2 * 1) = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    have h2 : Real.smoothTransition (2 * 1 - 1) = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    have h3 := rootValue_mem hi hQ ⟨i.val, by omega⟩
    rw [rootValue_eq hn, withPoint_self, zero_add, he] at h3
    have h4 := mul_mul_of_det_eq_zero (conjTranspose_mem_singularMatrices
      (hM Q ▸ adjugate_mem_singularMatrices h3)).2 (M Q)
    simp only [h1, h2, Complex.ofReal_one, sub_self, zero_mul, zero_add, one_mul, zero_smul,
      Complex.exp_log (pow_ne_zero 2 hκ0), smul_mul, Matrix.mul_smul, h4, smul_smul, ← add_smul]
    convert one_smul ℂ _ using 2
    field_simp
    ring

/-- The values of a multiple. -/
theorem value_smul (x : ℂ) (p : ℂ[X]) (P : Matrix (Fin 2) (Fin 2) ℂ[X]) :
    value x (p • P) = p.eval x • value x P := by
  ext a b
  simp [value]

/-- The values of the cubic model for a multiple of the projection. -/
theorem value_cubicModel_smul {e κ : ℂ} {Q : Matrix (Fin 2) (Fin 2) ℂ[X]}
    (h1 : (kernelProjection κ e Q).trace = 1) (h2 : (kernelProjection κ e Q).det = 0) (t x : ℂ) :
    value x (cubicModel e e κ Q (t • kernelProjection κ e Q)) =
      (x - e) • value x Q + t • value x (reduced κ e Q) := by
  have h3 := mul_self_of_trace_eq_one h1 h2
  have ha : ∀ P P', value x (P + P') = value x P + value x P' := fun _ _ => map_add _ _ _
  rw [cubicModel, reduced]
  generalize kernelProjection κ e Q = P at h3 ⊢
  have h4 : (1 - P) * t • P = 0 := by
    rw [Matrix.mul_smul, sub_mul, one_mul, h3, sub_self, smul_zero]
  rw [h4, trace_zero, C_0, mul_zero, zero_smul, sub_zero, ha, value_smul, value_mul, ha,
    value_mul,
    value_mul, value_mapMatrix_C, value_mapMatrix_C, value_mapMatrix_C, add_mul, Matrix.mul_assoc,
    h4, Matrix.mul_smul, Matrix.mul_assoc, h3]
  simp

/-- **The values of the points of the core.** -/
theorem value_clusterCore (hi : Injective (withPoint i 0)) (η : ℝ) {Q : Slice n}
    (hQ : Q ∈ fibre n (withPoint i 0)) (x : ℂ) :
    value (x + place (withPoint i 0)) (blockPolynomial (clusterCore i η Q)) =
      x • value (x + place (withPoint i 0)) (shifted (place (withPoint i 0)) Q) -
        (η : ℂ) ^ 2 • value (x + place (withPoint i 0))
          (reduced (rootWeight (withPoint i 0) ⟨i.val, by omega⟩) (place (withPoint i 0))
            (shifted (place (withPoint i 0)) Q)) := by
  have hn : 1 ≤ n := by have := i.2; omega
  obtain ⟨h1, h2⟩ := coreProjection_spec hi hQ
  have h3 := mul_self_of_trace_eq_one h1 h2
  have h4 := blockPolynomial_cubicChart hn hi hQ ⟨i.val, by omega⟩
    (-(η : ℂ) ^ 2 • coreProjection i Q)
  rw [withPoint_self, zero_add] at h4
  rw [clusterCore_eq, coreChart, h4]
  exact (value_cubicModel_smul h1 h2 _ _).trans
    (by rw [add_sub_cancel_right, neg_smul, sub_eq_add_neg])

/-- They are multiples of those of the point beneath, but for the middle one. -/
theorem value_clusterCore_of_ne_zero (hi : Injective (withPoint i 0)) (η : ℝ) {Q : Slice n}
    (hQ : Q ∈ fibre n (withPoint i 0)) {x : ℂ} (hx : x ≠ 0) :
    value (x + place (withPoint i 0)) (blockPolynomial (clusterCore i η Q)) =
      value (x + place (withPoint i 0)) (shifted (place (withPoint i 0)) Q) *
        (x • 1 - ((η : ℂ) ^ 2 * x⁻¹) • coreProjection i Q) := by
  have h1 := det_shifted_eq_mul (by have := i.2; omega) hQ ⟨i.val, by omega⟩
  rw [withPoint_self, zero_add] at h1
  have h2 := congrArg (value (x + place (withPoint i 0)))
    (smul_reduced (κ := rootWeight (withPoint i 0) ⟨i.val, by omega⟩) h1)
  rw [value_smul, value_mul, value_mapMatrix_C, eval_sub, eval_X, eval_C,
    add_sub_cancel_right] at h2
  rw [value_clusterCore hi η hQ, mul_sub, Matrix.mul_smul, mul_one, Matrix.mul_smul, coreProjection,
    ← h2, smul_smul, mul_assoc, inv_mul_cancel₀ hx, mul_one]

/-- The middle one is a derivative. -/
theorem value_clusterCore_zero (hi : Injective (withPoint i 0)) (η : ℝ) {Q : Slice n}
    (hQ : Q ∈ fibre n (withPoint i 0)) :
    value (place (withPoint i 0)) (blockPolynomial (clusterCore i η Q)) =
      (-(η : ℂ) ^ 2) • (value (place (withPoint i 0))
          ((shifted (place (withPoint i 0)) Q).map derivative) * coreProjection i Q) := by
  have h := value_clusterCore hi η hQ 0
  rw [zero_add, zero_smul, zero_sub] at h
  rw [h, reduced, value_mul, value_mapMatrix_C, neg_smul]
  congr 3
  ext a b
  have h1 := congrArg (Polynomial.eval (place (withPoint i 0)))
    (divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative
      (shifted (place (withPoint i 0)) Q a b) (place (withPoint i 0)))
  simpa [value] using h1

/-- Functions of a tuple with a pair inserted. -/
theorem apply_insertPair {α β : Type*} (f : α → β) (z : Fin (2 * n) → α) (p q : α)
    (k : Fin (2 * (n + 1))) : f (insertPair z p q k) = insertPair (f ∘ z) (f p) (f q) k := by
  unfold insertPair
  split_ifs <;> rfl

/-- The three close points do not move the centre. -/
theorem centred_insertPair (i : Fin n) (w : ℂ) (k : Fin (2 * (n + 1))) :
    centred (insertPair (withPoint i (-w)) 0 w) k =
      insertPair (withPoint i (-w)) 0 w k + place (withPoint i 0) := by
  have h1 : ∀ w, ∑ k, withPoint i w k = w + ∑ k ∈ Finset.univ \ {⟨i.val, by omega⟩},
      (symmetricPoints n k : ℂ) := fun w => Finset.sum_update_of_mem (Finset.mem_univ _) _ _
  have h2 : ∑ k, insertPair (withPoint i (-w)) 0 w k = 0 + w + ∑ k, withPoint i (-w) k :=
    congrArg Multiplicative.toAdd (prod_insertPair Multiplicative.ofAdd _ _ _)
  rw [centred, h2, h1, place, h1]
  push_cast
  ring

/-- **The values on the core are homotopic to those of the fibre beneath it**: at the three close
points to the value at the double point, with the orthogonal lines in the middle. -/
theorem exists_coreHomotopy_insertPair (i : Fin n) (hi : Injective (withPoint i 0)) {η : ℝ}
    (hη : 0 < η) (hη' : ∀ k, withPoint i 0 k ≠ 0 → η < ‖withPoint i 0 k‖) :
    ∃ w : ℝ × Slice n → Fin (2 * (n + 1)) → Matrix (Fin 2) (Fin 2) ℂ, ContDiff ℝ ∞ w ∧
      ∀ Q ∈ fibre n (withPoint i 0), (∀ r ∈ Icc (0 : ℝ) 1, ∀ k, w (r, Q) k ∈ singularMatrices) ∧
        w (0, Q) = rootValue (insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ)) (clusterCore i η Q) ∧
        w (1, Q) = insertPair (rootValue (withPoint i 0) Q)
          (rootValue (withPoint i 0) Q ⟨i.val, by omega⟩).adjugateᴴ
          (rootValue (withPoint i 0) Q ⟨i.val, by omega⟩) := by
  have hn : 1 ≤ n := by have := i.2; omega
  have h0 : ∀ Q, rootValue (withPoint i 0) Q ⟨i.val, by omega⟩ =
      value (place (withPoint i 0)) (shifted (place (withPoint i 0)) Q) := fun Q => by
    rw [rootValue_eq hn, withPoint_self, zero_add]
  -- the two outer ones of the three close points
  have h1 : ∀ s : ℂ, s ^ 2 = η ^ 2 → s ≠ 0 → ‖s‖ = η → ∃ w : ℝ × Slice n → _, ContDiff ℝ ∞ w ∧
      ∀ Q ∈ fibre n (withPoint i 0), (∀ r ∈ Icc (0 : ℝ) 1, w (r, Q) ∈ singularMatrices) ∧
        w (0, Q) = value (s + place (withPoint i 0)) (blockPolynomial (clusterCore i η Q)) ∧
        w (1, Q) = rootValue (withPoint i 0) Q ⟨i.val, by omega⟩ := fun s hs hs0 hs' => by
    obtain ⟨w, hw, h⟩ := exists_meetingValue hi hs0 fun k hk => hs'.trans_lt (hη' k hk)
    refine ⟨w, hw, fun Q hQ => ⟨(h Q hQ).1, (h Q hQ).2.1.trans ?_, (h Q hQ).2.2.trans (h0 Q).symm⟩⟩
    rw [value_clusterCore_of_ne_zero hi η hQ hs0, ← hs, sq s, mul_assoc, mul_inv_cancel₀ hs0,
      mul_one, ← smul_sub, Matrix.mul_smul]
  have hη0 : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hη.ne'
  have h2 : ∀ k, ∃ w : ℝ × Slice n → _, ContDiff ℝ ∞ w ∧
      ∀ Q ∈ fibre n (withPoint i 0), (∀ r ∈ Icc (0 : ℝ) 1, w (r, Q) ∈ singularMatrices) ∧
        w (0, Q) = value (withPoint i (-η) k + place (withPoint i 0))
          (blockPolynomial (clusterCore i η Q)) ∧
        w (1, Q) = rootValue (withPoint i 0) Q k := fun k => by
    by_cases hk : k = ⟨i.val, by omega⟩
    · subst hk
      rw [withPoint_self]
      exact h1 _ (neg_sq _) (neg_ne_zero.2 hη0) (by
        rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hη.le])
    · have h3 : withPoint i (-η) k = withPoint i 0 k := by
        rw [withPoint, withPoint, update_of_ne hk, update_of_ne hk]
      have h4 : withPoint i 0 k ≠ 0 := fun h => hk (hi (h.trans (withPoint_self i 0).symm))
      obtain ⟨w, hw, h⟩ := exists_otherValue hi η h4 (by
        rw [abs_of_pos hη]
        exact hη' k h4)
      refine ⟨w, hw, fun Q hQ => ⟨(h Q hQ).1, (h Q hQ).2.1.trans ?_, (h Q hQ).2.2⟩⟩
      rw [h3, value_clusterCore_of_ne_zero hi η hQ h4, rootValue_eq hn]
  choose z hz hz' using h2
  obtain ⟨p, hp, hp'⟩ := exists_turningValue hi hη.ne'
  obtain ⟨q, hq, hq'⟩ := h1 η rfl hη0 (by rw [Complex.norm_real, Real.norm_of_nonneg hη.le])
  refine ⟨fun x => insertPair (fun k => z k x) (p x) (q x), contDiff_pi.2 fun k => ?_,
    fun Q hQ => ⟨fun r hr k => ?_, ?_, ?_⟩⟩
  · unfold insertPair
    split_ifs
    · exact hz _
    · exact hp
    · exact hq
    · exact hz _
  · dsimp only
    unfold insertPair
    split_ifs
    · exact (hz' _ Q hQ).1 r hr
    · exact (hp' Q hQ).1 r hr
    · exact (hq' Q hQ).1 r hr
    · exact (hz' _ Q hQ).1 r hr
  · funext k
    rw [rootValue, centred_insertPair, apply_insertPair fun x => value (x + place (withPoint i 0))
      (blockPolynomial (clusterCore i η Q))]
    dsimp only
    rw [(hp' Q hQ).2.1, (hq' Q hQ).2.1, zero_add, value_clusterCore_zero hi η hQ]
    exact congrFun (congrArg (insertPair · _ _) (funext fun k => (hz' k Q hQ).2.1)) k
  · dsimp only
    rw [(hp' Q hQ).2.2, (hq' Q hQ).2.2, h0]
    exact congrArg (insertPair · _ _) (funext fun k => (hz' k Q hQ).2.2)

/-- The values along a snake that turns at the last point on the left. -/
theorem snakeValue_eq_insertPair {i : Fin n} (h : i.val + 1 = n)
    (v : Fin (2 * n) → Matrix (Fin 2) (Fin 2) ℂ) :
    snakeValue ⟨i.val, by omega⟩ v = insertPair v (v ⟨i.val, by omega⟩).adjugateᴴ
      (v ⟨i.val, by omega⟩) := by
  funext k
  dsimp only [snakeValue, insertPair]
  split_ifs <;>
    first
    | rfl
    | exact congrArg v (Fin.ext (by dsimp only; omega))
    | exact absurd h (by omega)

/-- **The values on the core are homotopic to those along a snake**, for the last point on the
left. -/
theorem exists_coreHomotopy {i : Fin n} (h : i.val + 1 = n) (hi : Injective (withPoint i 0)) {η : ℝ}
    (hη : 0 < η) (hη' : ∀ k, withPoint i 0 k ≠ 0 → η < ‖withPoint i 0 k‖) :
    ∃ w : ℝ × Slice n → Fin (2 * (n + 1)) → Matrix (Fin 2) (Fin 2) ℂ, ContDiff ℝ ∞ w ∧
      ∀ Q ∈ fibre n (withPoint i 0), (∀ r ∈ Icc (0 : ℝ) 1, ∀ k, w (r, Q) k ∈ singularMatrices) ∧
        w (0, Q) = rootValue (insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ)) (clusterCore i η Q) ∧
        w (1, Q) = snakeValue ⟨i.val, by omega⟩ (rootValue (withPoint i 0) Q) := by
  obtain ⟨w, hw, h1⟩ := exists_coreHomotopy_insertPair i hi hη hη'
  exact ⟨w, hw, fun Q hQ => ⟨(h1 Q hQ).1, (h1 Q hQ).2.1,
    (h1 Q hQ).2.2.trans (snakeValue_eq_insertPair h _).symm⟩⟩

end SeidelSmith
