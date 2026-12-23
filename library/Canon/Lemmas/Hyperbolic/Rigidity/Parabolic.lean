/-
Commuting independent elements of a group of isometries of hyperbolic 3-space that acts freely
and properly discontinuously are parabolic Möbius transformations.
-/
import Canon.Lemmas.Hyperbolic.CommutingPair
import Canon.Lemmas.Hyperbolic.CuspBound
import Canon.Lemmas.Hyperbolic.CuspModel

/-!
# Commuting independent isometries preserve the orientation and are parabolic

Let `Γ` be a group of isometries of hyperbolic 3-space that acts freely and such that every
closed ball meets only finitely many of its translates, and let `a`, `b` be commuting elements
of `Γ` with `a ^ m * b ^ n = 1` only for `m = n = 0`.  Then `a` is the Möbius transformation of a
matrix of `SL(2, ℂ)` of trace `2`: it preserves the orientation and is parabolic.

* `Hyperbolic.coe_eq_or_eq_neg_of_moebius_eq`: matrices with the same Möbius transformation are
  equal up to sign.
* `Hyperbolic.exists_eq_translation_of_commute_translation`: a Möbius transformation that
  commutes with a translation other than the identity is a translation.
* `Hyperbolic.im_mul_conj_eq_zero_of_commute_translation`: an isometry that reverses the
  orientation and commutes with two translations: the two translation vectors are proportional
  over the real numbers.
* `Hyperbolic.exists_zsmul_add_zsmul_eq_zero_of_conj_translation_mem`: two translations in a
  conjugate of `Γ` whose vectors are proportional over the real numbers have a common power.
* `Hyperbolic.exists_moebius_trace_eq_two_of_commute`: the statement above.
-/

open Complex ComplexConjugate Matrix Metric Set

noncomputable section

namespace Hyperbolic

open UpperHalfSpace

/-- Two matrices of `SL(2, ℂ)` with the same Möbius transformation are equal up to sign. -/
theorem coe_eq_or_eq_neg_of_moebius_eq {A B : SpecialLinearGroup (Fin 2) ℂ}
    (h : moebius A = moebius B) :
    (A : Matrix (Fin 2) (Fin 2) ℂ) = B ∨ (A : Matrix (Fin 2) (Fin 2) ℂ) = -B :=
  eq_or_eq_neg_of_forall_smul_eq A B fun p =>
    congrArg (fun f : UpperHalfSpace ≃ᵢ UpperHalfSpace => f p) h

/-- A matrix of `SL(2, ℂ)` and its negative have the same Möbius transformation. -/
theorem moebius_neg_matrix (A : SpecialLinearGroup (Fin 2) ℂ) : moebius (-A) = moebius A :=
  IsometryEquiv.ext fun p => sl_neg_smul A p

/-- The entries of the product of a matrix of `SL(2, ℂ)` with the matrix of a translation, on
either side. -/
theorem mul_translationMatrix_apply (K : SpecialLinearGroup (Fin 2) ℂ) (w : ℂ) :
    ((K * translationMatrix w) 0 0 = K 0 0 ∧ (K * translationMatrix w) 0 1 = K 0 0 * w + K 0 1 ∧
      (K * translationMatrix w) 1 0 = K 1 0 ∧ (K * translationMatrix w) 1 1 = K 1 0 * w + K 1 1) ∧
    ((translationMatrix w * K) 0 0 = K 0 0 + w * K 1 0 ∧
      (translationMatrix w * K) 0 1 = K 0 1 + w * K 1 1 ∧
      (translationMatrix w * K) 1 0 = K 1 0 ∧ (translationMatrix w * K) 1 1 = K 1 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := Geodesic.mul_entries K (translationMatrix w)
  obtain ⟨h5, h6, h7, h8⟩ := Geodesic.mul_entries (translationMatrix w) K
  have e1 : translationMatrix w 0 0 = 1 := rfl
  have e2 : translationMatrix w 0 1 = w := rfl
  have e3 : translationMatrix w 1 0 = 0 := rfl
  have e4 : translationMatrix w 1 1 = 1 := rfl
  simp only [e1, e2, e3, e4, mul_one, mul_zero, add_zero, zero_add, one_mul, zero_mul]
    at h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩

/-- A Möbius transformation that commutes with a translation other than the identity is a
translation. -/
theorem exists_eq_translation_of_commute_translation {K : SpecialLinearGroup (Fin 2) ℂ} {w : ℂ}
    (hw : w ≠ 0) (h : moebius K * translation w = translation w * moebius K) :
    ∃ v : ℂ, moebius K = translation v := by
  rw [← moebius_translationMatrix, ← map_mul, ← map_mul] at h
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩ := mul_translationMatrix_apply K w
  have hdet := Geodesic.det_eq K
  have key : K 1 0 = 0 ∧ K 0 0 = K 1 1 := by
    rcases coe_eq_or_eq_neg_of_moebius_eq h with e | e
    · have e00 := congrFun (congrFun e 0) 0
      have e01 := congrFun (congrFun e 0) 1
      rw [h1, h5] at e00
      rw [h2, h6] at e01
      have hc : K 1 0 = 0 := by
        have : w * K 1 0 = 0 := by linear_combination -e00
        exact (mul_eq_zero.1 this).resolve_left hw
      refine ⟨hc, ?_⟩
      have : w * (K 0 0 - K 1 1) = 0 := by linear_combination e01
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hw)
    · exfalso
      have e00 := congrFun (congrFun e 0) 0
      have e10 := congrFun (congrFun e 1) 0
      simp only [Matrix.neg_apply] at e00 e10
      rw [h1, h5] at e00
      rw [h3, h7] at e10
      have hc : K 1 0 = 0 := by linear_combination e10 / 2
      have ha : K 0 0 = 0 := by
        rw [hc] at e00
        linear_combination e00 / 2
      rw [ha, hc] at hdet
      simp at hdet
  obtain ⟨hc, had⟩ := key
  rw [hc, ← had] at hdet
  have ha : K 0 0 * K 0 0 = 1 := by linear_combination hdet
  have ha' : K 0 0 = 1 ∨ K 0 0 = -1 := mul_self_eq_one_iff.1 ha
  rcases ha' with h1' | h1'
  · refine ⟨K 0 1, ?_⟩
    rw [← moebius_translationMatrix]
    congr 1
    exact Geodesic.ext_entries h1' rfl hc (by rw [← had, h1']; rfl)
  · refine ⟨-K 0 1, ?_⟩
    rw [← moebius_translationMatrix, ← moebius_neg_matrix (translationMatrix _)]
    congr 1
    have e1 : translationMatrix (-K 0 1) 0 0 = 1 := rfl
    have e2 : translationMatrix (-K 0 1) 0 1 = -K 0 1 := rfl
    have e3 : translationMatrix (-K 0 1) 1 0 = 0 := rfl
    have e4 : translationMatrix (-K 0 1) 1 1 = 1 := rfl
    refine Geodesic.ext_entries ?_ ?_ ?_ ?_ <;>
      simp only [SpecialLinearGroup.coe_neg, Matrix.neg_apply, e1, e2, e3, e4, neg_neg, neg_zero]
    · exact h1'
    · exact hc
    · rw [← had, h1']

/-- An isometry `moebius M * reflection`, which reverses the orientation, that commutes with the
translation by `w`: the square of the upper left entry of `M` times `conj w` is `w`. -/
theorem sq_mul_conj_eq_of_commute_translation {M : SpecialLinearGroup (Fin 2) ℂ} {w : ℂ}
    (h : moebius M * reflection * translation w = translation w * (moebius M * reflection)) :
    M 0 0 ^ 2 * conj w = w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have h' : moebius (M * translationMatrix (conj w)) = moebius (translationMatrix w * M) := by
    rw [map_mul, map_mul, moebius_translationMatrix, moebius_translationMatrix]
    have hrt : reflection * translation w = translation (conj w) * reflection := by
      rw [← reflection_mul_translation_mul_reflection, mul_assoc, reflection_mul_reflection,
        mul_one]
    have h1 : moebius M * translation (conj w) * reflection =
        translation w * moebius M * reflection := by
      rw [mul_assoc, ← hrt, ← mul_assoc, h, mul_assoc]
    exact mul_right_cancel h1
  obtain ⟨⟨h1, h2, h3, -⟩, -⟩ := mul_translationMatrix_apply M (conj w)
  obtain ⟨-, h5, h6, h7, -⟩ := mul_translationMatrix_apply M w
  have hdet := Geodesic.det_eq M
  rcases coe_eq_or_eq_neg_of_moebius_eq h' with e | e
  · have e00 := congrFun (congrFun e 0) 0
    have e01 := congrFun (congrFun e 0) 1
    rw [h1, h5] at e00
    rw [h2, h6] at e01
    have hc : M 1 0 = 0 := by
      have : w * M 1 0 = 0 := by linear_combination -e00
      exact (mul_eq_zero.1 this).resolve_left hw
    rw [hc, mul_zero, sub_zero] at hdet
    linear_combination M 0 0 * e01 + w * hdet
  · exfalso
    have e00 := congrFun (congrFun e 0) 0
    have e10 := congrFun (congrFun e 1) 0
    simp only [Matrix.neg_apply] at e00 e10
    rw [h1, h5] at e00
    rw [h3, h7] at e10
    have hc : M 1 0 = 0 := by linear_combination e10 / 2
    have ha : M 0 0 = 0 := by
      rw [hc] at e00
      linear_combination e00 / 2
    rw [ha, hc] at hdet
    simp at hdet

/-- An isometry that reverses the orientation and commutes with two translations: the two
translation vectors are proportional over the real numbers. -/
theorem im_mul_conj_eq_zero_of_commute_translation {M : SpecialLinearGroup (Fin 2) ℂ} {w₁ w₂ : ℂ}
    (h₁ : moebius M * reflection * translation w₁ = translation w₁ * (moebius M * reflection))
    (h₂ : moebius M * reflection * translation w₂ = translation w₂ * (moebius M * reflection)) :
    (w₁ * conj w₂).im = 0 := by
  have e₁ := sq_mul_conj_eq_of_commute_translation h₁
  have e₂ := sq_mul_conj_eq_of_commute_translation h₂
  rw [← Complex.conj_eq_iff_im, map_mul, Complex.conj_conj]
  linear_combination conj w₂ * e₁ - conj w₁ * e₂

/-- Two translations in a conjugate of a group of isometries for which every closed ball meets
only finitely many of its translates: if the translation vectors are proportional over the real
numbers, then some power of the second translation, with nonzero exponent, is a power of the
first. -/
theorem exists_zsmul_add_zsmul_eq_zero_of_conj_translation_mem
    {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hpd : ∀ (c : UpperHalfSpace) (r : ℝ), {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ Γ ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite)
    (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) {w₁ w₂ : ℂ} (hw₁ : w₁ ≠ 0)
    (h₁ : h * translation w₁ * h⁻¹ ∈ Γ) (h₂ : h * translation w₂ * h⁻¹ ∈ Γ)
    (him : (w₁ * conj w₂).im = 0) :
    ∃ m n : ℤ, n ≠ 0 ∧ (m : ℂ) * w₁ + n * w₂ = 0 := by
  have hN : normSq w₁ ≠ 0 := fun h0 => hw₁ (normSq_eq_zero.1 h0)
  set ρ : ℝ := (w₂ * conj w₁).re / normSq w₁ with hρdef
  have hρ : w₂ = (ρ : ℂ) * w₁ := by
    have him' : (w₂ * conj w₁).im = 0 := by
      have : w₂ * conj w₁ = conj (w₁ * conj w₂) := by
        rw [map_mul, Complex.conj_conj, mul_comm]
      rw [this, Complex.conj_im, him, neg_zero]
    have h1 : w₂ * conj w₁ = (((w₂ * conj w₁).re : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simp [him'])
    have h2 : w₁ * conj w₁ = ((normSq w₁ : ℝ) : ℂ) := Complex.mul_conj w₁
    have hN' : ((normSq w₁ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hN
    rw [hρdef, Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff hN', ← h1, ← h2]
    ring
  set u : ℤ → ℂ := fun n => ((n * ρ - round (n * ρ) : ℝ) : ℂ) * w₁ with hu
  set F : ℤ → UpperHalfSpace ≃ᵢ UpperHalfSpace := fun n => h * translation (u n) * h⁻¹ with hF
  have hFmem : ∀ n, F n ∈ Γ := fun n => by
    have e : F n = (h * translation w₂ * h⁻¹) ^ n *
        (h * translation w₁ * h⁻¹) ^ (-round (n * ρ)) := by
      rw [conj_zpow, conj_zpow, translation_zpow, translation_zpow]
      have e1 : h * translation (n * w₂) * h⁻¹ * (h * translation ((-round (n * ρ) : ℤ) * w₁) * h⁻¹)
          = h * (translation (n * w₂) * translation ((-round (n * ρ) : ℤ) * w₁)) * h⁻¹ := by
        group
      rw [e1, ← translation_add]
      show h * translation (u n) * h⁻¹ = _
      congr 3
      rw [hu, hρ]
      push_cast
      ring
    rw [e]
    exact Γ.mul_mem (Γ.zpow_mem h₂ _) (Γ.zpow_mem h₁ _)
  have hdist : ∀ n, dist (F n (h basePoint)) (h basePoint) ≤ 1 + normSq w₁ := fun n => by
    have e1 : F n (h basePoint) = h (translationMatrix (u n) • basePoint) := by
      show h (translation (u n) (h⁻¹ (h basePoint))) = _
      rw [show h⁻¹ (h basePoint) = basePoint from h.symm_apply_apply basePoint,
        ← moebius_translationMatrix, moebius_apply]
    rw [e1, h.dist_eq, dist_comm]
    refine (dist_basePoint_smul_le _).trans ?_
    have e00 : translationMatrix (u n) 0 0 = 1 := rfl
    have e01 : translationMatrix (u n) 0 1 = u n := rfl
    have e10 : translationMatrix (u n) 1 0 = 0 := rfl
    have e11 : translationMatrix (u n) 1 1 = 1 := rfl
    rw [e00, e01, e10, e11, normSq_one, normSq_zero]
    have h3 : normSq (u n) ≤ normSq w₁ := by
      rw [hu]
      show normSq (((n * ρ - round (n * ρ) : ℝ) : ℂ) * w₁) ≤ normSq w₁
      rw [normSq_mul, normSq_ofReal]
      have h4 := abs_sub_round ((n : ℝ) * ρ)
      have h5 : ((n : ℝ) * ρ - round ((n : ℝ) * ρ)) * ((n : ℝ) * ρ - round ((n : ℝ) * ρ)) ≤ 1 := by
        have := abs_le.1 h4
        nlinarith [this.1, this.2]
      have h6 := normSq_nonneg w₁
      nlinarith
    have h6 := normSq_nonneg w₁
    linarith
  have hmem : ∀ n, F n ∈ {g : UpperHalfSpace ≃ᵢ UpperHalfSpace | g ∈ Γ ∧
      (g '' closedBall (h basePoint) (1 + normSq w₁) ∩
        closedBall (h basePoint) (1 + normSq w₁)).Nonempty} := fun n =>
    ⟨hFmem n, F n (h basePoint),
      ⟨_, mem_closedBall_self (by have := normSq_nonneg w₁; linarith), rfl⟩,
      mem_closedBall.2 (hdist n)⟩
  have hninj : ¬ Function.Injective F := fun hinj =>
    Set.infinite_of_injective_forall_mem hinj hmem (hpd _ _)
  obtain ⟨n, n', hFn, hne⟩ := Function.not_injective_iff.1 hninj
  have hun : u n = u n' := by
    have h1 : translation (u n) = translation (u n') := by
      have h2 : h * translation (u n) * h⁻¹ = h * translation (u n') * h⁻¹ := hFn
      exact mul_left_cancel (mul_right_cancel h2)
    exact translation_injective h1
  refine ⟨-(round (n * ρ) - round (n' * ρ)), n - n', sub_ne_zero.2 hne, ?_⟩
  have h3 : ((n * ρ - round (n * ρ) : ℝ) : ℂ) = ((n' * ρ - round (n' * ρ) : ℝ) : ℂ) :=
    mul_right_cancel₀ hw₁ hun
  rw [hρ]
  push_cast at h3 ⊢
  linear_combination w₁ * h3

/-- Let `Γ` be a group of isometries of hyperbolic 3-space that acts freely and such that every
closed ball meets only finitely many of its translates. If `Γ` contains two commuting Möbius
transformations `moebius A`, `moebius B` with `moebius A ^ m * moebius B ^ n = 1` only for
`m = n = 0`, then `moebius A` is conjugate, by a Möbius transformation, to the translation by
`1`. -/
theorem exists_moebius_eq_conj_translation_of_commute
    {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hfree : ∀ g ∈ Γ, ∀ p : UpperHalfSpace, g p = p → g = 1)
    (hpd : ∀ (c : UpperHalfSpace) (r : ℝ), {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ Γ ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite)
    {A B : SpecialLinearGroup (Fin 2) ℂ} (hA : moebius A ∈ Γ) (hB : moebius B ∈ Γ)
    (hab : moebius A * moebius B = moebius B * moebius A)
    (hind : ∀ m n : ℤ, moebius A ^ m * moebius B ^ n = 1 → m = 0 ∧ n = 0) :
    ∃ P : SpecialLinearGroup (Fin 2) ℂ,
      moebius A = moebius P * translation 1 * (moebius P)⁻¹ := by
  have hne : moebius A ≠ 1 := fun h1 => by
    have h2 := (hind 1 0 (by rw [zpow_one, zpow_zero, mul_one, h1])).1
    exact one_ne_zero h2
  by_cases htr : (A : Matrix (Fin 2) (Fin 2) ℂ).trace.im = 0 ∧
      |(A : Matrix (Fin 2) (Fin 2) ℂ).trace.re| ≤ 2
  · obtain ⟨him, hre⟩ := htr
    rcases hre.lt_or_eq with hlt | heq
    · exfalso
      rw [Matrix.trace_fin_two] at him hlt
      obtain ⟨p, hp⟩ := (exists_smul_eq_self_iff A).2 (Or.inr (Or.inr ⟨him, hlt⟩))
      exact hne (hfree _ hA p hp)
    · have h2 : (A : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 ∨
          (A : Matrix (Fin 2) (Fin 2) ℂ).trace = -2 := by
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 2) |>.1 heq with h | h
        · exact Or.inl (Complex.ext (by rw [h]; rfl) (by rw [him]; rfl))
        · exact Or.inr (Complex.ext (by rw [h]; rfl) (by rw [him]; simp))
      obtain ⟨P, hP⟩ := (exists_moebius_eq_conj_translation_iff A).2 ⟨hne, h2⟩
      exact ⟨P, by rw [← moebius_affineMatrix_zero_one, ← hP]⟩
  · exfalso
    obtain ⟨u, hu, P, hP⟩ := (exists_moebius_eq_conj_dilation_iff A).2 htr
    rw [hP] at hA hab hind
    exact not_commute_conj_dilation hpd hu P B hA hB hab hind

/-- The trace of a conjugate of the matrix of a translation is `2`. -/
theorem trace_conj_translationMatrix (P : SpecialLinearGroup (Fin 2) ℂ) (u : ℂ) :
    (P * translationMatrix u * P⁻¹) 0 0 + (P * translationMatrix u * P⁻¹) 1 1 = 2 := by
  obtain ⟨h00, -, -, h11⟩ := conj_translationMatrix_apply P u
  rw [h00, h11]
  ring

/-- **Commuting independent elements of the group of a complete hyperbolic 3-manifold preserve
the orientation and are parabolic.** Let `Γ` be a group of isometries of hyperbolic 3-space that
acts freely and such that every closed ball meets only finitely many of its translates. If `a`
and `b` are commuting elements of `Γ` with `a ^ m * b ^ n = 1` only for `m = n = 0`, then `a` is
the Möbius transformation of a matrix of trace `2`. -/
theorem exists_moebius_trace_eq_two_of_commute
    {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hfree : ∀ g ∈ Γ, ∀ p : UpperHalfSpace, g p = p → g = 1)
    (hpd : ∀ (c : UpperHalfSpace) (r : ℝ), {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ Γ ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite)
    {a b : UpperHalfSpace ≃ᵢ UpperHalfSpace} (ha : a ∈ Γ) (hb : b ∈ Γ) (hab : a * b = b * a)
    (hind : ∀ m n : ℤ, a ^ m * b ^ n = 1 → m = 0 ∧ n = 0) :
    ∃ A : SpecialLinearGroup (Fin 2) ℂ, a = moebius A ∧ A 0 0 + A 1 1 = 2 := by
  obtain ⟨A₂, hA₂⟩ := exists_moebius_eq_mul_self a
  obtain ⟨B₂, hB₂⟩ := exists_moebius_eq_mul_self b
  have hc : Commute a b := hab
  have hcomm : moebius A₂ * moebius B₂ = moebius B₂ * moebius A₂ := by
    rw [← hA₂, ← hB₂]
    exact (hc.mul_left hc).mul_right (hc.mul_left hc)
  have hind₂ : ∀ m n : ℤ, moebius A₂ ^ m * moebius B₂ ^ n = 1 → m = 0 ∧ n = 0 := fun m n h => by
    rw [← hA₂, ← hB₂, ← pow_two, ← pow_two, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
      ← zpow_mul] at h
    have h1 := hind _ _ h
    omega
  obtain ⟨P, hP⟩ := exists_moebius_eq_conj_translation_of_commute hfree hpd
    (hA₂ ▸ Γ.mul_mem ha ha) (hB₂ ▸ Γ.mul_mem hb hb) hcomm hind₂
  -- the square of `b` is a conjugate of a translation
  have hβ : ∃ v : ℂ, moebius B₂ = moebius P * translation v * (moebius P)⁻¹ := by
    have h1 : moebius (P⁻¹ * B₂ * P) * translation 1 = translation 1 * moebius (P⁻¹ * B₂ * P) := by
      have h2 : translation 1 = (moebius P)⁻¹ * moebius A₂ * moebius P := by
        rw [hP]
        group
      rw [h2, map_mul, map_mul, map_inv]
      calc (moebius P)⁻¹ * moebius B₂ * moebius P * ((moebius P)⁻¹ * moebius A₂ * moebius P)
          = (moebius P)⁻¹ * (moebius B₂ * moebius A₂) * moebius P := by group
        _ = (moebius P)⁻¹ * (moebius A₂ * moebius B₂) * moebius P := by rw [hcomm]
        _ = (moebius P)⁻¹ * moebius A₂ * moebius P *
            ((moebius P)⁻¹ * moebius B₂ * moebius P) := by group
    obtain ⟨v, hv⟩ := exists_eq_translation_of_commute_translation one_ne_zero h1
    refine ⟨v, ?_⟩
    rw [← hv, map_mul, map_mul, map_inv]
    group
  obtain ⟨v, hv⟩ := hβ
  -- `a` commutes with the squares of `a` and of `b`
  have haα : a * moebius A₂ = moebius A₂ * a := by
    rw [← hA₂]
    exact ((Commute.refl a).mul_right (Commute.refl a))
  have haβ : a * moebius B₂ = moebius B₂ * a := by
    rw [← hB₂]
    exact (hc.mul_right hc)
  have hconj : ∀ w : ℂ, a * (moebius P * translation w * (moebius P)⁻¹) =
      moebius P * translation w * (moebius P)⁻¹ * a →
      (moebius P)⁻¹ * a * moebius P * translation w =
        translation w * ((moebius P)⁻¹ * a * moebius P) := fun w h => by
    calc (moebius P)⁻¹ * a * moebius P * translation w
        = (moebius P)⁻¹ * (a * (moebius P * translation w * (moebius P)⁻¹)) * moebius P := by
          group
      _ = (moebius P)⁻¹ * (moebius P * translation w * (moebius P)⁻¹ * a) * moebius P := by
          rw [h]
      _ = translation w * ((moebius P)⁻¹ * a * moebius P) := by group
  have h1 := hconj 1 (hP ▸ haα)
  have hv' := hconj v (hv ▸ haβ)
  obtain ⟨M, hM | hM⟩ := exists_moebius_eq_or_eq_mul_reflection a
  · -- the orientation-preserving case
    have h2 : moebius (P⁻¹ * M * P) * translation 1 = translation 1 * moebius (P⁻¹ * M * P) := by
      rw [map_mul, map_mul, map_inv, ← hM]
      exact h1
    obtain ⟨u, hu⟩ := exists_eq_translation_of_commute_translation one_ne_zero h2
    refine ⟨P * translationMatrix u * P⁻¹, ?_, trace_conj_translationMatrix P u⟩
    rw [map_mul, map_mul, map_inv, moebius_translationMatrix, ← hu, map_mul, map_mul, map_inv,
      ← hM]
    group
  · -- the orientation-reversing case does not occur
    exfalso
    have e : (moebius P)⁻¹ * a * moebius P =
        moebius (P⁻¹ * M * SpecialLinearGroup.map (starRingEnd ℂ) P) * reflection := by
      have e1 : reflection * moebius P =
          moebius (SpecialLinearGroup.map (starRingEnd ℂ) P) * reflection := by
        rw [← reflection_mul_moebius_mul_reflection, mul_assoc, reflection_mul_reflection,
          mul_one]
      rw [hM, map_mul, map_mul, map_inv, mul_assoc, mul_assoc, e1]
      simp only [mul_assoc]
    rw [e] at h1 hv'
    have him := im_mul_conj_eq_zero_of_commute_translation h1 hv'
    have hmem1 : moebius P * translation 1 * (moebius P)⁻¹ ∈ Γ := hP ▸ hA₂ ▸ Γ.mul_mem ha ha
    have hmemv : moebius P * translation v * (moebius P)⁻¹ ∈ Γ := hv ▸ hB₂ ▸ Γ.mul_mem hb hb
    obtain ⟨m, n, hn, hmn⟩ := exists_zsmul_add_zsmul_eq_zero_of_conj_translation_mem hpd
      (moebius P) one_ne_zero hmem1 hmemv him
    have h3 : moebius A₂ ^ m * moebius B₂ ^ n = 1 := by
      rw [hP, hv, conj_zpow, conj_zpow, translation_zpow, translation_zpow]
      have e1 : moebius P * translation (m * 1) * (moebius P)⁻¹ *
          (moebius P * translation (n * v) * (moebius P)⁻¹) =
          moebius P * (translation (m * 1) * translation (n * v)) * (moebius P)⁻¹ := by
        group
      rw [e1, ← translation_add, hmn, translation_zero, mul_one, mul_inv_cancel]
    exact hn (hind₂ m n h3).2

end Hyperbolic
