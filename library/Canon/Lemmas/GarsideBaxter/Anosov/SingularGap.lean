/-
Singular value gaps of products of totally positive matrices.
-/
import Canon.Lemmas.GarsideBaxter.Anosov.PositiveContraction
import Canon.Skein.Teichmuller.FockGoncharov.TotalPositivity
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Singular value gaps of products of totally positive matrices

The ratio of two consecutive singular values of a product of `n` totally positive matrices from a
finite set, multiplied on both sides by invertible matrices from a finite set and by a non-zero
scalar, grows exponentially in `n`: the compounds of the factors are positive matrices.

## Main statements

* `GarsideBaxter.Anosov.exists_log_singularValue_div_ge`: that bound.
-/

open Matrix Finset
open scoped MatrixGroups

namespace GarsideBaxter.Anosov

variable {m : ℕ}

/-- The compound of a product of matrices is the product of the compounds. -/
theorem compound_list_prod (q : ℕ) (l : List (Matrix (Fin m) (Fin m) ℝ)) :
    SUnitEquation.compound q l.prod = (l.map (SUnitEquation.compound q)).prod := by
  induction l with
  | nil => simp [SUnitEquation.compound_one]
  | cons A l ih => simp [SUnitEquation.compound_mul, ih]

/-- The compound of the inverse matrix is inverse to the compound. -/
theorem compound_mul_compound_inv (q : ℕ) (g : GL (Fin m) ℝ) :
    SUnitEquation.compound q ((g⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) *
      SUnitEquation.compound q (g : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  rw [← SUnitEquation.compound_mul, Units.inv_mul, SUnitEquation.compound_one]

/-- A product of totally positive matrices is invertible. -/
theorem det_list_prod_ne_zero {ι : Type*} {T : ι → Matrix (Fin m) (Fin m) ℝ}
    (hT : ∀ e, (T e).IsTotallyPositive) (l : List ι) : (l.map T).prod.det ≠ 0 := by
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [List.map_cons, List.prod_cons, det_mul]
    exact mul_ne_zero (by simpa using (hT e m id id strictMono_id strictMono_id).ne') ih

/-- The gap at one index, squared. -/
theorem exists_sq_singularValue_le {ι κ : Type*} [Finite ι] [Finite κ]
    {T : ι → Matrix (Fin m) (Fin m) ℝ} (hT : ∀ e, (T e).IsTotallyPositive)
    (B : κ → GL (Fin m) ℝ) (k : Fin m) (hk : (k : ℕ) + 1 < m) :
    ∃ θ K : ℝ, 0 < θ ∧ θ < 1 ∧ 0 ≤ K ∧ ∀ (l : List ι) (k₁ k₂ : κ) (s : ℝ), s ≠ 0 →
      (toEuclideanLin (s • ((B k₁ : Matrix (Fin m) (Fin m) ℝ) * (l.map T).prod *
          (B k₂ : Matrix (Fin m) (Fin m) ℝ)))).singularValues (k + 1) ^ 2 ≤
        K * θ ^ l.length *
          (toEuclideanLin (s • ((B k₁ : Matrix (Fin m) (Fin m) ℝ) * (l.map T).prod *
            (B k₂ : Matrix (Fin m) (Fin m) ℝ)))).singularValues k ^ 2 := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  set q := (k : ℕ) + 1 with hq
  have : Nonempty (SUnitEquation.Sub (Fin m) q) := ⟨⟨Finset.Iic k, Fin.card_Iic k⟩⟩
  -- the compounds of the factors have entries in an interval of positive numbers
  set E : ι × SUnitEquation.Sub (Fin m) q × SUnitEquation.Sub (Fin m) q → ℝ :=
    fun p => SUnitEquation.compound q (T p.1) p.2.1 p.2.2 with hE
  have hEpos : ∀ p, 0 < E p := fun p =>
    hT p.1 q _ _ (p.2.1.1.orderEmbOfFin p.2.1.2).strictMono
      (p.2.2.1.orderEmbOfFin p.2.2.2).strictMono
  have hb : 0 ≤ ∑ p, E p := Finset.sum_nonneg fun p _ => (hEpos p).le
  have hi : 0 ≤ ∑ p, (E p)⁻¹ := Finset.sum_nonneg fun p _ => (inv_pos.2 (hEpos p)).le
  set a := (1 + ∑ p, (E p)⁻¹)⁻¹ with ha
  set b := 1 + ∑ p, E p with hbdef
  have ha0 : 0 < a := inv_pos.2 (by linarith)
  have hab : a ≤ b := (inv_le_one_of_one_le₀ (by linarith)).trans (by linarith)
  have hEmem : ∀ p, a ≤ E p ∧ E p ≤ b := fun p =>
    ⟨inv_le_of_inv_le₀ (hEpos p) (by
      linarith [Finset.single_le_sum (f := fun p => (E p)⁻¹)
        (fun p _ => (inv_pos.2 (hEpos p)).le) (Finset.mem_univ p)]),
      by linarith [Finset.single_le_sum (f := E) (fun p _ => (hEpos p).le) (Finset.mem_univ p)]⟩
  obtain ⟨θ, C, hθ0, hθ1, hC, hprod⟩ :=
    exists_mulVec_prod_le (ι := SUnitEquation.Sub (Fin m) q) ha0 hab
  set F : κ → ℝ := fun j => sumSq (SUnitEquation.compound q (B j : Matrix (Fin m) (Fin m) ℝ)) *
    sumSq (SUnitEquation.compound q ((B j)⁻¹ : GL (Fin m) ℝ).val) with hF
  have hF0 : ∀ j, 0 ≤ F j := fun j => mul_nonneg (sumSq_nonneg _) (sumSq_nonneg _)
  refine ⟨θ, Fintype.card (SUnitEquation.Sub (Fin m) q) * C * (∑ j, F j) * ∑ j, F j, hθ0, hθ1,
    by have := Finset.sum_nonneg (s := Finset.univ) fun j _ => hF0 j; positivity, ?_⟩
  intro l k₁ k₂ s hs
  set A := s • ((B k₁ : Matrix (Fin m) (Fin m) ℝ) * (l.map T).prod *
    (B k₂ : Matrix (Fin m) (Fin m) ℝ)) with hAdef
  set X := SUnitEquation.compound q (B k₁ : Matrix (Fin m) (Fin m) ℝ)
  set Y := SUnitEquation.compound q (B k₂ : Matrix (Fin m) (Fin m) ℝ)
  set X' := SUnitEquation.compound q ((B k₁)⁻¹ : GL (Fin m) ℝ).val
  set Y' := SUnitEquation.compound q ((B k₂)⁻¹ : GL (Fin m) ℝ).val
  set P := ((l.map T).map (SUnitEquation.compound q)).prod with hP
  have hA : SUnitEquation.compound q A = s ^ q • (X * P * Y) := by
    ext u v
    rw [hP, ← compound_list_prod, ← SUnitEquation.compound_mul, ← SUnitEquation.compound_mul,
      hAdef, Matrix.smul_apply]
    simp [SUnitEquation.compound, Matrix.submatrix_smul]
  obtain ⟨v, hv⟩ := hprod ((l.map T).map (SUnitEquation.compound q)) (by
    intro N hN
    simp only [List.map_map, List.mem_map] at hN
    obtain ⟨e, -, rfl⟩ := hN
    exact fun i j => hEmem (e, i, j))
  simp only [List.length_map, ← hP] at hv
  -- the bound on a hyperplane for the compound of `A`
  have hε : ∀ x, (v ᵥ* Y) ⬝ᵥ x = 0 →
      (SUnitEquation.compound q A *ᵥ x) ⬝ᵥ (SUnitEquation.compound q A *ᵥ x) ≤
        (s ^ q) ^ 2 * sumSq X * (C * θ ^ l.length * sumSq P) * sumSq Y * (x ⬝ᵥ x) := by
    intro x hx
    rw [← dotProduct_mulVec] at hx
    rw [hA, Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq, ← mulVec_mulVec, ← mulVec_mulVec]
    have h1 := (hv _ hx).trans (mul_le_mul_of_nonneg_left (dotProduct_mulVec_self_le Y x)
      (by have := sumSq_nonneg P; positivity))
    have h2 := (dotProduct_mulVec_self_le X (P *ᵥ (Y *ᵥ x))).trans
      (mul_le_mul_of_nonneg_left h1 (sumSq_nonneg X))
    calc _ ≤ (s ^ q) ^ 2 * (sumSq X * (C * θ ^ l.length * sumSq P * (sumSq Y * (x ⬝ᵥ x)))) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = _ := by ring
  have hmain := singularValue_sq_mul_sumSq_le A hk (v ᵥ* Y) hε
  -- the size of the compound of `A` from below
  have hCA : sumSq (SUnitEquation.compound q A) = (s ^ q) ^ 2 * sumSq (X * P * Y) := by
    rw [hA]
    simp [sumSq, mul_pow, Finset.mul_sum]
  have hlow : sumSq P ≤ sumSq X' * sumSq (X * P * Y) * sumSq Y' := by
    calc sumSq P = sumSq (X' * (X * P * Y) * Y') := by
          congr 1
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, compound_mul_compound_inv, Matrix.one_mul,
            Matrix.mul_assoc, ← SUnitEquation.compound_mul, Units.mul_inv,
            SUnitEquation.compound_one, Matrix.mul_one]
      _ ≤ sumSq (X' * (X * P * Y)) * sumSq Y' := sumSq_mul_le _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (sumSq_mul_le _ _) (sumSq_nonneg _)
  have hSpos : 0 < sumSq (X * P * Y) := by
    refine lt_of_le_of_ne (sumSq_nonneg _) fun h => ?_
    rw [← h] at hlow
    have hPpos : 0 < sumSq P := by
      have hdet : P.det ≠ 0 := by
        rw [hP, ← compound_list_prod]
        refine (SUnitEquation.isUnit_det_compound ?_).ne_zero
        exact isUnit_iff_ne_zero.2 (det_list_prod_ne_zero hT l)
      refine lt_of_le_of_ne (sumSq_nonneg _) fun h0 => hdet ?_
      have hz : P = 0 := by
        ext i j
        simp only [sumSq] at h0
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
          Finset.sum_nonneg fun j _ => sq_nonneg (P i j)).1 h0.symm i (Finset.mem_univ _)
        exact pow_eq_zero_iff two_ne_zero |>.1
          ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (P i j)).1 h1 j
            (Finset.mem_univ _))
      rw [hz]
      exact det_zero
    linarith [mul_zero (sumSq X'), zero_mul (sumSq Y')]
  rw [hCA] at hmain
  have hs2 : 0 < (s ^ q) ^ 2 := by positivity
  refine le_of_mul_le_mul_right (hmain.trans ?_) (mul_pos hs2 hSpos)
  have hFsum : ∀ j, F j ≤ ∑ j, F j := fun j =>
    Finset.single_le_sum (fun j _ => hF0 j) (Finset.mem_univ j)
  have hx : sumSq X * (C * θ ^ l.length * sumSq P) * sumSq Y ≤
      C * θ ^ l.length * ((∑ j, F j) * ∑ j, F j) * sumSq (X * P * Y) := by
    calc sumSq X * (C * θ ^ l.length * sumSq P) * sumSq Y
        ≤ sumSq X * (C * θ ^ l.length * (sumSq X' * sumSq (X * P * Y) * sumSq Y')) * sumSq Y :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlow (by positivity)) (sumSq_nonneg _)) (sumSq_nonneg _)
      _ = C * θ ^ l.length * (F k₁ * F k₂) * sumSq (X * P * Y) := by rw [hF]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul (hFsum k₁) (hFsum k₂) (hF0 _) ((hF0 _).trans (hFsum k₁)))
          (by positivity)) (sumSq_nonneg _)
  have hσ := sq_nonneg ((toEuclideanLin A).singularValues k)
  calc (Fintype.card (SUnitEquation.Sub (Fin m) q) : ℝ) *
        ((s ^ q) ^ 2 * sumSq X * (C * θ ^ l.length * sumSq P) * sumSq Y) *
          (toEuclideanLin A).singularValues k ^ 2
      = Fintype.card (SUnitEquation.Sub (Fin m) q) * (s ^ q) ^ 2 *
          (toEuclideanLin A).singularValues k ^ 2 *
            (sumSq X * (C * θ ^ l.length * sumSq P) * sumSq Y) := by ring
    _ ≤ Fintype.card (SUnitEquation.Sub (Fin m) q) * (s ^ q) ^ 2 *
          (toEuclideanLin A).singularValues k ^ 2 *
            (C * θ ^ l.length * ((∑ j, F j) * ∑ j, F j) * sumSq (X * P * Y)) :=
        mul_le_mul_of_nonneg_left hx (by positivity)
    _ = _ := by ring

/-- **Singular value gaps of products of totally positive matrices.**  Let `T` be a finite family
of totally positive matrices and `B` a finite family of invertible matrices.  Then the logarithms
of the ratios of consecutive singular values of `s • (B k₁ * T e₁ * ⋯ * T eₙ * B k₂)`, `s ≠ 0`,
grow at least linearly in `n`. -/
theorem exists_log_singularValue_div_ge {ι κ : Type*} [Finite ι] [Finite κ]
    {T : ι → Matrix (Fin m) (Fin m) ℝ} (hT : ∀ e, (T e).IsTotallyPositive)
    (B : κ → GL (Fin m) ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (l : List ι) (k₁ k₂ : κ) (s : ℝ), s ≠ 0 →
      ∀ i : ℕ, i + 1 < m → c * l.length - C ≤ Real.log
        ((toEuclideanLin (s • ((B k₁ : Matrix (Fin m) (Fin m) ℝ) * (l.map T).prod *
            (B k₂ : Matrix (Fin m) (Fin m) ℝ)))).singularValues i /
          (toEuclideanLin (s • ((B k₁ : Matrix (Fin m) (Fin m) ℝ) * (l.map T).prod *
            (B k₂ : Matrix (Fin m) (Fin m) ℝ)))).singularValues (i + 1)) := by
  choose θ K hθ0 hθ1 hK hb using fun i : {i : Fin m // (i : ℕ) + 1 < m} =>
    exists_sq_singularValue_le hT B i.1 i.2
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ -Real.log (θ i) / 2 := by
    rcases isEmpty_or_nonempty {i : Fin m // (i : ℕ) + 1 < m} with h | h
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨j, hj⟩ := Finite.exists_min fun i => -Real.log (θ i) / 2
      exact ⟨_, by linarith [Real.log_neg (hθ0 j) (hθ1 j)], hj⟩
  refine ⟨c, ∑ i, |Real.log (K i)| / 2, hc0, by positivity, ?_⟩
  intro l k₁ k₂ s hs i hi
  have hbi := hb ⟨⟨i, by omega⟩, hi⟩ l k₁ k₂ s hs
  set j : {i : Fin m // (i : ℕ) + 1 < m} := ⟨⟨i, by omega⟩, hi⟩
  set A := s • ((B k₁ : Matrix (Fin m) (Fin m) ℝ) * (l.map T).prod *
    (B k₂ : Matrix (Fin m) (Fin m) ℝ)) with hA
  have hdet : A.det ≠ 0 := by
    rw [hA, det_smul, det_mul, det_mul]
    refine mul_ne_zero (pow_ne_zero _ hs) (mul_ne_zero (mul_ne_zero ?_ ?_) ?_)
    · exact ((B k₁).isUnit.map Matrix.detMonoidHom).ne_zero
    · exact det_list_prod_ne_zero hT l
    · exact ((B k₂).isUnit.map Matrix.detMonoidHom).ne_zero
  have hinj : Function.Injective (toEuclideanLin A) := by
    intro x y h
    refine WithLp.ofLp_injective 2 ?_
    exact Matrix.mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det A).2 hdet.isUnit)
      (by simpa [toLpLin_apply] using congrArg WithLp.ofLp h)
  have hpos := (LinearMap.injective_iff_forall_lt_finrank_singularValues_pos _).1 hinj
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := finrank_euclideanSpace_fin
  have hx : 0 < (toEuclideanLin A).singularValues i := hpos i (by omega)
  have hy : 0 < (toEuclideanLin A).singularValues (i + 1) := hpos (i + 1) (by omega)
  set x := (toEuclideanLin A).singularValues i
  set y := (toEuclideanLin A).singularValues (i + 1)
  have hKpos : 0 < K j := by
    refine lt_of_le_of_ne (hK j) fun h => ?_
    rw [← h, zero_mul, zero_mul] at hbi
    nlinarith [mul_pos hy hy]
  have hlog := Real.log_le_log (pow_pos hy 2) hbi
  rw [Real.log_mul (mul_ne_zero hKpos.ne' (pow_ne_zero _ (hθ0 j).ne')) (pow_ne_zero 2 hx.ne'),
    Real.log_mul hKpos.ne' (pow_ne_zero _ (hθ0 j).ne'), Real.log_pow, Real.log_pow,
    Real.log_pow] at hlog
  rw [Real.log_div hx.ne' hy.ne']
  have h1 := mul_le_mul_of_nonneg_right (hc j) (Nat.cast_nonneg l.length)
  have h2 : Real.log (K j) / 2 ≤ ∑ i, |Real.log (K i)| / 2 :=
    (div_le_div_of_nonneg_right (le_abs_self _) zero_le_two).trans
      (Finset.single_le_sum (f := fun i => |Real.log (K i)| / 2) (fun i _ => by positivity)
        (Finset.mem_univ j))
  push_cast at hlog
  nlinarith

end GarsideBaxter.Anosov
