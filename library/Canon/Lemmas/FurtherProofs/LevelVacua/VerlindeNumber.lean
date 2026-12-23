/-
The Verlinde numbers from a positive eigenvector of the small fusion matrices.
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.PerronFrobenius
import Canon.Lemmas.FurtherProofs.LevelVacua.SmallFusionConnected
import Canon.Lemmas.FurtherProofs.LevelVacua.SmallFusionEigenvector

/-!
# The Verlinde numbers from the first row of an S-matrix

Let `C` be the Cartan datum of a simple Lie algebra and `k` a level.  A family `s` of positive
numbers, one for each label of level `k`, with `∑ x, (s x)² = 1`, which is an eigenvector of the
small fusion matrices, is the first row of the S-matrix of Kac and Peterson: the `(s x)²` are the
projector traces of the Verlinde algebra (`FurtherProofs.LevelVacua.sq_eq_projectorTrace`).  So
`∑ x, (s x) ^ (2 - 2 g)` is the Verlinde number of genus `g`
(`FurtherProofs.LevelVacua.sum_zpow_eq_number`).
-/

open QuantumGroup Verlinde Verlinde.AlcoveComplex Matrix

namespace FurtherProofs.LevelVacua

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : ℕ}

/-- The entries of a small fusion matrix off the diagonal are nonnegative. -/
theorem smallFusion_nonneg {A : Matrix (Label C k) (Label C k) ℤ} (hA : A ∈ smallFusion C k)
    {x y : Label C k} (h : x ≠ y) : 0 ≤ A x y := by
  rcases hA with ⟨i, -, -, rfl⟩ | ⟨-, rfl⟩
  · rw [minusculeFusion]
    split_ifs <;> simp
  · rw [shortRootFusion, if_neg h.symm]
    split_ifs <;> simp

/-- The projector traces are a multiple of the squares of the products of sines. -/
theorem ofReal_projectorTrace_eq_mul_sq (hC : C.IsSimple) (k : ℕ) (x : I → ℤ) :
    (projectorTrace C k x : ℂ) =
      4 ^ hC.1.finite_positiveRoots.toFinset.card / classNumber C k *
        (C.sinWeylProduct (C.lacingNumber * (k + C.dualCoxeterNumber)) (x + C.rho) : ℂ) ^ 2 := by
  have hk : 0 < k + C.dualCoxeterNumber := Nat.add_pos_right k (Nat.succ_pos _)
  have h4 : (4 : ℂ) ^ hC.1.finite_positiveRoots.toFinset.card =
      (-1) ^ hC.1.finite_positiveRoots.toFinset.card *
        ((2 * Complex.I) ^ hC.1.finite_positiveRoots.toFinset.card) ^ 2 := by
    rw [← pow_mul, mul_comm _ 2, pow_mul, ← mul_pow, mul_pow 2, Complex.I_sq]
    norm_num
  rw [ofReal_projectorTrace_eq hC, conj_alternant_rho hC hk, alternant_rho_eq_sinWeylProduct hC hk,
    h4]
  ring

/-- The projector traces of the labels of level `k` sum to one. -/
theorem sum_ofReal_projectorTrace (hC : C.IsSimple) (k : ℕ) :
    ∑ x : Label C k, (projectorTrace C k x.1 : ℂ) = 1 := by
  let o : Label C k := ⟨0, zero_mem_levelWeights hC k⟩
  refine .trans (Finset.sum_congr rfl fun σ _ => ?_)
    ((sum_projectorTrace_mul_conj hC o o).trans (if_pos rfl))
  have hσ : alternant C (k + C.dualCoxeterNumber) C.rho (σ.1 + C.rho) ≠ 0 :=
    alternant_rho_ne_zero hC
      ((mem_levelWeights_iff_forall_wallValue_pos (J := Unit) (C := fun _ => C)
        (k := fun _ => k) (fun _ => hC) () σ.1).1 σ.2)
  have h3 := simpleClass_mul_alternant hC 0 σ
  rw [zero_add] at h3
  rw [show simpleClass C k o.1 σ = 1 from (mul_eq_right₀ hσ).1 h3, map_one, mul_one, mul_one]

/-- **The first row of an S-matrix is determined by the small fusion matrices.** -/
theorem sq_eq_projectorTrace (hC : C.IsSimple) {s : Label C k → ℝ} (hs : ∀ x, 0 < s x)
    (h1 : ∑ x, s x ^ 2 = 1)
    (h : ∀ A ∈ smallFusion C k, ∃ c : ℝ, ∀ x, ∑ y, (A x y : ℝ) * s y = c * s x)
    (x : Label C k) : s x ^ 2 = projectorTrace C k x.1 := by
  obtain ⟨r, hr⟩ := exists_eq_smul_of_common_eigenvector
    (S := (fun A : Matrix (Label C k) (Label C k) ℤ => A.map (Int.cast : ℤ → ℝ)) ''
      smallFusion C k) (v := s)
    (w := fun x => C.sinWeylProduct (C.lacingNumber * (k + C.dualCoxeterNumber)) (x.1 + C.rho))
    (by
      rintro _ ⟨A, hA, rfl⟩ x y hxy
      exact Int.cast_nonneg (smallFusion_nonneg hA hxy))
    (fun x y => Relation.ReflTransGen.mono (r := fun x y => ∃ A ∈ smallFusion C k, A x y ≠ 0)
      (fun x y ⟨A, hA, h⟩ => ⟨_, ⟨A, hA, rfl⟩, Int.cast_ne_zero.2 h⟩) x y
      (reflTransGen_smallFusion hC x y))
    hs
    (fun x => hC.sinWeylProduct_add_rho_pos (d_dvd_lacingNumber_mul hC)
      ((mem_levelWeights_iff_mem_alcove hC x.1).1 x.2))
    (by
      rintro _ ⟨A, hA, rfl⟩
      exact (h A hA).imp fun c hc => funext hc)
    (by
      rintro _ ⟨A, hA, rfl⟩
      exact (exists_smallFusion_mul_sinWeylProduct hC hA).imp fun c hc => funext hc)
  have h1' : ∑ x : Label C k, (s x : ℂ) ^ 2 = 1 := by exact_mod_cast h1
  have h2 := sum_ofReal_projectorTrace hC k
  rw [← Complex.ofReal_inj, Complex.ofReal_pow]
  simp only [ofReal_projectorTrace_eq_mul_sq hC, hr, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_mul, mul_pow, ← Finset.mul_sum] at h1' h2 ⊢
  rw [mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h1') (h1'.trans h2.symm)]

/-- **The Verlinde number from the first row of an S-matrix.** -/
theorem sum_zpow_eq_number (hC : C.IsSimple) {s : Label C k → ℝ} (hs : ∀ x, 0 < s x)
    (h1 : ∑ x, s x ^ 2 = 1)
    (h : ∀ A ∈ smallFusion C k, ∃ c : ℝ, ∀ x, ∑ y, (A x y : ℝ) * s y = c * s x) (g : ℕ) :
    ∑ x, (s x : ℂ) ^ (2 - 2 * (g : ℤ)) = number C k g := by
  rw [LevelWeights.number_eq_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx : (s x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hs x).ne'
  rw [← sq_eq_projectorTrace hC hs h1 h x, Complex.ofReal_pow, inv_pow, ← pow_mul,
    zpow_sub₀ hx, div_eq_mul_inv]
  norm_cast

end FurtherProofs.LevelVacua
