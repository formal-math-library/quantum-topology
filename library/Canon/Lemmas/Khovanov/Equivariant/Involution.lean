/-
An involution of a space with polynomial cohomology on two classes of degree two.
-/
import Canon.Lemmas.SingularCohomology.GysinPolynomial

/-!
# An involution of a space with polynomial cohomology

When the cohomology of `X` is `ℤ[c, q]` with both classes of degree two, `σ` is an involution of
`X` that fixes `c`, and `f : Y → X` pulls `q` back to zero and both `c` and `σ^* q` to a class
without torsion, then `σ^* q = c - q`.

## Main results

* `KhovanovB.map_involution_eq_sub`.
-/

open AlgebraicTopology MvPolynomial DirectSum

namespace KhovanovB

variable {X : Type} [TopologicalSpace X] {c q : singularCohomologyB ℤ X ℤ 2}

/-- A weighted homogeneous polynomial of degree two in two variables of degree two is linear. -/
theorem exists_eq_of_isWeightedHomogeneous_two {P : MvPolynomial (Fin 2) ℤ}
    (hP : P.IsWeightedHomogeneous ![2, 2] 2) :
    ∃ a b : ℤ, P = C a * MvPolynomial.X 0 + C b * MvPolynomial.X 1 := by
  refine ⟨P.coeff (Finsupp.single 0 1), P.coeff (Finsupp.single 1 1), ?_⟩
  ext d
  rw [coeff_add, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X]
  by_cases hd : coeff d P = 0
  · rw [hd]
    by_cases h0 : Finsupp.single 0 1 = d
    · subst h0
      simp [hd, Finsupp.single_eq_single_iff]
    · by_cases h1 : Finsupp.single 1 1 = d
      · subst h1
        simp [hd, Finsupp.single_eq_single_iff]
      · simp [h0, h1]
  · have hw : d 0 + d 1 = 1 := by
      have h := hP hd
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
        Fin.sum_univ_two] at h
      simp at h
      omega
    have hd' : d = Finsupp.single 0 1 ∨ d = Finsupp.single 1 1 := by
      rcases Nat.eq_zero_or_pos (d 0) with h0 | h0
      · exact Or.inr (Finsupp.ext fun i => by fin_cases i <;> simp [h0] <;> omega)
      · exact Or.inl (Finsupp.ext fun i => by fin_cases i <;> simp <;> omega)
    rcases hd' with rfl | rfl <;> simp [Finsupp.single_eq_single_iff]

variable (hB : Function.Bijective
  (evenEval ℤ ![2, 2] (even_pair even_two even_two) (classPair ℤ c q)))

/-- The value of a linear polynomial. -/
theorem evenEval_linear (a b : ℤ) :
    evenEval ℤ ![2, 2] (even_pair even_two even_two) (classPair ℤ c q)
        (C a * MvPolynomial.X 0 + C b * MvPolynomial.X 1) =
      DirectSum.of (fun n => singularCohomologyB ℤ X ℤ n) 2 (a • c + b • q) := by
  rw [C_mul', C_mul', map_add, map_smul, map_smul, evenEval_X, evenEval_X, map_add, map_zsmul,
    map_zsmul]
  rfl

include hB

/-- The classes of degree two are the combinations of `c` and `q`. -/
theorem exists_eq_zsmul_add (x : singularCohomologyB ℤ X ℤ 2) :
    ∃ a b : ℤ, x = a • c + b • q := by
  obtain ⟨P, hP⟩ := hB.2 (DirectSum.of (fun n => singularCohomologyB ℤ X ℤ n) 2 x)
  obtain ⟨a, b, hab⟩ := exists_eq_of_isWeightedHomogeneous_two
    (weightedHomogeneousComponent_isWeightedHomogeneous (w := ![2, 2]) 2 P)
  refine ⟨a, b, DirectSum.of_injective (β := fun n => singularCohomologyB ℤ X ℤ n) 2 ?_⟩
  rw [← evenEval_linear, ← hab, ← of_evenEval_apply, hP, DirectSum.of_eq_same]

/-- The combinations are unique. -/
theorem eq_zero_of_zsmul_add {a b : ℤ} (h : a • c + b • q = 0) : a = 0 ∧ b = 0 := by
  have h' := hB.1 (a₁ := C a * MvPolynomial.X 0 + C b * MvPolynomial.X 1) (a₂ := 0)
    (by rw [evenEval_linear, h, map_zero, map_zero])
  have h0 := congrArg (coeff (Finsupp.single 0 1)) h'
  have h1 := congrArg (coeff (Finsupp.single 1 1)) h'
  rw [coeff_add, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X, coeff_zero] at h0 h1
  simp [Finsupp.single_eq_single_iff] at h0 h1
  exact ⟨h0, h1⟩

/-- **The involution exchanges `q` and `c - q`.** -/
theorem map_involution_eq_sub {Y : Type} [TopologicalSpace Y] (σ : C(X, X))
    (hσ : σ.comp σ = ContinuousMap.id X)
    (hσc : singularCohomologyB.map ℤ ℤ 2 σ c = c) (f : C(Y, X))
    (hfq : singularCohomologyB.map ℤ ℤ 2 f q = 0) {y : singularCohomologyB ℤ Y ℤ 2}
    (hfc : singularCohomologyB.map ℤ ℤ 2 f c = y)
    (hfσ : singularCohomologyB.map ℤ ℤ 2 (σ.comp f) q = y)
    (hy : ∀ k : ℤ, k • y = 0 → k = 0) : singularCohomologyB.map ℤ ℤ 2 σ q = c - q := by
  obtain ⟨a, b, hab⟩ := exists_eq_zsmul_add hB (singularCohomologyB.map ℤ ℤ 2 σ q)
  have ha : a = 1 := by
    rw [← singularCohomologyB.map_map, hab, map_add, map_zsmul, map_zsmul, hfc, hfq, zsmul_zero,
      add_zero] at hfσ
    refine sub_eq_zero.1 (hy (a - 1) ?_)
    rw [sub_zsmul, hfσ, one_zsmul, add_neg_cancel]
  subst ha
  have hq : singularCohomologyB.map ℤ ℤ 2 σ (singularCohomologyB.map ℤ ℤ 2 σ q) = q := by
    rw [singularCohomologyB.map_map, hσ, singularCohomologyB.map_id]
    rfl
  rw [hab, map_add, map_zsmul, map_zsmul, hσc, hab, one_zsmul] at hq
  have hb : (1 + b) • c + (b * b - 1) • q = 0 := by
    rw [zsmul_add, ← mul_zsmul, ← add_assoc] at hq
    rw [add_zsmul, one_zsmul, sub_zsmul, one_zsmul, ← add_assoc, hq, add_neg_cancel]
  have hb' : b = -1 := by
    have := (eq_zero_of_zsmul_add hB hb).1
    omega
  rw [hab, hb', one_zsmul, neg_zsmul, one_zsmul, sub_eq_add_neg]

end KhovanovB
