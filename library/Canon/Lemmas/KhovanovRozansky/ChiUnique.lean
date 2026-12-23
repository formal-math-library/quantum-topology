import Canon.KhovanovRozansky.Crossing
import Canon.Lemmas.KhovanovRozansky.ChiParameter
import Canon.Lemmas.MatrixFactorization.TensorIso
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The homomorphisms of degree `1` between the two resolutions of a crossing

For `n ≥ 2` and four different marks, the homomorphisms `C(Γ⁰) → C(Γ¹)` of degree `1` form, up to
homotopy, a space of dimension at most one, spanned by `χ₀`, and those in the other direction a
space spanned by `χ₁`. Such a homomorphism is given by two matrices with entries of degree at most
`2`, except one; the equation with the differentials determines the linear entries up to one
constant each by their values where two marks agree, then everything up to two constants.

## Main results

* `KhovanovRozansky.exists_eq_chiZeroMatrices`, `KhovanovRozansky.exists_eq_chiOneMatrices`: the
  matrices of all homomorphisms of degree `1`.
* `KhovanovRozansky.exists_homotopic_smul_chiZero`, `KhovanovRozansky.exists_homotopic_smul_chiOne`:
  such a homomorphism is homotopic to a rational multiple of `χ₀` or `χ₁`.
-/

open MatrixFactorization MvPolynomial

namespace KhovanovRozansky

variable {ι : Type}

/-- A polynomial of degree `2` is a linear form in the marks. -/
theorem mem_span_range_X {p : MvPolynomial ι ℚ} (hp : HasDegree p 2) :
    p ∈ Submodule.span ℚ (Set.range (X : ι → MvPolynomial ι ℚ)) := by
  rw [← homogeneousSubmodule_one_eq_span_X, mem_homogeneousSubmodule]
  intro d hd
  have h := hp hd
  rw [Finsupp.weight_apply, Finsupp.sum] at h ⊢
  simp only [Pi.one_apply, smul_eq_mul, mul_one, nsmul_eq_mul] at h ⊢
  have h' : ((∑ a ∈ d.support, d a : ℕ) : ℤ) * 2 = 2 := by
    rw [Nat.cast_sum, Finset.sum_mul]
    exact h
  omega

/-- The values of a linear form add. -/
theorem eval_add_of_hasDegree {p : MvPolynomial ι ℚ} (hp : HasDegree p 2) (v w : ι → ℚ) :
    eval (v + w) p = eval v p + eval w p := by
  refine Submodule.span_induction (p := fun p _ => eval (v + w) p = eval v p + eval w p)
    ?_ (by simp) (fun p q _ _ hp hq => ?_) (fun a p _ hp => ?_) (mem_span_range_X hp)
  · rintro _ ⟨i, rfl⟩
    simp
  · rw [map_add, map_add, map_add, hp, hq]
    ring
  · rw [smul_eval, smul_eval, smul_eval, hp]
    ring

/-- A linear form that vanishes wherever two different marks agree is a multiple of their
difference. -/
theorem eq_C_mul_sub [DecidableEq ι] {p : MvPolynomial ι ℚ} (hp : HasDegree p 2) {i j : ι}
    (hij : i ≠ j) (h : ∀ v : ι → ℚ, v i = v j → eval v p = 0) :
    p = C (eval (Pi.single i 1) p) * (X i - X j) := by
  have hsmul : ∀ (a : ℚ) (v : ι → ℚ), eval (a • v) p = a * eval v p := by
    intro a v
    refine Submodule.span_induction (p := fun p _ => eval (a • v) p = a * eval v p)
      ?_ (by simp) (fun p q _ _ hp hq => ?_) (fun b p _ hp => ?_) (mem_span_range_X hp)
    · rintro _ ⟨i, rfl⟩
      simp
    · rw [map_add, map_add, hp, hq]
      ring
    · rw [smul_eval, smul_eval, hp]
      ring
  refine MvPolynomial.funext fun v => ?_
  have e : v = (v i - v j) • (Pi.single i 1 : ι → ℚ) + (v - (v i - v j) • Pi.single i 1) := by
    abel
  have h0 : eval (v - (v i - v j) • (Pi.single i 1 : ι → ℚ)) p = 0 := by
    apply h
    simp [hij.symm]
  conv_lhs => rw [e, eval_add_of_hasDegree hp, hsmul, h0]
  simp
  ring


/-- A homomorphism of degree `0` between two factorizations given by matrices is block diagonal,
with homogeneous entries, and its blocks intertwine the matrices. -/
theorem exists_blocks {dG dH : Fin 2 ⊕ Fin 2 → ℤ}
    {f : (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ)}
    (hf : IsGradedMap (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2))
      (Sum.elim (fun _ => 0) (fun _ => 1)) dG (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2))
      (Sum.elim (fun _ => 0) (fun _ => 1)) dH f 0 0)
    {D₀ D₁ D₀' D₁' : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ)}
    (h : f ∘ₗ Matrix.toLin' (Matrix.fromBlocks 0 D₁ D₀ 0)
      = Matrix.toLin' (Matrix.fromBlocks 0 D₁' D₀' 0) ∘ₗ f) :
    ∃ A₀ A₁ : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ),
      f = Matrix.toLin' (Matrix.fromBlocks A₀ 0 0 A₁)
        ∧ (∀ i j, HasDegree (A₀ i j) (dG (Sum.inl j) - dH (Sum.inl i)))
        ∧ (∀ i j, HasDegree (A₁ i j) (dG (Sum.inr j) - dH (Sum.inr i)))
        ∧ A₁ * D₀ = D₀' * A₀ ∧ A₀ * D₁ = D₁' * A₁ := by
  obtain ⟨F, rfl⟩ := Matrix.toLin'.surjective f
  rw [isGradedMap_matrix_iff] at hf
  have hF : F = Matrix.fromBlocks F.toBlocks₁₁ 0 0 F.toBlocks₂₂ := by
    refine Matrix.ext fun i j => ?_
    obtain i | i := i <;> obtain j | j := j
    · rfl
    · exact (hf (Sum.inr j) (Sum.inl i)).1 (by simp)
    · exact (hf (Sum.inl j) (Sum.inr i)).1 (by simp)
    · rfl
  refine ⟨F.toBlocks₁₁, F.toBlocks₂₂, congrArg _ hF, fun i j => ?_, fun i j => ?_, ?_⟩
  · have h1 := (hf (Sum.inl j) (Sum.inl i)).2
    rwa [add_zero] at h1
  · have h1 := (hf (Sum.inr j) (Sum.inr i)).2
    rwa [add_zero] at h1
  · rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, hF] at h
    have h' := Matrix.toLin'.injective h
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at h'
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero] at h'
    exact ⟨(Matrix.fromBlocks_inj.1 h').2.2.1, (Matrix.fromBlocks_inj.1 h').2.1⟩

/-- A homogeneous polynomial of degree `0` is a constant, and one of negative degree is zero. -/
theorem eq_C_constantCoeff_of_hasDegree {p : MvPolynomial ι ℚ} {k : ℤ} (hp : HasDegree p k)
    (hk : k ≤ 0) : p = C (constantCoeff p) := by
  classical
  refine MvPolynomial.ext _ _ fun d => ?_
  rw [coeff_C]
  split_ifs with hd
  · rw [← hd, constantCoeff_eq]
  · by_contra h
    have h1 : Finsupp.weight (fun _ : ι => (2 : ℤ)) d = k := hp h
    rw [Finsupp.weight_apply, Finsupp.sum] at h1
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (Ne.symm hd)
    have h2 : d i • (2 : ℤ) ≤ ∑ a ∈ d.support, d a • (2 : ℤ) :=
      Finset.single_le_sum (f := fun a => d a • (2 : ℤ)) (fun a _ => by simp)
        (Finsupp.mem_support_iff.2 hi)
    have h3 : 0 < d i := Nat.pos_of_ne_zero hi
    rw [h1, nsmul_eq_mul] at h2
    omega


/-- A linear form `p` is a multiple of `xᵢ - xⱼ` if its product with `xₖ - xₗ`, for a mark `k`
other than the three, vanishes wherever `xᵢ` and `xⱼ` agree. -/
theorem eq_C_mul_sub_of_mul {p : MvPolynomial ι ℚ} (hp : HasDegree p 2) {i j k l : ι} (hij : i ≠ j)
    (hki : k ≠ i) (hkj : k ≠ j) (hkl : k ≠ l)
    (h : ∀ v : ι → ℚ, v i = v j → (v k - v l) * eval v p = 0) :
    ∃ a : ℚ, p = C a * (X i - X j) := by
  classical
  refine ⟨_, eq_C_mul_sub hp hij fun v hv => ?_⟩
  have h1 : eval (Pi.single k 1) p = 0 := by
    have := h (Pi.single k 1) (by simp [hki.symm, hkj.symm])
    simpa [hkl.symm] using this
  by_cases hkl' : v k = v l
  · have h2 := h (v + Pi.single k 1) (by simp [hki.symm, hkj.symm, hv])
    rw [eval_add_of_hasDegree hp, h1] at h2
    simpa [hkl.symm, hkl'] using h2
  · exact (mul_eq_zero.1 (h v hv)).resolve_left (sub_ne_zero.2 hkl')

section

variable {n : ℕ} {i₁ i₂ i₃ i₄ : ι}

/-- The matrices of a homomorphism `C(Γ⁰) → C(Γ¹)` of degree `1`: they are a rational multiple of
those of `χ₀`, up to the boundary of a rational multiple of the map `1 ↦ a'`. -/
theorem exists_eq_chiZeroMatrices (hn : 2 ≤ n) (hi : [i₁, i₂, i₃, i₄].Nodup)
    {A₀ A₁ : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ)}
    (h01 : HasDegree (A₀ 0 1) (4 - 2 * n)) (h11 : HasDegree (A₀ 1 1) 0)
    (k00 : HasDegree (A₁ 0 0) 2) (k01 : HasDegree (A₁ 0 1) 2)
    (k10 : HasDegree (A₁ 1 0) 0) (k11 : HasDegree (A₁ 1 1) 0)
    (h : A₀ * (resolutionZeroMatrices n (X i₁) (X i₂) (X i₃) (X i₄)).2
      = (resolutionOneMatrices n (X i₁) (X i₂) (X i₃) (X i₄)).2 * A₁) :
    ∃ c a : ℚ,
      A₀ = (C c : MvPolynomial ι ℚ) • (chiZeroMatrices n 0 (X i₁) (X i₂) (X i₃) (X i₄)).1
          + (resolutionOneMatrices n (X i₁) (X i₂) (X i₃) (X i₄)).2 * !![C a, 0; 0, 0] ∧
        A₁ = (C c : MvPolynomial ι ℚ) • (chiZeroMatrices n 0 (X i₁) (X i₂) (X i₃) (X i₄)).2
          + !![C a, 0; 0, 0] * (resolutionZeroMatrices n (X i₁) (X i₂) (X i₃) (X i₄)).2 := by
  classical
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
  obtain ⟨⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34, -⟩ := hi
  have n1 : (n : ℚ) + 1 ≠ 0 := by positivity
  have x14 : (X i₁ - X i₄ : MvPolynomial ι ℚ) ≠ 0 := sub_ne_zero.2 fun e => h14 (X_injective e)
  have x23 : (X i₂ - X i₃ : MvPolynomial ι ℚ) ≠ 0 := sub_ne_zero.2 fun e => h23 (X_injective e)
  have e00 := congrFun (congrFun h 0) 0
  have e01 := congrFun (congrFun h 0) 1
  have e10 := congrFun (congrFun h 1) 0
  simp only [resolutionZeroMatrices, resolutionOneMatrices, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at e00 e01 e10
  obtain ⟨k, hk⟩ : ∃ k : ℚ, A₀ 0 1 = C k := ⟨_, eq_C_constantCoeff_of_hasDegree h01 (by
    have : (2 : ℤ) ≤ n := by exact_mod_cast hn
    omega)⟩
  obtain ⟨m, hm⟩ : ∃ m : ℚ, A₀ 1 1 = C m := ⟨_, eq_C_constantCoeff_of_hasDegree h11 le_rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c : ℚ, A₁ 1 0 = C c := ⟨_, eq_C_constantCoeff_of_hasDegree k10 le_rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c : ℚ, A₁ 1 1 = C c := ⟨_, eq_C_constantCoeff_of_hasDegree k11 le_rfl⟩
  rw [hk, hc₁] at e00
  rw [hk, hc₂] at e01
  rw [hm, hc₁] at e10
  -- the point where the second and the third mark have the value `1` and the others `0`
  set v : ι → ℚ := fun i => if i = i₂ ∨ i = i₃ then 1 else 0 with hv
  have v1 : v i₁ = 0 := by simp [hv, h12, h13]
  have v2 : v i₂ = 1 := by simp [hv]
  have v3 : v i₃ = 1 := by simp [hv]
  have v4 : v i₄ = 0 := by simp [hv, Ne.symm h24, Ne.symm h34]
  have hπ : eval v (arcPoly n (X i₂) (X i₃)) = n + 1 := by simp [arcPoly, v2, v3]
  have k0 : k = 0 := by
    have := congrArg (eval v) e00
    simp only [map_add, map_sub, map_mul, eval_X, eval_C, v1, v2, v3, v4, hπ] at this
    simpa [n1] using this
  subst k0
  have hX : ∀ i : ι, HasDegree (X i : MvPolynomial ι ℚ) 2 := HasDegree.X
  have hC : ∀ c : ℚ, HasDegree (C c : MvPolynomial ι ℚ) 0 := isWeightedHomogeneous_C _
  obtain ⟨a₁, ha₁⟩ : ∃ a : ℚ, A₁ 0 0 + C c₁ * X i₁ = C a * (X i₁ - X i₄) := by
    refine eq_C_mul_sub_of_mul (k := i₂) (l := i₃) (k00.add ?_) h14 (Ne.symm h12) h24 h23
      fun w hw => ?_
    · simpa using (hC c₁).mul (hX i₁)
    · have := congrArg (eval w) e00
      simp only [map_add, map_sub, map_mul, eval_X, eval_C, hw] at this ⊢
      linear_combination -this
  obtain ⟨a₂, ha₂⟩ : ∃ a : ℚ, A₁ 0 1 + C c₂ * X i₂ = C a * (X i₂ - X i₃) := by
    refine eq_C_mul_sub_of_mul (k := i₁) (l := i₄) (k01.add ?_) h23 h12 h13 h14 fun w hw => ?_
    · simpa using (hC c₂).mul (hX i₂)
    · have := congrArg (eval w) e01
      simp only [map_add, map_sub, map_mul, map_neg, eval_X, eval_C, hw] at this ⊢
      linear_combination -this
  have l1 : A₀ 0 0 = -(C c₁ * (X i₁ - X i₃)) + C a₁ * (X i₁ + X i₂ - X i₃ - X i₄) := by
    refine mul_right_cancel₀ x14 ?_
    rw [C_0] at e00
    linear_combination e00 + (X i₁ + X i₂ - X i₃ - X i₄) * ha₁
  have l2 : A₀ 0 0 = -(C c₂ * (X i₂ - X i₄)) + C a₂ * (X i₁ + X i₂ - X i₃ - X i₄) := by
    refine mul_right_cancel₀ x23 ?_
    rw [C_0] at e01
    linear_combination e01 + (X i₁ + X i₂ - X i₃ - X i₄) * ha₂
  have q1 : -c₁ + a₁ = a₂ := by
    have := congrArg (eval (Pi.single i₁ 1)) (l1.symm.trans l2)
    simpa [h12, h13, h14, Ne.symm h12, Ne.symm h13, Ne.symm h14] using this
  have q2 : a₁ = -c₂ + a₂ := by
    have := congrArg (eval (Pi.single i₂ 1)) (l1.symm.trans l2)
    simpa [h12, h23, h24, Ne.symm h12, Ne.symm h23, Ne.symm h24] using this
  have hq := crossingQuot_mul_sub n (X i₁ : MvPolynomial ι ℚ) (X i₂) (X i₃) (X i₄)
  have q : (A₀ 1 0 + C c₁ * crossingQuot n (X i₁) (X i₂) (X i₃) (X i₄)
      - C a₁ * wideEdgeU₂ n (X i₁) (X i₂) (X i₃) (X i₄)) * (X i₁ - X i₄)
        + (C m + C c₁) * arcPoly n (X i₂) (X i₃) = 0 := by
    linear_combination e10 + wideEdgeU₂ n (X i₁) (X i₂) (X i₃) (X i₄) * ha₁ + C c₁ * hq
  have q3 : m = -c₁ := by
    have := congrArg (eval v) q
    simp only [map_add, map_sub, map_mul, eval_X, eval_C, v1, v4, hπ, map_zero, sub_self,
      mul_zero, zero_add] at this
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_right n1)
  have q4 : A₀ 1 0 = -(C c₁ * crossingQuot n (X i₁) (X i₂) (X i₃) (X i₄))
      + C a₁ * wideEdgeU₂ n (X i₁) (X i₂) (X i₃) (X i₄) := by
    refine mul_right_cancel₀ x14 ?_
    rw [q3, C_neg] at q
    linear_combination q
  have q5 : c₂ = -c₁ := by linarith
  subst q5 q1
  refine ⟨-c₁, -c₁ + a₁, Matrix.ext fun i j => ?_, Matrix.ext fun i j => ?_⟩
  · fin_cases i <;> fin_cases j <;>
      simp [chiZeroMatrices, resolutionOneMatrices, hk, hm, l1, q4, q3]
    all_goals ring
  · fin_cases i <;> fin_cases j <;>
      simp [chiZeroMatrices, resolutionZeroMatrices, hc₁, hc₂]
    · linear_combination ha₁
    · simp only [C_neg, C_add] at ha₂
      linear_combination ha₂

/-- The matrices of a homomorphism `C(Γ¹) → C(Γ⁰)` of degree `1`: they are a rational multiple of
those of `χ₁`, up to the boundary of a rational multiple of the map `b' ↦ ab`. -/
theorem exists_eq_chiOneMatrices (hn : 2 ≤ n) (hi : [i₁, i₂, i₃, i₄].Nodup)
    {A₀ A₁ : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ)}
    (h00 : HasDegree (A₀ 0 0) 0) (h01 : HasDegree (A₀ 0 1) (4 - 2 * n))
    (k00 : HasDegree (A₁ 0 0) 0) (k01 : HasDegree (A₁ 0 1) 2)
    (k10 : HasDegree (A₁ 1 0) 0) (k11 : HasDegree (A₁ 1 1) 2)
    (h : A₁ * (resolutionOneMatrices n (X i₁) (X i₂) (X i₃) (X i₄)).1
      = (resolutionZeroMatrices n (X i₁) (X i₂) (X i₃) (X i₄)).1 * A₀)
    (h' : A₀ * (resolutionOneMatrices n (X i₁) (X i₂) (X i₃) (X i₄)).2
      = (resolutionZeroMatrices n (X i₁) (X i₂) (X i₃) (X i₄)).2 * A₁) :
    ∃ c b : ℚ,
      A₀ = (C c : MvPolynomial ι ℚ) • (chiOneMatrices n 0 (X i₁) (X i₂) (X i₃) (X i₄)).1
          + !![0, 0; 0, C b] * (resolutionOneMatrices n (X i₁) (X i₂) (X i₃) (X i₄)).1 ∧
        A₁ = (C c : MvPolynomial ι ℚ) • (chiOneMatrices n 0 (X i₁) (X i₂) (X i₃) (X i₄)).2
          + (resolutionZeroMatrices n (X i₁) (X i₂) (X i₃) (X i₄)).1 * !![0, 0; 0, C b] := by
  classical
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
  obtain ⟨⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34, -⟩ := hi
  have n1 : (n : ℚ) + 1 ≠ 0 := by positivity
  have x23 : (X i₂ - X i₃ : MvPolynomial ι ℚ) ≠ 0 := sub_ne_zero.2 fun e => h23 (X_injective e)
  have x14 : (X i₁ - X i₄ : MvPolynomial ι ℚ) ≠ 0 := sub_ne_zero.2 fun e => h14 (X_injective e)
  have hs : (X i₁ + X i₂ - X i₃ - X i₄ : MvPolynomial ι ℚ) ≠ 0 := fun e => by
    have := congrArg (eval (Pi.single i₁ 1)) e
    simp [Ne.symm h12, Ne.symm h13, Ne.symm h14] at this
  have e01 := congrFun (congrFun h 0) 1
  have e11 := congrFun (congrFun h 1) 1
  have f00 := congrFun (congrFun h' 0) 0
  have f10 := congrFun (congrFun h' 1) 0
  have g10 := congrFun (congrFun (chiOneMatrices_fst_mul n (X i₁ : MvPolynomial ι ℚ) (X i₂) (X i₃)
    (X i₄) 0) 1) 0
  simp only [resolutionZeroMatrices, resolutionOneMatrices, chiOneMatrices, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at e01 e11 f00 f10 g10
  obtain ⟨k, hk⟩ : ∃ k : ℚ, A₀ 0 1 = C k := ⟨_, eq_C_constantCoeff_of_hasDegree h01 (by
    have : (2 : ℤ) ≤ n := by exact_mod_cast hn
    omega)⟩
  obtain ⟨c, hc⟩ : ∃ c : ℚ, A₀ 0 0 = C c := ⟨_, eq_C_constantCoeff_of_hasDegree h00 le_rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c : ℚ, A₁ 0 0 = C c := ⟨_, eq_C_constantCoeff_of_hasDegree k00 le_rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c : ℚ, A₁ 1 0 = C c := ⟨_, eq_C_constantCoeff_of_hasDegree k10 le_rfl⟩
  rw [hk, hc₁] at e01
  rw [hk, hc₂] at e11
  rw [hc, hk, hc₁, hc₂] at f00
  rw [hc₁, hc₂] at f10
  -- the point where the first and the last mark have the value `1` and the others `0`
  set v : ι → ℚ := fun i => if i = i₁ ∨ i = i₄ then 1 else 0 with hv
  have v1 : v i₁ = 1 := by simp [hv]
  have v2 : v i₂ = 0 := by simp [hv, Ne.symm h12, h24]
  have v3 : v i₃ = 0 := by simp [hv, Ne.symm h13, h34]
  have v4 : v i₄ = 1 := by simp [hv]
  have hπ : eval v (arcPoly n (X i₁) (X i₄)) = n + 1 := by simp [arcPoly, v1, v4]
  have k0 : k = 0 := by
    have := congrArg (eval v) e01
    simp only [map_add, map_sub, map_mul, eval_X, eval_C, v1, v2, v3, v4, hπ] at this
    simpa [n1] using this
  subst k0
  rw [C_0] at e01 e11 f00
  have q1 : c = c₁ := by
    have := congrArg (eval (Pi.single i₁ 1)) f00
    simpa [h12, h13, h14, Ne.symm h12, Ne.symm h13, Ne.symm h14] using this
  have q2 : c = c₂ := by
    have := congrArg (eval (Pi.single i₂ 1)) f00
    simpa [h12, h23, h24, Ne.symm h12, Ne.symm h23, Ne.symm h24] using this
  subst q1 q2
  have hX : ∀ i : ι, HasDegree (X i : MvPolynomial ι ℚ) 2 := HasDegree.X
  have hC : ∀ c : ℚ, HasDegree (C c : MvPolynomial ι ℚ) 0 := isWeightedHomogeneous_C _
  obtain ⟨b₁, hb₁⟩ : ∃ b : ℚ, A₁ 0 1 + C (-c) * X i₂ = C b * (X i₂ - X i₃) := by
    refine eq_C_mul_sub_of_mul (k := i₁) (l := i₄) (k01.add ?_) h23 h12 h13 h14 fun w hw => ?_
    · simpa using (hC (-c)).mul (hX i₂)
    · have := congrArg (eval w) e01
      simp only [map_add, map_sub, map_mul, map_zero, eval_X, eval_C, hw] at this ⊢
      linear_combination -this
  obtain ⟨b₂, hb₂⟩ : ∃ b : ℚ, A₁ 1 1 + C (-c) * X i₁ = C b * (X i₁ - X i₄) := by
    refine eq_C_mul_sub_of_mul (k := i₂) (l := i₃) (k11.add ?_) h14 (Ne.symm h12) h24 h23
      fun w hw => ?_
    · simpa using (hC (-c)).mul (hX i₁)
    · have := congrArg (eval w) e11
      simp only [map_add, map_sub, map_mul, map_zero, eval_X, eval_C, hw] at this ⊢
      linear_combination -this
  rw [C_neg] at hb₁ hb₂
  have l1 : A₀ 1 1 = C c * (X i₄ - X i₂) - C b₁ * (X i₁ + X i₂ - X i₃ - X i₄) := by
    refine mul_right_cancel₀ x23 ?_
    linear_combination -e01 - (X i₁ + X i₂ - X i₃ - X i₄) * hb₁
  have l2 : A₀ 1 1 = C c * (X i₁ - X i₃) + C b₂ * (X i₁ + X i₂ - X i₃ - X i₄) := by
    refine mul_right_cancel₀ x14 ?_
    linear_combination e11 + (X i₁ + X i₂ - X i₃ - X i₄) * hb₂
  have q3 : -b₁ = c + b₂ := by
    have := congrArg (eval (Pi.single i₁ 1)) (l1.symm.trans l2)
    simpa [h12, h13, h14, Ne.symm h12, Ne.symm h13, Ne.symm h14] using this
  have q4 : A₀ 1 0 = -(C c * crossingQuot n (X i₁) (X i₂) (X i₃) (X i₄))
      - C b₂ * wideEdgeU₂ n (X i₁) (X i₂) (X i₃) (X i₄) := by
    refine mul_right_cancel₀ hs ?_
    rw [l2] at f10
    push_cast at g10
    linear_combination f10 - C c * g10
  have q5 : b₁ = -b₂ - c := by linarith
  subst q5
  refine ⟨c, -b₂, Matrix.ext fun i j => ?_, Matrix.ext fun i j => ?_⟩
  · fin_cases i <;> fin_cases j <;>
      simp [chiOneMatrices, resolutionOneMatrices, hk, hc, l2, q4]
    all_goals ring
  · fin_cases i <;> fin_cases j <;>
      simp [chiOneMatrices, resolutionZeroMatrices, hc₁, hc₂]
    · simp only [C_neg, C_sub] at hb₁
      linear_combination hb₁
    · linear_combination hb₂

/-- A homomorphism `C(Γ⁰) → C(Γ¹)` of degree `1` is homotopic to a rational multiple of the map
`χ₀`. -/
theorem exists_homotopic_smul_chiZero (hn : 2 ≤ n) (hi : [i₁, i₂, i₃, i₄].Nodup)
    (f : resolutionZero n i₁ i₂ i₃ i₄ ⟶ (resolutionOne n i₁ i₂ i₃ i₄).gradingShift (-1)) :
    ∃ c : ℚ, ∀ g : resolutionZero n i₁ i₂ i₃ i₄ ⟶ (resolutionOne n i₁ i₂ i₃ i₄).gradingShift (-1),
      g.1 = (C c : MvPolynomial ι ℚ) • (chiZeroB n 0 i₁ i₂ i₃ i₄).1 →
        GradedFactorization.Homotopic f g := by
  obtain ⟨A₀, A₁, hA, hA₀, hA₁, h, h'⟩ := exists_blocks
    (dG := Sum.elim ![0, 2 - 2 * (n : ℤ)] ![1 - (n : ℤ), 1 - n])
    (dH := fun g => Sum.elim ![0, 4 - 2 * (n : ℤ)] ![1 - (n : ℤ), 3 - n] g + (-1) + (-1))
    f.2.1 f.2.2
  obtain ⟨c, a, e₀, e₁⟩ := exists_eq_chiZeroMatrices hn hi
    ((hA₀ 0 1).congr (by simp; ring)) ((hA₀ 1 1).congr (by simp; ring))
    ((hA₁ 0 0).congr (by simp; ring)) ((hA₁ 0 1).congr (by simp; ring))
    ((hA₁ 1 0).congr (by simp; ring)) ((hA₁ 1 1).congr (by simp; ring)) h'
  refine ⟨c, fun g hg => ⟨Matrix.toLin' (Matrix.fromBlocks 0 0 !![C a, 0; 0, 0] 0),
    isGradedMap_toLin'_fromBlocks_antidiag _ _ _ _ _ (fun i j => ?_)
      (fun i j => HasDegree.zero _), ?_⟩⟩
  · fin_cases i <;> fin_cases j
    · refine HasDegree.congr (k := 0) (isWeightedHomogeneous_C _ a) ?_
      show (0 : ℤ) = 0 + -(n + 1) - (1 - n + -1 + -1)
      ring
    · exact HasDegree.zero _
    · exact HasDegree.zero _
    · exact HasDegree.zero _
  · have hg' : g.1 = Matrix.toLin' (Matrix.fromBlocks
        ((C c : MvPolynomial ι ℚ) • (chiZeroMatrices n 0 (X i₁) (X i₂) (X i₃) (X i₄)).1) 0 0
        ((C c : MvPolynomial ι ℚ) • (chiZeroMatrices n 0 (X i₁) (X i₂) (X i₃) (X i₄)).2)) := by
      rw [hg]
      refine (map_smul Matrix.toLin' (C c : MvPolynomial ι ℚ) _).symm.trans ?_
      rw [Matrix.fromBlocks_smul, smul_zero]
    refine (congrArg₂ (fun u v : (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ]
        (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) => u - v) hA hg').trans
      (toLin'_fromBlocks_sub_eq_comp_add_comp _ _ _ _ _ 0 _ _ _ _ ?_ ?_)
    · rw [e₀, add_sub_cancel_left, Matrix.zero_mul, zero_add]
    · rw [e₁, add_sub_cancel_left, Matrix.mul_zero, add_zero]

/-- A homomorphism `C(Γ¹) → C(Γ⁰)` of degree `1` is homotopic to a rational multiple of the map
`χ₁`. -/
theorem exists_homotopic_smul_chiOne (hn : 2 ≤ n) (hi : [i₁, i₂, i₃, i₄].Nodup)
    (f : resolutionOne n i₁ i₂ i₃ i₄ ⟶ (resolutionZero n i₁ i₂ i₃ i₄).gradingShift (-1)) :
    ∃ c : ℚ, ∀ g : resolutionOne n i₁ i₂ i₃ i₄ ⟶ (resolutionZero n i₁ i₂ i₃ i₄).gradingShift (-1),
      g.1 = (C c : MvPolynomial ι ℚ) • (chiOneB n 0 i₁ i₂ i₃ i₄).1 →
        GradedFactorization.Homotopic f g := by
  obtain ⟨A₀, A₁, hA, hA₀, hA₁, h, h'⟩ := exists_blocks
    (dG := fun g => Sum.elim ![0, 4 - 2 * (n : ℤ)] ![1 - (n : ℤ), 3 - n] g + (-1))
    (dH := fun g => Sum.elim ![0, 2 - 2 * (n : ℤ)] ![1 - (n : ℤ), 1 - n] g + (-1))
    f.2.1 f.2.2
  obtain ⟨c, b, e₀, e₁⟩ := exists_eq_chiOneMatrices hn hi
    ((hA₀ 0 0).congr (by simp)) ((hA₀ 0 1).congr (by simp))
    ((hA₁ 0 0).congr (by simp)) ((hA₁ 0 1).congr (by simp))
    ((hA₁ 1 0).congr (by simp)) ((hA₁ 1 1).congr (by simp)) h h'
  refine ⟨c, fun g hg => ⟨Matrix.toLin' (Matrix.fromBlocks 0 !![0, 0; 0, C b] 0 0),
    isGradedMap_toLin'_fromBlocks_antidiag _ _ _ _ _ (fun i j => HasDegree.zero _)
      (fun i j => ?_), ?_⟩⟩
  · fin_cases i <;> fin_cases j
    · exact HasDegree.zero _
    · exact HasDegree.zero _
    · exact HasDegree.zero _
    · refine HasDegree.congr (k := 0) (isWeightedHomogeneous_C _ b) ?_
      show (0 : ℤ) = 3 - n + -1 + -(n + 1) - (2 - 2 * n + -1)
      ring
  · have hg' : g.1 = Matrix.toLin' (Matrix.fromBlocks
        ((C c : MvPolynomial ι ℚ) • (chiOneMatrices n 0 (X i₁) (X i₂) (X i₃) (X i₄)).1) 0 0
        ((C c : MvPolynomial ι ℚ) • (chiOneMatrices n 0 (X i₁) (X i₂) (X i₃) (X i₄)).2)) := by
      rw [hg]
      refine (map_smul Matrix.toLin' (C c : MvPolynomial ι ℚ) _).symm.trans ?_
      rw [Matrix.fromBlocks_smul, smul_zero]
    refine (congrArg₂ (fun u v : (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ]
        (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) => u - v) hA hg').trans
      (toLin'_fromBlocks_sub_eq_comp_add_comp _ _ _ _ 0 _ _ _ _ _ ?_ ?_)
    · rw [e₀, add_sub_cancel_left, Matrix.mul_zero, add_zero]
    · rw [e₁, add_sub_cancel_left, Matrix.zero_mul, zero_add]

end

/-! ### Multiples of a homomorphism -/

section

variable {n : ℕ} {w : MvPolynomial ι ℚ} {M N : GradedFactorization ι n w} {f : M ⟶ N}

/-- Every rational multiple of a homomorphism of graded factorizations is a homomorphism. -/
theorem exists_eq_C_smul (f : M ⟶ N) (c : ℚ) : ∃ g : M ⟶ N, g.1 = (C c : MvPolynomial ι ℚ) • f.1 :=
  ⟨⟨(C c : MvPolynomial ι ℚ) • f.1, f.2.1.C_smul c, by
    rw [LinearMap.smul_comp, LinearMap.comp_smul, f.2.2]⟩, rfl⟩

/-- Different rational multiples of a homomorphism that is not null-homotopic are not homotopic. -/
theorem eq_of_homotopic_C_smul (hf : ¬ GradedFactorization.Homotopic f 0) {g g' : M ⟶ N} {c c' : ℚ}
    (hg : g.1 = (C c : MvPolynomial ι ℚ) • f.1) (hg' : g'.1 = (C c' : MvPolynomial ι ℚ) • f.1)
    (h : GradedFactorization.Homotopic g g') : c = c' := by
  obtain ⟨h, hh, e⟩ := h
  by_contra hc
  refine hf ⟨(C (c - c')⁻¹ : MvPolynomial ι ℚ) • h, hh.C_smul _, ?_⟩
  rw [LinearMap.smul_comp, LinearMap.comp_smul, ← smul_add, ← e, hg, hg', ← sub_smul, ← C_sub,
    smul_smul, ← C_mul, inv_mul_cancel₀ (sub_ne_zero.2 hc), C_1, one_smul]
  exact sub_zero _

end

end KhovanovRozansky
