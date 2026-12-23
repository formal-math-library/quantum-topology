import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Schur.Leading
import Mathlib.LinearAlgebra.Vandermonde

/-!
# The Schur basis of the cohomology of a bundle of Grassmannians

The cohomology of the flags in a vector bundle of rank `c` with steps of ranks `1, …, n` is free
over that of the base, with the monomials in the `n` Chern classes `x_j` with exponents
`a_j < c - j` as a basis. Over the cohomology of the bundle of Grassmannians it is free with the
exponents `b_j < n - j`. It follows that the cohomology of the bundle of Grassmannians is free over
that of the base, with the Schur functions of the partitions with `n` parts up to `c - n` as a
basis. This file has the algebra, for modules with commuting operators.

## Main results

* `WebsterWilliamson.Schur.bijective_sum_jtDet`: the Schur functions are a basis.
-/

open MvPolynomial JacobiTrudi

namespace WebsterWilliamson.Schur

variable {n : ℕ}

section Polynomials

/-- Every monomial is a combination of those with exponents `b_j < n - j`, with polynomials in the
complete symmetric polynomials as coefficients. -/
theorem exists_sum_eq_monomial (a : Fin n → ℕ) :
    ∃ f : (∀ j : Fin n, Fin (n - j)) → MvPolynomial ℕ ℤ,
      ∏ j, X j ^ a j = ∑ b, aeval (completeHom X) (f b) *
        ∏ j, (X j : MvPolynomial (Fin n) ℤ) ^ (b j : ℕ) := by
  let θ : MvPolynomial ℕ ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ := aeval (completeHom X)
  let A : Subring (MvPolynomial (Fin n) ℤ) := θ.range.toSubring
  have hA (k : ℕ) : completeHom (X : Fin n → MvPolynomial (Fin n) ℤ) k ∈ A :=
    (AlgHom.mem_range θ).2 ⟨X k, aeval_X _ _⟩
  have hs := mem_span_of_mem_adjoin A X (exists_map_eq_prod hA) (y := ∏ j, X j ^ a j)
    (prod_mem fun j _ ↦ pow_mem (Algebra.subset_adjoin (Set.mem_range_self j)) _)
  have : {z | ∃ b : Fin n → ℕ, (∀ j, b j + j < n) ∧
      ∏ j, (X j : MvPolynomial (Fin n) ℤ) ^ b j = z} =
        Set.range fun b : ∀ j : Fin n, Fin (n - j) ↦ ∏ j, X j ^ (b j : ℕ) := by
    ext z
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨fun j ↦ ⟨b j, Nat.lt_sub_of_add_lt (hb j)⟩, rfl⟩
    · rintro ⟨b, rfl⟩
      exact ⟨fun j ↦ b j, fun j ↦ Nat.add_lt_of_lt_sub (b j).isLt, rfl⟩
  rw [this, Submodule.mem_span_range_iff_exists_fun] at hs
  obtain ⟨g, hg⟩ := hs
  choose f hf using fun b ↦ (g b).2
  refine ⟨f, hg.symm.trans (Finset.sum_congr rfl fun b _ ↦ ?_)⟩
  exact congrArg (· * _) (hf b).symm

theorem det_pow_eq_zero {S : Type*} [CommRing S] (x : Fin n → S) {a : Fin n → ℕ}
    (ha : ¬ Function.Injective a) : (Matrix.of fun i j ↦ x j ^ a i).det = 0 := by
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 ha
  refine Matrix.det_zero_of_row_eq hne (funext fun k ↦ ?_)
  simp only [Matrix.of_apply, hij]

/-- The coefficient at the largest exponents is a quotient of two alternants. -/
theorem det_pow_eq_mul {a : Fin n → ℕ} {f : (∀ j : Fin n, Fin (n - j)) → MvPolynomial ℕ ℤ}
    (h : ∏ j, X j ^ a j = ∑ b, aeval (completeHom X) (f b) *
      ∏ j, (X j : MvPolynomial (Fin n) ℤ) ^ (b j : ℕ)) :
    (Matrix.of fun i j : Fin n ↦ (X j : MvPolynomial (Fin n) ℤ) ^ a i).det =
      aeval (completeHom X) (f top) * (Matrix.of fun i j ↦ X j ^ (top i : ℕ)).det := by
  let θ : MvPolynomial ℕ ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ := aeval (completeHom X)
  have hθ (σ : Equiv.Perm (Fin n)) (f : MvPolynomial ℕ ℤ) : rename σ (θ f) = θ f := by
    refine DFunLike.congr_fun (algHom_ext (f := (rename σ).comp θ) (g := θ) fun k ↦ ?_) f
    have := map_completeHom (rename σ : MvPolynomial (Fin n) ℤ →ₐ[ℤ] _).toRingHom X k
    simpa [θ, completeHom, Equiv.prod_comp σ fun j : Fin n ↦
      geomSeries (X j : MvPolynomial (Fin n) ℤ)] using this
  have hσ (σ : Equiv.Perm (Fin n)) : ∏ j, X (σ j) ^ a j = ∑ b, θ (f b) *
      ∏ j, (X (σ j) : MvPolynomial (Fin n) ℤ) ^ (b j : ℕ) := by
    have := congrArg (rename σ) h
    simp only [map_prod, map_pow, rename_X, map_sum, map_mul] at this
    exact this.trans (Finset.sum_congr rfl fun b _ ↦ congrArg (· * _) (hθ σ (f b)))
  have h₁ : (Matrix.of fun i j : Fin n ↦ (X j : MvPolynomial (Fin n) ℤ) ^ a i).det =
      ∑ b : ∀ j : Fin n, Fin (n - j), θ (f b) * (Matrix.of fun i j ↦ X j ^ (b i : ℕ)).det := by
    simp only [det_pow_eq_sum, hσ, Finset.smul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_smul_comm]
  rw [h₁, Finset.sum_eq_single top (fun b _ hb ↦ ?_) fun h ↦ (h (Finset.mem_univ _)).elim]
  rw [det_pow_eq_zero _ fun h ↦ hb (eq_top_of_injective h), mul_zero]

theorem det_pow_top_ne_zero :
    (Matrix.of fun i j : Fin n ↦ (X j : MvPolynomial (Fin n) ℤ) ^ (top i : ℕ)).det ≠ 0 := by
  have h : (Matrix.of fun i j : Fin n ↦ (X j : MvPolynomial (Fin n) ℤ) ^ (top i : ℕ)) =
      (Matrix.vandermonde X).transpose.submatrix Fin.revPerm id := by
    ext1 i j
    simp [Matrix.vandermonde_apply, top, Fin.val_rev, Nat.sub_sub, add_comm]
  rw [h, Matrix.det_permute, Matrix.det_transpose]
  exact mul_ne_zero (Fin.revPerm.sign.isUnit.map (Int.castRingHom _)).ne_zero
    (Matrix.det_vandermonde_ne_zero_iff.2 X_injective)

/-- The quotient of two alternants is zero or, up to a sign, a Schur polynomial. -/
theorem eq_zero_or_exists_jtDet {c : ℕ} {a : Fin n → ℕ} (hc : ∀ j, a j < c)
    {g : MvPolynomial (Fin n) ℤ}
    (h : (Matrix.of fun i j : Fin n ↦ (X j : MvPolynomial (Fin n) ℤ) ^ a i).det =
      g * (Matrix.of fun i j ↦ X j ^ (top i : ℕ)).det) :
    g = 0 ∨ ∃ (u : ℤˣ) (p : Fin n → Fin (c - n + 1)), Antitone p ∧
      g = u • jtDet (completeHom X) fun j ↦ p j := by
  by_cases ha : Function.Injective a
  · obtain ⟨σ, p, hp, hσ⟩ := exists_perm_antitone ha hc
    refine .inr ⟨σ.sign, p, hp, mul_right_cancel₀ det_pow_top_ne_zero ?_⟩
    have h₁ := jtDet_completeHom_mul_alternant (X : Fin n → MvPolynomial (Fin n) ℤ) fun j ↦ p j
    have h₂ := Matrix.det_permute σ
      (Matrix.of fun i j ↦ (X j : MvPolynomial (Fin n) ℤ) ^ a i)
    have h₃ : (Matrix.of fun i j ↦ (X j : MvPolynomial (Fin n) ℤ) ^ a i).submatrix σ id =
        Matrix.of fun i j ↦ X j ^ ((p i : ℕ) + (n - 1 - (i : ℕ))) := by
      ext1 i j
      simp [hσ, top]
    have h₄ : ((σ.sign : ℤ) : MvPolynomial (Fin n) ℤ) * (σ.sign : ℤ) = 1 := by
      rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
    rw [h₃, ← h₁] at h₂
    rw [← h, Units.smul_def, smul_mul_assoc, zsmul_eq_mul]
    exact (congrArg _ h₂).trans (by rw [← mul_assoc, h₄, one_mul]) |>.symm
  · exact .inl (mul_right_cancel₀ det_pow_top_ne_zero
      (h.symm.trans ((det_pow_eq_zero _ ha).trans (zero_mul _).symm)))

end Polynomials

section Map

variable {S C M₁ M₂ : Type*} [CommRing S] [CommRing C] [AddCommGroup M₁] [AddCommGroup M₂]
  [Module C M₁] [Module S M₂] {q : M₁ →+ M₂} {h : ℕ → C} {g : ℕ → S}
  (hq : ∀ k m, q (h k • m) = g k • q m)

include hq

theorem map_aeval_smul (f : MvPolynomial ℕ ℤ) (m : M₁) : q (aeval h f • m) = aeval g f • q m := by
  induction f using MvPolynomial.induction_on generalizing m with
  | C a => simp [Int.cast_smul_eq_zsmul]
  | add f g hf hg => simp only [map_add, add_smul, hf, hg]
  | mul_X f k hf => simp only [map_mul, aeval_X, mul_smul, hf, hq]

theorem map_jtDet_smul {l : ℕ} (b : Fin l → ℕ) (m : M₁) : q (jtDet h b • m) = jtDet g b • q m := by
  have h₁ := map_jtDet (aeval h : MvPolynomial ℕ ℤ →ₐ[ℤ] C).toRingHom X b
  have h₂ := map_jtDet (aeval g : MvPolynomial ℕ ℤ →ₐ[ℤ] S).toRingHom X b
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X] at h₁ h₂
  rw [← h₁, ← h₂, map_aeval_smul hq]

end Map

section Basis

variable {S M₀ M₁ M₂ : Type*} [CommRing S] [AddCommGroup M₀] [AddCommGroup M₁] [AddCommGroup M₂]
  [Module S M₂] {p : M₀ →+ M₁} {q : M₁ →+ M₂} {x : Fin n → S}

theorem aeval_completeHom (f : MvPolynomial ℕ ℤ) :
    aeval x (aeval (completeHom (X : Fin n → MvPolynomial (Fin n) ℤ)) f) =
      aeval (completeHom x) f :=
  DFunLike.congr_fun (algHom_ext (f := (aeval x).comp (aeval (completeHom _)))
    (g := aeval (completeHom x)) fun k ↦ by
      simpa using map_completeHom (aeval x : MvPolynomial (Fin n) ℤ →ₐ[ℤ] S).toRingHom X k) f

theorem aeval_jtDet (b : Fin n → ℕ) :
    aeval x (jtDet (completeHom (X : Fin n → MvPolynomial (Fin n) ℤ)) b) =
      jtDet (completeHom x) b := by
  refine (map_jtDet (aeval x : MvPolynomial (Fin n) ℤ →ₐ[ℤ] S).toRingHom _ b).trans
    (congrArg (jtDet · b) (funext fun k ↦ ?_))
  simpa using map_completeHom (aeval x : MvPolynomial (Fin n) ℤ →ₐ[ℤ] S).toRingHom X k

section Expansion

variable (hq : ∀ k m, ∃ m', q m' = completeHom x k • q m)

include hq

theorem exists_map_eq_aeval_smul (f : MvPolynomial ℕ ℤ) (m : M₁) :
    ∃ m', q m' = aeval (completeHom x) f • q m := by
  induction f using MvPolynomial.induction_on generalizing m with
  | C a => exact ⟨a • m, by simp [Int.cast_smul_eq_zsmul]⟩
  | add f g hf hg =>
    obtain ⟨m₁, h₁⟩ := hf m
    obtain ⟨m₂, h₂⟩ := hg m
    exact ⟨m₁ + m₂, by rw [map_add, map_add, add_smul, h₁, h₂]⟩
  | mul_X f k hf =>
    obtain ⟨m₁, h₁⟩ := hq k m
    obtain ⟨m₂, h₂⟩ := hf m₁
    exact ⟨m₂, by rw [map_mul, aeval_X, mul_smul, h₂, h₁]⟩

/-- The product with a monomial with exponents below `c`, as a combination of those with exponents
`b_j < n - j`. The coefficient at the largest exponents is zero or, up to a sign, the product with a
Schur function. -/
theorem exists_prod_smul_eq {c : ℕ} {a : Fin n → ℕ} (hc : ∀ j, a j < c) (m : M₁) :
    ∃ g : (∀ j : Fin n, Fin (n - j)) → M₁,
      (∏ j, x j ^ a j) • q m = ∑ b, (∏ j, x j ^ (b j : ℕ)) • q (g b) ∧
      (q (g top) = 0 ∨ ∃ (u : ℤˣ) (b : Fin n → Fin (c - n + 1)), Antitone b ∧
        q (g top) = u • jtDet (completeHom x) (fun j ↦ b j) • q m) := by
  obtain ⟨f, hf⟩ := exists_sum_eq_monomial a
  choose g hg using fun b ↦ exists_map_eq_aeval_smul hq (f b) m
  refine ⟨g, ?_, ?_⟩
  · have := congrArg (aeval x) hf
    simp only [map_prod, map_pow, aeval_X, map_sum, map_mul, aeval_completeHom] at this
    rw [this, Finset.sum_smul]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [hg, ← mul_smul, mul_comm]
  · rw [hg, ← aeval_completeHom]
    refine (eq_zero_or_exists_jtDet hc (det_pow_eq_mul hf)).imp (fun h₀ ↦ ?_) ?_
    · rw [h₀, map_zero, zero_smul]
    · rintro ⟨u, b, hb, h₀⟩
      refine ⟨u, b, hb, ?_⟩
      rw [h₀, Units.smul_def, Units.smul_def, map_zsmul, aeval_jtDet, smul_assoc]

end Expansion

/-- The value of a polynomial whose monomials have exponents `a_j < c - j`. -/
theorem aeval_eq_sum_coeff {c : ℕ} {P : MvPolynomial (Fin n) ℤ}
    (hP : ∀ d ∈ P.support, ∀ j, d j < c - j) :
    aeval x P = ∑ a : ∀ j : Fin n, Fin (c - j),
      coeff (exponents fun j ↦ a j) P • ∏ j, x j ^ (a j : ℕ) := by
  classical
  let e (a : ∀ j : Fin n, Fin (c - j)) : Fin n →₀ ℕ := exponents fun j ↦ a j
  have he : Function.Injective e := fun a a' h ↦
    funext fun j ↦ Fin.ext (DFunLike.congr_fun h j)
  rw [aeval_def, eval₂_eq', Finset.sum_subset (s₁ := P.support)
    (s₂ := Finset.univ.map ⟨e, he⟩) (fun d hd ↦ ?_) fun d _ hd ↦ ?_, Finset.sum_map]
  · exact Finset.sum_congr rfl fun a _ ↦ by rw [zsmul_eq_mul]; rfl
  · exact Finset.mem_map.2 ⟨fun j ↦ ⟨d j, hP d hd j⟩, Finset.mem_univ _, Finsupp.ext fun j ↦ rfl⟩
  · rw [notMem_support_iff.1 hd, map_zero, zero_mul]

/-- The coefficients of a combination of Schur polynomials determine it, also from those at the
exponents in a set that only the Schur polynomials of the set contain. -/
theorem eq_zero_of_sum_coeff {c : ℕ} {T : Set {b : Fin n → Fin (c - n + 1) // Antitone b}}
    {f : {b : Fin n → Fin (c - n + 1) // Antitone b} → M₀}
    (hT : ∀ b ∈ T, ∀ b' ∉ T, coeff (exponents fun j ↦ (b.1 j : ℕ))
      (jtDet (completeHom (X : Fin n → MvPolynomial (Fin n) ℤ)) fun j ↦ b'.1 j) = 0)
    (h : ∀ b ∈ T, ∑ b', coeff (exponents fun j ↦ (b.1 j : ℕ))
      (jtDet (completeHom (X : Fin n → MvPolynomial (Fin n) ℤ)) fun j ↦ b'.1 j) • f b' = 0) :
    ∀ b ∈ T, f b = 0 := by
  classical
  by_contra! hne
  obtain ⟨b₀, hb₀⟩ := hne
  obtain ⟨b, hb, hmax⟩ := (Finset.univ.filter fun b ↦ b ∈ T ∧ f b ≠ 0).exists_max_image
    (fun b ↦ toLex (exponents fun j ↦ (b.1 j : ℕ))) ⟨b₀, by simpa using hb₀⟩
  have hJ (b : {b : Fin n → Fin (c - n + 1) // Antitone b}) : Antitone fun j ↦ (b.1 j : ℕ) :=
    fun i j hij ↦ Fin.le_def.1 (b.2 hij)
  obtain ⟨hbT, hb⟩ := (Finset.mem_filter.1 hb).2
  refine hb ((h b hbT).symm.trans ?_).symm
  rw [Finset.sum_eq_single b (fun b' _ hb' ↦ ?_) (by simp)]
  · exact (congrArg (· • f b) (coeff_jtDet_self (hJ b))).trans (one_smul _ _)
  · by_contra h₀
    have h₁ := toLex_le_of_mem_support (hJ b') (mem_support_iff.2 fun h ↦ h₀ (by
      rw [h, zero_smul]))
    have h₂ := hmax b' (Finset.mem_filter.2 ⟨Finset.mem_univ _, not_not.1 fun h ↦ h₀ (by
      rw [hT b hbT b' h, zero_smul]), fun h ↦ h₀ (by rw [h, smul_zero])⟩)
    exact hb' (Subtype.ext (funext fun j ↦ Fin.ext
      (DFunLike.congr_fun (toLex.injective (h₂.antisymm h₁)) j)))

/-- A combination of Schur functions, as a combination of monomials with exponents
`a_j < c - j`. -/
theorem sum_jtDet_smul_eq {c : ℕ} (hc : n ≤ c) (g : M₀ →+ M₂)
    (f : {b : Fin n → Fin (c - n + 1) // Antitone b} → M₀) :
    ∑ b, jtDet (completeHom x) (fun j ↦ b.1 j) • g (f b) = ∑ a : ∀ j : Fin n, Fin (c - j),
      (∏ j, x j ^ (a j : ℕ)) • g (∑ b, coeff (exponents fun j ↦ (a j : ℕ))
        (jtDet (completeHom (X : Fin n → MvPolynomial (Fin n) ℤ)) fun j ↦ b.1 j) • f b) := by
  have hx (b : {b : Fin n → Fin (c - n + 1) // Antitone b}) :=
    aeval_eq_sum_coeff (x := x) (c := c) (P := jtDet (completeHom X) fun j ↦ b.1 j) fun d hd j ↦ by
      have := apply_le_of_mem_support (fun i j hij ↦ Fin.le_def.1 (b.2 hij)) hd j
      have := (b.1 ⟨0, j.pos⟩).isLt
      omega
  simp only [← aeval_jtDet (x := x), hx, map_sum, map_zsmul, Finset.smul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by
    rw [smul_assoc, smul_comm]

/-- The Schur functions are independent, if the monomials with exponents `a_j < c - j` are. -/
theorem eq_zero_of_sum_jtDet {c : ℕ} (hc : n ≤ c) {g : M₀ →+ M₂}
    (h : Function.Injective fun f : (∀ j : Fin n, Fin (c - j)) → M₀ ↦
      ∑ a, (∏ j, x j ^ (a j : ℕ)) • g (f a))
    {f : {b : Fin n → Fin (c - n + 1) // Antitone b} → M₀}
    (hf : ∑ b, jtDet (completeHom x) (fun j ↦ b.1 j) • g (f b) = 0) : f = 0 :=
  funext fun b ↦ eq_zero_of_sum_coeff (T := Set.univ) (fun _ _ _ h ↦ (h trivial).elim)
    (fun b _ ↦ congrFun (h (a₂ := 0) ((sum_jtDet_smul_eq hc g f).symm.trans (hf.trans (by simp))))
      fun j ↦ ⟨b.1 j, by have := (b.1 j).isLt; omega⟩) b trivial

/-- **The Schur basis.** Let `M₂` be free over `M₁` with the monomials in `n` operators `x_j` with
exponents `b_j < n - j` as a basis, and free over `M₀` with the exponents `a_j < c - j`. Let `M₁` be
stable under the complete symmetric functions of the `x_j`. Then `M₁` is free over `M₀`, and the
Schur functions of the partitions with `n` parts up to `c - n` are a basis. -/
theorem bijective_sum_jtDet {c : ℕ} (hc : n ≤ c)
    (hq : ∀ k m, ∃ m', q m' = completeHom x k • q m) {s : (Fin n → ℕ) → M₁ → M₁}
    (hs : ∀ b m, q (s b m) = jtDet (completeHom x) b • q m)
    (h₁ : Function.Bijective fun f : (∀ j : Fin n, Fin (n - j)) → M₁ ↦
      ∑ b, (∏ j, x j ^ (b j : ℕ)) • q (f b))
    (h₂ : Function.Bijective fun f : (∀ j : Fin n, Fin (c - j)) → M₀ ↦
      ∑ a, (∏ j, x j ^ (a j : ℕ)) • q (p (f a))) :
    Function.Bijective fun f : {b : Fin n → Fin (c - n + 1) // Antitone b} → M₀ ↦
      ∑ b, s (fun j ↦ b.1 j) (p (f b)) := by
  classical
  have hsingle (m : M₁) : ∑ b : ∀ j : Fin n, Fin (n - j), (∏ j, x j ^ (b j : ℕ)) •
      q ((Pi.single top m : _ → M₁) b) = (∏ j, x j ^ (top j : ℕ)) • q m := by
    rw [Finset.sum_eq_single top (fun b _ hb ↦ by simp [hb]) fun h ↦ (h (Finset.mem_univ _)).elim,
      Pi.single_eq_same]
  have hi : Function.Injective q := fun m m' hm ↦ Pi.single_injective top <| h₁.1 <| by
    simp only [hsingle, hm]
  have hsum (f : {b : Fin n → Fin (c - n + 1) // Antitone b} → M₀) :
      q (∑ b, s (fun j ↦ b.1 j) (p (f b))) =
        ∑ b, jtDet (completeHom x) (fun j ↦ b.1 j) • q (p (f b)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun b _ ↦ hs _ _
  refine ⟨fun f f' hf ↦ sub_eq_zero.1 (eq_zero_of_sum_jtDet hc (g := q.comp p) h₂.1 ?_),
    fun m ↦ ?_⟩
  · have := congrArg q hf
    simp only [hsum] at this
    simp only [AddMonoidHom.comp_apply, Pi.sub_apply, map_sub, smul_sub, Finset.sum_sub_distrib,
      this, sub_self]
  · obtain ⟨f, hf⟩ := h₂.2 ((∏ j, x j ^ (top j : ℕ)) • q m)
    choose g hg hg' using fun a : ∀ j : Fin n, Fin (c - j) ↦
      exists_prod_smul_eq hq (c := c) (a := fun j ↦ a j) (fun j ↦ by have := (a j).isLt; omega)
        (p (f a))
    have hm : ∑ a, g a top = m := by
      have := h₁.1 (a₁ := fun b ↦ ∑ a, g a b) (a₂ := Pi.single top m) <| by
        simp only [hsingle, ← hf, hg, map_sum, Finset.smul_sum]
        exact Finset.sum_comm
      simpa using congrFun this top
    have hF (a : ∀ j : Fin n, Fin (c - j)) :
        ∃ F : {b : Fin n → Fin (c - n + 1) // Antitone b} → M₀,
          ∑ b, jtDet (completeHom x) (fun j ↦ b.1 j) • q (p (F b)) = q (g a top) := by
      obtain h₀ | ⟨u, b, hb, h₀⟩ := hg' a
      · exact ⟨0, by simp [h₀]⟩
      · refine ⟨Pi.single ⟨b, hb⟩ (u • f a), ?_⟩
        rw [h₀, Finset.sum_eq_single ⟨b, hb⟩ (fun b _ hb ↦ by simp [hb])
          fun h ↦ (h (Finset.mem_univ _)).elim, Pi.single_eq_same, Units.smul_def, map_zsmul,
          map_zsmul, smul_comm]
        rfl
    choose F hF using hF
    refine ⟨fun b ↦ ∑ a, F a b, hi ((hsum _).trans ?_)⟩
    simp only [map_sum, Finset.smul_sum]
    rw [Finset.sum_comm, ← hm, map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ hF a

end Basis

end WebsterWilliamson.Schur
