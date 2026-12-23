/-
Algebra for the antiparallel second Reidemeister move.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.DegreeHomogeneous
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Signs from polynomiality, and the algebra of a cancellation

In the antiparallel second move the weights of the local foams are known up to signs.  Sums over
the pigments `e` of a set `S` of `± xₑ ^ k / ∏ (xₑ - xⱼ)` occur as entries of endomorphisms of
state spaces, so they are polynomials; negative degree then makes them vanish, which fixes the
signs.  The last part is the matrix algebra that turns maps split up to such signs into a
homotopy equivalence.

* `GlFoam.signedSum`: the sums.
* `GlFoam.signedSum_eq`: constant signs give the Lagrange sums.
* `GlFoam.signs_eq`: the sums below the top vanish only for constant signs.
* `GlFoam.signedSum_eq_zero`: so do they when their products with those of other signs, times
  `∏ (xₐ - xⱼ)`, are polynomials.
* `GlFoam.interpolation_sign`: an interpolation with values `± 1` that is a polynomial of degree
  zero has one value.
* `GlFoam.exists_contraction`: a split mono, a split epi and a retraction between them.
-/

namespace GlFoam

open MvPolynomial LinkPoly.FoamEvaluation

section Signs

variable {σ : Type*}

/-- A rational function of negative degree that is a polynomial vanishes. -/
theorem eq_zero_of_hasDegree_neg {y : RatFun σ ℤ} {m : ℤ} (h : HasDegree y m) (hm : m < 0)
    (hp : y ∈ (algebraMap (MvPolynomial σ ℤ) (RatFun σ ℤ)).range) : y = 0 := by
  obtain ⟨p, rfl⟩ := hp
  have : p.support = ∅ := Finset.eq_empty_of_forall_notMem fun d hd => by
    have := h.degree_eq_of_mem_support hd
    omega
  rw [support_eq_empty.1 this, map_zero]

/-- A number with square one has degree zero. -/
theorem hasDegree_of_sq_eq_one {y : RatFun σ ℤ} (h : y ^ 2 = 1) : HasDegree y 0 := by
  rcases sq_eq_one_iff.1 h with rfl | rfl
  · simpa using hasDegree_algebraMap (isHomogeneous_one σ ℤ)
  · simpa using hasDegree_algebraMap (isHomogeneous_one σ ℤ).neg

/-- A number with square one is regular along every diagonal. -/
theorem mem_regularAlong_of_sq_eq_one {y : RatFun σ ℤ} (h : y ^ 2 = 1) (a b : σ) :
    y ∈ regularAlong (R := ℤ) a b := by
  rcases sq_eq_one_iff.1 h with rfl | rfl
  · exact one_mem _
  · exact neg_mem (one_mem _)

/-- The variables are different rational functions. -/
theorem algebraMap_X_injective :
    Function.Injective fun e : σ => algebraMap (MvPolynomial σ ℤ) (RatFun σ ℤ) (X e) :=
  fun _ _ h => X_injective (IsFractionRing.injective (MvPolynomial σ ℤ) (RatFun σ ℤ) h)

variable [DecidableEq σ]

/-- The sum over `e ∈ S` of `ε e * xₑ ^ k / ∏ (xₑ - xⱼ)`, the product over the other `j ∈ S`. -/
noncomputable def signedSum (S : Finset σ) (ε : σ → RatFun σ ℤ) (k : ℕ) : RatFun σ ℤ :=
  ∑ e ∈ S, ε e * algebraMap _ (RatFun σ ℤ) (X e : MvPolynomial σ ℤ) ^ k /
    ∏ j ∈ S.erase e, diagonal ℤ e j

variable {S : Finset σ} {ε ε' : σ → RatFun σ ℤ}

/-- **The Lagrange sums.**  With one sign `c` the sum is `c` at the top and `0` below. -/
theorem signedSum_eq {c : RatFun σ ℤ} (hε : ∀ e ∈ S, ε e = c) {k : ℕ} (hk : k < S.card) :
    signedSum S ε k = if k + 1 = S.card then c else 0 := by
  have h := Lagrange.coeff_eq_sum (F := RatFun σ ℤ) (s := S)
    (v := fun e : σ => algebraMap (MvPolynomial σ ℤ) (RatFun σ ℤ) (X e))
    algebraMap_X_injective.injOn
    (P := Polynomial.C c * Polynomial.X ^ k)
    (lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le k c) (by exact_mod_cast hk))
  rw [Polynomial.coeff_C_mul_X_pow] at h
  rw [show signedSum S ε k = if S.card - 1 = k then c else 0 from ?_]
  · refine if_congr ?_ rfl rfl
    omega
  rw [h]
  refine Finset.sum_congr rfl fun e he => ?_
  simp [hε e he, diagonal]

/-- **Sums that vanish below the top fix the signs.** -/
theorem signs_eq (h : ∀ k, k + 1 < S.card → signedSum S ε k = 0) {e e₀ : σ} (he : e ∈ S)
    (he₀ : e₀ ∈ S) : ε e = ε e₀ := by
  by_contra hne
  set v : σ → RatFun σ ℤ := fun f => algebraMap (MvPolynomial σ ℤ) (RatFun σ ℤ) (X f) with hv
  have hee : e ≠ e₀ := fun he' => hne (he' ▸ rfl)
  have hmem : e ∈ S.erase e₀ := Finset.mem_erase.2 ⟨hee, he⟩
  set P := Lagrange.basis (S.erase e₀) v e
  have hdeg : P.natDegree + 1 < S.card := by
    rw [Lagrange.natDegree_basis algebraMap_X_injective.injOn hmem, Finset.card_erase_of_mem he₀]
    have : 1 < S.card := Finset.one_lt_card.2 ⟨e, he, e₀, he₀, hee⟩
    omega
  have key : ∑ f ∈ S, (ε f - ε e₀) * P.eval (v f) / ∏ j ∈ S.erase f, diagonal ℤ f j = 0 := by
    simp only [Polynomial.eval_eq_sum_range, Finset.mul_sum, Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' : k + 1 < S.card := by simp only [Finset.mem_range] at hk; omega
    have h₁ := h k hk'
    have h₂ := signedSum_eq (S := S) (ε := fun _ => ε e₀) (fun _ _ => rfl) (k := k) (by omega)
    rw [if_neg hk'.ne] at h₂
    calc ∑ f ∈ S, (ε f - ε e₀) * (P.coeff k * v f ^ k) / ∏ j ∈ S.erase f, diagonal ℤ f j
        = P.coeff k * (signedSum S ε k - signedSum S (fun _ => ε e₀) k) := by
          rw [signedSum, signedSum, ← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun f _ => by simp only [hv]; ring
      _ = 0 := by rw [h₁, h₂, sub_zero, mul_zero]
  rw [Finset.sum_eq_single e] at key
  · rw [Lagrange.eval_basis_self algebraMap_X_injective.injOn hmem, mul_one,
      div_eq_zero_iff] at key
    rcases key with key | key
    · exact hne (sub_eq_zero.1 key)
    · obtain ⟨j, hj, hj0⟩ := Finset.prod_eq_zero_iff.1 key
      exact diagonal_ne_zero (R := ℤ) (Finset.mem_erase.1 hj).1.symm hj0
  · intro f hf hfe
    rcases eq_or_ne f e₀ with rfl | hf0
    · simp
    · rw [Lagrange.eval_basis_of_ne hfe.symm (Finset.mem_erase.2 ⟨hf0, hf⟩), mul_zero, zero_div]
  · exact fun hn => absurd he hn

/-- The degree of a sum. -/
theorem hasDegree_signedSum (hε : ∀ e ∈ S, ε e ^ 2 = 1) (k : ℕ) :
    HasDegree (signedSum S ε k) ((k : ℤ) - ((S.card : ℤ) - 1)) := by
  refine HasDegree.sum _ fun e he => ?_
  rw [div_eq_mul_inv, ← Finset.prod_inv_distrib]
  have h1 := (hasDegree_of_sq_eq_one (hε e he)).mul
    (hasDegree_algebraMap ((isHomogeneous_X ℤ e).pow k))
  have h2 := HasDegree.prod (S.erase e) (f := fun j => (diagonal ℤ e j)⁻¹) (m := fun _ => -1)
    fun j hj => by simpa using hasDegree_zpow_diagonal (Finset.mem_erase.1 hj).1.symm (-1)
  rw [map_pow] at h1
  have hc : 1 ≤ S.card := Finset.card_pos.2 ⟨e, he⟩
  have e' : ((0 : ℤ) + ((1 * k : ℕ) : ℤ)) + ∑ _j ∈ S.erase e, (-1 : ℤ) =
      (k : ℤ) - ((S.card : ℤ) - 1) := by
    simp only [Finset.sum_const, Finset.card_erase_of_mem he, nsmul_eq_mul]
    push_cast [Nat.cast_sub hc]
    ring
  exact e' ▸ h1.mul h2

/-- A sum is regular along a diagonal outside its set. -/
theorem signedSum_mem_regularAlong (hε : ∀ e ∈ S, ε e ^ 2 = 1) (k : ℕ) {a b : σ}
    (hab : a ∉ S ∨ b ∉ S) : signedSum S ε k ∈ regularAlong (R := ℤ) a b := by
  refine sum_mem fun e he => ?_
  rw [div_eq_mul_inv, ← Finset.prod_inv_distrib]
  refine mul_mem (mul_mem (mem_regularAlong_of_sq_eq_one (hε e he) a b) ?_) (prod_mem fun j hj => ?_)
  · exact pow_mem (algebraMap_mem_regularAlong a b _) k
  · obtain ⟨hje, hjS⟩ := Finset.mem_erase.1 hj
    rw [← zpow_neg_one]
    refine zpow_diagonal_mem_regularAlong hje.symm (fun h => ?_) (fun h => ?_) _ <;>
      simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;> tauto

/-- A product of sums over `S` that becomes a polynomial after multiplication with the differences
of a further variable and those of `S` is a polynomial. -/
theorem mem_range_of_mul_prod_diagonal {r : RatFun σ ℤ} {a : σ} (ha : a ∉ S)
    (hr : ∀ b c : σ, b ∉ S ∨ c ∉ S → r ∈ regularAlong (R := ℤ) b c)
    (hp : r * ∏ j ∈ S, diagonal ℤ a j ∈ (algebraMap (MvPolynomial σ ℤ) (RatFun σ ℤ)).range) :
    r ∈ (algebraMap (MvPolynomial σ ℤ) (RatFun σ ℤ)).range := by
  obtain ⟨A, hA⟩ := hp
  refine exists_algebraMap_eq_of_forall_regularAlong (fun b c hbc => ?_)
    (S.toList.map fun j => (a, j)) (fun p hq => ?_) (A := A) ?_
  · by_cases hbc' : b ∈ S ∧ c ∈ S
    · rw [show r = algebraMap _ (RatFun σ ℤ) A * ∏ j ∈ S, (diagonal ℤ a j)⁻¹ by
        rw [hA, Finset.prod_inv_distrib, mul_inv_cancel_right₀]
        exact Finset.prod_ne_zero_iff.2 fun j hj =>
          diagonal_ne_zero fun h => ha (by subst h; exact hj)]
      refine mul_mem (algebraMap_mem_regularAlong b c A) (prod_mem fun j hj => ?_)
      rw [← zpow_neg_one]
      refine zpow_diagonal_mem_regularAlong (fun h => ha (by subst h; exact hj)) (fun h => ?_)
        (fun h => ?_) _ <;>
        simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;> tauto
    · exact hr b c (not_and_or.1 hbc')
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hq
    exact fun h : a = j => ha (by subst h; exact Finset.mem_toList.1 hj)
  · rw [hA, List.map_map, map_list_prod, List.map_map]
    congr 1
    exact (Finset.prod_map_toList S _).symm.trans rfl |>.symm

/-- **The vanishing below the top.**  If the products of the sums of two systems of signs, times
the differences of a further variable and the variables of `S`, are polynomials, then the sums of
the first system vanish below the top. -/
theorem signedSum_eq_zero (hε : ∀ e ∈ S, ε e ^ 2 = 1) (hε' : ∀ e ∈ S, ε' e ^ 2 = 1) {a : σ}
    (ha : a ∉ S)
    (h : ∀ i l, i < S.card → l < S.card → i + l + 2 < 2 * S.card →
      (signedSum S ε i * signedSum S ε' l) * ∏ j ∈ S, diagonal ℤ a j ∈
        (algebraMap (MvPolynomial σ ℤ) (RatFun σ ℤ)).range)
    {k : ℕ} (hk : k + 1 < S.card) : signedSum S ε k = 0 := by
  have hzero : ∀ i l, i < S.card → l < S.card → i + l + 2 < 2 * S.card →
      signedSum S ε i * signedSum S ε' l = 0 := fun i l hi hl hil =>
    eq_zero_of_hasDegree_neg ((hasDegree_signedSum hε i).mul (hasDegree_signedSum hε' l))
      (by omega) (mem_range_of_mul_prod_diagonal ha (fun b c hbc =>
        mul_mem (signedSum_mem_regularAlong hε i hbc) (signedSum_mem_regularAlong hε' l hbc))
        (h i l hi hl hil))
  by_cases hl : ∃ l, l + 1 < S.card ∧ signedSum S ε' l ≠ 0
  · obtain ⟨l, hl, hne⟩ := hl
    exact (mul_eq_zero.1 (hzero k l (by omega) (by omega) (by omega))).resolve_right hne
  · simp only [not_exists, not_and, not_not] at hl
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.1 (show 0 < S.card by omega)
    refine (mul_eq_zero.1 (hzero k (S.card - 1) (by omega) (by omega) (by omega))).resolve_right ?_
    rw [signedSum_eq (fun e he => signs_eq hl he he₀) (by omega), if_pos (by omega)]
    exact fun h0 => by simpa [h0] using hε' e₀ he₀

/-- **One sign.**  If the interpolation at `xₐ` of the values `ε e = ± 1` at the `xₑ`, `e ∈ S`,
is a polynomial, all values are that polynomial. -/
theorem interpolation_sign (hε : ∀ e ∈ S, ε e ^ 2 = 1) {a : σ} (ha : a ∉ S) {r : RatFun σ ℤ}
    (hr : r = ∑ e ∈ S, ε e * ((∏ j ∈ S.erase e, diagonal ℤ a j) /
      ∏ j ∈ S.erase e, diagonal ℤ e j))
    (hp : r ∈ (algebraMap (MvPolynomial σ ℤ) (RatFun σ ℤ)).range) {e : σ} (he : e ∈ S) :
    ε e = r := by
  classical
  have hdeg : HasDegree r 0 := by
    rw [hr]
    refine HasDegree.sum _ fun f hf => ?_
    rw [← Finset.prod_div_distrib]
    have h1 := HasDegree.prod (S.erase f) (f := fun j => diagonal ℤ a j / diagonal ℤ f j)
      (m := fun _ => 0) fun j hj => by
        obtain ⟨hjf, hjS⟩ := Finset.mem_erase.1 hj
        rw [div_eq_mul_inv]
        simpa using (hasDegree_zpow_diagonal (fun h => ha (by subst h; exact hjS)) 1).mul
          (hasDegree_zpow_diagonal hjf.symm (-1))
    simpa using (hasDegree_of_sq_eq_one (hε f hf)).mul h1
  obtain ⟨p, hp⟩ := hp
  obtain ⟨c, rfl⟩ : ∃ c : ℤ, p = C c := by
    refine ⟨coeff 0 p, ?_⟩
    ext d
    rw [coeff_C]
    split_ifs with hd
    · rw [hd]
    · refine notMem_support_iff.1 fun hd' => hd ?_
      have := (hp ▸ hdeg).degree_eq_of_mem_support hd'
      exact (Finsupp.degree_eq_zero_iff d).1 (by omega) |>.symm
  -- the signs as integers
  have hs : ∀ f ∈ S, ∃ s : ℤ, ε f = algebraMap _ (RatFun σ ℤ) (C s : MvPolynomial σ ℤ) := by
    intro f hf
    rcases sq_eq_one_iff.1 (hε f hf) with h | h
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩
  choose! s hs using hs
  set P : σ → MvPolynomial σ ℤ := fun f => ∏ j ∈ S.erase f, (X f - X j) with hP
  set L : σ → MvPolynomial σ ℤ := fun f => ∏ j ∈ S.erase f, (X a - X j) with hL
  have hne : ∀ f, P f ≠ 0 := fun f => Finset.prod_ne_zero_iff.2 fun j hj =>
    sub_ne_zero.2 fun h => (Finset.mem_erase.1 hj).1 (X_injective h).symm
  have hPd : ∀ f, algebraMap _ (RatFun σ ℤ) (P f) = ∏ j ∈ S.erase f, diagonal ℤ f j := fun f => by
    simp [hP, diagonal]
  have hLd : ∀ f, algebraMap _ (RatFun σ ℤ) (L f) = ∏ j ∈ S.erase f, diagonal ℤ a j := fun f => by
    simp [hL, diagonal]
  have key : C c * ∏ f ∈ S, P f = ∑ f ∈ S, C (s f) * L f * ∏ g ∈ S.erase f, P g := by
    refine IsFractionRing.injective (MvPolynomial σ ℤ) (RatFun σ ℤ) ?_
    rw [map_mul, hp, hr, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [map_mul, map_mul, ← hs f hf, ← hPd f, ← hLd f, ← Finset.mul_prod_erase S P hf, map_mul]
    field_simp [(map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial σ ℤ) (RatFun σ ℤ))).2
      (hne f)]
  -- set `xₐ` equal to `xₑ`
  set φ : MvPolynomial σ ℤ →ₐ[ℤ] MvPolynomial σ ℤ := rename (Function.update id a e)
  have hid : ∀ j ∈ S, φ (X j) = X j := fun j hj => by
    rw [rename_X, Function.update_of_ne (fun h => ha (by subst h; exact hj)), id]
  have hφP : ∀ f ∈ S, φ (P f) = P f := fun f hf => by
    rw [hP, map_prod]
    exact Finset.prod_congr rfl fun j hj => by
      rw [map_sub, hid f hf, hid j (Finset.mem_erase.1 hj).2]
  have hφL : ∀ f ∈ S, φ (L f) = if f = e then P e else 0 := fun f hf => by
    rw [hL, map_prod]
    split_ifs with hfe
    · subst hfe
      exact Finset.prod_congr rfl fun j hj => by
        rw [map_sub, hid j (Finset.mem_erase.1 hj).2, rename_X, Function.update_self]
    · refine Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hfe, he⟩) ?_
      rw [map_sub, hid e he, rename_X, Function.update_self, sub_self]
  have hk := congrArg φ key
  rw [map_mul, map_sum, map_prod, Finset.prod_congr rfl hφP, Finset.sum_eq_single e] at hk
  · rw [map_mul, map_mul, hφL e he, if_pos rfl, map_prod,
      Finset.prod_congr rfl fun g hg => hφP g (Finset.mem_erase.1 hg).2, rename_C, rename_C,
      mul_assoc, Finset.mul_prod_erase S P he] at hk
    rw [hs e he, ← hp, mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun f _ => hne f) hk]
  · intro f hf hfe
    rw [map_mul, map_mul, hφL f hf, if_neg hfe, mul_zero, zero_mul]
  · exact fun hn => absurd he hn

end Signs

section Contraction

variable {R : Type*} [CommRing R] {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

/-- **The algebra of the cancellation**, with rows acted on from the right.  Let `d₁ d₂ = 0`, let
`d₁` have the retraction `s` and `d₂` the section `t`, let `i₀` and `p₀` compose after correction
to an invertible `X`, and let the sizes agree.  Then the middle is the sum of the image of `d₁`,
of `δ` and of a copy of the last module, by maps that are sums of products of the given ones. -/
theorem exists_contraction (d₁ : Matrix α β R) (d₂ : Matrix β γ R) (s : Matrix β α R)
    (t : Matrix γ β R) (i₀ : Matrix δ β R) (p₀ : Matrix β δ R) (X' : Matrix δ δ R)
    (hd : d₁ * d₂ = 0) (hs : d₁ * s = 1) (ht : t * d₂ = 1)
    (hX : (i₀ * ((1 : Matrix β β R) - d₂ * t)) * (((1 : Matrix β β R) - s * d₁) * p₀) * X' = 1)
    (hcard : Fintype.card α + Fintype.card δ + Fintype.card γ = Fintype.card β) :
    let i := i₀ * ((1 : Matrix β β R) - d₂ * t)
    let p := ((1 : Matrix β β R) - s * d₁) * p₀ * X'
    let s' := ((1 : Matrix β β R) - p * i) * s
    let t' := t * ((1 : Matrix β β R) - p * i) * ((1 : Matrix β β R) - s' * d₁)
    i * d₂ = 0 ∧ d₁ * p = 0 ∧ i * p = 1 ∧ d₁ * s' = 1 ∧ t' * d₂ = 1 ∧ i * s' = 0 ∧ t' * s' = 0 ∧
      t' * p = 0 ∧ s' * d₁ + p * i + d₂ * t' = 1 := by
  intro i p s' t'
  have hid : i * d₂ = 0 := by
    simp only [i, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, ht, Matrix.mul_one, sub_self,
      Matrix.mul_zero]
  have hdp : d₁ * p = 0 := by
    simp only [p, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, hs, Matrix.one_mul, sub_self,
      Matrix.zero_mul]
  have hip : i * p = 1 := by
    simp only [i, p, ← Matrix.mul_assoc] at hX ⊢
    exact hX
  have hds : d₁ * s' = 1 := by
    simp only [s', Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, hs, ← Matrix.mul_assoc, hdp,
      Matrix.zero_mul, sub_zero]
  have his : i * s' = 0 := by
    simp only [s', Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, ← Matrix.mul_assoc, hip,
      sub_self]
  have htd : t' * d₂ = 1 := by
    simp only [t', Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc,
      hid, hd, Matrix.mul_zero, sub_zero, ht]
  have hts : t' * s' = 0 := by
    simp only [t', Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, hds, Matrix.mul_one, sub_self,
      Matrix.mul_zero]
  have htp : t' * p = 0 := by
    simp only [t', Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, hdp, Matrix.mul_zero, sub_zero,
      hip, Matrix.mul_one, sub_self]
  refine ⟨hid, hdp, hip, hds, htd, his, hts, htp, ?_⟩
  have hU : Matrix.fromRows (Matrix.fromRows d₁ i) t' *
      Matrix.fromCols (Matrix.fromCols s' p) d₂ = 1 := by
    rw [Matrix.fromRows_mul_fromCols, Matrix.fromRows_mul_fromCols, Matrix.fromRows_mul,
      Matrix.mul_fromCols, hds, hdp, his, hip, hd, hid, htd, hts, htp]
    ext (j | j) (k | k) <;> (try rcases j with j | j) <;> (try rcases k with k | k) <;>
      simp [Matrix.one_apply]
  have := (Matrix.mul_eq_one_comm_of_card_eq _ _ _ (by
    simp only [Fintype.card_sum]; omega)).1 hU
  rw [Matrix.fromCols_mul_fromRows, Matrix.fromCols_mul_fromRows] at this
  exact this

end Contraction

end GlFoam
