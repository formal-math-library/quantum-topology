import Canon.Lemmas.Lie.Sl2Verma
import Canon.Lie.VermaModule

/-!
# Coordinates on the Verma modules of `sl₂`

Let `M` be a module of `U(sl₂)` with a vector `v` such that `e v = 0`, `h v = λ(h) v` and the
vectors `fᵏ v` are a basis of `M`: a Verma module of highest weight `λ`. This file has the linear
forms on `M` that are used to describe its dual, and the automorphism `x ↦ -xᵗ` of `sl₂`.

## Main definitions and results

* `LieAlgebra.Sl2Chevalley.negTranspose`: the automorphism `x ↦ -xᵗ` of `sl₂`; it is an
  involution, it is `-1` on the Cartan subalgebra and it exchanges `e` and `-f`.
* `LieAlgebra.Sl2Chevalley.IsVermaVector`: the three properties of `v` above.
* `LieAlgebra.Sl2Chevalley.coeffForm`: the `k`-th coordinate in the basis `fʲ v`;
  `IsVermaVector.dual_ext`: a linear form is determined by its values on the basis.
* `LieAlgebra.Sl2Chevalley.wt`: the weight `λ - k α` of `fᵏ v`;
  `coeffForm_eq_zero_of_ne`: the `k`-th coordinate vanishes on the vectors of any other weight;
  `IsVermaVector.eq_zero_of_forall_ne`: there are no vectors of other weights.
* `LieAlgebra.Sl2Chevalley.sumForm`: the sum of all coordinates.
* `LieAlgebra.Sl2Chevalley.isVermaVector_mk_one`: the class of `1` in the Verma module of `sl₂`
  is such a vector `v`, of weight `λ - ρ`.
-/

noncomputable section

namespace LieAlgebra

namespace Sl2Chevalley

open SpecialLinear UniversalEnvelopingAlgebra Polynomial Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable (K : Type*) [Field K]

/-- The automorphism `x ↦ -xᵗ` of `sl₂`. -/
def negTranspose : sl (Fin 2) K ≃ₗ⁅K⁆ sl (Fin 2) K where
  toFun x := ⟨-x.val.transpose, by
    change Matrix.trace (-x.val.transpose) = 0
    rw [Matrix.trace_neg, Matrix.trace_transpose, show Matrix.trace x.val = 0 from x.property,
      neg_zero]⟩
  map_add' x y := Subtype.ext (by
    change -(x.val + y.val).transpose = -x.val.transpose + -y.val.transpose
    rw [Matrix.transpose_add, neg_add])
  map_smul' c x := Subtype.ext (by
    change -(c • x.val).transpose = c • -x.val.transpose
    rw [Matrix.transpose_smul, smul_neg])
  map_lie' {x y} := Subtype.ext (by
    change -(x.val * y.val - y.val * x.val).transpose =
      -x.val.transpose * -y.val.transpose - -y.val.transpose * -x.val.transpose
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul]
    noncomm_ring)
  invFun x := ⟨-x.val.transpose, by
    change Matrix.trace (-x.val.transpose) = 0
    rw [Matrix.trace_neg, Matrix.trace_transpose, show Matrix.trace x.val = 0 from x.property,
      neg_zero]⟩
  left_inv x := Subtype.ext (by
    change -(-x.val.transpose).transpose = x.val
    rw [Matrix.transpose_neg, Matrix.transpose_transpose, neg_neg])
  right_inv x := Subtype.ext (by
    change -(-x.val.transpose).transpose = x.val
    rw [Matrix.transpose_neg, Matrix.transpose_transpose, neg_neg])

/-- The automorphism `x ↦ -xᵗ` of `sl₂` is an involution. -/
theorem negTranspose_negTranspose (x : sl (Fin 2) K) : negTranspose K (negTranspose K x) = x :=
  (negTranspose K).left_inv x

/-- The automorphism `x ↦ -xᵗ` sends `e` to `-f`. -/
theorem negTranspose_e : negTranspose K (e K) = -f K := by
  refine (ext_iff_val K _ _).2 ⟨?_, ?_, ?_⟩
  · change -(e K).val 0 0 = -(f K).val 0 0
    rw [(e_val K).1, (f_val K).1]
  · change -(e K).val 1 0 = -(f K).val 0 1
    rw [(e_val K).2.2, (f_val K).2.1]
  · change -(e K).val 0 1 = -(f K).val 1 0
    rw [(e_val K).2.1, (f_val K).2.2]

/-- The automorphism `x ↦ -xᵗ` sends `f` to `-e`. -/
theorem negTranspose_f : negTranspose K (f K) = -e K := by
  refine (ext_iff_val K _ _).2 ⟨?_, ?_, ?_⟩
  · change -(f K).val 0 0 = -(e K).val 0 0
    rw [(e_val K).1, (f_val K).1]
  · change -(f K).val 1 0 = -(e K).val 0 1
    rw [(e_val K).2.1, (f_val K).2.2]
  · change -(f K).val 0 1 = -(e K).val 1 0
    rw [(e_val K).2.2, (f_val K).2.1]

/-- The automorphism `x ↦ -xᵗ` sends `h` to `-h`. -/
theorem negTranspose_h : negTranspose K (h K) = -h K := by
  refine (ext_iff_val K _ _).2 ⟨?_, ?_, ?_⟩
  · rfl
  · change -(h K).val 1 0 = -(h K).val 0 1
    rw [(h_val K).2.1, (h_val K).2.2]
  · change -(h K).val 0 1 = -(h K).val 1 0
    rw [(h_val K).2.1, (h_val K).2.2]

/-- The coefficients of `h p = μ p - 2 X p'` on polynomials. -/
theorem coeff_vermaH (μ : K) (p : K[X]) (k : ℕ) :
    (vermaH K μ p).coeff k = (μ - 2 * k) * p.coeff k := by
  have h2 : (2 : K[X]) = C 2 := (C_ofNat 2).symm
  rw [vermaH_apply, coeff_sub, coeff_C_mul, mul_assoc, h2, coeff_C_mul]
  rcases k with _ | k
  · rw [coeff_X_mul_zero, Nat.cast_zero]
    ring
  · rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

section PolyMap

variable {M : Type*} [AddCommGroup M] [Module K M]
  [Module (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) M] (v : M)

/-- The linear map `p ↦ p(f) v` from the polynomials to a module of `U(sl₂)`. -/
def polyMap : K[X] →ₗ[K] M :=
  ((LinearMap.toSpanSingleton (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) _ v).restrictScalars
    K).comp (aeval (ι K (f K))).toLinearMap

/-- The map `p ↦ p(f) v` sends a polynomial `p` to `p(f)` applied to `v`. -/
theorem polyMap_apply (p : K[X]) : polyMap K v p = aeval (ι K (f K)) p • v :=
  rfl

/-- The map `p ↦ p(f) v` sends `X ^ k` to `fᵏ v`. -/
theorem polyMap_X_pow (k : ℕ) : polyMap K v (X ^ k) = ι K (f K) ^ k • v := by
  rw [polyMap_apply, map_pow, aeval_X]

end PolyMap

section Cartan

variable [CharZero K]

/-- The automorphism `x ↦ -xᵗ` of `sl₂` is `-1` on the Cartan subalgebra. -/
theorem negTranspose_of_mem_cartan (x : cartan K) :
    negTranspose K (x : sl (Fin 2) K) = -(x : sl (Fin 2) K) := by
  have hx : (x : sl (Fin 2) K) = x.1.val 0 0 • h K := congrArg Subtype.val (eq_smul_hCartan K x)
  rw [hx, map_smul, negTranspose_h, smul_neg]

/-- The coordinate of a member of the Cartan subalgebra of `sl₂` along `h`. -/
def hCoord : Dual K (cartan K) where
  toFun x := x.1.val 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coordinate of `h` along `h` is `1`. -/
theorem hCoord_hCartan : hCoord K (hCartan K) = 1 :=
  hCartan_val K

variable {K}

/-- A linear form on the Cartan subalgebra of `sl₂` is determined by its value at `h`. -/
theorem dual_cartan_ext {μ ν : Dual K (cartan K)} (hμν : μ (hCartan K) = ν (hCartan K)) :
    μ = ν := by
  refine LinearMap.ext fun x => ?_
  rw [eq_smul_hCartan K x, map_smul, map_smul, hμν]

variable (K)

/-- The weight `λ - k α` of `fᵏ v`, for a highest weight vector `v` of weight `λ`; `α(h) = 2`. -/
def wt (l : Dual K (cartan K)) (k : ℕ) : Dual K (cartan K) :=
  l - (2 * k : K) • hCoord K

/-- The weight `λ - k α` takes the value `λ(h) - 2 k` at `h`. -/
theorem wt_hCartan (l : Dual K (cartan K)) (k : ℕ) :
    wt K l k (hCartan K) = l (hCartan K) - 2 * k := by
  rw [wt, LinearMap.sub_apply, LinearMap.smul_apply, hCoord_hCartan, smul_eq_mul, mul_one]

/-- The weights `λ - k α` are distinct. -/
theorem wt_injective (l : Dual K (cartan K)) : Function.Injective (wt K l) := by
  intro j k hjk
  have h1 := congrArg (fun μ : Dual K (cartan K) => μ (hCartan K)) hjk
  simp only [wt_hCartan] at h1
  have h2 : (j : K) = k := by linear_combination (-1 / 2 : K) * h1
  exact Nat.cast_injective h2

variable {K}
variable {M : Type*} [AddCommGroup M] [Module K M]
  [Module (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) M]

/-- A vector `v` of a module of `U(sl₂)` that is killed by `e`, on which `h` acts by `λ(h)`, and
such that the vectors `fᵏ v` are a basis of the module: the generator of a Verma module of highest
weight `λ`. -/
structure IsVermaVector (l : Dual K (cartan K)) (v : M) : Prop where
  /-- `e` kills the vector. -/
  e_smul : ι K (e K) • v = 0
  /-- `h` acts on the vector by `λ(h)`. -/
  h_smul : ι K (h K) • v = l (hCartan K) • v
  /-- Every vector of the module is `p(f) v` for exactly one polynomial `p`. -/
  bijective : Function.Bijective fun p : K[X] => aeval (ι K (f K)) p • v

variable {v : M} {l : Dual K (cartan K)}

namespace IsVermaVector

/-- For a Verma vector `v` the map `p ↦ p(f) v` from the polynomials to the module is bijective. -/
theorem bijective_polyMap (hv : IsVermaVector l v) : Function.Bijective (polyMap K v) :=
  hv.bijective

/-- `h fᵏ v = (λ(h) - 2 k) fᵏ v`. -/
theorem h_smul_pow (hv : IsVermaVector l v) (k : ℕ) :
    ι K (h K) • ι K (f K) ^ k • v = (l (hCartan K) - 2 * k) • ι K (f K) ^ k • v :=
  ι_h_smul_pow_smul hv.e_smul hv.h_smul k

/-- `e fᵏ⁺¹ v = (k + 1) (λ(h) - k) fᵏ v`. -/
theorem e_smul_pow_succ (hv : IsVermaVector l v) (k : ℕ) :
    ι K (e K) • ι K (f K) ^ (k + 1) • v =
      ((k + 1) * (l (hCartan K) - k)) • ι K (f K) ^ k • v :=
  ι_e_smul_pow_succ_smul hv.e_smul hv.h_smul k

/-- No power of `f` kills the vector. -/
theorem pow_smul_ne_zero (hv : IsVermaVector l v) (k : ℕ) : ι K (f K) ^ k • v ≠ 0 := by
  rw [← polyMap_X_pow K]
  intro h0
  exact pow_ne_zero k X_ne_zero (hv.bijective_polyMap.1 (h0.trans (map_zero _).symm))

/-- The vector `fᵏ v` has weight `λ - k α`. -/
theorem smul_pow (hv : IsVermaVector l v) (k : ℕ) (x : cartan K) :
    ι K (x : sl (Fin 2) K) • ι K (f K) ^ k • v = wt K l k x • ι K (f K) ^ k • v := by
  have hx : (x : sl (Fin 2) K) = x.1.val 0 0 • h K := congrArg Subtype.val (eq_smul_hCartan K x)
  have hw : wt K l k x = x.1.val 0 0 * (l (hCartan K) - 2 * k) := by
    conv_lhs => rw [eq_smul_hCartan K x]
    rw [map_smul, wt_hCartan, smul_eq_mul]
  rw [hx, map_smul, smul_assoc, hv.h_smul_pow, hw, mul_smul]

/-- Two linear forms that agree on the vectors `fʲ v` are equal. -/
theorem dual_ext (hv : IsVermaVector l v) {g₁ g₂ : Dual K M}
    (hg : ∀ j : ℕ, g₁ (ι K (f K) ^ j • v) = g₂ (ι K (f K) ^ j • v)) : g₁ = g₂ := by
  have h1 : g₁ ∘ₗ polyMap K v = g₂ ∘ₗ polyMap K v := by
    refine lhom_ext' fun n => LinearMap.ext fun a => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      ← smul_X_eq_monomial, map_smul, map_smul, map_smul, polyMap_X_pow, hg n]
  refine LinearMap.ext fun m => ?_
  obtain ⟨p, rfl⟩ := hv.bijective_polyMap.2 m
  exact LinearMap.congr_fun h1 p

/-- If `h` acts on `p(f) v` by a scalar `c`, the coefficients of `p` vanish in the degrees `k`
with `c ≠ λ(h) - 2 k`. -/
theorem coeff_eq_zero_of_smul_eq (hv : IsVermaVector l v) {p : K[X]} {c : K}
    (hp : ι K (h K) • polyMap K v p = c • polyMap K v p) {k : ℕ} (hk : c ≠ l (hCartan K) - 2 * k) :
    p.coeff k = 0 := by
  have h2 : ι K (h K) • polyMap K v p = polyMap K v (vermaH K (l (hCartan K)) p) := by
    rw [polyMap_apply, polyMap_apply, ι_smul_aeval_smul hv.e_smul hv.h_smul p (h K), vermaHom_h]
  have h3 : vermaH K (l (hCartan K)) p = c • p := by
    apply hv.bijective_polyMap.1
    rw [← h2, hp, map_smul]
  have h4 : (l (hCartan K) - 2 * k) * p.coeff k = c * p.coeff k := by
    rw [← coeff_vermaH, h3, coeff_smul, smul_eq_mul]
  by_contra h0
  exact hk (mul_right_cancel₀ h0 h4).symm

/-- A vector on which the Cartan subalgebra acts by a linear form that is none of the weights
`λ - k α` is zero. -/
theorem eq_zero_of_forall_ne (hv : IsVermaVector l v) {ν : Dual K (cartan K)}
    (hν : ∀ k : ℕ, ν ≠ wt K l k) {m : M}
    (hm : ∀ x : cartan K, ι K (x : sl (Fin 2) K) • m = ν x • m) : m = 0 := by
  obtain ⟨p, rfl⟩ := hv.bijective_polyMap.2 m
  have hp : p = 0 := Polynomial.ext fun k => by
    rw [coeff_zero]
    refine hv.coeff_eq_zero_of_smul_eq (hm (hCartan K)) fun hk => hν k (dual_cartan_ext ?_)
    rw [wt_hCartan, hk]
  rw [hp, map_zero]

end IsVermaVector

/-- The `k`-th coordinate in the basis `fʲ v`. -/
def coeffForm (hv : IsVermaVector l v) (k : ℕ) : Dual K M :=
  lcoeff K k ∘ₗ (LinearEquiv.ofBijective (polyMap K v) hv.bijective_polyMap).symm

/-- The `k`-th coordinate of `p(f) v` is the coefficient of `X ^ k` in the polynomial `p`. -/
theorem coeffForm_polyMap (hv : IsVermaVector l v) (k : ℕ) (p : K[X]) :
    coeffForm hv k (polyMap K v p) = p.coeff k := by
  change lcoeff K k ((LinearEquiv.ofBijective (polyMap K v) hv.bijective_polyMap).symm
    (LinearEquiv.ofBijective (polyMap K v) hv.bijective_polyMap p)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

/-- The coordinates of the basis vectors. -/
theorem coeffForm_pow_smul (hv : IsVermaVector l v) (k j : ℕ) :
    coeffForm hv k (ι K (f K) ^ j • v) = if k = j then 1 else 0 := by
  rw [← polyMap_X_pow K, coeffForm_polyMap, coeff_X_pow]

/-- The `k`-th coordinate vanishes on the vectors of every weight but `λ - k α`. -/
theorem coeffForm_eq_zero_of_ne (hv : IsVermaVector l v) (k : ℕ) {ν : Dual K (cartan K)}
    (hν : ν ≠ wt K l k) {m : M}
    (hm : ∀ x : cartan K, ι K (x : sl (Fin 2) K) • m = ν x • m) : coeffForm hv k m = 0 := by
  obtain ⟨p, rfl⟩ := hv.bijective_polyMap.2 m
  rw [coeffForm_polyMap]
  refine hv.coeff_eq_zero_of_smul_eq (hm (hCartan K)) fun hk => hν (dual_cartan_ext ?_)
  rw [wt_hCartan, hk]

/-- The sum of all coordinates in the basis `fʲ v`. -/
def sumForm (hv : IsVermaVector l v) : Dual K M :=
  leval (1 : K) ∘ₗ (LinearEquiv.ofBijective (polyMap K v) hv.bijective_polyMap).symm

/-- The sum of all coordinates of the basis vector `fʲ v` is `1`. -/
theorem sumForm_pow_smul (hv : IsVermaVector l v) (j : ℕ) :
    sumForm hv (ι K (f K) ^ j • v) = 1 := by
  rw [← polyMap_X_pow K]
  change leval (1 : K) ((LinearEquiv.ofBijective (polyMap K v) hv.bijective_polyMap).symm
    (LinearEquiv.ofBijective (polyMap K v) hv.bijective_polyMap (X ^ j))) = 1
  rw [LinearEquiv.symm_apply_apply]
  change eval 1 (X ^ j) = 1
  rw [eval_pow, eval_X, one_pow]

end Cartan

section Verma

open LieModule LieAlgebra.IsKilling

variable [CharZero K] (b : (rootSystem (cartan K)).Base) (l : Dual K (cartan K))

/-- For `sl₂` with `e` a positive root vector, the class of `1` in the Verma module `M(λ)` is
killed by `e`, the Cartan subalgebra acts on it by `λ - ρ`, and the vectors `fᵏ v` are a basis
of the module. -/
theorem isVermaVector_mk_one (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2) :
    IsVermaVector (l - halfSumPos (cartan K) b)
      (Submodule.Quotient.mk 1 : ShiftedVermaModule (cartan K) b l) := by
  obtain ⟨α, hα⟩ := exists_root_apply_two K
  have he : ι K (e K) ∈ vermaIdeal (cartan K) b l :=
    Ideal.subset_span (Or.inl ⟨α, (hb α).2 hα, e K, e_mem_rootSpace_of_apply K hα, rfl⟩)
  have hh : ι K (h K) - algebraMap K _ ((l - halfSumPos (cartan K) b) (hCartan K)) ∈
      vermaIdeal (cartan K) b l := Ideal.subset_span (Or.inr ⟨hCartan K, rfl⟩)
  have hval : ∀ x : cartan K, (l - halfSumPos (cartan K) b) x =
      x.1.val 0 0 * (l - halfSumPos (cartan K) b) (hCartan K) := fun x => by
    conv_lhs => rw [eq_smul_hCartan K x]
    rw [map_smul, smul_eq_mul]
  have hmk : ∀ u : UniversalEnvelopingAlgebra K (sl (Fin 2) K),
      u • (Submodule.Quotient.mk 1 : ShiftedVermaModule (cartan K) b l) =
        Submodule.Quotient.mk u := fun u => by
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  refine ⟨?_, ?_, bijective_aeval_smul_mk ?_ he hh⟩
  · rw [hmk]
    exact (Submodule.Quotient.mk_eq_zero _).2 he
  · rw [← algebraMap_smul (UniversalEnvelopingAlgebra K (sl (Fin 2) K))
      ((l - halfSumPos (cartan K) b) (hCartan K)), hmk, hmk]
    exact (Submodule.Quotient.eq _).2 hh
  · rintro s (⟨β, hβ, x, hx, rfl⟩ | ⟨x, rfl⟩)
    · exact vermaRep_ι_apply_one_of_mem_rootSpace K _ ((hb β).1 hβ) hx
    · rw [hval x]
      exact vermaRep_ι_sub_apply_one K _ x

end Verma

end Sl2Chevalley

end LieAlgebra

end
