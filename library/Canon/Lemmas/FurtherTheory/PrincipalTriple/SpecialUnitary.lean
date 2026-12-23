/-
Principal triples in the Lie algebra of the special unitary group.
-/
import Canon.Lemmas.FurtherTheory.PrincipalTriple.Rank

/-!
# Principal triples of the special unitary groups

A triple of `su(N)` with the relations of `su(2)` is principal exactly when the representation on
`ℂ ^ N` is irreducible, and there is such a triple for every `N`: the representation of spin
`(N - 1) / 2`.  The centraliser of its nilpotent element has dimension `N - 1`, the rank of `SU(N)`.

## Main results

* `FurtherTheory.PrincipalTriple.card_sub_one_le_finrank`: no centraliser in the complexified Lie
  algebra of `SU(n)` has dimension below `n - 1`.
* `FurtherTheory.PrincipalTriple.isPrincipalTriple_specialUnitaryGroup_iff`: a triple is principal
  exactly when it is irreducible.
* `FurtherTheory.PrincipalTriple.finrank_eq_card_sub_one`,
  `FurtherTheory.PrincipalTriple.complexCentralizer_eq_span_pow`: the highest weight vectors of
  `su(n)` under a principal triple are `e, e ^ 2, …, e ^ (n - 1)`, of weight `1, 2, …, n - 1`.
-/

open Module Matrix Gauge
open scoped Matrix.Norms.Frobenius ComplexOrder

noncomputable section

namespace FurtherTheory.PrincipalTriple

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The complexified Lie algebra of `SU(n)` consists of the matrices of trace zero. -/
theorem mem_span_lieAlgebra_specialUnitaryGroup_iff {X : Matrix n n ℂ} :
    X ∈ Submodule.span ℂ (lieAlgebra (specialUnitaryGroup n ℂ)) ↔ X.trace = 0 := by
  constructor
  · intro hX
    refine (Submodule.span_le (p := LinearMap.ker (traceLinearMap n ℂ ℂ))).2 (fun Y hY => ?_) hX
    exact ((mem_lieAlgebra_specialUnitaryGroup_iff Y).1 hY).2
  · intro hX
    have h1 : (1 / 2 : ℂ) • (X - Xᴴ) ∈ lieAlgebra (specialUnitaryGroup n ℂ) := by
      refine (mem_lieAlgebra_specialUnitaryGroup_iff _).2
        ⟨?_, by simp [trace_conjTranspose, hX]⟩
      rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, ← smul_neg, neg_sub]
      simp
    have h2 : (-Complex.I / 2 : ℂ) • (X + Xᴴ) ∈ lieAlgebra (specialUnitaryGroup n ℂ) := by
      refine (mem_lieAlgebra_specialUnitaryGroup_iff _).2
        ⟨?_, by simp [trace_conjTranspose, hX]⟩
      rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, ← neg_smul,
        add_comm Xᴴ]
      congr 1
      simp [Complex.ext_iff]
      norm_num
    have h3 : X = (1 / 2 : ℂ) • (X - Xᴴ) + Complex.I • ((-Complex.I / 2 : ℂ) • (X + Xᴴ)) := by
      rw [smul_smul, show Complex.I * (-Complex.I / 2) = 1 / 2 by
        linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I]
      module
    rw [h3]
    exact add_mem (Submodule.subset_span h1) (Submodule.smul_mem _ _ (Submodule.subset_span h2))

/-- The centraliser of a matrix in the complexified Lie algebra of `SU(n)`. -/
theorem mem_complexCentralizer_specialUnitaryGroup_iff {x X : Matrix n n ℂ} :
    X ∈ complexCentralizer (specialUnitaryGroup n ℂ) x ↔ X.trace = 0 ∧ x * X = X * x := by
  rw [complexCentralizer, Submodule.mem_inf, mem_span_lieAlgebra_specialUnitaryGroup_iff,
    LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  rfl

/-- No centraliser in the complexified Lie algebra of `SU(n)` has dimension below `n - 1`. -/
theorem card_sub_one_le_finrank {x : Matrix n n ℂ} (hx : x.trace = 0) :
    Fintype.card n - 1 ≤ finrank ℂ (complexCentralizer (specialUnitaryGroup n ℂ) x) := by
  -- a diagonal matrix with different entries
  let k := Fintype.equivFin n
  let c : ℝ := (∑ i, ((k i : ℕ) : ℝ)) / Fintype.card n
  let d : n → ℂ := fun i => Complex.I * (((k i : ℕ) : ℝ) - c : ℝ)
  have hd : Function.Injective d := fun i j h => by
    have h1 := mul_left_cancel₀ Complex.I_ne_zero h
    have h2 : ((k i : ℕ) : ℝ) = (k j : ℕ) := by
      have := Complex.ofReal_injective h1
      linarith
    exact k.injective (Fin.ext (Nat.cast_injective h2))
  have hT : diagonal d ∈ lieAlgebra (specialUnitaryGroup n ℂ) := by
    refine (mem_lieAlgebra_specialUnitaryGroup_iff _).2 ⟨?_, ?_⟩
    · ext i j
      rcases eq_or_ne i j with rfl | hij
      · simp [d]
      · simp [diagonal_apply_ne _ hij, diagonal_apply_ne _ hij.symm]
    · rw [trace_diagonal, ← Finset.mul_sum, ← Complex.ofReal_sum, Finset.sum_sub_distrib]
      rcases isEmpty_or_nonempty n with h | h
      · simp
      · have : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
        simp [c, mul_div_cancel₀ _ this]
  have hdiag : ∀ X ∈ complexCentralizer (specialUnitaryGroup n ℂ) (diagonal d),
      X = diagonal X.diag := fun X hX => by
    have h := (mem_complexCentralizer_specialUnitaryGroup_iff.1 hX).2
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp
    · have h1 := congrFun (congrFun h i) j
      rw [diagonal_mul, mul_diagonal, mul_comm] at h1
      rw [diagonal_apply_ne _ hij]
      by_contra h0
      exact hij (hd (mul_left_cancel₀ h0 h1))
  refine le_trans ?_ (finrank_le_of_commutative
    (fun g hg => (mem_specialUnitaryGroup_iff.1 hg).1) isCompact_specialUnitaryGroup.isClosed hT
    (fun X hX Y hY => ?_) (mem_span_lieAlgebra_specialUnitaryGroup_iff.2 hx))
  · let s : (n → ℂ) →ₗ[ℂ] ℂ := traceLinearMap n ℂ ℂ ∘ₗ diagonalLinearMap n ℂ ℂ
    have h1 := s.finrank_range_add_finrank_ker
    have h2 : finrank ℂ (LinearMap.range s) ≤ 1 := (Submodule.finrank_le _).trans (by simp)
    have h3 : finrank ℂ (LinearMap.ker s) ≤
        finrank ℂ (complexCentralizer (specialUnitaryGroup n ℂ) (diagonal d)) := by
      rw [(Submodule.equivMapOfInjective (diagonalLinearMap n ℂ ℂ) diagonal_injective _).finrank_eq]
      refine Submodule.finrank_mono ?_
      rintro _ ⟨v, hv, rfl⟩
      refine mem_complexCentralizer_specialUnitaryGroup_iff.2 ⟨hv, ?_⟩
      simp [diagonal_mul_diagonal, mul_comm]
    rw [finrank_fintype_fun_eq_card] at h1
    omega
  · rw [hdiag X hX, hdiag Y hY, diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp [mul_comm]

/-- A matrix that commutes with `x` and kills a cyclic vector of `x` is zero. -/
theorem eq_zero_of_cyclic {x Y : Matrix n n ℂ} {u : n → ℂ}
    (hu : Submodule.span ℂ (Set.range fun k : ℕ => x ^ k *ᵥ u) = ⊤) (hY : x * Y = Y * x)
    (h : Y *ᵥ u = 0) : Y = 0 := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [zero_mulVec]
  have hi : (Pi.single i 1 : n → ℂ) ∈ Submodule.span ℂ (Set.range fun k : ℕ => x ^ k *ᵥ u) :=
    hu ▸ Submodule.mem_top
  refine (Submodule.span_le (p := LinearMap.ker Y.mulVecLin)).2 ?_ hi
  rintro _ ⟨k, rfl⟩
  have hk : Y * x ^ k = x ^ k * Y := ((show Commute x Y from hY).pow_left k).symm.eq
  rw [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, hk, ← mulVec_mulVec, h,
    mulVec_zero]

/-- The centraliser of a matrix with a cyclic vector in the complexified Lie algebra of `SU(n)` has
dimension at most `n - 1`. -/
theorem finrank_le_of_cyclic {x : Matrix n n ℂ} {u : n → ℂ}
    (hu : Submodule.span ℂ (Set.range fun k : ℕ => x ^ k *ᵥ u) = ⊤) :
    finrank ℂ (complexCentralizer (specialUnitaryGroup n ℂ) x) ≤ Fintype.card n - 1 := by
  set C := complexCentralizer (specialUnitaryGroup n ℂ) x
  let φ : C →ₗ[ℂ] (n → ℂ) := (mulVecBilin ℂ ℂ).flip u ∘ₗ C.subtype
  have hφ : ∀ X : C, φ X = (X : Matrix n n ℂ) *ᵥ u := fun X => rfl
  have hC : ∀ X : C, x * X = X * x := fun X =>
    (mem_complexCentralizer_specialUnitaryGroup_iff.1 X.2).2
  have hinj : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun X hX =>
    Subtype.ext (eq_zero_of_cyclic hu (hC X) hX)
  rcases isEmpty_or_nonempty n with h | h
  · have := LinearMap.finrank_le_finrank_of_injective hinj
    simpa using this
  · have hne : LinearMap.range φ ≠ ⊤ := fun htop => by
      obtain ⟨X, hX⟩ := LinearMap.range_eq_top.1 htop u
      have h1 : (X : Matrix n n ℂ) - 1 = 0 := eq_zero_of_cyclic hu
        (by rw [mul_sub, sub_mul, hC, mul_one, one_mul]) (by rw [sub_mulVec, ← hφ, hX]; simp)
      have h2 := (mem_complexCentralizer_specialUnitaryGroup_iff.1 X.2).1
      rw [sub_eq_zero.1 h1, trace_one] at h2
      exact Nat.cast_ne_zero.2 Fintype.card_ne_zero h2
    have h1 := Submodule.finrank_lt hne
    rw [LinearMap.finrank_range_of_inj hinj, finrank_fintype_fun_eq_card] at h1
    omega

/-! ### Raising and lowering -/

/-- The relations of `su(2)`, with `e = t₁ + i t₂` and `H = i t₃`: `[H, e] = e`. -/
theorem raise_relation {t : Fin 3 → Matrix n n ℂ} (h0 : t 1 * t 2 - t 2 * t 1 = t 0)
    (h1 : t 2 * t 0 - t 0 * t 2 = t 1) :
    (Complex.I • t 2) * (t 0 + Complex.I • t 1) - (t 0 + Complex.I • t 1) * (Complex.I • t 2) =
      t 0 + Complex.I • t 1 := by
  have h2 : (Complex.I • t 2) * (t 0 + Complex.I • t 1) -
      (t 0 + Complex.I • t 1) * (Complex.I • t 2) =
      Complex.I • (t 2 * t 0 - t 0 * t 2) - (Complex.I * Complex.I) • (t 1 * t 2 - t 2 * t 1) := by
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub, smul_add]
    abel
  rw [h2, h0, h1, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_comm]

/-- The raising relation for powers: `[H, e ^ k] = k e ^ k`. -/
theorem raise_pow {H e : Matrix n n ℂ} (h : H * e - e * H = e) (k : ℕ) :
    H * e ^ k - e ^ k * H = (k : ℂ) • e ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : H * e ^ (k + 1) - e ^ (k + 1) * H =
        (H * e ^ k - e ^ k * H) * e + e ^ k * (H * e - e * H) := by
      simp only [pow_succ, sub_mul, mul_sub, mul_assoc]
      abel
    rw [h1, ih, h, smul_mul_assoc, ← pow_succ, Nat.cast_succ, add_smul, one_smul]

/-- A matrix `e` with `[H, e] = e` is nilpotent. -/
theorem isNilpotent_of_raise {H e : Matrix n n ℂ} (h : H * e - e * H = e) : IsNilpotent e := by
  by_contra hne
  let D : Module.End ℂ (Matrix n n ℂ) := LinearMap.mulLeft ℂ H - LinearMap.mulRight ℂ H
  refine Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))
    ((Module.End.finite_hasEigenvalue D).subset ?_)
  rintro _ ⟨k, rfl⟩
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.2 (raise_pow h k), fun h0 => hne ⟨k, h0⟩⟩

omit [DecidableEq n] in
/-- A subspace stable under `H` and `e`, where `[H, e] = c e` with `c` real and not zero, contains
an eigenvector of `H` that `e` kills. -/
theorem exists_extremal {H e : Matrix n n ℂ} {c : ℝ} (hc : c ≠ 0)
    (h : H * e - e * H = (c : ℂ) • e) {W : Submodule ℂ (n → ℂ)} (hW : W ≠ ⊥)
    (hH : ∀ v ∈ W, H *ᵥ v ∈ W) (he : ∀ v ∈ W, e *ᵥ v ∈ W) :
    ∃ w ∈ W, w ≠ 0 ∧ e *ᵥ w = 0 ∧ ∃ μ : ℂ, H *ᵥ w = μ • w := by
  let D : Module.End ℂ W := H.mulVecLin.restrict hH
  have : Nontrivial W := (Submodule.nontrivial_iff_ne_bot).2 hW
  obtain ⟨μ, hμ, hmax⟩ := Set.exists_max_image {μ | D.HasEigenvalue μ} (fun μ => c * μ.re)
    (Module.End.finite_hasEigenvalue D) (Module.End.exists_eigenvalue D)
  obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
  have hw1 : H *ᵥ (w : n → ℂ) = μ • (w : n → ℂ) := congrArg Subtype.val hw.apply_eq_smul
  refine ⟨w, w.2, fun h0 => hw.2 (Subtype.ext h0), ?_, μ, hw1⟩
  by_contra hne
  have h1 : D.HasEigenvalue (μ + c) := Module.End.hasEigenvalue_of_hasEigenvector
    (x := ⟨e *ᵥ w, he w w.2⟩) ⟨Module.End.mem_eigenspace_iff.2 (Subtype.ext ?_),
      fun h0 => hne (congrArg Subtype.val h0)⟩
  · have h2 := hmax _ h1
    have h3 : 0 < c * c := mul_self_pos.2 hc
    simp only [Complex.add_re, Complex.ofReal_re, mul_add] at h2
    linarith
  · show H *ᵥ (e *ᵥ (w : n → ℂ)) = (μ + c) • (e *ᵥ (w : n → ℂ))
    have h2 : H * e = e * H + (c : ℂ) • e := by rw [← h]; abel
    rw [mulVec_mulVec, h2, add_mulVec, ← mulVec_mulVec, hw1, mulVec_smul, smul_mulVec, add_smul]

/-- An idempotent `P` that commutes with a nilpotent `e` commutes with all that commutes with
`e + P`. -/
theorem commute_idempotent {R : Type*} [Ring R] {e P Y : R} (he : IsNilpotent e)
    (hP : P * P = P) (heP : e * P = P * e) (hY : (e + P) * Y = Y * (e + P)) : P * Y = Y * P := by
  have hunit : IsUnit (1 + e) := he.isUnit_one_add
  obtain ⟨m, hm⟩ := he
  set Q := 1 - P with hQ
  have hPQ : P * Q = 0 := by rw [hQ, mul_sub, mul_one, hP, sub_self]
  have hQP : Q * P = 0 := by rw [hQ, sub_mul, one_mul, hP, sub_self]
  have heQ : e * Q = Q * e := by rw [hQ, mul_sub, sub_mul, mul_one, one_mul, heP]
  have hsum : P + Q = 1 := by rw [hQ]; abel
  -- the two parts of `Y` off the diagonal
  have h1 : P * Y * Q = 0 := by
    have h : SemiconjBy (P * Y * Q) e (1 + e) := by
      have h2 := congrArg (fun A => P * A * Q) hY
      simp only [add_mul, mul_add] at h2
      rw [show P * (e * Y) = e * (P * Y) by rw [← mul_assoc, ← heP, mul_assoc],
        show P * (P * Y) = P * Y by rw [← mul_assoc, hP],
        show P * (Y * e) * Q = P * Y * Q * e by simp only [mul_assoc, heQ],
        show P * (Y * P) * Q = 0 by simp only [mul_assoc, hPQ, mul_zero], add_zero] at h2
      rw [SemiconjBy, ← h2, add_mul, one_mul, add_comm, mul_assoc e]
    have h3 := h.pow_right m
    rw [SemiconjBy, hm, mul_zero] at h3
    exact ((hunit.pow m).mul_right_eq_zero).1 h3.symm
  have h2 : Q * Y * P = 0 := by
    have h : SemiconjBy (Q * Y * P) (1 + e) e := by
      have h2 := congrArg (fun A => Q * A * P) hY
      simp only [add_mul, mul_add] at h2
      rw [show Q * (e * Y) = e * (Q * Y) by rw [← mul_assoc, ← heQ, mul_assoc],
        show Q * (P * Y) = 0 by rw [← mul_assoc, hQP, zero_mul],
        show Q * (Y * e) * P = Q * Y * P * e by simp only [mul_assoc, heP],
        show Q * (Y * P) * P = Q * Y * P by simp only [mul_assoc, hP], zero_mul, add_zero] at h2
      rw [SemiconjBy, mul_add, mul_one, add_comm, ← h2, mul_assoc e]
    have h3 := h.pow_right m
    rw [SemiconjBy, hm, zero_mul] at h3
    exact ((hunit.pow m).mul_left_eq_zero).1 h3
  calc P * Y = P * Y * (P + Q) := by rw [hsum, mul_one]
    _ = (P + Q) * Y * P := by rw [mul_add, h1, add_mul, add_mul, h2]
    _ = Y * P := by rw [hsum, one_mul]

/-- The orthogonal projection onto an invariant subspace of skew-Hermitian matrices commutes with
them. -/
theorem exists_projection {ι : Type*} {t : ι → Matrix n n ℂ} (ht : ∀ a, (t a)ᴴ = -t a)
    {W : Submodule ℂ (n → ℂ)} (hW : ∀ a, ∀ v ∈ W, t a *ᵥ v ∈ W) :
    ∃ P : Matrix n n ℂ, P * P = P ∧ Pᴴ = P ∧ (∀ a, t a * P = P * t a) ∧
      ∀ v, v ∈ W ↔ P *ᵥ v = v := by
  let K : Submodule ℂ (EuclideanSpace ℂ n) := W.map
    ((WithLp.linearEquiv 2 ℂ (n → ℂ)).symm : (n → ℂ) →ₗ[ℂ] EuclideanSpace ℂ n)
  have hK : ∀ v, WithLp.toLp 2 v ∈ K ↔ v ∈ W := fun v => by
    constructor
    · rintro ⟨w, hw, h⟩
      obtain rfl : w = v := WithLp.toLp_injective 2 h
      exact hw
    · exact fun hv => ⟨v, hv, rfl⟩
  set P : Matrix n n ℂ := toEuclideanLin.symm (K.starProjection : EuclideanSpace ℂ n →ₗ[ℂ] _)
    with hP
  have hPv : ∀ v, WithLp.toLp 2 (P *ᵥ v) = K.starProjection (WithLp.toLp 2 v) := fun v => by
    have h : toEuclideanLin P (WithLp.toLp 2 v) = WithLp.toLp 2 (P *ᵥ v) := toLpLin_apply _ _ _ _
    rw [← h, hP, LinearEquiv.apply_symm_apply]
    rfl
  have hmem : ∀ v, P *ᵥ v ∈ W := fun v => by
    rw [← hK, hPv]
    exact K.starProjection_apply_mem _
  have hfix : ∀ v, v ∈ W ↔ P *ᵥ v = v := fun v => by
    rw [← hK, ← Submodule.starProjection_eq_self_iff, ← hPv]
    exact ⟨fun h => WithLp.toLp_injective 2 h, fun h => congrArg _ h⟩
  refine ⟨P, ?_, ?_, fun a => ?_, hfix⟩
  · refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [← mulVec_mulVec]
    exact (hfix _).1 (hmem _)
  · refine isSymmetric_toEuclideanLin_iff.1 ?_
    rw [hP, LinearEquiv.apply_symm_apply]
    exact K.starProjection_isSymmetric
  · refine Matrix.ext_of_mulVec_single fun i => ?_
    set v : n → ℂ := Pi.single i 1
    refine WithLp.toLp_injective 2 ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, hPv (t a *ᵥ v)]
    refine (Submodule.eq_starProjection_of_mem_orthogonal ((hK _).2 (hW a _ (hmem v))) ?_).symm
    intro k hk
    have h1 : WithLp.toLp 2 (t a *ᵥ v) - WithLp.toLp 2 (t a *ᵥ P *ᵥ v) =
        toEuclideanLin (t a) (WithLp.toLp 2 v - K.starProjection (WithLp.toLp 2 v)) := by
      rw [map_sub, ← hPv, toLpLin_apply, toLpLin_apply]
    have h2 : toEuclideanLin (-t a) k ∈ K := by
      have := K.neg_mem ((hK _).2 (hW a _ ((hK k.ofLp).1 hk)))
      rwa [map_neg, LinearMap.neg_apply, toLpLin_apply]
    rw [h1, ← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint, ht]
    exact K.sub_starProjection_mem_orthogonal _ _ h2

/-! ### Principal triples -/

section Triple

variable {t : Fin 3 → Matrix n n ℂ}

/-- A vector that `t₁ - i t₂` kills and `t₃` scales is cyclic for `t₁ + i t₂` if the triple is
irreducible. -/
theorem span_eq_top_of_irreducible (h2 : t 0 * t 1 - t 1 * t 0 = t 2)
    (h0 : t 1 * t 2 - t 2 * t 1 = t 0) (h1 : t 2 * t 0 - t 0 * t 2 = t 1)
    (hirr : ∀ W : Submodule ℂ (n → ℂ), (∀ a, ∀ v ∈ W, t a *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    {u : n → ℂ} (hu : u ≠ 0) (hfu : (-t 0 + Complex.I • t 1) *ᵥ u = 0) {μ : ℂ}
    (hHu : (Complex.I • t 2) *ᵥ u = μ • u) :
    Submodule.span ℂ (Set.range fun k : ℕ => (t 0 + Complex.I • t 1) ^ k *ᵥ u) = ⊤ := by
  set e := t 0 + Complex.I • t 1 with he
  set f := -t 0 + Complex.I • t 1 with hf
  set H := Complex.I • t 2 with hH
  have hHe : H * e - e * H = e := raise_relation h0 h1
  have hfe : f * e = e * f - (2 : ℂ) • H := by
    have h3 : e * f - f * e = (2 : ℂ) • Complex.I • (t 0 * t 1 - t 1 * t 0) := by
      simp only [he, hf, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_neg, neg_mul]
      module
    rw [hH, ← h2, ← h3]
    abel
  set W := Submodule.span ℂ (Set.range fun k : ℕ => e ^ k *ᵥ u)
  have hmem : ∀ k, e ^ k *ᵥ u ∈ W := fun k => Submodule.subset_span ⟨k, rfl⟩
  have hHk : ∀ k : ℕ, H *ᵥ (e ^ k *ᵥ u) = (μ + k) • (e ^ k *ᵥ u) := fun k => by
    induction k with
    | zero => simp [hHu]
    | succ k ih =>
      have h3 : H * e = e * H + e := by rw [← sub_eq_iff_eq_add'.1 hHe]
      rw [pow_succ', ← mulVec_mulVec, mulVec_mulVec, h3, add_mulVec, ← mulVec_mulVec, ih,
        mulVec_smul, Nat.cast_succ, ← add_assoc, add_smul (μ + k), one_smul]
  have hfk : ∀ k : ℕ, f *ᵥ (e ^ k *ᵥ u) ∈ W := fun k => by
    induction k with
    | zero => simp [hfu]
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, mulVec_mulVec, hfe, sub_mulVec, ← mulVec_mulVec, smul_mulVec,
        hHk]
      refine W.sub_mem ?_ (W.smul_mem _ (W.smul_mem _ (hmem k)))
      refine (Submodule.span_le (p := W.comap e.mulVecLin)).2 ?_ ih
      rintro _ ⟨j, rfl⟩
      show e *ᵥ (e ^ j *ᵥ u) ∈ W
      rw [mulVec_mulVec, ← pow_succ']
      exact hmem _
  have hstab : ∀ A : Matrix n n ℂ, (∀ k, A *ᵥ (e ^ k *ᵥ u) ∈ W) → ∀ v ∈ W, A *ᵥ v ∈ W := by
    intro A hA v hv
    refine (Submodule.span_le (p := W.comap A.mulVecLin)).2 ?_ hv
    rintro _ ⟨j, rfl⟩
    exact hA j
  have hek : ∀ k, e *ᵥ (e ^ k *ᵥ u) ∈ W := fun k => by
    rw [mulVec_mulVec, ← pow_succ']
    exact hmem _
  refine (hirr W fun a v hv => ?_).resolve_left fun hbot => hu ?_
  · have hev := hstab e hek v hv
    have hfv := hstab f hfk v hv
    have hHv := hstab H (fun k => hHk k ▸ W.smul_mem _ (hmem k)) v hv
    fin_cases a
    · have h3 : t 0 = (1 / 2 : ℂ) • (e - f) := by rw [he, hf]; module
      show t 0 *ᵥ v ∈ W
      rw [h3, smul_mulVec, sub_mulVec]
      exact W.smul_mem _ (W.sub_mem hev hfv)
    · have h3 : t 1 = (-Complex.I / 2 : ℂ) • (e + f) := by
        rw [he, hf, show t 0 + Complex.I • t 1 + (-t 0 + Complex.I • t 1) =
          (2 * Complex.I) • t 1 by module, smul_smul,
          show -Complex.I / 2 * (2 * Complex.I) = 1 by linear_combination -Complex.I_mul_I, one_smul]
      show t 1 *ᵥ v ∈ W
      rw [h3, smul_mulVec, add_mulVec]
      exact W.smul_mem _ (W.add_mem hev hfv)
    · have h3 : t 2 = (-Complex.I : ℂ) • H := by
        rw [hH, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
      show t 2 *ᵥ v ∈ W
      rw [h3, smul_mulVec]
      exact W.smul_mem _ hHv
  · have h3 := hmem 0
    rw [hbot, pow_zero, one_mulVec] at h3
    exact (Submodule.mem_bot ℂ).1 h3

/-- The lowering relation `[H, f] = -f`, with `f = -t₁ + i t₂` and `H = i t₃`. -/
theorem lower_relation (h0 : t 1 * t 2 - t 2 * t 1 = t 0) (h1 : t 2 * t 0 - t 0 * t 2 = t 1) :
    (Complex.I • t 2) * (-t 0 + Complex.I • t 1) - (-t 0 + Complex.I • t 1) * (Complex.I • t 2) =
      ((-1 : ℝ) : ℂ) • (-t 0 + Complex.I • t 1) := by
  have h3 := raise_relation (t := ![-t 0, t 1, -t 2]) (by simp [← h0]; abel) (by simp [← h1])
  simp only [Matrix.cons_val, smul_neg, neg_mul, mul_neg] at h3
  rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, ← neg_inj.2 h3]
  abel

/-- An irreducible triple has a cyclic vector for `t₁ + i t₂`. -/
theorem exists_cyclic (h2 : t 0 * t 1 - t 1 * t 0 = t 2) (h0 : t 1 * t 2 - t 2 * t 1 = t 0)
    (h1 : t 2 * t 0 - t 0 * t 2 = t 1)
    (hirr : ∀ W : Submodule ℂ (n → ℂ), (∀ a, ∀ v ∈ W, t a *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∃ u : n → ℂ,
      Submodule.span ℂ (Set.range fun k : ℕ => (t 0 + Complex.I • t 1) ^ k *ᵥ u) = ⊤ := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨0, Subsingleton.elim _ _⟩
  · obtain ⟨u, -, hu0, hfu, μ, hμ⟩ := exists_extremal (by norm_num) (lower_relation h0 h1) (W := ⊤)
      top_ne_bot (fun _ _ => Submodule.mem_top) (fun _ _ => Submodule.mem_top)
    exact ⟨u, span_eq_top_of_irreducible h2 h0 h1 hirr hu0 hfu hμ⟩

/-- **Principal triples of `SU(n)`.**  A triple in the Lie algebra of `SU(n)` with the relations of
`su(2)` is principal exactly when `ℂ ^ n` is irreducible under it. -/
theorem isPrincipalTriple_specialUnitaryGroup_iff
    (ht : ∀ a, t a ∈ lieAlgebra (specialUnitaryGroup n ℂ)) (h2 : t 0 * t 1 - t 1 * t 0 = t 2)
    (h0 : t 1 * t 2 - t 2 * t 1 = t 0) (h1 : t 2 * t 0 - t 0 * t 2 = t 1) :
    IsPrincipalTriple (specialUnitaryGroup n ℂ) t ↔
      ∀ W : Submodule ℂ (n → ℂ), (∀ a, ∀ v ∈ W, t a *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤ := by
  have hsk : ∀ a, (t a)ᴴ = -t a := fun a => ((mem_lieAlgebra_specialUnitaryGroup_iff _).1 (ht a)).1
  have htr : ∀ a, (t a).trace = 0 := fun a =>
    ((mem_lieAlgebra_specialUnitaryGroup_iff _).1 (ht a)).2
  have hHe := raise_relation h0 h1
  have hHf := lower_relation h0 h1
  constructor
  · intro hp W hW
    by_contra hne
    push Not at hne
    obtain ⟨P, hPP, hPH, hPt, hPW⟩ := exists_projection hsk hW
    set e := t 0 + Complex.I • t 1 with he
    set f := -t 0 + Complex.I • t 1 with hf
    have heH : eᴴ = f := by
      rw [he, hf, conjTranspose_add, conjTranspose_smul, hsk, hsk]
      simp
    have heP : e * P = P * e := by
      rw [he, add_mul, mul_add, hPt, smul_mul_assoc, hPt, mul_smul_comm]
    -- a vector of `W` that `e` kills, and one of the complement that `eᴴ` kills
    obtain ⟨w, hwW, hw0, hew, -⟩ := exists_extremal (H := Complex.I • t 2) (e := e) one_ne_zero
      (by rw [hHe, Complex.ofReal_one, one_smul]) hne.1
      (fun v hv => by rw [smul_mulVec]; exact W.smul_mem _ (hW 2 v hv))
      (fun v hv => by
        rw [he, add_mulVec, smul_mulVec]
        exact W.add_mem (hW 0 v hv) (W.smul_mem _ (hW 1 v hv)))
    let W' : Submodule ℂ (n → ℂ) := LinearMap.ker P.mulVecLin
    have hW'm : ∀ v, v ∈ W' ↔ P *ᵥ v = 0 := fun v => Iff.rfl
    have hW' : ∀ a, ∀ v ∈ W', t a *ᵥ v ∈ W' := fun a v hv => by
      rw [hW'm, mulVec_mulVec, ← hPt, ← mulVec_mulVec, (hW'm v).1 hv, mulVec_zero]
    have hW'0 : W' ≠ ⊥ := fun hbot => hne.2 <| by
      refine eq_top_iff.2 fun v _ => (hPW v).2 ?_
      have h3 : P *ᵥ v - v ∈ W' := by
        rw [hW'm, mulVec_sub, mulVec_mulVec, hPP, sub_self]
      rw [hbot, Submodule.mem_bot, sub_eq_zero] at h3
      exact h3
    obtain ⟨w', hwW', hw0', hfw, -⟩ := exists_extremal (by norm_num) hHf hW'0
      (fun v hv => by rw [smul_mulVec]; exact W'.smul_mem _ (hW' 2 v hv))
      (fun v hv => by
        rw [hf, add_mulVec, smul_mulVec, neg_mulVec]
        exact W'.add_mem (W'.neg_mem (hW' 0 v hv)) (W'.smul_mem _ (hW' 1 v hv)))
    -- a matrix that commutes with `e` and not with `P`
    set X := vecMulVec w (star w') with hX
    have hXP : X * P = 0 := by
      have h3 : star w' ᵥ* P = star (Pᴴ *ᵥ w') := by rw [star_mulVec, conjTranspose_conjTranspose]
      rw [hX, vecMulVec_mul, h3, hPH, (hW'm w').1 hwW', star_zero, vecMulVec_zero]
    have hPX : P * X = X := by rw [hX, mul_vecMulVec, (hPW w).1 hwW]
    have hXe : X * e = 0 := by
      have h3 : star w' ᵥ* e = star (eᴴ *ᵥ w') := by rw [star_mulVec, conjTranspose_conjTranspose]
      rw [hX, vecMulVec_mul, h3, heH, hfw, star_zero, vecMulVec_zero]
    have heX : e * X = 0 := by rw [hX, mul_vecMulVec, hew, zero_vecMulVec]
    have hX0 : X ≠ 0 := by
      rw [hX, Ne, vecMulVec_eq_zero, star_eq_zero, not_or]
      exact ⟨hw0, hw0'⟩
    have hXtr : X.trace = 0 := by rw [← hPX, trace_mul_comm, hXP, trace_zero]
    set c : ℂ := P.trace / Fintype.card n
    have hn : Nonempty n := by
      by_contra hn
      rw [not_nonempty_iff] at hn
      exact hw0 (Subsingleton.elim _ _)
    have hx : (e + P - c • 1).trace = 0 := by
      have h3 : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      rw [trace_sub, trace_add, trace_smul, trace_one, smul_eq_mul, div_mul_cancel₀ _ h3, he,
        trace_add, trace_smul, htr, htr]
      simp
    have hcomm : ∀ Y, (e + P - c • 1) * Y = Y * (e + P - c • 1) ↔ (e + P) * Y = Y * (e + P) :=
      fun Y => by
        rw [sub_mul (e + P), mul_sub Y (e + P), smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
          sub_left_inj]
    refine (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (?_ : complexCentralizer
      (specialUnitaryGroup n ℂ) (e + P - c • 1) ≤ complexCentralizer (specialUnitaryGroup n ℂ) e)
      ?_)).not_ge (hp.2.2 _ (mem_span_lieAlgebra_specialUnitaryGroup_iff.2 hx))
    · intro Y hY
      rw [mem_complexCentralizer_specialUnitaryGroup_iff, hcomm] at hY
      have h3 := commute_idempotent (isNilpotent_of_raise hHe) hPP heP hY.2
      refine mem_complexCentralizer_specialUnitaryGroup_iff.2 ⟨hY.1, ?_⟩
      have h4 := hY.2
      rwa [add_mul, mul_add, h3, add_left_inj] at h4
    · intro heq
      have h3 : X ∈ complexCentralizer (specialUnitaryGroup n ℂ) (e + P - c • 1) :=
        heq ▸ mem_complexCentralizer_specialUnitaryGroup_iff.2 ⟨hXtr, by rw [heX, hXe]⟩
      rw [mem_complexCentralizer_specialUnitaryGroup_iff, hcomm, add_mul, mul_add, heX, hXe, hPX,
        hXP, add_zero, zero_add] at h3
      exact hX0 h3.2
  · intro hirr
    refine ⟨ht, ⟨h2, h0, h1⟩, fun x hx => ?_⟩
    obtain ⟨u, hu⟩ := exists_cyclic h2 h0 h1 hirr
    exact (finrank_le_of_cyclic hu).trans
      (card_sub_one_le_finrank (mem_span_lieAlgebra_specialUnitaryGroup_iff.1 hx))

/-- **The decomposition of `su(n)` under a principal triple.**  With `e = t₁ + i t₂` the matrices in
the complexified Lie algebra that commute with `e`, which are the vectors of highest weight, are the
combinations of `e, e ^ 2, …, e ^ (n - 1)`; as `[i t₃, e ^ k] = k e ^ k`, the Lie algebra is the sum
of representations of spin `1, 2, …, n - 1`, one of each. -/
theorem complexCentralizer_eq_span_pow (ht : IsPrincipalTriple (specialUnitaryGroup n ℂ) t) :
    complexCentralizer (specialUnitaryGroup n ℂ) (t 0 + Complex.I • t 1) =
      Submodule.span ℂ (Set.range fun k : Fin (Fintype.card n - 1) =>
        (t 0 + Complex.I • t 1) ^ ((k : ℕ) + 1)) := by
  obtain ⟨hmem, ⟨h2, h0, h1⟩, -⟩ := id ht
  obtain ⟨u, hu⟩ := exists_cyclic h2 h0 h1
    ((isPrincipalTriple_specialUnitaryGroup_iff hmem h2 h0 h1).1 ht)
  have hraise := raise_pow (raise_relation h0 h1)
  set e := t 0 + Complex.I • t 1
  set H := Complex.I • t 2
  -- the powers below `n` are not zero
  have hne : ∀ k ≤ Fintype.card n - 1, k ≠ 0 → e ^ k ≠ 0 := fun k hk hk0 h => by
    have h3 : Submodule.span ℂ (Set.range fun j : Fin k => e ^ (j : ℕ) *ᵥ u) = ⊤ := by
      refine eq_top_iff.2 (hu ▸ Submodule.span_le.2 ?_)
      rintro _ ⟨j, rfl⟩
      rcases lt_or_ge j k with hj | hj
      · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
      · have h4 : e ^ j = 0 := by rw [← Nat.sub_add_cancel hj, pow_add, h, mul_zero]
        simp [h4]
    have h4 := finrank_range_le_card (R := ℂ) fun j : Fin k => e ^ (j : ℕ) *ᵥ u
    rw [Set.finrank, h3, finrank_top, finrank_fintype_fun_eq_card, Fintype.card_fin] at h4
    omega
  have hli : LinearIndependent ℂ fun k : Fin (Fintype.card n - 1) => e ^ ((k : ℕ) + 1) :=
    Module.End.eigenvectors_linearIndependent' (LinearMap.mulLeft ℂ H - LinearMap.mulRight ℂ H)
      (fun k : Fin (Fintype.card n - 1) => (((k : ℕ) + 1 : ℕ) : ℂ))
      (fun j k h => Fin.ext (by simpa using h)) _
      fun k => ⟨Module.End.mem_eigenspace_iff.2 (hraise _), hne _ (by omega) (Nat.succ_ne_zero _)⟩
  refine (Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_).symm
  · rintro _ ⟨k, rfl⟩
    refine mem_complexCentralizer_specialUnitaryGroup_iff.2 ⟨?_, (Commute.self_pow e _).eq⟩
    have h3 := congrArg Matrix.trace (hraise ((k : ℕ) + 1))
    rw [trace_sub, trace_mul_comm, sub_self, trace_smul] at h3
    exact (smul_eq_zero.1 h3.symm).resolve_left (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))
  · rw [finrank_span_eq_card hli, Fintype.card_fin]
    exact finrank_le_of_cyclic hu

/-- The centraliser of the nilpotent element of a principal triple of `SU(n)` has dimension `n - 1`,
the rank of the group. -/
theorem finrank_eq_card_sub_one (ht : IsPrincipalTriple (specialUnitaryGroup n ℂ) t) :
    finrank ℂ (complexCentralizer (specialUnitaryGroup n ℂ) (t 0 + Complex.I • t 1)) =
      Fintype.card n - 1 := by
  obtain ⟨hmem, ⟨h2, h0, h1⟩, -⟩ := id ht
  obtain ⟨u, hu⟩ := exists_cyclic h2 h0 h1
    ((isPrincipalTriple_specialUnitaryGroup_iff hmem h2 h0 h1).1 ht)
  refine le_antisymm (finrank_le_of_cyclic hu) (card_sub_one_le_finrank ?_)
  exact mem_span_lieAlgebra_specialUnitaryGroup_iff.1 (add_mem (Submodule.subset_span (hmem 0))
    (Submodule.smul_mem _ _ (Submodule.subset_span (hmem 1))))

end Triple

end FurtherTheory.PrincipalTriple

end
