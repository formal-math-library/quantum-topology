/-
Matrix-valued functions with a prescribed skew-Hermitian logarithmic derivative.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Isometric primitives of skew-Hermitian one-forms

A connection form on an open set of a Euclidean space, with values in the skew-Hermitian matrices,
is the pullback `Σ h⋆ dh` of the canonical connection of a Stiefel manifold by finitely many
smooth blocks `h` with `Σ h⋆ h = 1` (Narasimhan–Ramanan's lemma). Every coefficient is made
bounded by a bounded coordinate, so the blocks have the form `√f exp(i φ) R` with fixed `R`.

## Main results

* `UniversalConnection.exists_pair_mul`: a form `r dl` is a sum of two forms `s dθ`, `|s| < 1`.
* `UniversalConnection.exists_isometric_of_pairs`: blocks for `Σ i s dθ P`, `P` projections.
* `UniversalConnection.exists_isometric_primitive`: blocks for every skew-Hermitian one-form,
  their number depending only on the space and the size of the matrices.
-/

open Complex Set
open scoped ContDiff ComplexConjugate Matrix.Norms.L2Operator

noncomputable section

namespace UniversalConnection

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {K : Set EX}

/-- A form `r dl`, `l` linear, is the sum of two forms `s dθ` with `|s| < 1`. -/
theorem exists_pair_mul (l : EX →L[ℝ] ℝ) {r : EX → ℝ} (hr : ContDiffOn ℝ ∞ r K) :
    ∃ s θ : Bool → EX → ℝ, (∀ b, ContDiffOn ℝ ∞ (s b) K) ∧ (∀ b, ContDiffOn ℝ ∞ (θ b) K) ∧
      (∀ b, ∀ y ∈ K, s b y ∈ Ioo (-1) 1) ∧ ∀ y ∈ K, UniqueDiffWithinAt ℝ K y → ∀ v,
        s true y * fderivWithin ℝ (θ true) K y v + s false y * fderivWithin ℝ (θ false) K y v =
          r y * l v := by
  let x : EX → ℝ := fun y => Real.arctan (l y) / 2
  let p : EX → ℝ := fun y => 2 * (1 + l y ^ 2) * r y
  let q : EX → ℝ := fun y => Real.sqrt (1 + p y ^ 2)
  have hq0 : ∀ y, 0 < q y := fun y => Real.sqrt_pos.2 (by positivity)
  have hx : ContDiff ℝ ∞ x := ((Real.contDiff_arctan).comp l.contDiff).div_const 2
  have hp : ContDiffOn ℝ ∞ p K :=
    (contDiffOn_const.mul (contDiffOn_const.add (l.contDiff.contDiffOn.pow 2))).mul hr
  have hq : ContDiffOn ℝ ∞ q K :=
    (contDiffOn_const.add (hp.pow 2)).sqrt fun y _ => by positivity
  have hs : ContDiffOn ℝ ∞ (fun y => p y / q y) K := hp.div hq fun y _ => (hq0 y).ne'
  have hsb : ∀ y, |p y / q y| < 1 := fun y => by
    rw [abs_div, abs_of_pos (hq0 y), div_lt_one (hq0 y), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hxb : ∀ y, |x y| < 1 := fun y => by
    rw [abs_lt]
    have := Real.arctan_lt_pi_div_two (l y)
    have := Real.neg_pi_div_two_lt_arctan (l y)
    have := Real.pi_le_four
    constructor <;> simp only [x] <;> linarith
  refine ⟨fun b y => bif b then p y / q y else -(p y / q y * x y),
    fun b y => bif b then q y * x y else q y, ?_, ?_, ?_, ?_⟩
  · rintro (_ | _)
    exacts [(hs.mul hx.contDiffOn).neg, hs]
  · rintro (_ | _)
    exacts [hq, hq.mul hx.contDiffOn]
  · rintro (_ | _) y -
    · refine abs_lt.1 ?_
      simp only [cond_false, abs_neg, abs_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg _) (hsb y) (hxb y).le
    · exact abs_lt.1 (hsb y)
  · intro y hy hu v
    have hq' := ((hq y hy).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have hx' : HasFDerivWithinAt x ((2 * (1 + l y ^ 2))⁻¹ • l) K y := by
      have h := (((Real.hasDerivAt_arctan (l y)).comp_hasFDerivAt y l.hasFDerivAt).mul_const
        2⁻¹).hasFDerivWithinAt (s := K)
      refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      field_simp
    simp only [cond_true, cond_false]
    have hd : fderivWithin ℝ (fun y => q y * x y) K y v =
        q y * ((2 * (1 + l y ^ 2))⁻¹ * l v) + x y * fderivWithin ℝ q K y v := by
      rw [(hq'.fun_mul hx').fderivWithin hu]
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul]
    rw [hd]
    have := hq0 y
    have : (1 + l y ^ 2) ≠ 0 := by positivity
    field_simp
    simp only [p]
    ring

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [StarRing 𝔸] [StarModule ℂ 𝔸]

/-- The block `√f exp(i φ) R` is smooth, and `h⋆ h` and `h⋆ dh` are `f R²` and
`(df / 2 + i f dφ) R²`. -/
theorem star_mul_fderivWithin_block {f φ : EX → ℝ} (hf : ContDiffOn ℝ ∞ f K)
    (hφ : ContDiffOn ℝ ∞ φ K) (hf0 : ∀ y ∈ K, 0 < f y) {R : 𝔸} (hR : IsSelfAdjoint R)
    {h : EX → 𝔸} (hh : h = fun y => ((Real.sqrt (f y) : ℂ) * Complex.exp (φ y * I)) • R) :
    ContDiffOn ℝ ∞ h K ∧ ∀ y ∈ K, UniqueDiffWithinAt ℝ K y →
      star (h y) * h y = (f y : ℂ) • (R * R) ∧ ∀ v, star (h y) * fderivWithin ℝ h K y v =
        ((fderivWithin ℝ f K y v / 2 : ℝ) + (f y * fderivWithin ℝ φ K y v : ℝ) * I : ℂ) •
          (R * R) := by
  subst hh
  have hc : ContDiffOn ℝ ∞ (fun y => (Real.sqrt (f y) : ℂ) * Complex.exp (φ y * I)) K :=
    (ofRealCLM.contDiff.comp_contDiffOn (hf.sqrt fun y hy => (hf0 y hy).ne')).mul
      ((ofRealCLM.contDiff.comp_contDiffOn hφ).mul contDiffOn_const).cexp
  refine ⟨hc.smul contDiffOn_const, fun y hy hu => ?_⟩
  have hexp : conj (Complex.exp (φ y * I)) * Complex.exp (φ y * I) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp
  have hsq : (Real.sqrt (f y) : ℂ) * Real.sqrt (f y) = f y := by
    rw [← ofReal_mul, Real.mul_self_sqrt (hf0 y hy).le]
  refine ⟨?_, fun v => ?_⟩
  · simp only [star_smul, hR.star_eq, smul_mul_smul_comm]
    congr 1
    rw [star_def, map_mul, conj_ofReal]
    linear_combination (Real.sqrt (f y) : ℂ) * Real.sqrt (f y) * hexp + hsq
  · have hf' := ((hf y hy).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have hφ' := ((hφ y hy).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have hd := ((ofRealCLM.hasFDerivAt.comp_hasFDerivWithinAt y (hf'.sqrt (hf0 y hy).ne')).mul
      ((ofRealCLM.hasFDerivAt.comp_hasFDerivWithinAt y hφ').mul_const I).cexp).smul_const R
    erw [hd.fderivWithin hu]
    simp only [Function.comp_apply, ofRealCLM_apply, ContinuousLinearMap.smulRight_apply,
      add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.coe_comp, smul_eq_mul, star_smul, hR.star_eq, smul_mul_smul_comm]
    congr 1
    rw [star_def, map_mul, conj_ofReal]
    have hs0 : (Real.sqrt (f y) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (hf0 y hy)).ne'
    push_cast
    field_simp
    linear_combination
      ((Real.sqrt (f y) : ℂ) ^ 2 * 2 * (fderivWithin ℝ φ K y v : ℂ) * I +
        (fderivWithin ℝ f K y v : ℂ)) * hexp + 2 * (fderivWithin ℝ φ K y v : ℂ) * I * hsq

/-- Projections `P` and pairs `(s, θ)` with `|s| < 1` give blocks with `Σ h⋆ h = 1` and
`Σ h⋆ dh = Σ i s dθ P`. -/
theorem exists_isometric_of_pairs {J : Type*} [Fintype J] (P : J → 𝔸)
    (hP : ∀ j, IsSelfAdjoint (P j)) (hP2 : ∀ j, IsIdempotentElem (P j)) {s θ : J → EX → ℝ}
    (hs : ∀ j, ContDiffOn ℝ ∞ (s j) K) (hθ : ∀ j, ContDiffOn ℝ ∞ (θ j) K)
    (hsb : ∀ j, ∀ y ∈ K, s j y ∈ Ioo (-1) 1) :
    ∃ h : Option (J × Fin 3) → EX → 𝔸, (∀ t, ContDiffOn ℝ ∞ (h t) K) ∧
      ∀ y ∈ K, UniqueDiffWithinAt ℝ K y → (∑ t, star (h t y) * h t y = 1) ∧ ∀ v,
        ∑ t, star (h t y) * fderivWithin ℝ (h t) K y v =
          ∑ j, ((s j y * fderivWithin ℝ (θ j) K y v : ℝ) * I : ℂ) • P j := by
  let N : ℝ := Fintype.card J + 1
  have hN : 0 < N := by positivity
  let w : ℝ := N⁻¹
  let f : Option (J × Fin 3) → EX → ℝ := fun t y => t.elim w fun jk =>
    ![w * (1 + s jk.1 y) / 2, w * (1 - s jk.1 y) / 2, w] jk.2
  let φ : Option (J × Fin 3) → EX → ℝ := fun t y => t.elim 0 fun jk =>
    ![N * θ jk.1 y, -(N * θ jk.1 y), 0] jk.2
  let R : Option (J × Fin 3) → 𝔸 := fun t => t.elim 1 fun jk => ![P jk.1, P jk.1, 1 - P jk.1] jk.2
  have hf : ∀ t, ContDiffOn ℝ ∞ (f t) K := by
    rintro (_ | ⟨j, k⟩)
    · exact contDiffOn_const
    · fin_cases k
      exacts [((contDiffOn_const.add (hs j)).const_smul w).div_const 2,
        ((contDiffOn_const.sub (hs j)).const_smul w).div_const 2, contDiffOn_const]
  have hφ : ∀ t, ContDiffOn ℝ ∞ (φ t) K := by
    rintro (_ | ⟨j, k⟩)
    · exact contDiffOn_const
    · fin_cases k
      exacts [(hθ j).const_smul N, ((hθ j).const_smul N).neg, contDiffOn_const]
  have hf0 : ∀ t, ∀ y ∈ K, 0 < f t y := by
    have hw : 0 < w := inv_pos.2 hN
    rintro (_ | ⟨j, k⟩) y hy
    · exact hw
    · obtain ⟨h1, h2⟩ := hsb j y hy
      fin_cases k
      exacts [div_pos (mul_pos hw (by linarith)) two_pos,
        div_pos (mul_pos hw (by linarith)) two_pos, hw]
  have hR : ∀ t, IsSelfAdjoint (R t) := by
    rintro (_ | ⟨j, k⟩)
    · exact .one 𝔸
    · fin_cases k
      exacts [hP j, hP j, (IsSelfAdjoint.one 𝔸).sub (hP j)]
  refine ⟨fun t y => ((Real.sqrt (f t y) : ℂ) * Complex.exp (φ t y * I)) • R t,
    fun t => (star_mul_fderivWithin_block (hf t) (hφ t) (hf0 t) (hR t) rfl).1, fun y hy hu => ?_⟩
  have hB := fun t => (star_mul_fderivWithin_block (hf t) (hφ t) (hf0 t) (hR t) rfl).2 y hy hu
  have h1P : ∀ j, (1 - P j) * (1 - P j) = 1 - P j := fun j => (hP2 j).one_sub
  refine ⟨?_, fun v => ?_⟩
  · have hj : ∀ j, (f (some (j, 0)) y : ℂ) • (P j * P j) +
        (f (some (j, 1)) y : ℂ) • (P j * P j) +
          (f (some (j, 2)) y : ℂ) • ((1 - P j) * (1 - P j)) = (w : ℂ) • (1 : 𝔸) := by
      intro j
      simp only [f, Option.elim, Matrix.cons_val, (hP2 j).eq, h1P]
      rw [smul_sub, ← add_sub_assoc, ← add_smul]
      have : ((w * (1 + s j y) / 2 : ℝ) : ℂ) + (w * (1 - s j y) / 2 : ℝ) = w := by
        push_cast
        ring
      rw [this, add_sub_cancel_left]
    simp only [(hB _).1, Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_three]
    have h0 : (f none y : ℂ) • (R none * R none) = (w : ℂ) • (1 : 𝔸) := by
      simp only [f, R, Option.elim, mul_one]
    refine (congrArg₂ (· + ·) h0 (Finset.sum_congr rfl fun j _ => hj j)).trans ?_
    · rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← add_smul]
      have : (w : ℂ) + (Fintype.card J : ℂ) * w = ((N * w : ℝ) : ℂ) := by
        simp only [N]
        push_cast
        ring
      rw [this, mul_inv_cancel₀ hN.ne', ofReal_one, one_smul]
  · let d : Option (J × Fin 3) → ℂ := fun t =>
      (fderivWithin ℝ (f t) K y v / 2 : ℝ) + (f t y * fderivWithin ℝ (φ t) K y v : ℝ) * I
    simp only [fun t => (hB t).2 v, Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_three]
    have h0 : d none = 0 := by
      simp [d, f, φ, fderivWithin_const_apply]
    refine (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => ?_)).trans (zero_add _)
    · show d none • _ = 0
      rw [h0, zero_smul]
    show d (some (j, 0)) • (P j * P j) + d (some (j, 1)) • (P j * P j) +
      d (some (j, 2)) • ((1 - P j) * (1 - P j)) = _
    have hs' := ((hs j y hy).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have hθ' := ((hθ j y hy).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have e0 : fderivWithin ℝ (fun z => w * (1 + s j z) / 2) K y v =
        w * fderivWithin ℝ (s j) K y v / 2 := by
      simp only [div_eq_mul_inv]
      rw [(((hs'.const_add 1).const_mul w).mul_const 2⁻¹).fderivWithin hu]
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    have e1 : fderivWithin ℝ (fun z => w * (1 - s j z) / 2) K y v =
        -(w * fderivWithin ℝ (s j) K y v / 2) := by
      simp only [div_eq_mul_inv]
      rw [(((hs'.const_sub 1).const_mul w).mul_const 2⁻¹).fderivWithin hu]
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        neg_apply]
      ring
    have g0 : fderivWithin ℝ (fun z => N * θ j z) K y v = N * fderivWithin ℝ (θ j) K y v := by
      rw [(hθ'.const_mul N).fderivWithin hu]
      rfl
    have g1 : fderivWithin ℝ (fun z => -(N * θ j z)) K y v =
        -(N * fderivWithin ℝ (θ j) K y v) := by
      rw [(hθ'.const_mul N).fun_neg.fderivWithin hu]
      rfl
    have h2 : d (some (j, 2)) = 0 := by
      simp [d, f, φ, fderivWithin_const_apply]
    rw [h2, zero_smul, add_zero, (hP2 j).eq, ← add_smul]
    congr 1
    simp only [d, e0, e1, g0, g1, f, φ, Option.elim, Matrix.cons_val]
    have hw : (w : ℂ) * (N : ℂ) = 1 := by
      rw [← ofReal_mul, inv_mul_cancel₀ hN.ne', ofReal_one]
    push_cast
    linear_combination (s j y * fderivWithin ℝ (θ j) K y v * I : ℂ) * hw

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- The skew-Hermitian matrices are spanned over the real numbers by `i` times finitely many
projections, with continuous coordinates. -/
theorem exists_projection_coord :
    ∃ (p : ℕ) (P : Fin p → Matrix k k ℂ) (coord : Fin p → Matrix k k ℂ →L[ℝ] ℝ),
      (∀ b, IsSelfAdjoint (P b)) ∧ (∀ b, IsIdempotentElem (P b)) ∧
        ∀ a : Matrix k k ℂ, star a = -a → ∑ b, ((coord b a : ℂ) * I) • P b = a := by
  let s : Set (Matrix k k ℂ) :=
    (fun P => (I : ℂ) • P) '' {P | IsSelfAdjoint P ∧ IsIdempotentElem P}
  obtain ⟨t, hts, hspan, hli⟩ := exists_linearIndependent ℝ s
  have : Fintype t := hli.setFinite.fintype
  let e := (Fintype.equivFin t).symm
  have hts' : ∀ b, ∃ P, (IsSelfAdjoint P ∧ IsIdempotentElem P) ∧ (I : ℂ) • P = (e b : Matrix k k ℂ) :=
    fun b => hts (e b).2
  choose P hP hPe using hts'
  let Φ : (Fin (Fintype.card t) → ℝ) →ₗ[ℝ] Matrix k k ℂ :=
    Fintype.linearCombination ℝ fun b => (e b : Matrix k k ℂ)
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_rightInverse_of_surjective Φ.rangeRestrict
    (LinearMap.range_rangeRestrict Φ)
  obtain ⟨χ, hχ⟩ := ψ.exists_extend
  refine ⟨Fintype.card t, P,
    fun b => ((LinearMap.proj b).comp χ).toContinuousLinearMap, fun b => (hP b).1,
    fun b => (hP b).2, fun a ha => ?_⟩
  have hmem : a ∈ LinearMap.range Φ := by
    rw [Fintype.range_linearCombination, show (Set.range fun b => (e b : Matrix k k ℂ)) = t from
      (e.surjective.range_comp Subtype.val).trans Subtype.range_coe, hspan]
    let H : Matrix k k ℂ := -I • a
    have hH : H.IsHermitian := by
      show star H = H
      simp [H, star_smul, ha]
    let U : Matrix k k ℂ := hH.eigenvectorUnitary
    have hU : star U * U = 1 := Unitary.coe_star_mul_self _
    have hH' : H = U * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) * star U :=
      hH.spectral_theorem
    have ha' : a = ∑ j, hH.eigenvalues j • ((I : ℂ) • (U * Matrix.single j j 1 * star U)) := by
      have : a = (I : ℂ) • H := by simp [H, smul_smul]
      refine this.trans ((congrArg (I • ·) hH').trans ?_)
      simp only [← Matrix.sum_single_eq_diagonal, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm, RCLike.real_smul_eq_coe_smul (K := ℂ)]
      congr 1
      rw [← smul_mul_assoc, ← mul_smul_comm, Matrix.smul_single, smul_eq_mul, mul_one]
      rfl
    rw [ha']
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine mem_image_of_mem _ ⟨?_, ?_⟩
    · rw [IsSelfAdjoint, star_mul, star_mul, star_star, mul_assoc,
        Matrix.star_eq_conjTranspose (Matrix.single j j (1 : ℂ)), Matrix.conjTranspose_single,
        star_one]
    · show _ * _ = _
      rw [show U * Matrix.single j j 1 * star U * (U * Matrix.single j j 1 * star U) =
        U * Matrix.single j j 1 * (star U * U) * (Matrix.single j j 1 * star U) by noncomm_ring,
        hU, mul_one, ← mul_assoc, mul_assoc U, Matrix.single_mul_single_same, mul_one]
  have h1 : Φ (χ a) = a := by
    have h2 : χ a = ψ ⟨a, hmem⟩ := LinearMap.congr_fun hχ ⟨a, hmem⟩
    rw [h2]
    exact congrArg Subtype.val (LinearMap.congr_fun hψ ⟨a, hmem⟩)
  conv_rhs => rw [← h1]
  simp only [Φ, Fintype.linearCombination_apply, ← hPe, RCLike.real_smul_eq_coe_smul (K := ℂ),
    smul_smul]
  rfl

/-- A smooth skew-Hermitian one-form on a set with unique derivatives has finitely many isometric
primitives, as many as the dimensions of the space and of the matrices allow. -/
theorem exists_isometric_primitive [FiniteDimensional ℝ EX] :
    ∃ m : ℕ, ∀ K : Set EX, UniqueDiffOn ℝ K → ∀ a : EX → EX →L[ℝ] Matrix k k ℂ,
      ContDiffOn ℝ ∞ a K → (∀ y ∈ K, ∀ v, star (a y v) = -a y v) →
      ∃ h : Fin m → EX → Matrix k k ℂ, (∀ t, ContDiffOn ℝ ∞ (h t) K) ∧
        ∀ y ∈ K, (∑ t, star (h t y) * h t y = 1) ∧
          ∀ v, ∑ t, star (h t y) * fderivWithin ℝ (h t) K y v = a y v := by
  obtain ⟨p, P, coord, hP, hP2, hcoord⟩ := exists_projection_coord (k := k)
  let c := Module.finBasis ℝ EX
  let ι := (Fin (Module.finrank ℝ EX) × Fin p)
  let τ := Option ((ι × Bool) × Fin 3)
  refine ⟨Fintype.card τ, fun K hK a ha hskew => ?_⟩
  choose s θ hs hθ hsb hsθ using fun i : ι =>
    exists_pair_mul (K := K) (c.coord i.1).toContinuousLinearMap
      (r := fun y => coord i.2 (a y (c i.1)))
      ((coord i.2).contDiff.comp_contDiffOn (ha.clm_apply contDiffOn_const))
  obtain ⟨h, hh, hh'⟩ := exists_isometric_of_pairs (K := K)
    (fun j : ι × Bool => P j.1.2) (fun j => hP j.1.2) (fun j => hP2 j.1.2)
    (fun j => hs j.1 j.2) (fun j => hθ j.1 j.2) (fun j => hsb j.1 j.2)
  let e := (Fintype.equivFin τ).symm
  refine ⟨fun t => h (e t), fun t => hh _, fun y hy => ⟨?_, fun v => ?_⟩⟩
  · exact (e.sum_comp fun t => star (h t y) * h t y).trans (hh' y hy (hK y hy)).1
  refine (e.sum_comp fun t => star (h t y) * fderivWithin ℝ (h t) K y v).trans
    (((hh' y hy (hK y hy)).2 v).trans ?_)
  have hav : a y v = ∑ i, c.coord i v • a y (c i) := by
    refine (congrArg (a y) (c.sum_repr v).symm).trans ((map_sum (a y) _ _).trans ?_)
    exact Finset.sum_congr rfl fun i _ => (a y).map_smul _ _
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  conv_rhs => rw [← hcoord (a y v) (hskew y hy v)]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Fintype.sum_bool, ← Finset.sum_smul, ← add_mul, ← ofReal_add,
    hsθ _ y hy (hK y hy) v]
  congr 1
  rw [← Finset.sum_mul, ← ofReal_sum]
  congr 2
  rw [hav, map_sum]
  simp [mul_comm]

end UniversalConnection
