/-
The Schur functions at `p_k = (l^k - l^(-k)) / ς(k)`.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.CentredDeterminant
import Canon.Lemmas.Homfly.TorusKnot.FramedProduct
import Canon.Lemmas.Homfly.TorusKnot.VarsigmaBasic
import Canon.Lemmas.SymmetricFunction.CompleteFunctions
import Canon.Lemmas.SymmetricFunction.Exponential
import Canon.Lemmas.TopologicalVertex.Expansion
import Canon.Lemmas.Young.HookLengthRow
import Canon.Homfly.TorusKnotExpansion

/-!
# The hook and content formula

Let `u` be an element of infinite order of a field of characteristic zero and
`[m] = u^m - u^(-m)`.  The Schur function at `p_k = (L^k - L^(-k)) / [k]` is
`∏ (L u^c - L⁻¹ u^(-c)) / [h]`, over the cells with content `c` and hook length `h`.  For
`L = u^N` it is the value at `u^(N-1), u^(N-3), …, u^(1-N)`, a quotient of alternants; both
sides are Laurent polynomials in `L`, so they agree for every `L`.

## Main definitions

* `Homfly.TorusKnot.bracket`: `[m]`.

## Main results

* `Homfly.TorusKnot.specializePowerSum_schur_hookContent`: the formula.
* `Homfly.TorusKnot.evalStar_schur`: its value is the quantum dimension.
-/

noncomputable section

namespace Homfly.TorusKnot

open Finset SymmetricFunction JacobiTrudi

variable {F : Type*} [Field F]

/-- The bracket `u^m - u^(-m)`. -/
def bracket (u : Fˣ) (m : ℤ) : F :=
  ((u ^ m : Fˣ) : F) - ((u ^ (-m) : Fˣ) : F)

variable {u : Fˣ} (hu : ∀ m : ℤ, m ≠ 0 → u ^ m ≠ 1)
include hu

/-- The brackets of nonzero integers do not vanish. -/
theorem bracket_ne_zero {m : ℤ} (hm : m ≠ 0) : bracket u m ≠ 0 := fun h => by
  refine hu (2 * m) (by omega) ?_
  have h1 : u ^ m = u ^ (-m) := Units.ext (sub_eq_zero.1 h)
  rw [two_mul, zpow_add]
  nth_rewrite 1 [h1]
  rw [← zpow_add, neg_add_cancel, zpow_zero]

omit hu in
/-- The alternant at `u^n, u^(n-2), …, u^(-n)`. -/
theorem det_pow_principal (n : ℕ) (b : Fin (n + 1) → ℕ) :
    Matrix.det (Matrix.of fun i j : Fin (n + 1) => ((u ^ ((n : ℤ) - 2 * (j : ℕ)) : Fˣ) : F) ^ b i) =
      ∏ i, ∏ j ∈ Ioi i, bracket u ((b i : ℤ) - b j) := by
  have e := Homfly.SymColour.det_zpow_centred (v := u) n fun i => -(b i : ℤ)
  have hM : (Matrix.of fun i j : Fin (n + 1) =>
      ((u ^ ((n : ℤ) - 2 * (j : ℕ)) : Fˣ) : F) ^ b i) =
        Matrix.of fun i j : Fin (n + 1) => ((u ^ (-(b i : ℤ) * (2 * (j : ℕ) - n)) : Fˣ) : F) := by
    ext i j
    rw [Matrix.of_apply, Matrix.of_apply, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
    congr 2
    ring
  rw [hM, e]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  rw [bracket]
  congr 3 <;> ring

omit hu in
/-- The Jacobi–Trudi determinant at `u^n, …, u^(-n)` is a quotient of alternants. -/
theorem jtDet_principal_mul (n : ℕ) (b : Fin (n + 1) → ℕ) :
    jtDet (completeHom fun j : Fin (n + 1) => ((u ^ ((n : ℤ) - 2 * (j : ℕ)) : Fˣ) : F)) b *
        ∏ i : Fin (n + 1), ∏ j ∈ Ioi i, bracket u ((j : ℕ) - (i : ℕ)) =
      ∏ i : Fin (n + 1), ∏ j ∈ Ioi i, bracket u ((b i : ℤ) - b j + (j : ℕ) - (i : ℕ)) := by
  have h := jtDet_completeHom_mul_alternant
    (fun j : Fin (n + 1) => ((u ^ ((n : ℤ) - 2 * (j : ℕ)) : Fˣ) : F)) b
  rw [det_pow_principal, det_pow_principal] at h
  have e : ∀ a : Fin (n + 1) → ℕ, ∀ i j : Fin (n + 1),
      (((a i + (n + 1 - 1 - (i : ℕ)) : ℕ) : ℤ) - ((a j + (n + 1 - 1 - (j : ℕ)) : ℕ) : ℤ)) =
        (a i : ℤ) - a j + (j : ℕ) - (i : ℕ) := fun a i j => by
    have := i.isLt
    have := j.isLt
    omega
  refine Eq.trans ?_ (h.trans ?_)
  · congr 1
    refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => congrArg _ ?_
    have := i.isLt
    have := j.isLt
    omega
  · exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => congrArg _ (e b i j)

omit hu in
/-- The pairs of rows against the hook lengths and the contents. -/
theorem prod_pairs_mul_hookLength (μ : YoungDiagram) {N : ℕ} (hN : μ.colLen 0 ≤ N) :
    (∏ i ∈ range N, ∏ j ∈ Ico (i + 1) N,
        bracket u ((μ.rowLen i : ℤ) - μ.rowLen j + j - i)) *
        ∏ c ∈ μ.cells, bracket u (μ.hookLength c) =
      (∏ i ∈ range N, ∏ j ∈ Ico (i + 1) N, bracket u ((j : ℤ) - i)) *
        ∏ c ∈ μ.cells, bracket u ((N : ℤ) + ((c.2 : ℤ) - c.1)) := by
  rw [μ.prod_cells_eq_prod_rows hN, μ.prod_cells_eq_prod_rows hN, ← prod_mul_distrib,
    ← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have h := μ.prod_hookLength_row_mul hN hi fun m => bracket u (m : ℤ)
  rw [mul_comm (∏ j ∈ range (μ.rowLen i), _)] at h
  calc (∏ j ∈ Ico (i + 1) N, bracket u ((μ.rowLen i : ℤ) - μ.rowLen j + j - i)) *
        ∏ j ∈ range (μ.rowLen i), bracket u (μ.hookLength (i, j))
      = ∏ m ∈ range (μ.rowLen i + (N - 1 - i)), bracket u ((m + 1 : ℕ) : ℤ) := by
        refine Eq.trans ?_ h
        congr 1
        refine prod_congr rfl fun j hj => congrArg _ ?_
        rw [mem_Ico] at hj
        have := μ.rowLen_anti i j (by omega)
        omega
    _ = _ := by
        rw [add_comm, prod_range_add, prod_Ico_eq_prod_range, show N - (i + 1) = N - 1 - i by omega]
        congr 1
        · exact prod_congr rfl fun m _ => congrArg _ (by omega)
        · exact prod_congr rfl fun m _ => congrArg _ (by omega)

/-- **The value at `u^n, …, u^(-n)`.** -/
theorem jtDet_principal_eq_hookContent (μ : YoungDiagram) {n : ℕ} (hn : μ.colLen 0 ≤ n + 1) :
    jtDet (completeHom fun j : Fin (n + 1) => ((u ^ ((n : ℤ) - 2 * (j : ℕ)) : Fˣ) : F))
        (fun i : Fin (n + 1) => μ.rowLen i) =
      ∏ c ∈ μ.cells, bracket u (((n + 1 : ℕ) : ℤ) + ((c.2 : ℤ) - c.1)) /
        bracket u (μ.hookLength c) := by
  have hconv : ∀ g : ℕ → ℕ → F, ∏ i ∈ range (n + 1), ∏ j ∈ Ico (i + 1) (n + 1), g i j =
      ∏ i : Fin (n + 1), ∏ j ∈ Ioi i, g i j := fun g => by
    rw [← Fin.prod_univ_eq_prod_range (fun i => ∏ j ∈ Ico (i + 1) (n + 1), g i j)]
    refine prod_congr rfl fun i _ => ?_
    have hmap : (Ioi i).map Fin.valEmbedding = Ico ((i : ℕ) + 1) (n + 1) := by
      rw [Fin.map_valEmbedding_Ioi]
      ext j
      simp [mem_Ioo, mem_Ico]
    rw [← hmap, prod_map]
    rfl
  have hden : (∏ i ∈ range (n + 1), ∏ j ∈ Ico (i + 1) (n + 1), bracket u ((j : ℤ) - i)) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun j hj => bracket_ne_zero hu (by
      rw [mem_Ico] at hj
      omega)
  have hhook : (∏ c ∈ μ.cells, bracket u (μ.hookLength c)) ≠ 0 :=
    prod_ne_zero_iff.2 fun c hc => bracket_ne_zero hu (by
      obtain ⟨i, j⟩ := c
      have h1 := YoungDiagram.mem_iff_lt_rowLen.1 hc
      have h2 := YoungDiagram.mem_iff_lt_colLen.1 hc
      show ((μ.rowLen i + μ.colLen j - i - j - 1 : ℕ) : ℤ) ≠ 0
      omega)
  have h1 := jtDet_principal_mul (u := u) n fun i : Fin (n + 1) => μ.rowLen i
  rw [← hconv fun i j => bracket u ((j : ℕ) - (i : ℕ)),
    ← hconv fun i j => bracket u ((μ.rowLen i : ℤ) - μ.rowLen j + j - i)] at h1
  have h2 := prod_pairs_mul_hookLength (u := u) μ hn
  rw [← h1] at h2
  rw [prod_div_distrib, eq_div_iff hhook]
  refine mul_left_cancel₀ hden ?_
  linear_combination h2

/-- The power sums of `u^n, u^(n-2), …, u^(-n)`. -/
theorem sum_principal_pow (n k : ℕ) :
    ∑ j : Fin (n + 1), ((u ^ ((n : ℤ) - 2 * (j : ℕ)) : Fˣ) : F) ^ (k + 1) =
      bracket (u ^ ((n + 1 : ℕ) : ℤ)) (k + 1 : ℕ) / bracket u (k + 1 : ℕ) := by
  rw [eq_div_iff (bracket_ne_zero hu (by omega)), Finset.sum_mul,
    Fin.sum_univ_eq_sum_range
      (fun j => ((u ^ ((n : ℤ) - 2 * (j : ℕ)) : Fˣ) : F) ^ (k + 1) * bracket u (k + 1 : ℕ))]
  have h : ∀ j : ℕ, ((u ^ ((n : ℤ) - 2 * (j : ℕ)) : Fˣ) : F) ^ (k + 1) * bracket u (k + 1 : ℕ) =
      ((u ^ (((k + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) - 2 * j)) : Fˣ) : F) -
        ((u ^ (((k + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) - 2 * (j + 1 : ℕ))) : Fˣ) : F) := fun j => by
    rw [bracket, mul_sub, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_mul,
      ← zpow_natCast, ← zpow_mul, ← zpow_add, ← zpow_add]
    congr 3 <;> push_cast <;> ring
  rw [sum_congr rfl fun j _ => h j,
    sum_range_sub' fun j : ℕ => ((u ^ (((k + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) - 2 * j)) : Fˣ) : F),
    bracket, ← zpow_mul, ← zpow_mul]
  congr 3 <;> push_cast <;> ring

variable [Algebra ℚ F]

omit hu in
/-- A homomorphism of rings carries a specialisation of symmetric functions to the specialisation
at the images. -/
theorem ringHom_specializePowerSum {K L : Type*} [CommRing K] [Algebra ℚ K] [CommRing L]
    [Algebra ℚ L] (f : K →+* L) (p : ℕ → K) (x : MvPolynomial ℕ ℚ) :
    f (specializePowerSum p x) = specializePowerSum (fun j => f (p j)) x := by
  have h : f.toRatAlgHom.comp (specializePowerSum p) = specializePowerSum fun j => f (p j) := by
    refine MvPolynomial.algHom_ext fun m => ?_
    simp only [specializePowerSum, AlgHom.comp_apply, MvPolynomial.aeval_X]
    exact map_completeOfPowerSum f.toRatAlgHom p (m + 1)
  exact DFunLike.congr_fun h x

omit hu in
/-- At `p_k = ∑ x^k` a Schur function is the Jacobi–Trudi determinant of the complete
functions. -/
theorem specializePowerSum_schur_eq_jtDet {N : ℕ} (x : Fin N → F) {p : ℕ → F}
    (hp : ∀ k, p (k + 1) = ∑ j, x j ^ (k + 1)) (μ : YoungDiagram) (hN : μ.colLen 0 ≤ N) :
    specializePowerSum p (schur ℚ μ) =
      jtDet (completeHom x) fun i : Fin N => μ.rowLen i := by
  have : CharZero F := charZero_of_injective_ringHom (algebraMap ℚ F).injective
  have hc : completeOfPowerSum p = completeHom x :=
    eq_completeHom_of_newton x (by rw [completeOfPowerSum]) fun k => by
      rw [Nat.cast_add_one, succ_mul_completeOfPowerSum]
      exact sum_congr rfl fun i _ => by rw [hp]
  exact map_schur (specializePowerSum p).toRingHom (completeHom_zero x) (fun m => by
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, specializePowerSum, MvPolynomial.aeval_X, hc])
    μ hN

/-- **The hook and content formula**: the Schur function at `p_k = (L^k - L^(-k)) / [k]`. -/
theorem specializePowerSum_schur_hookContent (μ : YoungDiagram) (L : Fˣ) :
    specializePowerSum (fun k => bracket L k / bracket u k) (schur ℚ μ) =
      ∏ c ∈ μ.cells, bracket (L * u ^ ((c.2 : ℤ) - c.1)) 1 / bracket u (μ.hookLength c) := by
  classical
  let G₁ : LaurentPolynomial F := specializePowerSum (fun k : ℕ =>
    LaurentPolynomial.C (bracket u k)⁻¹ *
      (LaurentPolynomial.T (k : ℤ) - LaurentPolynomial.T (-(k : ℤ)))) (schur ℚ μ)
  let G₂ : LaurentPolynomial F := ∏ c ∈ μ.cells,
    LaurentPolynomial.C (bracket u (μ.hookLength c))⁻¹ *
    (LaurentPolynomial.C ((u ^ ((c.2 : ℤ) - c.1) : Fˣ) : F) * LaurentPolynomial.T 1 -
      LaurentPolynomial.C ((u ^ (-((c.2 : ℤ) - c.1)) : Fˣ) : F) * LaurentPolynomial.T (-1))
  have h₁ : ∀ L : Fˣ, LaurentPolynomial.eval₂ (RingHom.id F) L G₁ =
      specializePowerSum (fun k => bracket L k / bracket u k) (schur ℚ μ) := fun L => by
    rw [ringHom_specializePowerSum]
    refine congrArg (fun p => specializePowerSum p (schur ℚ μ)) (funext fun k => ?_)
    rw [map_mul, map_sub, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T,
      LaurentPolynomial.eval₂_T, RingHom.id_apply, ← bracket, div_eq_inv_mul]
  have h₂ : ∀ L : Fˣ, LaurentPolynomial.eval₂ (RingHom.id F) L G₂ =
      ∏ c ∈ μ.cells, bracket (L * u ^ ((c.2 : ℤ) - c.1)) 1 / bracket u (μ.hookLength c) :=
    fun L => by
      rw [map_prod]
      refine prod_congr rfl fun c _ => ?_
      rw [map_mul, map_sub, map_mul, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_C,
        LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T,
        RingHom.id_apply, RingHom.id_apply, RingHom.id_apply, bracket, bracket, mul_zpow, mul_zpow,
        ← zpow_mul, ← zpow_mul, ← Units.val_mul, ← Units.val_mul, div_eq_inv_mul, mul_one,
        mul_neg_one, mul_comm (L ^ (1 : ℤ)), mul_comm (L ^ (-1 : ℤ))]
  suffices h : G₁ = G₂ by rw [← h₁, h, h₂]
  obtain ⟨m, f, hf⟩ := (G₁ - G₂).exists_T_pow
  have hroot : ∀ n : ℕ, μ.colLen 0 ≤ n + 1 →
      f.eval (((u ^ ((n + 1 : ℕ) : ℤ)) : Fˣ) : F) = 0 := fun n hn => by
    have e := congrArg (LaurentPolynomial.eval₂ (RingHom.id F) (u ^ ((n + 1 : ℕ) : ℤ))) hf
    rw [LaurentPolynomial.eval₂_toLaurent, map_mul, map_sub, h₁, h₂,
      specializePowerSum_schur_eq_jtDet _ (fun k => (sum_principal_pow hu n k).symm) μ hn,
      jtDet_principal_eq_hookContent hu μ hn] at e
    rw [Polynomial.eval₂_id] at e
    rw [e, sub_eq_zero.2 (prod_congr rfl fun c _ => ?_), zero_mul]
    rw [bracket, bracket, bracket, ← zpow_add, ← zpow_mul, ← zpow_mul, mul_one, mul_neg_one]
  have hinf : Set.Infinite {x : F | f.IsRoot x} := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => (((u ^ ((n + μ.colLen 0 + 1 : ℕ) : ℤ)) : Fˣ) : F)) (fun a b hab => ?_)
      fun n => hroot (n + μ.colLen 0) (by omega)
    have h1 := Units.ext hab
    by_contra hne
    refine hu (((a + μ.colLen 0 + 1 : ℕ) : ℤ) - (b + μ.colLen 0 + 1 : ℕ)) (by omega) ?_
    rw [zpow_sub, h1, mul_inv_cancel]
  have hf0 := Polynomial.eq_zero_of_infinite_isRoot f hinf
  rw [hf0, map_zero] at hf
  exact sub_eq_zero.1 (((LaurentPolynomial.isUnit_T (m : ℤ)).mul_left_eq_zero).1 hf.symm)

omit hu

/-- `q^(1/2)` as a unit. -/
def halfUnit : (LaurentSeries ℂ)ˣ :=
  ⟨halfPow 1, halfPow (-1), halfPow_mul_neg 1, by rw [mul_comm, halfPow_mul_neg]⟩

/-- The integral powers of `q^(1/2)`. -/
theorem halfUnit_zpow (m : ℤ) : ((halfUnit ^ m : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) =
    halfPow (m : ℂ) := by
  obtain ⟨k, rfl | rfl⟩ := m.eq_nat_or_neg
  · rw [zpow_natCast, Units.val_pow_eq_pow_val]
    simp [halfUnit, halfPow_pow]
  · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    simp [halfUnit, halfPow_pow]

/-- The brackets of `q^(1/2)` are the series `ς`. -/
theorem bracket_halfUnit (m : ℤ) : bracket halfUnit m = varsigma (m : ℂ) := by
  rw [bracket, halfUnit_zpow, halfUnit_zpow, varsigma_eq_halfPow, Int.cast_neg]

/-- `q^(1/2)` has infinite order. -/
theorem halfUnit_zpow_ne_one {m : ℤ} (hm : m ≠ 0) : halfUnit ^ m ≠ 1 := fun h => by
  refine varsigma_ne_zero (R := ℂ) (a := (m : ℂ)) (Int.cast_ne_zero.2 hm) ?_
  rw [← bracket_halfUnit, bracket, h, zpow_neg, h, inv_one, sub_self]

/-- **The evaluation of a Schur function is the quantum dimension.** -/
theorem evalStar_schur (l : ℂˣ) (V : YoungDiagram) :
    evalStar l (MvPolynomial.map (algebraMap ℚ (LaurentSeries ℂ))
        (specializePowerSum (fun k => MvPolynomial.X (k - 1)) (schur ℚ V))) =
      quantumDimension l V := by
  let L : (LaurentSeries ℂ)ˣ := Units.map (HahnSeries.C : ℂ →+* LaurentSeries ℂ).toMonoidHom l
  have hL : ∀ m : ℤ, ((L ^ m : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) =
      HahnSeries.C ((l ^ m : ℂˣ) : ℂ) := fun m => by
    rw [← map_zpow]
    rfl
  rw [← RingHom.comp_apply, ringHom_specializePowerSum]
  refine ((?_ : _ = specializePowerSum (fun k : ℕ => bracket L k / bracket halfUnit k)
      (schur ℚ V)).trans
    (specializePowerSum_schur_hookContent (fun m hm => halfUnit_zpow_ne_one hm) V L)).trans ?_
  · refine DFunLike.congr_fun (congrArg MvPolynomial.aeval (funext fun m =>
      completeOfPowerSum_congr (fun k hk => ?_) (m + 1))) (schur ℚ V)
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [RingHom.comp_apply, MvPolynomial.map_X, evalStar, MvPolynomial.eval_X, bracket_halfUnit,
      bracket, hL, hL, Nat.succ_sub_one, ← map_sub, zpow_natCast, zpow_neg, zpow_natCast,
      ← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Int.cast_natCast]
  · refine prod_congr rfl fun c _ => ?_
    have hq : ∀ m : ℤ, ((halfUnit ^ m : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) =
        qPow ((m : ℂ) / 2) := fun m => by
      rw [halfUnit_zpow, halfPow, expPow_eq_qPow, Rat.smul_def]
      congr 1
      push_cast
      ring
    have hL1 : ((L : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) = HahnSeries.C (l : ℂ) := rfl
    have hL2 : ((L⁻¹ : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) =
        HahnSeries.C ((l⁻¹ : ℂˣ) : ℂ) := rfl
    rw [bracket, bracket, zpow_one, zpow_neg_one, mul_inv_rev, ← zpow_neg,
      Units.val_mul, Units.val_mul,
      hL1, hL2, hq, hq, hq, hq]
    push_cast
    ring_nf

end Homfly.TorusKnot

end
