/-
The eigenvalues of the braiding on the square of a symmetric power.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.BraidExpansion
import Canon.Lemmas.Homfly.SymmetricColoured.ModelBraiding
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The eigenvalues of the braiding on the square of a symmetric power

On the pairs of monomials of degree `n` in two colours of content `(2 n - M, M)`, `M ≤ n`, the
braiding is a matrix of size `M + 1`.  It commutes with the generator from the content
`(2 n - M + 1, M - 1)`, whose matrix is triangular and injective, and on the cokernel, of dimension
one, it is multiplication by `ε_M = (-1) ^ M v ^ (n² - 2 n M + M² - M)`.  So the traces of its
`r`-th powers differ by `ε_M ^ r` for consecutive `M`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Homfly.SymColour.trace_pairMatrix_pow_succ`: the recursion of the traces of the powers;
* `Homfly.SymColour.pairLin_iterate_single`: the powers of the braiding on the pairs.
-/

noncomputable section

open Finset QHolonomic Matrix

namespace Homfly.SymColour

variable {K : Type*} [Field K] (v : Kˣ) (n : ℕ)

/-- The monomial of degree `n` in two colours with `i` boxes of the second. -/
def twoMono (i : ℕ) : ℕ →₀ ℕ :=
  moveMono 0 i (Finsupp.single 0 n)

/-- The pair of monomials of degree `n` of content `(2 n - M, M)` whose first has `i` boxes of the
second colour. -/
def twoPair (M : ℕ) (i : Fin (M + 1)) : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) :=
  (twoMono n i, twoMono n (M - i))

/-- The braiding on combinations of pairs of monomials. -/
def pairLin : ((ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K) →ₗ[K] ((ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K) :=
  Finsupp.linearCombination K fun p => symBraid v p.1 p.2

/-- The matrix of the braiding on the pairs of content `(2 n - M, M)`. -/
def pairMatrix (M : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) K :=
  fun u i => symBraid v (twoPair n M i).1 (twoPair n M i).2 (twoPair n M u)

/-- The matrix of the generator from the content `M` to the content `M + 1`. -/
def genMatrix (M : ℕ) : Matrix (Fin (M + 2)) (Fin (M + 1)) K :=
  fun u i =>
    (if u = i.succ then ((v ^ (2 * ((M - i : ℕ) : ℤ) - n) : Kˣ) : K) * qInt v ((n - i : ℕ) : ℤ)
      else 0) +
    if u = i.castSucc then qInt v ((n - (M - i) : ℕ) : ℤ) else 0

variable {v n}

/-- The entries of `twoMono`. -/
theorem twoMono_apply (i c : ℕ) :
    twoMono n i c = if c = 0 then n - i else if c = 1 then i else 0 := by
  rw [twoMono, moveMono_apply]
  split_ifs <;> simp_all [Finsupp.single_eq_of_ne]

/-- `twoMono` is injective. -/
theorem twoMono_injective : Function.Injective (twoMono n) := fun i j h => by
  simpa [twoMono_apply] using DFunLike.congr_fun h 1

/-- `twoPair` is injective. -/
theorem twoPair_injective (M : ℕ) : Function.Injective (twoPair n M) := fun _ _ h =>
  Fin.ext (twoMono_injective (Prod.ext_iff.1 h).1)

/-- A monomial of `twoMono` is an index of the model in two colours. -/
theorem twoMono_mem {i : ℕ} (hi : i ≤ n) :
    twoMono n i ∈ (Finset.range (1 + 1)).finsuppAntidiag n := by
  refine mem_mono.2 ⟨?_, fun c hc => by
    rw [twoMono_apply, if_neg (by omega), if_neg (by omega)]⟩
  rw [Finsupp.sum_of_support_subset _ (s := range 2) ?_ _ fun _ _ => rfl]
  · simp [sum_range_succ, twoMono_apply, Nat.sub_add_cancel hi]
  · intro c hc
    rw [Finsupp.mem_support_iff, twoMono_apply] at hc
    simp only [mem_range]
    split_ifs at hc <;> omega

/-- Lowering a monomial of two colours. -/
theorem lowerMono_twoMono {i : ℕ} (hi : i < n) :
    lowerMono 0 (twoMono n i) = twoMono n (i + 1) :=
  lowerMono_moveMono (by simpa using hi)

/-- The image of a pair is a combination of the pairs of the same content. -/
theorem pairLin_single {M : ℕ} (hM : M ≤ n) (i : Fin (M + 1)) :
    pairLin v (Finsupp.single (twoPair n M i) 1) =
      ∑ u, pairMatrix v n M u i • Finsupp.single (twoPair n M u) (1 : K) := by
  classical
  rw [pairLin, Finsupp.linearCombination_single, one_smul]
  set S := symBraid v (twoPair n M i).1 (twoPair n M i).2 with hS
  have hi := i.isLt
  have hsub : S.support ⊆ univ.image (twoPair n M) := by
    intro p hp
    have h1 := (Finsupp.mem_supported K S).1 (symBraid_content (twoPair n M i).1 (twoPair n M i).2)
      hp
    have h2 := (Finsupp.mem_supported K S).1 (symBraid_mem (n := n) (m := 1) v
      ⟨_, twoMono_mem (by omega : (i : ℕ) ≤ n)⟩ ⟨_, twoMono_mem (by omega : M - i ≤ n)⟩) hp
    obtain ⟨⟨hp1, hp1'⟩, hp2, hp2'⟩ := And.intro (mem_mono.1 h2.1) (mem_mono.1 h2.2)
    have hc := DFunLike.congr_fun (h1 : p.1 + p.2 = _) 1
    simp only [twoPair, Finsupp.add_apply, twoMono_apply, one_ne_zero, if_false, if_true] at hc
    have key : ∀ q : ℕ →₀ ℕ, q.sum (fun _ x => x) = n → (∀ c, 1 < c → q c = 0) →
        q = twoMono n (q 1) := by
      intro q hq hq'
      have hq0 : q 0 + q 1 = n := by
        rw [← hq, Finsupp.sum_of_support_subset _ (s := range 2) ?_ _ fun _ _ => rfl]
        · simp [sum_range_succ]
        · intro c hc'
          rw [mem_range]
          by_contra h
          exact Finsupp.mem_support_iff.1 hc' (hq' c (by omega))
      ext c
      rw [twoMono_apply]
      split_ifs with h0 h1'
      · subst h0; omega
      · rw [h1']
      · exact hq' c (by omega)
    refine mem_image.2 ⟨⟨p.1 1, by omega⟩, mem_univ _, ?_⟩
    rw [twoPair, Fin.val_mk, show M - p.1 1 = p.2 1 by omega, ← key _ hp1 hp1', ← key _ hp2 hp2']
  conv_lhs => rw [← Finsupp.sum_single S, Finsupp.sum_of_support_subset S hsub _ (by simp),
    sum_image (twoPair_injective M).injOn]
  refine sum_congr rfl fun u _ => ?_
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rfl

/-- The generator on a pair of content `M < n`. -/
theorem lowerPair_twoPair {M : ℕ} (hM : M < n) (i : Fin (M + 1)) :
    lowerPair v 0 (Finsupp.single (twoPair n M i) 1) =
      ∑ u, genMatrix v n M u i • Finsupp.single (twoPair n (M + 1) u) (1 : K) := by
  have hi := i.isLt
  rw [twoPair, lowerPair_single]
  simp only [genMatrix, add_smul, sum_add_distrib, ite_smul, zero_smul, sum_ite_eq', mem_univ,
    if_true, one_mul, twoPair, Fin.val_succ, Fin.val_castSucc]
  rw [rootDegree, twoMono_apply, twoMono_apply, twoMono_apply, if_pos rfl, if_pos rfl,
    if_neg (by omega), if_pos rfl, lowerMono_twoMono (by omega), lowerMono_twoMono (by omega),
    show M + 1 - (i + 1) = M - i by omega, show M + 1 - (i : ℕ) = M - i + 1 by omega,
    mul_comm (qInt v ((n - (i : ℕ) : ℕ) : ℤ)),
    show -(((n - (M - i) : ℕ) : ℤ) - ((M - i : ℕ) : ℤ)) = 2 * ((M - i : ℕ) : ℤ) - n by omega]

/-- The braiding commutes with the generator on the pairs of content `M < n`. -/
theorem pairLin_lowerPair (hv : ∀ z : ℤ, z ≠ 0 → v ^ z ≠ 1) {M : ℕ} (hM : M < n)
    (i : Fin (M + 1)) :
    pairLin v (lowerPair v 0 (Finsupp.single (twoPair n M i) (1 : K))) =
      lowerPair v 0 (pairLin v (Finsupp.single (twoPair n M i) 1)) := by
  have hi := i.isLt
  set a := twoMono n i with ha
  set r := M - (i : ℕ) with hr
  have hb : ∀ c, 0 < c → Finsupp.single 0 n c = (0 : ℕ) := fun c hc =>
    Finsupp.single_eq_of_ne (by omega)
  have hrn : r < (Finsupp.single 0 n) 0 := by simp; omega
  have h := symBraid_moveMono_succ (v := v) hb hrn a
  rw [Finsupp.single_eq_same] at h
  have hq : qInt v ((n - r : ℕ) : ℤ) ≠ 0 := qInt_ne_zero_of_zpow hv (by omega)
  rw [eq_inv_smul_iff₀ hq] at h
  simp only [twoPair, ← ha, ← hr, lowerPair_single, map_add, map_smul, pairLin,
    Finsupp.linearCombination_single, one_smul, one_mul]
  rw [lowerMono_twoMono (by omega : r < n), twoMono_apply, twoMono_apply r 0, if_pos rfl,
    if_pos rfl, rootDegree, twoMono_apply r 0, twoMono_apply r 1, if_pos rfl,
    if_neg (by omega), if_pos rfl]
  have e : (((v ^ (-(((n - r : ℕ) : ℤ) - (r : ℤ))) : Kˣ) : K)) =
      ((v ^ (-((n : ℤ) - 2 * r)) : Kˣ) : K) := by
    congr 2
    omega
  rw [e, ha, twoMono_apply, if_pos rfl] at *
  simp only [twoMono] at h ⊢
  rw [h, mul_comm (qInt v _) (((v ^ _ : Kˣ) : K))]
  abel

/-- **The matrices intertwine.** -/
theorem pairMatrix_mul_genMatrix (hv : ∀ z : ℤ, z ≠ 0 → v ^ z ≠ 1) {M : ℕ} (hM : M < n) :
    pairMatrix v n (M + 1) * genMatrix v n M = genMatrix v n M * pairMatrix v n M := by
  classical
  ext u i
  have h := pairLin_lowerPair hv hM i
  rw [lowerPair_twoPair hM, pairLin_single hM.le, map_sum, map_sum] at h
  simp only [map_smul, pairLin_single (Nat.succ_le_of_lt hM), lowerPair_twoPair hM, smul_sum,
    smul_smul] at h
  have h1 := DFunLike.congr_fun h (twoPair n (M + 1) u)
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
    (twoPair_injective (M + 1)).eq_iff, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
    if_true] at h1
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simpa [mul_comm] using h1

variable (v n) in
/-- The eigenvalue on the cokernel of the generator at content `M`. -/
def twoEigen (M : ℕ) : K :=
  (-1) ^ M * ((v ^ ((n : ℤ) * n - 2 * n * M + M * M - M) : Kˣ) : K)

variable (v n) in
/-- The functional that kills the image of the generator, equal to one at the first pair. -/
def cokerRow (M : ℕ) : Fin (M + 1) → K := fun i =>
  ∏ t ∈ range (i : ℕ), -(((v ^ ((n : ℤ) - 2 * ((M - 1 - t : ℕ) : ℤ)) : Kˣ) : K) *
    qInt v ((n - (M - 1 - t) : ℕ) : ℤ) / qInt v ((n - t : ℕ) : ℤ))

/-- A functional kills the image of the generator exactly when it is a multiple of `cokerRow`. -/
theorem vecMul_genMatrix_eq_zero (hv : ∀ z : ℤ, z ≠ 0 → v ^ z ≠ 1) {M : ℕ} (hM : M < n)
    (ψ : Fin (M + 2) → K) :
    ψ ᵥ* genMatrix v n M = 0 ↔ ψ = ψ 0 • cokerRow v n (M + 1) := by
  have hrec : ∀ i : Fin (M + 1), (ψ ᵥ* genMatrix v n M) i =
      ψ i.succ * (((v ^ (2 * ((M - i : ℕ) : ℤ) - n) : Kˣ) : K) * qInt v ((n - i : ℕ) : ℤ)) +
        ψ i.castSucc * qInt v ((n - (M - i) : ℕ) : ℤ) := by
    intro i
    simp [Matrix.vecMul, dotProduct, genMatrix, mul_add, sum_add_distrib]
  have hne : ∀ i : Fin (M + 1), qInt v ((n - i : ℕ) : ℤ) ≠ 0 := fun i =>
    qInt_ne_zero_of_zpow hv (by have := i.isLt; omega)
  have hc : ∀ i : Fin (M + 1), cokerRow v n (M + 1) i.succ *
      (((v ^ (2 * ((M - i : ℕ) : ℤ) - n) : Kˣ) : K) * qInt v ((n - i : ℕ) : ℤ)) =
      -(cokerRow v n (M + 1) i.castSucc * qInt v ((n - (M - i) : ℕ) : ℤ)) := by
    intro i
    simp only [cokerRow, Fin.val_succ, Fin.val_castSucc, prod_range_succ, Nat.add_sub_cancel]
    rw [show 2 * ((M - i : ℕ) : ℤ) - n = -((n : ℤ) - 2 * ((M - i : ℕ) : ℤ)) by ring,
      _root_.zpow_neg,
      Units.val_inv_eq_inv_val]
    have h0 := hne i
    have h1 := Units.ne_zero (v ^ ((n : ℤ) - 2 * ((M - i : ℕ) : ℤ)))
    field_simp
  constructor
  · intro h
    funext i
    induction i using Fin.induction with
    | zero => simp [cokerRow]
    | succ i ih =>
      have h1 := congrFun h i
      rw [hrec, Pi.zero_apply] at h1
      rw [Pi.smul_apply, smul_eq_mul] at ih ⊢
      refine mul_right_cancel₀ (mul_ne_zero
        (Units.ne_zero (v ^ (2 * ((M - i : ℕ) : ℤ) - n))) (hne i)) ?_
      rw [mul_assoc, hc, eq_neg_of_add_eq_zero_left h1, ih]
      ring
  · intro h
    funext i
    rw [hrec, h, Pi.zero_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc,
      hc]
    ring

/-- The last value of `cokerRow`. -/
theorem cokerRow_last (hv : ∀ z : ℤ, z ≠ 0 → v ^ z ≠ 1) {M : ℕ} (hM : M ≤ n) :
    cokerRow v n M (Fin.last M) =
      (-1) ^ M * ((v ^ ((n : ℤ) * M - M * M + M) : Kˣ) : K) := by
  rw [cokerRow, Fin.val_last, prod_congr rfl fun t _ =>
      (show -(((v ^ ((n : ℤ) - 2 * ((M - 1 - t : ℕ) : ℤ)) : Kˣ) : K) *
          qInt v ((n - (M - 1 - t) : ℕ) : ℤ) / qInt v ((n - t : ℕ) : ℤ)) =
        (-1) * ((v ^ ((n : ℤ) - 2 * ((M - 1 - t : ℕ) : ℤ)) : Kˣ) : K) *
          (qInt v ((n - (M - 1 - t) : ℕ) : ℤ) * (qInt v ((n - t : ℕ) : ℤ))⁻¹) by ring),
    prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_inv_distrib, prod_const, card_range,
    prod_range_reflect (fun t => qInt v ((n - t : ℕ) : ℤ)) M,
    mul_inv_cancel₀ (prod_ne_zero_iff.2 fun t ht => qInt_ne_zero_of_zpow hv (by
      rw [mem_range] at ht; omega)), mul_one, ← Units.coe_prod]
  congr 2
  clear hM
  induction M with
  | zero => simp
  | succ M ih =>
    rw [prod_range_succ']
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    rw [prod_congr rfl fun t _ => by rw [show M - (t + 1) = M - 1 - t by omega], ih]
    rw [← _root_.zpow_add]
    congr 1
    push_cast
    ring

/-- The braiding sends the pair whose second monomial is highest to the one with the two
exchanged. -/
theorem pairMatrix_last {M : ℕ} (u : Fin (M + 1)) :
    pairMatrix v n M u (Fin.last M) =
      if u = 0 then ((v ^ (((n - M : ℕ) : ℤ) * n) : Kˣ) : K) else 0 := by
  classical
  rw [pairMatrix, symBraid, if_pos]
  · simp only [twoPair, Fin.val_last, Nat.sub_self, Finsupp.single_apply, twoMono_apply, if_pos,
      Nat.sub_zero, Prod.mk.injEq]
    refine if_congr ⟨fun h => Fin.ext (twoMono_injective h.1).symm, ?_⟩ rfl rfl
    rintro rfl
    simp
  · intro c hc
    rw [Finsupp.mem_support_iff, twoPair] at hc
    simp only [Fin.val_last, Nat.sub_self, twoMono_apply] at hc
    rw [mem_singleton]
    split_ifs at hc with h0 h1 <;> omega

/-- The functional is an eigenvector of the braiding. -/
theorem cokerRow_vecMul_pairMatrix (hv : ∀ z : ℤ, z ≠ 0 → v ^ z ≠ 1) {M : ℕ} (hM : M < n) :
    cokerRow v n (M + 1) ᵥ* pairMatrix v n (M + 1) =
      twoEigen v n (M + 1) • cokerRow v n (M + 1) := by
  set φ := cokerRow v n (M + 1) with hφ
  have hφ0 : φ 0 = 1 := by simp [hφ, cokerRow]
  have hφG : φ ᵥ* genMatrix v n M = 0 := (vecMul_genMatrix_eq_zero hv hM φ).2 (by
    rw [hφ0, one_smul])
  set ψ := φ ᵥ* pairMatrix v n (M + 1) with hψ
  have hψG : ψ ᵥ* genMatrix v n M = 0 := by
    rw [hψ, vecMul_vecMul, pairMatrix_mul_genMatrix hv hM, ← vecMul_vecMul, hφG, zero_vecMul]
  have h1 := (vecMul_genMatrix_eq_zero hv hM ψ).1 hψG
  have h2 : ψ (Fin.last (M + 1)) = ((v ^ (((n - (M + 1) : ℕ) : ℤ) * n) : Kˣ) : K) := by
    simp [hψ, Matrix.vecMul, dotProduct, pairMatrix_last, hφ0]
  rw [congrFun h1, Pi.smul_apply, smul_eq_mul, cokerRow_last hv (by omega)] at h2
  have h3 : ψ 0 = twoEigen v n (M + 1) := by
    refine mul_right_cancel₀ (mul_ne_zero (pow_ne_zero (M + 1) (by norm_num : (-1 : K) ≠ 0))
      (Units.ne_zero (v ^ ((n : ℤ) * (M + 1 : ℕ) - (M + 1 : ℕ) * (M + 1 : ℕ) + (M + 1 : ℕ))))) ?_
    rw [h2, twoEigen, mul_mul_mul_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul,
      ← Units.val_mul, ← _root_.zpow_add]
    congr 2
    push_cast [Nat.cast_sub (show M + 1 ≤ n by omega)]
    ring
  rw [h1, h3, hφ]

/-- **The recursion of the traces of the powers of the braiding.** -/
theorem trace_pairMatrix_pow_succ (hv : ∀ z : ℤ, z ≠ 0 → v ^ z ≠ 1) {M : ℕ} (hM : M < n)
    (r : ℕ) :
    (pairMatrix v n (M + 1) ^ r).trace =
      twoEigen v n (M + 1) ^ r + (pairMatrix v n M ^ r).trace := by
  classical
  set T := pairMatrix v n (M + 1) ^ r with hT
  set G := genMatrix v n M with hG
  set φ := cokerRow v n (M + 1) with hφ
  have hTG : T * G = G * pairMatrix v n M ^ r := by
    rw [hT]
    clear hT T
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, Matrix.mul_assoc, pairMatrix_mul_genMatrix hv hM, ← Matrix.mul_assoc, ih,
        Matrix.mul_assoc, pow_succ]
  have hφT : φ ᵥ* T = twoEigen v n (M + 1) ^ r • φ := by
    rw [hT]
    clear hT hTG T
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, ← vecMul_vecMul, ih, smul_vecMul, cokerRow_vecMul_pairMatrix hv hM, smul_smul,
        ← pow_succ]
  have hφ0 : φ 0 = 1 := by simp [hφ, cokerRow]
  have hφG : φ ᵥ* G = 0 := (vecMul_genMatrix_eq_zero hv hM φ).2 (by rw [← hφ, hφ0, one_smul])
  -- the basis of the first pair and the image of the generator
  let P : Matrix (Fin (M + 2)) (Fin (M + 2)) K := fun u =>
    Fin.cons (if u = 0 then 1 else 0) (G u)
  have hP : P.BlockTriangular id := by
    intro u j hju
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
    · have hu : u ≠ 0 := (show (0 : Fin (M + 2)) < u from hju).ne'
      simp [P, hu]
    · simp only [P, Fin.cons_succ, hG, genMatrix]
      have h1 : u ≠ j.succ := (show j.succ < u from hju).ne'
      have h2 : u ≠ j.castSucc := (Fin.castSucc_lt_succ.trans (show j.succ < u from hju)).ne'
      simp [h1, h2]
  have hdet : IsUnit P.det := by
    rw [det_of_isUpperTriangular hP, isUnit_iff_ne_zero, prod_ne_zero_iff]
    intro j _
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
    · simp [P]
    · simp only [P, Fin.cons_succ, hG, genMatrix, if_true]
      rw [if_neg (Fin.castSucc_lt_succ).ne', add_zero]
      exact mul_ne_zero (Units.ne_zero _) (qInt_ne_zero_of_zpow hv (by have := j.isLt; omega))
  have hφP : φ ᵥ* P = Pi.single 0 1 := by
    funext j
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
    · simp [Matrix.vecMul, dotProduct, P, hφ0]
    · rw [Pi.single_eq_of_ne (Fin.succ_ne_zero j)]
      exact congrFun hφG j
  set Q := P⁻¹ * T * P with hQ
  have hTP : P * Q = T * P := by
    rw [hQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  have htr : Q.trace = T.trace := by
    rw [hQ, Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  rw [← htr, Matrix.trace, Fin.sum_univ_succ]
  congr 1
  · -- the first diagonal entry
    have h1 : (φ ᵥ* (P * Q)) 0 = (φ ᵥ* (T * P)) 0 := by rw [hTP]
    rw [← vecMul_vecMul φ P Q, ← vecMul_vecMul φ T P, hφP, hφT, smul_vecMul, hφP] at h1
    simpa using h1
  · -- the other diagonal entries
    refine sum_congr rfl fun j _ => ?_
    let y : Fin (M + 2) → K := Fin.cons 0 fun i => (pairMatrix v n M ^ r) i j
    have h1 : (fun u => (P * Q) u j.succ) = P *ᵥ y := by
      funext u
      rw [hTP, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      simp only [y, Fin.cons_zero, mul_zero, zero_add, Fin.cons_succ, P]
      exact congrFun (congrFun hTG u) j
    have h2 : P *ᵥ (fun u => Q u j.succ) = P *ᵥ y := by
      rw [← h1]
      funext u
      rfl
    have h3 := congrArg (fun x => P⁻¹ *ᵥ x) h2
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at h3
    have h4 := congrFun h3 j.succ
    simp only [y, Fin.cons_succ] at h4
    exact h4

/-- The powers of the braiding on the pairs of content `M`. -/
theorem pairLin_iterate_single {M : ℕ} (hM : M ≤ n) (r : ℕ) (i : Fin (M + 1)) :
    (pairLin v)^[r] (Finsupp.single (twoPair n M i) 1) =
      ∑ u, (pairMatrix v n M ^ r) u i • Finsupp.single (twoPair n M u) (1 : K) := by
  classical
  induction r with
  | zero => simp [Matrix.one_apply]
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    simp only [map_smul, pairLin_single hM, smul_sum, smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_smul, pow_succ', Matrix.mul_apply]
    congr 1
    exact sum_congr rfl fun w _ => mul_comm _ _

end Homfly.SymColour

end
