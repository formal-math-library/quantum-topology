import Canon.Lemmas.FurtherTheorems.KnotsQuivers.PhaseFamily
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Splitting and merging the classes of a quiver family indexed by pairs
-/

open Finset QuiverSeries

namespace FurtherTheorems.KnotsQuivers

variable {K : Type*} [Field K] {q b : K}

/-- The phases of a family, rewritten. -/
theorem IsPhaseFamily.congr {σ : Type*} [Fintype σ] [DecidableEq σ] {φ ψ : σ → ZMod 4}
    {F : (σ → ℕ) → K} (hF : IsPhaseFamily q b φ F) (h : φ = ψ) : IsPhaseFamily q b ψ F := h ▸ hF

/-- Multiplication by a quotient of values of `(q²; q²)_n`, for the totals of two classes. -/
theorem IsPhaseFamily.mul_quotient {σ : Type*} [Fintype σ] [DecidableEq σ]
    (hq : ∀ n, 0 < n → q ^ n ≠ 1) (hq0 : q ≠ 0) (hb : b ≠ 0) {φ : σ → ZMod 4} {F : (σ → ℕ) → K}
    (hF : IsPhaseFamily q b φ F) {s t : σ} (hst : s ≠ t) :
    IsPhaseFamily q b φ fun g =>
      F g * (qPochhammerSelf (q ^ 2) (g t + g s) / qPochhammerSelf (q ^ 2) (g t)) := by
  have hp : ∀ n, 0 < n → (q ^ 2) ^ n ≠ 1 := fun n hn => by rw [← pow_mul]; exact hq _ (by omega)
  have h : ((2 + 2 * (Pi.single t 1 : σ → ℤ) s - 2 : ℤ) : ZMod 4) = 0 := by
    rw [Pi.single_eq_of_ne hst]
    decide
  convert hF.mul_qPochhammer hq hq0 hb s 2 0 (Pi.single t 1) h using 2 with g
  have hX : (-q) ^ (2 : ℤ) * b ^ (0 : ℤ) * q ^ (2 * ∑ x, (Pi.single t 1 : σ → ℤ) x * (g x : ℤ)) =
      (q ^ 2) ^ (g t + 1) := by
    rw [sum_eq_single_of_mem t (mem_univ t) fun x _ hx => by rw [Pi.single_eq_of_ne hx, zero_mul],
      Pi.single_eq_same, one_mul, show (2 : ℤ) * (g t : ℤ) = ((2 * g t : ℕ) : ℤ) by push_cast; rfl,
      zpow_natCast, zpow_zero, mul_one, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
    ring
  rw [hX, qPochhammerSelf_add, mul_div_cancel_left₀ _ (qPochhammerSelf_ne_zero hp _)]

/-- The first of two classes is split in two parts, weighted by the Gaussian binomial
coefficient. -/
theorem IsPhaseFamily.split_three (hq : ∀ n, 0 < n → q ^ n ≠ 1) (hq0 : q ≠ 0) (hb : b ≠ 0)
    {F : ℕ → ℕ → K} {φ₀ φ₁ : ZMod 4}
    (hF : IsPhaseFamily q b ![φ₀, φ₁] fun g => F (g 0) (g 1)) :
    IsPhaseFamily q b ![φ₀, φ₀, φ₁] fun g => F (g 0 + g 1) (g 2) *
      (qPochhammerSelf (q ^ 2) (g 0 + g 1) /
        (qPochhammerSelf (q ^ 2) (g 0) * qPochhammerSelf (q ^ 2) (g 1))) := by
  convert (hF.split hq hq0 hb 0).comp_equiv (finSuccEquiv 2).symm using 1
  · funext i
    fin_cases i <;> rfl
  · funext g
    simp only [classSum_mergeInto]
    simp [add_comm (g 1) (g 0)]

/-- Both of two classes are split in two parts, weighted by Gaussian binomial coefficients. -/
theorem IsPhaseFamily.split_four (hq : ∀ n, 0 < n → q ^ n ≠ 1) (hq0 : q ≠ 0) (hb : b ≠ 0)
    {F : ℕ → ℕ → K} {φ₀ φ₁ : ZMod 4}
    (hF : IsPhaseFamily q b ![φ₀, φ₁] fun g => F (g 0) (g 1)) :
    IsPhaseFamily q b ![φ₀, φ₀, φ₁, φ₁] fun g => F (g 0 + g 1) (g 2 + g 3) *
      (qPochhammerSelf (q ^ 2) (g 0 + g 1) /
        (qPochhammerSelf (q ^ 2) (g 0) * qPochhammerSelf (q ^ 2) (g 1))) *
      (qPochhammerSelf (q ^ 2) (g 2 + g 3) /
        (qPochhammerSelf (q ^ 2) (g 2) * qPochhammerSelf (q ^ 2) (g 3))) := by
  convert ((hF.split_three hq hq0 hb).split hq hq0 hb 2).comp_equiv (finSuccEquiv' 2).symm using 1
  · funext i
    fin_cases i <;> rfl
  · funext g
    simp only [classSum_mergeInto]
    simp [show Fin.succAbove (2 : Fin 4) 1 = 1 from rfl,
      show Fin.succAbove (2 : Fin 4) 2 = 3 from rfl, add_comm (g 3) (g 2)]

/-- The last two of three classes are merged. -/
theorem IsPhaseFamily.merge_three {G : (Fin 3 → ℕ) → K} {φ₀ φ₁ : ZMod 4}
    (hG : IsPhaseFamily q b ![φ₀, φ₁, φ₁] G) :
    IsPhaseFamily q b ![φ₀, φ₁] fun g => ∑ u ∈ range (g 1 + 1), G ![g 0, u, g 1 - u] := by
  have hφ : ![φ₀, φ₁, φ₁] = ![φ₀, φ₁] ∘ ![0, 1, 1] := by funext i; fin_cases i <;> rfl
  rw [hφ] at hG
  convert hG.push (![0, 1, 1] : Fin 3 → Fin 2) using 1
  funext g
  have hmem : ∀ d, d ∈ classFiber (![0, 1, 1] : Fin 3 → Fin 2) g ↔ d 0 = g 0 ∧ d 1 + d 2 = g 1 :=
    fun d => by
      rw [mem_classFiber, funext_iff, Fin.forall_fin_two]
      simp [classSum, sum_filter, Fin.sum_univ_three]
  refine sum_nbij' (fun u => ![g 0, u, g 1 - u]) (fun d => d 1) (fun u hu => ?_) (fun d hd => ?_)
    (fun u _ => rfl) (fun d hd => ?_) (fun u _ => rfl)
  · exact mem_coe.2 ((hmem _).2 ⟨rfl, Nat.add_sub_of_le (Nat.lt_succ_iff.1 (mem_range.1 hu))⟩)
  · have := (hmem d).1 hd
    exact mem_coe.2 (mem_range.2 (by omega))
  · have := (hmem d).1 hd
    funext i
    fin_cases i <;> simp <;> omega

/-- The first and third and the second and fourth of four classes are merged. -/
theorem IsPhaseFamily.merge_four {G : (Fin 4 → ℕ) → K} {φ₀ φ₁ : ZMod 4}
    (hG : IsPhaseFamily q b ![φ₀, φ₁, φ₀, φ₁] G) :
    IsPhaseFamily q b ![φ₀, φ₁] fun g => ∑ m ∈ range (g 0 + 1), ∑ i ∈ range (g 1 + 1),
      G ![m, i, g 0 - m, g 1 - i] := by
  have hφ : ![φ₀, φ₁, φ₀, φ₁] = ![φ₀, φ₁] ∘ ![0, 1, 0, 1] := by funext i; fin_cases i <;> rfl
  rw [hφ] at hG
  convert hG.push (![0, 1, 0, 1] : Fin 4 → Fin 2) using 1
  funext g
  have hmem : ∀ d, d ∈ classFiber (![0, 1, 0, 1] : Fin 4 → Fin 2) g ↔
      d 0 + d 2 = g 0 ∧ d 1 + d 3 = g 1 := fun d => by
    rw [mem_classFiber, funext_iff, Fin.forall_fin_two]
    simp [classSum, sum_filter, Fin.sum_univ_four]
  rw [← sum_product']
  refine sum_nbij' (fun u => ![u.1, u.2, g 0 - u.1, g 1 - u.2]) (fun d => (d 0, d 1))
    (fun u hu => ?_) (fun d hd => ?_) (fun u _ => rfl) (fun d hd => ?_) (fun u _ => rfl)
  · have := mem_product.1 hu
    simp only [mem_range] at this
    refine mem_coe.2 ((hmem _).2 ?_)
    simp
    omega
  · have := (hmem d).1 hd
    exact mem_product.2 ⟨mem_range.2 (by omega), mem_range.2 (by omega)⟩
  · have := (hmem d).1 hd
    funext i
    fin_cases i <;> simp <;> omega

/-- Exchanging two classes exchanges their phases. -/
theorem IsPhaseFamily.swap_pair {F : (Fin 2 → ℕ) → K} {φ₀ φ₁ : ZMod 4}
    (hF : IsPhaseFamily q b ![φ₀, φ₁] F) :
    IsPhaseFamily q b ![φ₁, φ₀] fun g => F ![g 1, g 0] := by
  convert hF.comp_equiv (Equiv.swap 0 1) using 1
  · funext i
    fin_cases i <;> rfl
  · funext g
    exact congrArg F (funext fun i => by fin_cases i <;> rfl)

/-- Two classes of equal phase are merged. -/
theorem IsPhaseFamily.merge_two {G : (Fin 2 → ℕ) → K} {c : ZMod 4}
    (hG : IsPhaseFamily q b ![c, c] G) :
    IsPhaseFamily q b (fun _ : Fin 1 => c) fun g => ∑ k ∈ range (g 0 + 1), G ![k, g 0 - k] := by
  have hφ : ![c, c] = (fun _ : Fin 1 => c) ∘ fun _ => 0 := by funext i; fin_cases i <;> rfl
  rw [hφ] at hG
  convert hG.push (fun _ => (0 : Fin 1)) using 1
  funext g
  have hmem : ∀ d, d ∈ classFiber (fun _ : Fin 2 => (0 : Fin 1)) g ↔ d 0 + d 1 = g 0 := fun d => by
    rw [mem_classFiber, funext_iff, Fin.forall_fin_one]
    simp [classSum, Fin.sum_univ_two]
  refine sum_nbij' (fun k => ![k, g 0 - k]) (fun d => d 0) (fun k hk => ?_) (fun d hd => ?_)
    (fun k _ => rfl) (fun d hd => ?_) (fun k _ => rfl)
  · exact mem_coe.2 ((hmem _).2 (Nat.add_sub_of_le (Nat.lt_succ_iff.1 (mem_range.1 hk))))
  · have := (hmem d).1 hd
    exact mem_coe.2 (mem_range.2 (by omega))
  · have := (hmem d).1 hd
    funext i
    fin_cases i
    · rfl
    · simp; omega

end FurtherTheorems.KnotsQuivers
