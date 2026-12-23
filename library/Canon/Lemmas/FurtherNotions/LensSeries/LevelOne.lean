/-
The quantum PSU(n) invariant at the level one.
-/
import Canon.Lemmas.FurtherNotions.LensSeries.RootWeights
import Canon.Lemmas.QuantumInvariant.ColourModule
import Canon.Lemmas.QuantumInvariant.Sl2ClassicalLimit
import Canon.Lemmas.QuantumInvariant.TrivialColour
import Canon.Lemmas.RootSystem.TypeAForm
import Canon.Lemmas.RootSystem.TypeALevelWeights

/-!
# The quantum `PSU(n)` invariant at the level one

For `r = n + 1` the trivial colour is the only one of the quantum `PSU(n)` invariant, so the
invariant has no other value than `1`.

## Main results

* `FurtherNotions.LensSeries.eq_zero_of_mem_rootWeights`
* `FurtherNotions.LensSeries.formula_eq_one`
-/

open QuantumGroup QuantumGroup.CartanDatum QuantumInvariant WRT WRT.Lie

namespace FurtherNotions.LensSeries

/-- The weight `0` is the only weight of `sl_n` of level at most `1` in the root lattice. -/
theorem eq_zero_of_mem_rootWeights {m : ℕ} (hm : 1 ≤ m) {μ : Fin m → ℤ}
    (h1 : μ ∈ (typeA m).levelWeights 1) (hμ : μ ∈ IsPSUValue.rootWeights (m + 1)) : μ = 0 := by
  obtain ⟨h0, hs⟩ := (mem_levelWeights_typeA_iff hm).1 h1
  obtain ⟨β, rfl⟩ := mem_rootWeights_iff.1 hμ
  obtain ⟨f, hf, hsum⟩ := exists_typeAWeight_eq ((typeA m).toWeight β)
  have h := scaledWeightForm_typeAWeight f (Pi.single (Fin.last m) 1)
  rw [hf, scaledWeightForm_toWeight_left, index_typeA, hsum] at h
  generalize (typeA m).toWeight β = μ at *
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at h
  have hle : ∑ i : Fin m, ((i : ℤ) + 1) * μ i ≤ m := calc
    _ ≤ ∑ i : Fin m, (m : ℤ) * μ i := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (by have := i.2; omega) (h0 i)
    _ ≤ m := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (by omega) (by exact_mod_cast hs)
  have h1 : ∀ i ∈ Finset.univ, 0 ≤ (((i : Fin m) : ℤ) + 1) * μ i := fun i _ =>
    mul_nonneg (by omega) (h0 i)
  have hz := Int.eq_zero_of_dvd_of_nonneg_of_lt (Finset.sum_nonneg h1) (hle.trans_lt (lt_add_one _))
    ((dvd_sub_right (dvd_mul_right _ _)).1 (h ▸ dvd_mul_right _ _))
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg h1).1 hz i (Finset.mem_univ i)
  exact (mul_eq_zero.1 hi).resolve_left (by omega)

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k N : ℕ}
  {L : AddSubgroup (I → ℤ)}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → I → ℤ} {w₀ : List I}

/-- Where the trivial colour is the only one, the surgery formula gives `1`. -/
theorem formula_eq_one (h : IsLevelValue.IsModule C k ρ col w₀)
    (h0 : (0 : I → ℤ) ∈ C.levelWeights k) (hL : ∀ μ ∈ C.levelWeights k, μ ∈ L → μ = 0) {b : ℕ}
    (w : List (Fin (b - 1) × Bool)) :
    IsLevelValue.formula C k L ρ col (braiding C ratParam ρ ρ w₀) w = 1 := by
  classical
  have hq : ∀ n : ℕ, n ≠ 0 → (ratParam ^ C.index : (RatFunc ℂ)ˣ) ^ n ≠ 1 := fun n hn =>
    pow_index_pow_ne_one C ratParam (IsLongestWord.isFiniteType _ h.2.1) not_isOfFinOrder_ratFuncX
      n hn
  have hcol : IsLevelValue.colour C k L ρ col = Pi.single 0 1 := by
    funext μ
    rw [IsLevelValue.colour]
    split_ifs with hμ
    · rw [hL μ hμ.1 hμ.2, Pi.single_eq_same,
        quantumDim_eq_braidValue_nil C ratParam ρ (braiding C ratParam ρ ρ w₀)]
      convert braidValue_single_zero C ratParam hq h.1 h.2.1 (h.2.2 h0) _ using 3
      funext ν
      simp [Pi.single_apply, eq_comm]
    · rw [Pi.single_eq_of_ne]
      rintro rfl
      exact hμ ⟨h0, zero_mem _⟩
  have hv : ∀ {b : ℕ} (v : List (Fin (b - 1) × Bool)),
      IsLevelValue.linkValue C k L ρ col (braiding C ratParam ρ ρ w₀) v = 1 := fun v => by
    rw [IsLevelValue.linkValue, hcol, braidValue_single_zero C ratParam hq h.1 h.2.1 (h.2.2 h0) v]
    simp
  rw [IsLevelValue.formula, hv, hv, hv]
  simp

end FurtherNotions.LensSeries
