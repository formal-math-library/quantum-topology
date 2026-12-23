/-
Products over the positive roots of type A by their heights.
-/
import Canon.Lemmas.FurtherNotions.LensSeries.Series
import Canon.Lemmas.FurtherNotions.LensSeries.WeylGaussSum
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.Lemmas.RootSystem.TypeAHighest

/-!
# The heights of the positive roots of type `A`

Type `A_m` has `m + 1 - i` positive roots of height `i`, so a product over the positive roots of a
function of the height is a product of powers.

## Main results

* `FurtherNotions.LensSeries.prod_positiveRoots_typeA`
* `FurtherNotions.LensSeries.six_mul_form_twoRho_rho_typeA`
-/

noncomputable section

open Finset QuantumGroup QuantumGroup.CartanDatum

namespace FurtherNotions.LensSeries

/-- The vectors `e_a - e_b`, `a < b ≤ m`, are positive roots of type `A_m`. -/
theorem typeAPair_mem_positiveRoots {m b : ℕ} (hb : b ≤ m) :
    ∀ a < b, typeAPair m a b ∈ (typeA m).positiveRoots := by
  have h : ∀ a b, a < b → b ≤ m → typeAPair m a b ∈ (typeA m).roots := by
    intro a
    induction a with
    | zero =>
      rintro (_ | b) h0 hb
      · exact absurd h0 (lt_irrefl 0)
      · exact typeAPair_zero_mem_roots b hb
    | succ a ih =>
      intro b hab hb
      have h1 := (typeA m).rootReflection_mem_roots (⟨a, by omega⟩ : Fin m) (ih b (by omega) hb)
      have h2 : typeASwap a a = a + 1 ∧ typeASwap a b = b := by
        unfold typeASwap
        constructor <;> split_ifs <;> omega
      rwa [typeA_rootReflection_typeAPair (by omega) hb, h2.1, h2.2] at h1
  refine fun a hab => ⟨h a b hab hb, fun l => ?_⟩
  simp only [typeAPair, Pi.zero_apply]
  split_ifs <;> omega

/-- The height of the root `e_a - e_b` is `b - a`. -/
theorem form_typeAPair_rho {m a b : ℕ} (ha : a ≤ m) (hb : b ≤ m) :
    (typeA m).form (typeAPair m a b) (typeA m).rho = b - a := by
  have h : ∀ c ≤ m, ∑ l : Fin m, (if c ≤ (l : ℕ) then (1 : ℤ) else 0) = m - c := fun c hc => by
    rw [Fin.sum_univ_eq_sum_range (fun l => if c ≤ l then (1 : ℤ) else 0) m, ← sum_filter]
    have : (range m).filter (c ≤ ·) = Ico c m := by
      ext l
      simp [and_comm]
    rw [this, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hc]
  calc (typeA m).form (typeAPair m a b) (typeA m).rho = ∑ l, typeAPair m a b l :=
        sum_congr rfl fun l _ => by
          show _ * (((1 : ℕ) : ℤ) * 1) = _
          rw [Nat.cast_one, one_mul, mul_one]
    _ = _ := by
        simp only [typeAPair, sum_sub_distrib, h a ha, h b hb]
        ring

/-- **Heights of type `A`.** A product over the positive roots of a function of the height. -/
theorem prod_positiveRoots_typeA {M : Type*} [CommMonoid M] (m : ℕ) (g : ℤ → M) :
    ∏ β ∈ (isFiniteType_typeA m).finite_positiveRoots.toFinset,
        g ((typeA m).form β (typeA m).rho) =
      ∏ i ∈ Ico 1 (m + 1), g i ^ (m + 1 - i) := by
  have hS : ∀ x ∈ (Ico 1 (m + 1)).sigma fun i => range (m + 1 - i), 0 < x.1 ∧ x.2 + x.1 ≤ m :=
    fun x hx => by
      obtain ⟨h1, h2⟩ := mem_sigma.1 hx
      rw [mem_Ico] at h1
      rw [mem_range] at h2
      omega
  calc _ = ∏ x ∈ (Ico 1 (m + 1)).sigma fun i => range (m + 1 - i), g x.1 := by
        refine (prod_bij (fun x _ => typeAPair m x.2 (x.2 + x.1)) (fun x hx => ?_)
          (fun x hx y hy h => ?_) (fun β hβ => ?_) fun x hx => ?_).symm
        · exact (Set.Finite.mem_toFinset _).2
            (typeAPair_mem_positiveRoots (hS x hx).2 _ (Nat.lt_add_of_pos_right (hS x hx).1))
        · have hx := hS x hx
          have hy := hS y hy
          have key : ∀ l < m, (x.2 ≤ l ∧ l < x.2 + x.1 ↔ y.2 ≤ l ∧ l < y.2 + y.1) := fun l hl => by
            have := congrFun h ⟨l, hl⟩
            simp only [typeAPair] at this
            split_ifs at this <;> omega
          have h1 := key x.2 (by omega)
          have h2 := key y.2 (by omega)
          have h3 := key (x.2 + x.1 - 1) (by omega)
          have h4 := key (y.2 + y.1 - 1) (by omega)
          exact Sigma.ext (by omega) (heq_of_eq (by omega))
        · obtain ⟨hβ, h0⟩ := (Set.Finite.mem_toFinset _).1 hβ
          obtain ⟨a, b, ha, hb, rfl⟩ := typeA_exists_typeAPair_of_mem_roots hβ
          have hab : a < b := by
            by_contra hle
            refine ne_zero_of_mem_roots hβ (funext fun l => le_antisymm ?_ (h0 l))
            simp only [typeAPair, Pi.zero_apply]
            split_ifs <;> omega
          refine ⟨⟨b - a, a⟩, ?_, by rw [Nat.add_sub_cancel' hab.le]⟩
          simp only [mem_sigma, mem_Ico, mem_range]
          omega
        · rw [form_typeAPair_rho (by have := hS x hx; omega) (hS x hx).2]
          push_cast
          rw [add_sub_cancel_left]
    _ = _ := by
        rw [prod_sigma]
        simp only [prod_const, card_range]

/-- The form of the sum of the positive roots and its half. -/
theorem six_mul_form_twoRho_rho_typeA (m : ℕ) :
    6 * (typeA m).form (typeA m).twoRho (typeA m).rho = (m + 1 : ℕ) * ((m + 1 : ℕ) ^ 2 - 1) := by
  have h := congrArg Multiplicative.toAdd
    (prod_positiveRoots_typeA m (M := Multiplicative ℤ) Multiplicative.ofAdd)
  simp only [toAdd_prod, toAdd_ofAdd, toAdd_pow, nsmul_eq_mul] at h
  rw [← six_mul_sum_Ico, form_twoRho_eq_sum (isFiniteType_typeA m), h]

end FurtherNotions.LensSeries

end
