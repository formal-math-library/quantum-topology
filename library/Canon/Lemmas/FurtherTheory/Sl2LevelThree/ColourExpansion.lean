/-
The state sum of a closed braid is linear in the colour of every component.
-/
import Canon.Lemmas.QuantumInvariant.SlotWeight
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix

/-!
# The linear expansion of the state sum

The state sum of a closed braid whose components carry combinations of colours is the
combination of the state sums with one colour on each component
(`FurtherTheory.Sl2LevelThree.braidValue_eq_sum_colours`).
-/

namespace FurtherTheory.Sl2LevelThree

open QuantumGroup QuantumInvariant QuantumInvariant.IsLinkValue

variable {I : Type*} [Fintype I] [DecidableEq I] {K : Type*} [Field K] {C : CartanDatum I}
  {s : Kˣ} {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- Every component has a first slot, and a product over the first slots is the product over the
components read at their first slots. -/
theorem exists_firstSlot (w : List (Fin (n - 1) × Bool)) :
    ∃ σ : ReshetikhinTuraev.Component w → Fin n,
      ∀ F : ReshetikhinTuraev.Component w → Fin n → K,
        (∏ j : Fin n,
          if ∀ i : Fin j.val, ReshetikhinTuraev.Component.mk w (Fin.castLE j.isLt.le i) ≠
              ReshetikhinTuraev.Component.mk w j then
            F (ReshetikhinTuraev.Component.mk w j) j
          else 1) = ∏ k, F k (σ k) := by
  classical
  have hex : ∀ k, ∃ j : Fin n, ReshetikhinTuraev.Component.mk w j = k ∧
      ∀ i, ReshetikhinTuraev.Component.mk w i = k → j ≤ i := fun k => by
    obtain ⟨j, hj⟩ := ReshetikhinTuraev.Component.mk_surjective w k
    obtain ⟨i, hi, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin n))
      {i | ReshetikhinTuraev.Component.mk w i = k} ⟨j, hj⟩
    exact ⟨i, hi, fun i' hi' => le_of_not_gt (hmin i' hi')⟩
  choose σ hmem hmin using hex
  have hle : ∀ j, σ (ReshetikhinTuraev.Component.mk w j) ≤ j := fun j => hmin _ j rfl
  refine ⟨σ, fun F => Eq.trans ?_ (prod_first_slot w fun k => F k (σ k))⟩
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs with hj
  · have heq : σ (ReshetikhinTuraev.Component.mk w j) = j := by
      refine le_antisymm (hle j) ?_
      by_contra hlt
      exact hj ⟨_, lt_of_not_ge hlt⟩ (hmem (ReshetikhinTuraev.Component.mk w j))
    rw [heq]
  · rfl

/-- **The state sum is linear in every colour.**  It is the sum over the choices of one colour
for every component, from a finite set that contains the colours of the basis, of the products
of the coefficients times the state sums of these choices. -/
theorem braidValue_eq_sum_colours
    (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K) {col : ι → I → ℤ}
    (B : Finset (I → ℤ)) (hB : ∀ a, col a ∈ B) (c : Matrix (ι × ι) (ι × ι) K)
    (w : List (Fin (n - 1) × Bool)) (ω : ReshetikhinTuraev.Component w → (I → ℤ) → K) :
    braidValue C s ρ col c w ω =
      ∑ μ : ReshetikhinTuraev.Component w → B, (∏ k, ω k (μ k)) *
        braidValue C s ρ col c w fun k ν => if (μ k : I → ℤ) = ν then 1 else 0 := by
  classical
  obtain ⟨σ, hσ⟩ := exists_firstSlot (K := K) w
  unfold braidValue
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  simp only [hσ fun k j => ω k (col (f j)),
    fun μ : ReshetikhinTuraev.Component w → B =>
      hσ fun k j => if (μ k : I → ℤ) = col (f j) then (1 : K) else 0,
    ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun k (b : B) => ω k b * if (b : I → ℤ) = col (f (σ k)) then 1 else 0]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single ⟨col (f (σ k)), hB _⟩
    (fun b _ hb => by rw [if_neg fun h => hb (Subtype.ext h), mul_zero])
    (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, mul_one]

end FurtherTheory.Sl2LevelThree
