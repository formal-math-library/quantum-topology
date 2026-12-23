import Canon.Lemmas.LieSuper.StateSum
import Canon.Jacobi.Operations

/-!
# Parity and graded symmetry of the tensor of a diagram

The state sum of a diagram for coefficients that respect the degrees vanishes at labels of the
legs whose degrees do not add up to zero, and exchanging two neighbouring legs exchanges the two
labels with the Koszul sign of their degrees. For a metrized Lie superalgebra the tensor of a
diagram is therefore even and symmetric in the graded sense under the permutations of its legs.

## Main results

* `Jacobi.Diagram.superStateSum_eq_zero_of_odd`, `LieSuperalgebraB.tensorCoeff_eq_zero_of_odd`:
  the tensor of a diagram is even.
* `Jacobi.Diagram.superStateSum_relabelLegs_swap`,
  `LieSuperalgebraB.tensorCoeff_relabelLegs_swap`: two neighbouring legs are exchanged.
-/

namespace Jacobi

namespace Diagram

open Function

section Parity

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {n m : ℕ}
  (p : ι → ZMod 2) (Ω : ι → ι → R) (F : ι → ι → ι → R)

omit [Fintype ι] in
/-- The weight of a labelling in which the two ends of an edge have labels of different degrees
is zero. -/
theorem edgeWeight_eq_zero_of_degree_ne {H : Type*} [Fintype H] {r : H → ℕ} (hr : Injective r)
    (π : Equiv.Perm H) (hπ : ∀ x, π (π x) = x) (hπ' : ∀ x, π x ≠ x)
    (hΩ0 : ∀ i j, p i ≠ p j → Ω i j = 0) (l : H → ι) {x : H} (hx : p (l (π x)) ≠ p (l x)) :
    edgeWeight p Ω r π l = 0 := by
  unfold edgeWeight
  have hz : (∏ x : H, if r x < r (π x) then Ω (l x) (l (π x)) else 1) = 0 := by
    rcases lt_or_gt_of_ne (fun e => hπ' x (hr e).symm) with h | h
    · exact Finset.prod_eq_zero (Finset.mem_univ x) (by rw [if_pos h, hΩ0 _ _ (Ne.symm hx)])
    · refine Finset.prod_eq_zero (Finset.mem_univ (π x)) ?_
      rw [hπ, if_pos h, hΩ0 _ _ hx]
  rw [hz, mul_zero]

/-- The sum of the degrees of matched points whose two ends have the same degree is zero. -/
theorem sum_degree_eq_zero {H : Type*} [Fintype H] (π : Equiv.Perm H) (hπ : ∀ x, π (π x) = x)
    (hπ' : ∀ x, π x ≠ x) (q : H → ZMod 2) (hq : ∀ x, q (π x) = q x) : ∑ x, q x = 0 := by
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  exact Finset.sum_involution (fun x _ => π x) (fun x _ => by rw [hq, h2])
    (fun x _ _ => hπ' x) (fun x _ => Finset.mem_univ _) (fun x _ => hπ x)

/-- **Parity.** The state sum of a diagram vanishes at labels of the legs whose degrees do not
add up to zero, for coefficients `Ω` and `F` that vanish unless the degrees of their indices add
up to zero. -/
theorem superStateSum_eq_zero_of_odd (hΩ0 : ∀ i j, p i ≠ p j → Ω i j = 0)
    (hF0 : ∀ i j k, p i + p j + p k ≠ 0 → F i j k = 0) (D : Diagram (Fin n) (Fin m))
    (a : Fin m → ι) (ha : ∑ l, p (a l) ≠ 0) : superStateSum p Ω F D a = 0 := by
  unfold superStateSum
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hq : ∀ x, p (Sum.elim s a (D.pair x)) = p (Sum.elim s a x)
  · by_cases hv : ∀ v, p (s (v, 0)) + p (s (v, 1)) + p (s (v, 2)) = 0
    · exfalso
      apply ha
      have h1 := sum_degree_eq_zero D.pair D.pair_pair D.pair_ne (fun x => p (Sum.elim s a x)) hq
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at h1
      simp only [Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_three, hv, Finset.sum_const_zero,
        zero_add] at h1
      exact h1
    · obtain ⟨v, hv⟩ := not_forall.mp hv
      rw [Finset.prod_eq_zero (Finset.mem_univ v) (hF0 _ _ _ hv), mul_zero]
  · obtain ⟨x, hx⟩ := not_forall.mp hq
    rw [edgeWeight_eq_zero_of_degree_ne p Ω (rank_injective n m) D.pair D.pair_pair D.pair_ne hΩ0
      _ hx, zero_mul]

/-- The exchange of two points of the right summand, extended by the identity. -/
theorem sumCongr_refl_swap {α β : Type*} [DecidableEq α] [DecidableEq β] (a b : β) :
    Equiv.sumCongr (Equiv.refl α) (Equiv.swap a b) = Equiv.swap (Sum.inr a) (Sum.inr b) := by
  ext x
  rcases x with x | x
  · simp [Equiv.swap_apply_def]
  · simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.swap_apply_def, Sum.inr.injEq]
    split_ifs <;> rfl

/-- **Graded symmetry.** Exchanging two neighbouring legs of a diagram exchanges the two labels
in the state sum, with the Koszul sign of their degrees. -/
theorem superStateSum_relabelLegs_swap (hΩ0 : ∀ i j, p i ≠ p j → Ω i j = 0)
    (hΩ : ∀ i j, Ω j i = ksgn R (p i) (p j) * Ω i j) (D : Diagram (Fin n) (Fin m))
    {i j : Fin m} (hij : (j : ℕ) = i + 1) (a : Fin m → ι) :
    superStateSum p Ω F (D.relabelLegs (Equiv.swap i j)) a =
      ksgn R (p (a i)) (p (a j)) * superStateSum p Ω F D (a ∘ Equiv.swap i j) := by
  unfold superStateSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : (Sum.elim s a) ∘ legEquiv (Fin n) (Equiv.swap i j) =
      Sum.elim s (a ∘ Equiv.swap i j) := by
    funext x
    rcases x with x | x <;> rfl
  have h2 : legEquiv (Fin n) (Equiv.swap i j) = Equiv.swap (Sum.inr i) (Sum.inr j) :=
    sumCongr_refl_swap i j
  rw [relabelLegs, edgeWeight_map, h1, h2,
    edgeWeight_swap_adjacent (rank_injective n m) D.pair D.pair_pair D.pair_ne p Ω hΩ0 hΩ _
      (by simp only [rank]; omega)]
  simp only [Sum.elim_inr, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [ksgn_comm]
  ring

end Parity

end Diagram

end Jacobi

namespace LieSuperalgebraB

open Jacobi Jacobi.Diagram

variable {R : Type*} [CommRing R] {L : Type*} [AddCommGroup L] [Module R L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {g : LieSuperalgebraB R L} {B : LinearMap.BilinForm R L}

/-- **Parity.** The tensor of a diagram is even: its coefficient at basis vectors whose degrees do
not add up to zero vanishes. -/
theorem tensorCoeff_eq_zero_of_odd (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    (hG : IsUnit (LinearMap.BilinForm.toMatrix b.basis B).det) {n m : ℕ}
    (D : Diagram (Fin n) (Fin m)) (a : Fin m → ι) (ha : ∑ l, b.degree (a l) ≠ 0) :
    g.tensorCoeff B b D a = 0 :=
  superStateSum_eq_zero_of_odd b.degree _ _
    (fun _ _ hij => casimirMatrix_eq_zero h b.mem_part hG hij)
    (fun _ _ _ hijk => structure_eq_zero h b.mem_part hijk) D a ha

/-- **Graded symmetry.** Exchanging two neighbouring legs of a diagram exchanges the two factors
of its tensor, with the sign `-1` when both are odd. -/
theorem tensorCoeff_relabelLegs_swap (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    (hG : IsUnit (LinearMap.BilinForm.toMatrix b.basis B).det) {n m : ℕ}
    (D : Diagram (Fin n) (Fin m)) {i j : Fin m} (hij : (j : ℕ) = i + 1) (a : Fin m → ι) :
    g.tensorCoeff B b (D.relabelLegs (Equiv.swap i j)) a =
      ksgn R (b.degree (a i)) (b.degree (a j)) * g.tensorCoeff B b D (a ∘ Equiv.swap i j) :=
  superStateSum_relabelLegs_swap b.degree _ _
    (fun _ _ hij => casimirMatrix_eq_zero h b.mem_part hG hij)
    (fun i j => casimirMatrix_symm h b.mem_part hG i j) D hij a

end LieSuperalgebraB
