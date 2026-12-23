/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cone.Weight
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Sums over cones and multilinear functions

Two triangles of a cone meet in every edge of the first kind.  If a function of the new labels and
states is multilinear in vectors at these edges, the sums over their labels and over the states of
the triangles can be taken in each vector.

## Main results

* `FurtherTheorems.GraphHQFT.coneSum_multilinear`
-/

open CategoryTheory MonoidalCategory TensorCat HQFT.StateSum

universe w w' v₁ u₁

noncomputable section

section Multilinear

variable {k : Type*} [CommSemiring k] {α : Type*} [Fintype α] [DecidableEq α] {M : α → Type*}
  [∀ a, AddCommMonoid (M a)] [∀ a, Module k (M a)]

/-- **A multilinear function of sums with coefficients.** -/
theorem MultilinearMap.sum_piFinset_smul (Θ : MultilinearMap k M k) {J : α → Type*}
    (T : ∀ a, Finset (J a)) (c : ∀ a, J a → k) (z : ∀ a, J a → M a) :
    ∑ μ ∈ Fintype.piFinset T, (∏ a, c a (μ a)) * Θ (fun a => z a (μ a)) =
      Θ fun a => ∑ j ∈ T a, c a j • z a j := by
  rw [Θ.map_sum_finset]
  exact Finset.sum_congr rfl fun μ _ => (Θ.map_smul_univ _ _).symm

/-- A sum over families indexed by pairs with a Boolean. -/
theorem Fintype.sum_piFinset_prod_bool {N A : Type*} [AddCommMonoid A] (T : α × Bool → Finset N)
    (f : (α × Bool → N) → A) : ∑ r ∈ Fintype.piFinset T, f r =
      ∑ q ∈ Fintype.piFinset fun a => T (a, true) ×ˢ T (a, false),
        f fun i => bif i.2 then (q i.1).1 else (q i.1).2 := by
  refine Finset.sum_nbij' (fun r a => (r (a, true), r (a, false)))
    (fun q i => bif i.2 then (q i.1).1 else (q i.1).2) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Fintype.mem_piFinset] at hr ⊢
    exact fun a => Finset.mem_product.2 ⟨hr _, hr _⟩
  · intro q hq
    simp only [Fintype.mem_piFinset, Finset.mem_product] at hq ⊢
    rintro ⟨a, _ | _⟩
    exacts [(hq a).2, (hq a).1]
  · intro r _
    funext ⟨a, o⟩
    cases o <;> rfl
  · intro q _
    rfl
  · intro r _
    refine congrArg f (funext fun ⟨a, o⟩ => ?_)
    cases o <;> rfl

/-- **A multilinear function of the sums at edges where two triangles meet**, over the labels of the
edges and the states of the triangles there. -/
theorem MultilinearMap.sum_pairs (Θ : MultilinearMap k M k) {J : Type*} (T : α → Finset J)
    (w : J → k) (S : α → J → Finset ℕ) (N : α × Bool → J → Finset ℕ)
    (W : α × Bool → J → ℕ → ℕ → k) (z : ∀ a, J → ℕ → ℕ → M a) :
    Θ (fun a => ∑ j ∈ T a, w j • ∑ t ∈ S a j, ∑ p ∈ N (a, true) j, ∑ q ∈ N (a, false) j,
        (W (a, true) j t p * W (a, false) j t q) • z a j p q) =
      ∑ μ ∈ Fintype.piFinset T, (∏ a, w (μ a)) * ∑ t ∈ Fintype.piFinset fun a => S a (μ a),
        ∑ r ∈ Fintype.piFinset fun i => N i (μ i.1),
          Θ (fun a => z a (μ a) (r (a, true)) (r (a, false))) * ∏ i, W i (μ i.1) (t i.1) (r i) := by
  rw [← Θ.sum_piFinset_smul]
  refine Finset.sum_congr rfl fun μ _ => congrArg _ ?_
  rw [Θ.map_sum_finset]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [← Finset.sum_product']
  rw [← Θ.sum_piFinset_smul, Fintype.sum_piFinset_prod_bool]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [mul_comm, Fintype.prod_prod_type]
  simp

end Multilinear

namespace FurtherTheorems.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ) {α β : Type} [Fintype α] [Fintype β] {M : (β → R.Label) → α → Type*}
  [∀ ν a, AddCommMonoid (M ν a)] [∀ ν a, Module k (M ν a)]

/-- The sum over a cone is additive in the function. -/
theorem coneSum_sum {I : Type*} {ι : Type} [Fintype ι] (l : Fin 3) (after : Bool) (sign : ι → Bool)
    (fst : ι → α) (snd : ι → β) (g : G) (y : ι → R.Label) (x₀ : α → R.Label) (x₁ : β → R.Label)
    (s : ι → ℕ) (T : Finset I) (F : I → (α → R.Label) → (β → R.Label) → (ι → ℕ) → k) :
    coneSum R l after sign fst snd g y x₀ x₁ s (fun μ ν r => ∑ m ∈ T, F m μ ν r) =
      ∑ m ∈ T, coneSum R l after sign fst snd g y x₀ x₁ s (F m) := by
  induction T using Finset.cons_induction with
  | empty => simp [coneSum]
  | cons m T hm ih =>
    simp only [Finset.sum_cons]
    rw [← ih]
    simp only [coneSum, add_mul, Finset.sum_add_distrib, mul_add]

open scoped Classical in
/-- **The sum over a cone of a multilinear function** of vectors at the edges of the first kind,
where two triangles of different signs meet. -/
theorem coneSum_multilinear (l : Fin 3) (after : Bool) (snd : α × Bool → β) (g : G)
    (y : α × Bool → R.Label) (x₀ : α → R.Label) (x₁ : β → R.Label) (s : α × Bool → ℕ)
    (Θ : ∀ ν, MultilinearMap k (M ν) k) (z : ∀ ν a, R.Label → ℕ → ℕ → M ν a) :
    coneSum R l after Prod.snd Prod.fst snd g y x₀ x₁ s (fun μ ν r =>
        Θ ν fun a => z ν a (μ a) (r (a, true)) (r (a, false))) =
      (PivotalCategoryB.categoryDim k (R.S 1))⁻¹ * ∑ e ∈ R.labelsOfDegree g, R.weight e *
        ∑ ν ∈ Fintype.piFinset fun b =>
          R.labelsOfDegree (spokeDegree (isLower l).2 after e.1 (x₁ b).1), (∏ b, R.weight (ν b)) *
        ∑ u ∈ Fintype.piFinset fun b =>
          Finset.range (spokeRank R (isLower l).2 after e (x₁ b) (ν b)),
        Θ ν fun a => ∑ j ∈ R.labelsOfDegree (spokeDegree (isLower l).1 after e.1 (x₀ a).1),
          R.weight j • ∑ t ∈ Finset.range (spokeRank R (isLower l).1 after e (x₀ a) j),
          ∑ p ∈ Finset.range (cornerRank R l (y (a, true)) j (ν (snd (a, true)))),
          ∑ q ∈ Finset.range (cornerRank R l (y (a, false)) j (ν (snd (a, false)))),
            (coneWeight R.gp l after e (y (a, true)) (x₀ a) (x₁ (snd (a, true))) j
              (ν (snd (a, true))) t (u (snd (a, true))) (s (a, true)) p *
            coneWeight R.gn l after e (y (a, false)) (x₀ a) (x₁ (snd (a, false))) j
              (ν (snd (a, false))) t (u (snd (a, false))) (s (a, false)) q) • z ν a j p q := by
  unfold coneSum
  refine congrArg _ (Finset.sum_congr rfl fun e _ => congrArg _ ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have key := fun u : β → ℕ => (Θ ν).sum_pairs
    (fun a => R.labelsOfDegree (spokeDegree (isLower l).1 after e.1 (x₀ a).1)) R.weight
    (fun a j => Finset.range (spokeRank R (isLower l).1 after e (x₀ a) j))
    (fun i j => Finset.range (cornerRank R l (y i) j (ν (snd i))))
    (fun i j t => coneWeight (if i.2 then R.gp else R.gn) l after e (y i) (x₀ i.1) (x₁ (snd i)) j
      (ν (snd i)) t (u (snd i)) (s i)) (z ν)
  simp only [if_true, Bool.false_eq_true, if_false] at key
  simp only [key, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun μ _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun μ _ =>
    Finset.sum_congr rfl fun t _ => Finset.sum_congr (by congr!) fun r _ => ?_
  ring

open scoped Classical in
/-- **The sum over a cone of a multilinear function** of vectors at the edges of the second kind,
where two triangles of different signs meet. -/
theorem coneSum_multilinear_snd {M : (α → R.Label) → β → Type*} [∀ μ b, AddCommMonoid (M μ b)]
    [∀ μ b, Module k (M μ b)] (l : Fin 3) (after : Bool) (fst : β × Bool → α) (g : G)
    (y : β × Bool → R.Label) (x₀ : α → R.Label) (x₁ : β → R.Label) (s : β × Bool → ℕ)
    (Θ : ∀ μ, MultilinearMap k (M μ) k) (z : ∀ μ b, R.Label → ℕ → ℕ → M μ b) :
    coneSum R l after (fun i => !i.2) fst Prod.fst g y x₀ x₁ s (fun μ ν r =>
        Θ μ fun b => z μ b (ν b) (r (b, true)) (r (b, false))) =
      (PivotalCategoryB.categoryDim k (R.S 1))⁻¹ * ∑ e ∈ R.labelsOfDegree g, R.weight e *
        ∑ μ ∈ Fintype.piFinset fun a =>
          R.labelsOfDegree (spokeDegree (isLower l).1 after e.1 (x₀ a).1), (∏ a, R.weight (μ a)) *
        ∑ t ∈ Fintype.piFinset fun a =>
          Finset.range (spokeRank R (isLower l).1 after e (x₀ a) (μ a)),
        Θ μ fun b => ∑ j ∈ R.labelsOfDegree (spokeDegree (isLower l).2 after e.1 (x₁ b).1),
          R.weight j • ∑ u ∈ Finset.range (spokeRank R (isLower l).2 after e (x₁ b) j),
          ∑ p ∈ Finset.range (cornerRank R l (y (b, true)) (μ (fst (b, true))) j),
          ∑ q ∈ Finset.range (cornerRank R l (y (b, false)) (μ (fst (b, false))) j),
            (coneWeight R.gn l after e (y (b, true)) (x₀ (fst (b, true))) (x₁ b)
              (μ (fst (b, true))) j (t (fst (b, true))) u (s (b, true)) p *
            coneWeight R.gp l after e (y (b, false)) (x₀ (fst (b, false))) (x₁ b)
              (μ (fst (b, false))) j (t (fst (b, false))) u (s (b, false)) q) • z μ b j p q := by
  unfold coneSum
  refine congrArg _ (Finset.sum_congr rfl fun e _ => congrArg _ ?_)
  refine Finset.sum_congr rfl fun μ _ => ?_
  have key := fun t : α → ℕ => (Θ μ).sum_pairs
    (fun b => R.labelsOfDegree (spokeDegree (isLower l).2 after e.1 (x₁ b).1)) R.weight
    (fun b j => Finset.range (spokeRank R (isLower l).2 after e (x₁ b) j))
    (fun i j => Finset.range (cornerRank R l (y i) (μ (fst i)) j))
    (fun i j u => coneWeight (if i.2 then R.gn else R.gp) l after e (y i) (x₀ (fst i)) (x₁ i.1)
      (μ (fst i)) j (t (fst i)) u (s i)) (z μ)
  simp only [if_true, Bool.false_eq_true, if_false] at key
  simp only [key, Finset.mul_sum]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun ν _ =>
    Finset.sum_congr rfl fun u _ => Finset.sum_congr (by congr!) fun r _ => ?_)
  rw [mul_assoc]
  refine congrArg _ (congrArg _ (congrArg _ (Finset.prod_congr rfl fun i _ => ?_)))
  rcases i with ⟨b, _ | _⟩ <;> simp

end FurtherTheorems.GraphHQFT

end
