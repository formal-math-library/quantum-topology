/-
Contracting multilinear forms along dual bases.
-/
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Contracting forms along dual systems

Finitely many tetrahedra carry multilinear forms in the vectors at their four sides, the sides
are matched in faces and every face pairs the spaces of its two sides. A dual system gives
spanning families on both sides of each face that are dual for the pairing, their indices numbers
below the dimension. The contracted product of the forms does not depend on the dual system and
is carried by linear maps that respect forms and pairings.

## Main definitions

* `SpineCalculus.IsDualSystem`: dual spanning families at all faces.
* `SpineCalculus.contract`: the contracted product.

## Main results

* `SpineCalculus.IsDualSystem.contract_eq`: independence of the dual system.
* `SpineCalculus.IsDualSystem.contract_map`: naturality.
-/

open scoped Classical

namespace SpineCalculus

universe u v w

variable {k : Type w} [Field k] {Tet : Type u} {Face : Type v} [Fintype Tet] [Fintype Face]
  (side : Face × Bool ≃ Tet × Fin 4) {V : Tet → Fin 4 → Type*}
  [∀ t a, AddCommGroup (V t a)] [∀ t a, Module k (V t a)]
  (β : ∀ f, V (side (f, false)).1 (side (f, false)).2 →ₗ[k]
    V (side (f, true)).1 (side (f, true)).2 →ₗ[k] k)

/-- The families `vec t a` of the first `n` numbers span the space of every side and are dual for
the pairing of every face. -/
structure IsDualSystem (n : Face → ℕ) (vec : ∀ t a, ℕ → V t a) : Prop where
  /-- The families at the two sides of a face are dual. -/
  dual : ∀ f, ∀ i < n f, ∀ j < n f,
    β f (vec _ _ i) (vec _ _ j) = if i = j then 1 else 0
  /-- They span. -/
  span : ∀ t a (v : V t a), ∃ c : ℕ → k,
    v = ∑ i ∈ Finset.range (n (side.symm (t, a)).1), c i • vec t a i

variable (Ψ : ∀ t, MultilinearMap k (V t) k)

/-- The forms evaluated on the families, the two sides of a face getting one index, summed over
the indices. -/
noncomputable def contract (n : Face → ℕ) (vec : ∀ t a, ℕ → V t a) : k :=
  ∑ r ∈ Fintype.piFinset fun f => Finset.range (n f),
    ∏ t, Ψ t fun a => vec t a (r (side.symm (t, a)).1)

variable {side β} {n n' : Face → ℕ} {vec vec' : ∀ t a, ℕ → V t a}

/-- Two dual systems give the same contraction. -/
theorem IsDualSystem.contract_eq (h : IsDualSystem side β n vec)
    (h' : IsDualSystem side β n' vec') : contract side Ψ n' vec' = contract side Ψ n vec := by
  choose M hM using fun t a i => h.span t a (vec' t a i)
  let MM : Tet × Fin 4 → ℕ → ℕ → k := fun x => M x.1 x.2
  have hsym : ∀ x, (side.symm ((side x).1, (side x).2)).1 = x.1 := fun x => by simp
  have hδ : ∀ f, ∀ a < n f, ∀ b < n f,
      ∑ i ∈ Finset.range (n' f), MM (side (f, false)) i a * MM (side (f, true)) i b =
        if a = b then 1 else 0 := by
    intro f b hb a ha
    have hP : ∀ i, β f (vec' _ _ i) (vec _ _ b) = MM (side (f, false)) i b := fun i => by
      rw [hM _ _ i, map_sum, LinearMap.sum_apply, hsym, Finset.sum_eq_single b]
      · simp [h.dual f b hb b hb, MM]
      · intro j hj hjb
        simp [h.dual f j (Finset.mem_range.1 hj) b hb, hjb]
      · simp [hb]
    have hQ : ∀ i, β f (vec _ _ a) (vec' _ _ i) = MM (side (f, true)) i a := fun i => by
      rw [hM _ _ i, map_sum, hsym, Finset.sum_eq_single a]
      · simp [h.dual f a ha a ha, MM]
      · intro j hj hja
        simp [h.dual f a ha j (Finset.mem_range.1 hj), Ne.symm hja]
      · simp [ha]
    obtain ⟨c, hc⟩ := h'.span _ _ (vec (side (f, false)).1 (side (f, false)).2 a)
    rw [hsym] at hc
    have hc' : ∀ i < n' f, c i = MM (side (f, true)) i a := fun i hi => by
      rw [← hQ i, hc, map_sum, LinearMap.sum_apply, Finset.sum_eq_single i]
      · simp [h'.dual f i hi i hi]
      · intro j hj hji
        simp [h'.dual f j (Finset.mem_range.1 hj) i hi, hji]
      · simp [hi]
    rw [if_congr (eq_comm (a := b) (b := a)) rfl rfl, ← h.dual f a ha b hb]
    conv_rhs => rw [hc, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_smul, LinearMap.smul_apply, hP, hc' i (Finset.mem_range.1 hi), smul_eq_mul]
    ring
  calc contract side Ψ n' vec'
      = ∑ r ∈ Fintype.piFinset fun f => Finset.range (n' f),
          ∑ q ∈ Fintype.piFinset fun t => Fintype.piFinset fun a =>
              Finset.range (n (side.symm (t, a)).1),
            (∏ t, ∏ a, M t a (r (side.symm (t, a)).1) (q t a)) *
              ∏ t, Ψ t fun a => vec t a (q t a) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        conv_lhs =>
          enter [2, t]
          rw [show (fun a => vec' t a (r (side.symm (t, a)).1)) = fun a =>
            ∑ j ∈ Finset.range (n (side.symm (t, a)).1),
              M t a (r (side.symm (t, a)).1) j • vec t a j from funext fun a => hM _ _ _,
            MultilinearMap.map_sum_finset]
        rw [Finset.prod_univ_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun t _ => by rw [MultilinearMap.map_smul_univ, smul_eq_mul]
    _ = ∑ q ∈ Fintype.piFinset fun t => Fintype.piFinset fun a =>
          Finset.range (n (side.symm (t, a)).1),
        (∏ f, if (fun x : Tet × Fin 4 => q x.1 x.2) (side (f, false)) =
            (fun x : Tet × Fin 4 => q x.1 x.2) (side (f, true)) then (1 : k) else 0) *
          ∏ t, Ψ t fun a => vec t a (q t a) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [← Finset.sum_mul]
        congr 1
        have hq' : ∀ x : Tet × Fin 4, q x.1 x.2 < n (side.symm x).1 := fun x =>
          Finset.mem_range.1 (Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 hq x.1) x.2)
        have hprod : ∀ r : Face → ℕ, ∏ t, ∏ a, M t a (r (side.symm (t, a)).1) (q t a) =
            ∏ f, MM (side (f, false)) (r f) (q (side (f, false)).1 (side (f, false)).2) *
              MM (side (f, true)) (r f) (q (side (f, true)).1 (side (f, true)).2) := fun r => by
          rw [← Fintype.prod_prod_type', ← Equiv.prod_comp side, Fintype.prod_prod_type]
          exact Finset.prod_congr rfl fun f _ => by simp [MM, mul_comm]
        simp only [hprod]
        rw [← Finset.prod_univ_sum (fun f => Finset.range (n' f))
          fun f i => MM (side (f, false)) i (q (side (f, false)).1 (side (f, false)).2) *
            MM (side (f, true)) i (q (side (f, true)).1 (side (f, true)).2)]
        refine Finset.prod_congr rfl fun f _ => ?_
        exact hδ f _ (by simpa using hq' (side (f, false))) _ (by simpa using hq' (side (f, true)))
    _ = contract side Ψ n vec := by
        simp only [Fintype.prod_boole, boole_mul, ← Finset.sum_filter, contract]
        refine Finset.sum_nbij' (fun q f => q (side (f, false)).1 (side (f, false)).2)
          (fun r t a => r (side.symm (t, a)).1) ?_ ?_ ?_ ?_ ?_
        · intro q hq
          simp only [Finset.mem_filter, Fintype.mem_piFinset] at hq ⊢
          intro f
          simpa using hq.1 (side (f, false)).1 (side (f, false)).2
        · intro r hr
          simp only [Finset.mem_filter, Fintype.mem_piFinset] at hr ⊢
          exact ⟨fun t a => hr _, fun f => by simp⟩
        · intro q hq
          simp only [Finset.mem_filter] at hq
          funext t a
          obtain ⟨⟨f, b⟩, hx⟩ := side.surjective (t, a)
          simp only [← hx, Equiv.symm_apply_apply]
          have hf := hq.2 f
          have ht : (side (f, b)).1 = t := congrArg Prod.fst hx
          have ha : (side (f, b)).2 = a := congrArg Prod.snd hx
          subst ht ha
          cases b
          · rfl
          · exact hf
        · intro r _
          funext f
          simp
        · intro q hq
          simp only [Finset.mem_filter] at hq
          refine Finset.prod_congr rfl fun t _ => ?_
          congr 1
          funext a
          obtain ⟨⟨f, b⟩, hx⟩ := side.surjective (t, a)
          have hf := hq.2 f
          have ht : (side (f, b)).1 = t := congrArg Prod.fst hx
          have ha : (side (f, b)).2 = a := congrArg Prod.snd hx
          subst ht ha
          simp only [Prod.mk.eta, Equiv.symm_apply_apply]
          cases b
          · rfl
          · rw [hf]

variable {V' : Tet → Fin 4 → Type*} [∀ t a, AddCommGroup (V' t a)] [∀ t a, Module k (V' t a)]
  {β' : ∀ f, V' (side (f, false)).1 (side (f, false)).2 →ₗ[k]
    V' (side (f, true)).1 (side (f, true)).2 →ₗ[k] k}

/-- Linear surjections that respect forms and pairings carry one contraction onto the other. -/
theorem IsDualSystem.contract_map (h : IsDualSystem side β n vec)
    {Ψ' : ∀ t, MultilinearMap k (V' t) k} {vec'' : ∀ t a, ℕ → V' t a}
    (h' : IsDualSystem side β' n' vec'')
    (Θ : ∀ t a, V t a →ₗ[k] V' t a) (hΘ : ∀ t a, Function.Surjective (Θ t a))
    (hβ : ∀ f v w, β' f (Θ _ _ v) (Θ _ _ w) = β f v w)
    (hΨ : ∀ t v, Ψ' t (fun a => Θ t a (v a)) = Ψ t v) :
    contract side Ψ' n' vec'' = contract side Ψ n vec := by
  have himage : IsDualSystem side β' n fun t a i => Θ t a (vec t a i) := by
    refine ⟨fun f i hi j hj => (hβ f _ _).trans (h.dual f i hi j hj), fun t a v => ?_⟩
    obtain ⟨w, rfl⟩ := hΘ t a v
    obtain ⟨c, hc⟩ := h.span t a w
    refine ⟨c, (congrArg (Θ t a) hc).trans ?_⟩
    simp
  rw [himage.contract_eq Ψ' h']
  simp only [contract, hΨ]

end SpineCalculus
