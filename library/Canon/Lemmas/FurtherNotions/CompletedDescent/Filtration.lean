/-
The filtration of an algebra of series by the weights of the coefficients.
-/
import Canon.FieldTheory.WeissDescent.Completed

/-!
# Complete filtrations of algebras of series

The elements of a prefactorization algebra made of series are filtered by the weights of their
coefficients.  The filtration is complete when scalars, differential and products do not lower the
weight and series that are approached coefficient by coefficient by elements are elements.

* `FurtherNotions.PrefactorizationAlgebra.isCompleteFiltration_of_elements`.
-/

open TopologicalSpace

universe u v w

namespace FurtherNotions.PrefactorizationAlgebra

variable {R : Type*} [CommRing R] {X : Type w} [TopologicalSpace X] {α : Type u}
  {P : α → Type*} [∀ a, AddCommGroup (P a)] [Module R (∀ a, P a)]
  {F : PrefactorizationAlgebra.{v} R X} {e : ∀ U p, (F.obj U).X p →ₗ[R] ∀ a, P a}
  {S : Opens X → ℤ → Set (∀ a, P a)} {one : ∀ a, P a}
  {mul : (∀ a, P a) → (∀ a, P a) → ∀ a, P a} {d : (∀ a, P a) → ∀ a, P a} {wt : α → ℕ}

/-- **The filtration by weights is complete** when the operations do not lower the weight and the
elements are closed under coefficientwise limits. -/
theorem isCompleteFiltration_of_elements (hF : F.IsAlgebraOfElements e S one mul d)
    (hsmul : ∀ k (r : R) (x : ∀ a, P a), (∀ a, wt a < k → x a = 0) → ∀ a, wt a < k → (r • x) a = 0)
    (hd : ∀ U p, ∀ x ∈ S U p, ∀ k, (∀ a, wt a < k → x a = 0) → ∀ a, wt a < k → d x a = 0)
    (hmul : ∀ U V : Opens X, Disjoint U V → ∀ p q, ∀ x ∈ S U p, ∀ y ∈ S V q, ∀ j k,
      (∀ a, wt a < j → x a = 0) → (∀ a, wt a < k → y a = 0) → ∀ a, wt a < j + k → mul x y a = 0)
    (hlim : ∀ U p (x : ℕ → ∀ a, P a), (∀ k, x k ∈ S U p) →
      (∀ a k, wt a < k → x k a = x (wt a + 1) a) → (fun a => x (wt a + 1) a) ∈ S U p) :
    IsCompleteFiltration F fun k U p => {x | ∀ a, wt a < k → e U p x a = 0} where
  zero U p := Set.eq_univ_of_forall fun _ _ ha => absurd ha (Nat.not_lt_zero _)
  succ_subset k U p x hx a ha := hx a (ha.trans (Nat.lt_succ_self k))
  exists_submodule k U p := by
    refine ⟨{ carrier := {x | ∀ a, wt a < k → e U p x a = 0}
              add_mem' := fun {x y} hx hy a ha => ?_
              zero_mem' := fun a _ => by rw [map_zero]; rfl
              smul_mem' := fun r x hx a ha => ?_ }, rfl⟩
    · rw [map_add, Pi.add_apply, hx a ha, hy a ha, add_zero]
    · rw [map_smul]
      exact hsmul k r _ hx a ha
  d_mem k U p x hx a ha := by
    rw [hF.map_d]
    exact hd U p _ (hF.range_eq U p ▸ Set.mem_range_self x) k hx a ha
  mul_mem {U V W} hU hV h {p q r} hr j k x hx y hy a ha := by
    rw [hF.map_mul]
    exact hmul U V h p q _ (hF.range_eq U p ▸ Set.mem_range_self x) _
      (hF.range_eq V q ▸ Set.mem_range_self y) j k hx hy a ha
  eq_zero U p x hx := hF.injective U p (by
    rw [map_zero]
    exact funext fun a => hx (wt a + 1) a (Nat.lt_succ_self _))
  exists_limit U p x hx := by
    have hstep : ∀ a k, wt a < k → e U p (x k) a = e U p (x (wt a + 1)) a := fun a k hk => by
      induction k, Nat.succ_le_of_lt hk using Nat.le_induction with
      | base => rfl
      | succ k hk' ih =>
        have := hx k a hk'
        rw [map_sub, Pi.sub_apply, sub_eq_zero] at this
        exact this.trans (ih hk')
    obtain ⟨b, hb⟩ : (fun a => e U p (x (wt a + 1)) a) ∈ Set.range (e U p) := by
      rw [hF.range_eq]
      exact hlim U p (fun k => e U p (x k))
        (fun k => hF.range_eq U p ▸ Set.mem_range_self _) hstep
    refine ⟨b, fun k a ha => ?_⟩
    rw [map_sub, Pi.sub_apply, hb, sub_eq_zero]
    exact (hstep a k ha).symm

end FurtherNotions.PrefactorizationAlgebra
