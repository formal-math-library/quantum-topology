/-
The algebras of Birman, Wenzl and Murakami are finitely generated modules.
-/
import Mathlib.RingTheory.Finiteness.Subalgebra
import Canon.Lemmas.KazhdanWenzl.BCD.TowerGenerated

/-!
# Finiteness of the algebras of Birman, Wenzl and Murakami

* `FurtherTheory.AssociatedFusion.finite_bwmAlgebra`
-/

namespace FurtherTheory.AssociatedFusion

open BWMAlgebra

/-- The Birman–Wenzl–Murakami algebras are finitely generated modules. -/
theorem finite_bwmAlgebra {R : Type*} [CommRing R] (lam : Rˣ) (δ z : R) (n : ℕ) :
    Module.Finite R (BWMAlgebra R lam δ z n) := by
  induction n with
  | zero =>
    exact Module.Finite.of_surjective (Algebra.linearMap R (BWMAlgebra R lam δ z 0))
      (algebraMap_surjective_of_le_one lam δ z (Nat.zero_le 1))
  | succ m ih =>
    rcases m with _ | k
    · exact Module.Finite.of_surjective (Algebra.linearMap R (BWMAlgebra R lam δ z (0 + 1)))
        (algebraMap_surjective_of_le_one lam δ z le_rfl)
    · let F := LinearMap.range (incl lam δ z (Nat.le_succ (k + 1))).toLinearMap
      have hF : F.FG := by
        have h := (Module.Finite.fg_top (R := R) (M := BWMAlgebra R lam δ z (k + 1))).map
          (incl lam δ z (Nat.le_succ (k + 1))).toLinearMap
        rwa [Submodule.map_top] at h
      refine ⟨?_⟩
      have htop : F * Submodule.span R {1, gLast lam δ z k, eLast lam δ z k} * F = ⊤ := by
        refine eq_top_iff.2 fun x _ => ?_
        have hone : (1 : BWMAlgebra R lam δ z (k + 2)) ∈
            ({1, gLast lam δ z k, eLast lam δ z k} : Set _) := Or.inl rfl
        have hm : ∀ u v c, (c = 1 ∨ c = gLast lam δ z k ∨ c = eLast lam δ z k) →
            incl lam δ z (Nat.le_succ (k + 1)) u * c * incl lam δ z (Nat.le_succ (k + 1)) v ∈
              F * Submodule.span R {1, gLast lam δ z k, eLast lam δ z k} * F := fun u v c hc =>
          Submodule.mul_mem_mul
            (Submodule.mul_mem_mul ⟨u, rfl⟩ (Submodule.subset_span hc)) ⟨v, rfl⟩
        induction x using induction_last with
        | hone u v =>
          rw [← mul_one (incl lam δ z _ u)]
          exact hm u v 1 (Or.inl rfl)
        | hg u v => exact hm u v _ (Or.inr (Or.inl rfl))
        | he u v => exact hm u v _ (Or.inr (Or.inr rfl))
        | hadd x y hx hy => exact add_mem (hx trivial) (hy trivial)
        | hsmul c x hx => exact Submodule.smul_mem _ c (hx trivial)
      rw [← htop]
      exact (hF.mul (Submodule.fg_span (Set.toFinite _))).mul hF

end FurtherTheory.AssociatedFusion
