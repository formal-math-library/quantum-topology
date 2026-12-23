import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms

/-!
# Induction on finite simplicial sets

A property of simplicial sets that holds of the standard simplices and is inherited by finite
coproducts and by pushouts along monomorphisms holds of every finite simplicial set. This is the
induction on simplices by which mapping stacks out of finite simplicial sets are iterated fibre
products.
-/

universe u

open CategoryTheory Limits Simplicial

namespace SSet

open relativeCellComplexOfMono

/-- A property of simplicial sets stable under isomorphisms that holds of the standard simplices
and is inherited by finite coproducts of finite simplicial sets and by pushouts of finite
simplicial sets along monomorphisms holds of every finite simplicial set. -/
theorem finite_induction {P : ObjectProperty SSet.{u}} [P.IsClosedUnderIsomorphisms]
    (simplex : ∀ n : ℕ, P Δ[n])
    (coproduct : ∀ (J : Type u) [Finite J] (X : J → SSet.{u}), (∀ j, (X j).Finite) →
      (∀ j, P (X j)) → P (∐ X))
    (pushout : ∀ {A B C D : SSet.{u}} {f : A ⟶ B} {g : A ⟶ C} {f' : C ⟶ D} {g' : B ⟶ D},
      IsPushout f g g' f' → Mono g → A.Finite → B.Finite → C.Finite →
        P A → P B → P C → P D)
    (X : SSet.{u}) [X.Finite] : P X := by
  obtain ⟨d, hd⟩ : ∃ d, X.HasDimensionLT d := X.hasDimensionLT_of_finite
  induction d using Nat.strong_induction_on generalizing X with | _ d ih => ?_
  let i := (⊥ : X.Subcomplex).ι
  have key : ∀ k ≤ d, P (skeletonOfMono i k : SSet) := by
    intro k hk
    induction k with
    | zero =>
      have h0 : skeletonOfMono i 0 = ⊥ := by simp [i]
      rw [h0]
      have hI : IsInitial (∐ fun j : PEmpty.{u + 1} => j.elim : SSet.{u}) :=
        IsInitial.ofUniqueHom (fun W => Sigma.desc fun j => j.elim)
          fun W f => Sigma.hom_ext _ _ fun j => j.elim
      exact P.prop_of_iso (hI.uniqueUpToIso Subcomplex.isInitialBot)
        (coproduct PEmpty (fun j => j.elim) (fun j => j.elim) fun j => j.elim)
    | succ k ihk =>
      have : Finite (Cell i k) := Finite.of_injective
        (fun c => (⟨c.simplex, c.nonDegenerate⟩ : X.nonDegenerate k))
        fun c c' h => Cell.ext (Subtype.ext_iff.1 h)
      have hb : ∀ _ : Cell i k, P (∂Δ[k] : SSet.{u}) := fun _ => ih k (by lia) _ inferInstance
      have hmono : Mono (l i k) := inferInstance
      exact pushout (isPushout i k) hmono inferInstance inferInstance inferInstance
        (coproduct _ _ (fun _ => inferInstance) hb) (ihk (by lia))
        (coproduct _ _ (fun _ => inferInstance) fun _ => simplex k)
  have htop : skeletonOfMono i d = ⊤ := top_le_iff.1 <| by
    rw [Subcomplex.le_iff_contains_nonDegenerate]
    intro n x _
    exact (skeleton_le_skeletonOfMono i d) _ (X.mem_skeleton x.1 (X.dim_lt_of_nonDegenerate x d))
  exact P.prop_of_iso ((eqToIso (by rw [htop])) ≪≫ Subcomplex.topIso X) (key d le_rfl)

end SSet
