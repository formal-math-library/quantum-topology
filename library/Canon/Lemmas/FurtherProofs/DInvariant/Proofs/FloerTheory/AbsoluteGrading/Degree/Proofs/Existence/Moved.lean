import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FiniteTypeFoundations.MoritaCore.Homology
import Canon.Lemmas.Topology.Bruschlinsky
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# The moved classes of marked circles

A space `X` has a marking of its fundamental group by a free group and maps to `S`; the circles
`e j` of `S` are the images of representatives of the generators run backwards.  A map of `S` that
comes from a map of `X` acting on the marking by an automorphism `α` moves the classes of these
circles by the matrix of `α` on the classes of words.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.degree_moved_of_marking`: the degrees along
  the moved circles. -/

open FundamentalGroup Bruschlinsky FiniteTypeFoundations.MoritaCore
  FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

/-- A map to the circle gives a loop class the degree along any loop that it represents. -/
theorem toAdd_fundamentalGroupEquiv_map {X : Type*} [TopologicalSpace X] {x₀ : X}
    (v : C(X, Circle)) {w : FundamentalGroup X x₀} {γ : C(Circle, X)} (h : RepresentsLoop w γ) :
    (Circle.fundamentalGroupEquiv (v x₀) (FundamentalGroup.map v x₀ w)).toAdd =
      Circle.degree (v.comp γ) := by
  rw [(Circle.representsLoop_iff (v.comp γ) _).1 (h.map v), toAdd_ofAdd]

/-- **Moved classes**: if `f` comes from `g` and `g` acts on a marking by `α`, the circles of the
generators run backwards are moved on the classes by the matrix of `α`. -/
theorem degree_moved_of_marking {S X : Type} [TopologicalSpace S] [TopologicalSpace X] {n : ℕ}
    {x₀ : X} (ι : C(X, S)) (E : FundamentalGroup X x₀ ≃* FreeGroup (Fin n ⊕ Fin n)) (f : C(S, S))
    (g : C(X, X)) (hfg : ι.comp g = f.comp ι) (α : Aut n)
    (hmove : ∀ w γ, RepresentsLoop (E.symm w) γ → RepresentsLoop (E.symm (α w)) (g.comp γ))
    (c : Fin n ⊕ Fin n → C(Circle, X)) (hc : ∀ j, RepresentsLoop (E.symm (FreeGroup.of j)) (c j))
    (e : Fin n ⊕ Fin n → C(Circle, S)) (he : ∀ j t, e j t = ι (c j t⁻¹)) (j : Fin n ⊕ Fin n)
    (u : H1 S) :
    degree (f.comp (e j)) u = ∑ i, classMatrix α i j * degree (e i) u := by
  obtain ⟨v, rfl⟩ := cls_surjective u
  let ψ : FreeGroup (Fin n ⊕ Fin n) → ℤ := fun x =>
    (Circle.fundamentalGroupEquiv _ (FundamentalGroup.map (v.comp ι) x₀ (E.symm x))).toAdd
  let back : C(Circle, Circle) := ⟨fun t => t⁻¹, continuous_inv⟩
  have hadd : ∀ x y, ψ (x * y) = ψ x + ψ y := fun x y => by
    simp only [ψ, map_mul, toAdd_mul]
  have hinv : ∀ x, ψ x⁻¹ = -ψ x := fun x => by simp only [ψ, map_inv, toAdd_inv]
  have key : ∀ x γ, RepresentsLoop (E.symm x) γ →
      Circle.degree ((v.comp ι).comp (γ.comp back)) = -ψ x := fun x γ h => by
    rw [← hinv]
    refine (toAdd_fundamentalGroupEquiv_map (v.comp ι) ?_).symm
    rw [map_inv]
    exact h.inv fun z => rfl
  have hdeg : ∀ i, degree (e i) (cls v) = -ψ (FreeGroup.of i) := fun i => by
    rw [degree_cls, ← key _ _ (hc i)]
    congr 1
    ext t
    simp [he, back]
  have hmoved : f.comp (e j) = ι.comp ((g.comp (c j)).comp back) := by
    ext t
    show f (e j t) = ι (g (c j t⁻¹))
    rw [he]
    exact (congrArg (fun F : C(X, S) => F (c j t⁻¹)) hfg).symm
  calc degree (f.comp (e j)) (cls v)
      = -ψ (α (FreeGroup.of j)) := by
        rw [degree_cls, hmoved, ← key _ _ (hmove _ _ (hc j))]
        rfl
    _ = ∑ i, classMatrix α i j * degree (e i) (cls v) := by
        rw [eq_sum_of_additive ψ hadd, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by simp [hdeg, classMatrix]

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
