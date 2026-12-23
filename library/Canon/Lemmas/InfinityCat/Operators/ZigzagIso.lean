import Canon.InfinityCat.Dualisable
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian

/-!
# Triangle identities and isomorphic tensor products

A triangle identity for a tensor product and a coevaluation gives one for every isomorphic tensor
product, with the transported coevaluation.

## Main results

* `InfinityCat.IsZigzag.comp_iso`
-/

universe w u v

open CategoryTheory SSet

namespace InfinityCat

variable {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}}

/-- A triangle identity transports along an isomorphism of tensor products. -/
theorem IsZigzag.comp_iso {x y z u t p q : E} {h : z ⟶ u} {π : ∀ i : Fin 2, p ⟶ ![x, y] i}
    {κ : ∀ i : Fin 2, q ⟶ ![y, x] i} {c : p ⟶ t} {η : z ⟶ t} {ε : q ⟶ u}
    (H : IsZigzag P h π κ c η ε) {t' : E} (σ : t ⟶ t') [IsIso σ]
    [P.IsHomLift (𝟙 (FinPtd.of.{w} 1)) σ] :
    IsZigzag P h π κ (c ≫ σ) (η ≫ σ) ε := by
  obtain ⟨w, tx, xu, ω, τ, s, e, e', a, b, o, ι, j, r, k, ⟨hω, hτ, hs⟩, he, he', ⟨ha, ha₀, ha₁⟩,
    hb, ho, hι, ⟨hj, hj₀, hj₁⟩, hr, hk⟩ := H
  refine ⟨w, tx, xu, ω, fun i => match i with
    | 0 => τ 0 ≫ σ
    | 1 => τ 1, s, e, e', a, b, o, ι, j, r, k, ⟨hω, fun i => ?_, hs⟩, he, he',
    ⟨ha, ?_, ha₁⟩, hb, ho, hι, ⟨hj, ?_, hj₁⟩, hr, hk⟩
  · match i with
    | 0 =>
      have : P.IsStronglyCocartesian (FinPtd.rho.{w} 2 0) (show tx ⟶ t from τ 0) := hτ 0
      have := Functor.IsStronglyCocartesian.of_isIso P (𝟙 (FinPtd.of.{w} 1)) σ
      have h' := Functor.IsStronglyCocartesian.comp (p := P) (f := FinPtd.rho.{w} 2 0)
        (g := 𝟙 (FinPtd.of.{w} 1)) (φ := show tx ⟶ t from τ 0) (ψ := σ)
      rw [Category.comp_id] at h'
      exact h'
    | 1 => exact hτ 1
  · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ σ) ha₀)).trans (Category.assoc _ _ _)
  · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ σ) hj₀)).trans (Category.assoc _ _ _)

end InfinityCat
