/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.LambdaChart
import Canon.Lemmas.Surface.PuncturedTorusTriangulation
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Teichmuller.PantsSystemExists

/-!
# Wolpert's form on the decorated punctured torus

The once-punctured torus with its triangulation by the meridian, the longitude and the diagonal:
the pullback of `∑ dℓᵢ ∧ dτᵢ` in the chart of lambda lengths.

## Main statements

* `FurtherTheory.weilPeterssonPullback_smul`: the pullback in rescaled coordinates.
* `FurtherTheory.DecoratedTorus.exists_chart`: the pullback is one form, with the value `-4 / t ^ 2`
  on the first two unit vectors where all lambda lengths are `t`.
-/

open Teichmuller Topology

namespace FurtherTheory

/-- Coordinates rescaled by `a` multiply the pullback by `a ^ 2`. -/
theorem weilPeterssonPullback_smul {S V κ : Type*} [TopologicalSpace S] [Fintype κ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (c : κ → C(Circle, S))
    (τ : κ → FiniteAreaSpace S → ℝ) (X : V → FiniteAreaSpace S) (a : ℝ) (y v w : V) :
    weilPeterssonPullback c τ (fun u => X (a • u)) y v w =
      a ^ 2 * weilPeterssonPullback c τ X (a • y) v w := by
  have key : ∀ f : V → ℝ, fderiv ℝ (fun u => f (a • u)) y = a • fderiv ℝ f (a • y) :=
    fun f => by
      have := fderiv_comp_smul (𝕜 := ℝ) (f := f) (x := y) a
      exact this
  rw [weilPeterssonPullback, weilPeterssonPullback, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [key fun u => FiniteAreaSpace.lengthFunction (c i) (X u), key fun u => τ i (X u)]
  simp only [smul_apply, smul_eq_mul]
  ring

namespace DecoratedTorus

/-- The torus with its puncture filled in has genus one and one puncture. -/
theorem isPuncturedSurface :
    Surface.IsPuncturedSurface (Subtype.val : Surface.puncturedTorus → Circle × Circle) 1 1 := by
  have hrange : (Set.range (Subtype.val : Surface.puncturedTorus → Circle × Circle))ᶜ = {1} := by
    ext z
    simp [Surface.puncturedTorus]
  exact ⟨Surface.isOfType_of_homeomorph_standard Surface.torusHomeomorphStandard,
    Surface.puncturedTorus.isOpen.isOpenEmbedding_subtypeVal,
    by rw [hrange]; exact Set.finite_singleton _, by rw [hrange, Set.ncard_singleton]⟩

/-- **The chart of lambda lengths**: for every pants decomposition of the punctured torus and all
its twists, `∑ dℓᵢ ∧ dτᵢ` is pulled back to one form `ω`, which is alternating and has the value
`-4 / t ^ 2` on the first two unit vectors where all lambda lengths are `t`. -/
theorem exists_chart :
    ∃ (Ψ : OpenPartialHomeomorph
        (DecoratedSpace (Subtype.val : Surface.puncturedTorus → Circle × Circle)) (Fin 3 → ℝ))
      (ω : DecoratedSpace (Subtype.val : Surface.puncturedTorus → Circle × Circle) →
        (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ), Ψ.source = Set.univ ∧
      (∀ x e, Ψ x e = x.lambdaLength (Surface.IdealTriangulation.puncturedTorus.edgeSet e)) ∧
      (∃ (m : ℕ) (c : Fin m → C(Circle, Surface.puncturedTorus)), IsPantsSystem c) ∧
      (∀ (m : ℕ) (c : Fin m → C(Circle, Surface.puncturedTorus)), IsPantsSystem c →
        (∃ (aR aL : Fin m → C(Circle, Surface.puncturedTorus))
          (τ : Fin m → FiniteAreaSpace Surface.puncturedTorus → ℝ),
          ∀ i, IsOrientedTwistFunction (Subtype.val : Surface.puncturedTorus → Circle × Circle)
            Surface.IdealTriangulation.puncturedTorus c i (aR i) (aL i) (τ i)) ∧
        ∀ (aR aL : Fin m → C(Circle, Surface.puncturedTorus))
          (τ : Fin m → FiniteAreaSpace Surface.puncturedTorus → ℝ),
          (∀ i, IsOrientedTwistFunction (Subtype.val : Surface.puncturedTorus → Circle × Circle)
            Surface.IdealTriangulation.puncturedTorus c i (aR i) (aL i) (τ i)) →
          ∀ x, (∀ i, DifferentiableAt ℝ
                (fun y => FiniteAreaSpace.lengthFunction (c i) (Ψ.symm y).forget) (Ψ x) ∧
              DifferentiableAt ℝ (fun y => twistLength (c i) (τ i) (Ψ.symm y).forget) (Ψ x)) ∧
            ∀ v w, weilPeterssonPullback c (fun i => twistLength (c i) (τ i))
              (fun y => (Ψ.symm y).forget) (Ψ x) v w = ω x v w) ∧
      (∀ x v w, ω x w v = -ω x v w) ∧
      (∀ x t, (∀ e, Ψ x e = t) → ω x (Pi.single 0 1) (Pi.single 1 1) = -4 / t ^ 2) ∧
      ∃ x, ∀ e, Ψ x e = 1 := by
  obtain ⟨Ψ, hs, ht, hΨ, h⟩ :=
    exists_chart_lambdaLength isPuncturedSurface Surface.IdealTriangulation.puncturedTorus
  refine ⟨Ψ, _, hs, hΨ, exists_isPantsSystem isPuncturedSurface (by norm_num), h,
    fun x v w => ?_, fun x t hx => ?_, Ψ.symm fun _ => 1, fun e => ?_⟩
  · simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun k _ => by ring
  · have hside : ∀ f k, Surface.IdealTriangulation.puncturedTorus.side f k =
        Surface.IdealTriangulation.torusSide f k := fun _ _ => rfl
    simp only [hx, hside, Fin.sum_univ_two, Fin.sum_univ_three,
      show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl]
    simp [Surface.IdealTriangulation.torusSide]
    ring
  · rw [Ψ.right_inv (ht ▸ fun _ => one_pos)]

end DecoratedTorus

end FurtherTheory
