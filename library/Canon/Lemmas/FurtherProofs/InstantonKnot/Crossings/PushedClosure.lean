/-
The inclusion of a circle closure is moved off the curve.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.CircleClosure
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.GeneralPosition

/-!
# The curve of a circle closure

The curve of a circle closure of a link may run through a solid torus in the exterior of the link.
It is pushed off by a diffeomorphism of the closed manifold that is the identity off the exterior.

## Main results

* `InstantonKnot.IsCircleClosure.exists_disjoint_curve`: the inclusion is moved such that the curve
  misses a solid torus.
-/

open Set Knot
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **The curve misses a solid torus** after a change of the inclusion. -/
theorem IsCircleClosure.exists_disjoint_curve {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
    {L : Link (𝓡 3) M n} {T : Tube L} {o : Manifold.Orientation (𝓡 3) M} {A : Marked}
    {incl : M → A.Y} {act : Circle → A.Y → A.Y} (h : IsCircleClosure o T A incl act)
    {K : Link (𝓡 3) A.Y 1} (TK : Tube K) {κ : ℝ × ℂ → M} (hκ : ∀ p, TK 0 p = incl (κ p))
    (hoff : ∀ p j q, κ p ≠ T j q) :
    ∃ incl' : M → A.Y, IsCircleClosure o T A incl' act ∧
      Disjoint A.curve (solidTorus fun p => incl' (κ p)) := by
  obtain ⟨Ψ, hΨ, hfix, hd⟩ := A.exists_push TK
  have hκL : ∀ p, κ p ∉ L.carrier := fun p hp => by
    obtain ⟨j, t, ht⟩ := mem_iUnion.1 hp
    exact hoff p j (t, 0) (ht.symm.trans (T.core j t).symm)
  have hκT : ∀ p, κ p ∈ T.exterior := fun p hp => by
    obtain ⟨j, q, -, hq⟩ := mem_iUnion.1 hp
    exact hoff p j q hq.symm
  have hTL : ∀ j t (w : ℂ), w ≠ 0 → T j (t, w) ∉ L.carrier := fun j t w hw hp => by
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 hp
    exact hw (T.injective ((T.core i s).trans hs)).2.1.symm
  have hT : ∀ j t (w : ℂ), w ≠ 0 → Ψ (incl (T j (t, w))) = incl (T j (t, w)) :=
    fun j t w hw => hfix _ <| by
      rintro ⟨p, -, hp⟩
      exact hoff p j (t, w) (h.injOn (hκL p) (hTL j t w hw) ((hκ p).symm.trans hp))
  have hS : (Ψ ∘ incl) '' T.exterior = incl '' T.exterior := by
    have h1 : ∀ y ∉ incl '' T.exterior, Ψ y = y := fun y hy => hfix y <| by
      rintro ⟨p, -, rfl⟩
      exact hy ⟨κ p, hκT p, (hκ p).symm⟩
    rw [image_comp]
    refine subset_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨y, hy, rfl⟩
      by_contra h2
      exact h2 ((Ψ.injective (h1 _ h2)).symm ▸ hy)
    · obtain ⟨z, rfl⟩ := Ψ.surjective y
      refine mem_image_of_mem _ (by_contra fun h2 => h2 (h1 z h2 ▸ hy))
  refine ⟨Ψ ∘ incl, ?_, ?_⟩
  · exact
      { injOn := Ψ.injective.comp_injOn h.injOn
        isLocalDiffeomorphAt := fun x hx =>
          IsLocalDiffeomorphAt.comp _ _ (h.isLocalDiffeomorphAt x hx) (Ψ.isLocalDiffeomorph _)
        preservesAt := fun x hx => (hΨ _).comp (h.preservesAt x hx)
          (Ψ.contMDiff.mdifferentiableAt (by simp))
          ((h.isLocalDiffeomorphAt x hx).contMDiffAt.mdifferentiableAt (by simp))
        isFreeCircleAction := hS ▸ h.isFreeCircleAction
        isConnected_diff := hS ▸ h.isConnected_diff
        act_incl := fun c j t w hw hw1 => by
          rw [Function.comp_apply, Function.comp_apply, hT j t w hw, hT j t _ (by simp [hw]),
            h.act_incl c j t w hw hw1]
        surface_incl := fun x hx => by
          obtain ⟨x', hx', e⟩ := hS.subset ⟨x, hx, rfl⟩
          exact e ▸ h.surface_incl x' hx'
        surface_act := hS ▸ h.surface_act
        isConnected_surface := h.isConnected_surface
        genus := h.genus
        grading_incl := fun j => by
          simpa [hT] using h.grading_incl j }
  · have h1 : solidTorus (fun p => (Ψ ∘ incl) (κ p)) = Ψ '' solidTorus (TK 0) := by
      simp only [solidTorus, image_image, hκ, Function.comp_apply]
    exact h1 ▸ hd

end FurtherProofs.InstantonKnot
