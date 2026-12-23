/-
Negative definite forms and the intersection form on homology.
-/
import Canon.Lemmas.FurtherTheory.DefiniteForm.IntegralForm
import Canon.Lemmas.Manifold.HomologyIntersectionForm

/-!
# Negative definite forms and the intersection form on homology

Let `Q` be the intersection form of a compact oriented four-manifold `X` on `H₂(X; ℤ)`.  Then `X` is
negative definite exactly when `Q` is negative on every class outside its radical.

## Main results

* `FurtherTheory.hasNegativeDefiniteForm_iff_homology`.
-/

open scoped Manifold ContDiff
open Set AlgebraicTopology FloerAnalysis Manifold.IsHomologyIntersectionForm

noncomputable section

namespace FurtherTheory

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
  {oX : Manifold.Orientation (𝓡∂ 4) X}

/-- **The intersection form on homology.**  The manifold is negative definite exactly when the form
on `H₂(X; ℤ)` is negative outside its radical. -/
theorem hasNegativeDefiniteForm_iff_homology
    {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))}
    (hQ : Manifold.IsHomologyIntersectionForm oX Q) :
    HasNegativeDefiniteForm oX ↔ ∀ x, (∃ y, Q x y ≠ 0) → Q x x < 0 := by
  obtain ⟨⟨N, hN⟩, N', hN'⟩ := exists_isHomologyFinite_boundary X
  obtain ⟨⟨μ, hμ, hsurj⟩, hval⟩ := hQ
  have hv : ∀ z, Manifold.IsFundamentalCycle oX z →
      ∀ (α β : relativeCocycles ℤ X ℤ ((𝓡∂ 4).boundary X) 2) x y, IsCapClass z α.1 x →
        IsCapClass z β.1 y → (Q x y : ℚ) =
          cocyclePairing ((𝓡∂ 4).boundary X) z (rationalCocycle α) (rationalCocycle β) :=
    fun z hz α β x y hx hy => by
      rw [hval z α β x y hz hx hy, cocyclePairing_rationalCocycle]
  rw [hasNegativeDefiniteForm_iff_integral]
  constructor
  · rintro h x ⟨y, hy⟩
    obtain ⟨α, hα⟩ := hsurj x
    obtain ⟨β, hβ⟩ := hsurj y
    rw [hval μ α α x x hμ hα hα]
    refine h α (fun ht => hy ?_) μ hμ
    refine Int.cast_injective (α := ℚ) ((hv μ hμ α β x y hα hβ).trans ?_)
    rw [Int.cast_zero]
    exact cocyclePairing_eq_zero hμ.2.1
      (Subtype.ext ((relativeToAbsolute_rationalCocycle_eq_zero_iff hN α).2 ht)) _
  · intro h α hα z hz
    obtain ⟨x, hx⟩ := exists_isCapClass α.2 hz.2.1
    rw [← hval z α α x x hz hx hx]
    refine h x (not_forall_not.1 fun h0 => hα ?_)
    refine (relativeToAbsolute_rationalCocycle_eq_zero_iff hN α).1
      (relativeToAbsolute_mk_eq_zero_of_forall_cup hz _ fun φ => ?_)
    obtain ⟨n, β, hn, hβ⟩ := exists_smul_mk_eq_rationalCocycle hN hN' φ
    obtain ⟨y, hy⟩ := exists_isCapClass β.2 hz.2.1
    have h1 : cocyclePairing ((𝓡∂ 4).boundary X) z (rationalCocycle α) (rationalCocycle β) = 0 := by
      rw [← hv z hz α β x y hx hy, not_not.1 (h0 y), Int.cast_zero]
    have h2 : cocyclePairing ((𝓡∂ 4).boundary X) z (rationalCocycle α)
        ((n : ℚ) • φ - rationalCocycle β) = 0 := by
      rw [cocyclePairing_comm hz.2.1]
      refine cocyclePairing_eq_zero hz.2.1 (Subtype.ext ?_) _
      exact (congrArg (relativeToAbsolute ℚ X ℚ ((𝓡∂ 4).boundary X) 2)
        (sub_eq_zero.2 hβ)).trans (isLinearMap_relativeToAbsolute ℚ ℚ _ 2).map_zero
    rw [map_sub, h1, sub_zero, map_smul] at h2
    exact (smul_eq_zero.1 h2).resolve_left (Nat.cast_ne_zero.2 hn)

end FurtherTheory

end
