/-
Negative definite forms read on integral classes.
-/
import Canon.FloerAnalysis.DefiniteForm
import Canon.Lemmas.FurtherTheory.DefiniteForm.Form
import Canon.Lemmas.FurtherTheory.DefiniteForm.Integral
import Canon.Lemmas.Manifold.CompactHomologyFinite

/-!
# Negative definite forms on integral classes

A compact oriented four-manifold is negative definite exactly when every integral class relative to
the boundary whose image in `H²(X; ℤ)` is not torsion has a negative square.

## Main results

* `FurtherTheory.hasNegativeDefiniteForm_iff_integral`.
-/

open scoped Manifold ContDiff
open Set AlgebraicTopology FloerAnalysis

noncomputable section

namespace FurtherTheory

/-- The cup products of integral cocycles do not change when the values are read in `ℚ`. -/
theorem cocyclePairing_rationalCocycle {X : Type} [TopologicalSpace X] {S : Set X}
    (α β : relativeCocycles ℤ X ℤ S 2) (z : singularChain X (2 + 2)) :
    cocyclePairing S z (rationalCocycle α) (rationalCocycle β) =
      (Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 α.1 β.1) z : ℚ) := by
  refine Eq.trans (congrArg (Finsupp.linearCombination ℤ · z) (funext fun σ => ?_))
    (linearCombination_comp_addMonoidHom (Int.castRingHom ℚ).toAddMonoidHom _ z)
  exact (Int.cast_mul _ _).symm

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
  {oX : Manifold.Orientation (𝓡∂ 4) X}

variable (X) in
/-- A compact manifold and its boundary have finitely generated homology. -/
theorem exists_isHomologyFinite_boundary :
    (∃ N, IsHomologyFinite X N) ∧ ∃ N, IsHomologyFinite ((𝓡∂ 4).boundary X) N := by
  refine ⟨exists_isHomologyFinite_of_compactSpace (𝓡∂ 4) X, ?_⟩
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 3)) ((𝓡∂ 4).boundary X) :=
    Manifold.BoundaryChart.boundaryChartedSpace 4 X
  have : CompactSpace ((𝓡∂ 4).boundary X) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 4) (M := X) (n := ∞) (by simp)).isCompact
  exact exists_isHomologyFinite_of_compactSpace (𝓡 3) _

/-- **Integral classes.**  The manifold is negative definite exactly when every integral class
relative to the boundary whose image in `H²(X; ℤ)` is not torsion has a negative square. -/
theorem hasNegativeDefiniteForm_iff_integral :
    HasNegativeDefiniteForm oX ↔ ∀ α : relativeCocycles ℤ X ℤ ((𝓡∂ 4).boundary X) 2,
      relativeToAbsolute ℤ X ℤ ((𝓡∂ 4).boundary X) 2 (Submodule.Quotient.mk α) ∉
          Submodule.torsion ℤ _ →
        ∀ z, Manifold.IsFundamentalCycle oX z →
          Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 α.1 α.1) z < 0 := by
  obtain ⟨⟨N, hN⟩, N', hN'⟩ := exists_isHomologyFinite_boundary X
  have hsq : ∀ (α : relativeCocycles ℤ X ℤ ((𝓡∂ 4).boundary X) 2) z,
      Manifold.IsFundamentalCycle oX z → IsCupSquare oX
        (relativeToAbsolute ℚ X ℚ ((𝓡∂ 4).boundary X) 2 (Submodule.Quotient.mk (rationalCocycle α)))
        (Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 α.1 α.1) z : ℤ) :=
    fun α z hz => ⟨z, rationalCocycle α, hz, rfl, (cocyclePairing_rationalCocycle α α z).symm⟩
  constructor
  · intro h α hα z hz
    obtain ⟨q, hq, hs⟩ := h _ ⟨Submodule.Quotient.mk (rationalCocycle α), rfl⟩
      (mt (relativeToAbsolute_rationalCocycle_eq_zero_iff hN α).1 hα)
    rw [eq_of_isCupSquare hs (hsq α z hz)] at hq
    exact_mod_cast hq
  · rintro h _ ⟨a, rfl⟩ hc
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨n, α, hn, hα⟩ := exists_smul_mk_eq_rationalCocycle hN hN' φ
    obtain ⟨z, hz⟩ := Manifold.exists_isFundamentalCycle_halfSpace (m := 3) oX
    obtain ⟨q, hq, -⟩ := existsUnique_isCupSquare_of_mem_range oX ⟨Submodule.Quotient.mk φ, rfl⟩
    refine ⟨q, ?_, hq⟩
    have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn
    have he := congrArg (relativeToAbsolute ℚ X ℚ ((𝓡∂ 4).boundary X) 2) hα
    rw [(isLinearMap_relativeToAbsolute ℚ ℚ _ 2).map_smul] at he
    have h1 := h α (fun ht => hc ((smul_eq_zero.1 (he.trans
      ((relativeToAbsolute_rationalCocycle_eq_zero_iff hN α).2 ht))).resolve_left hn')) z hz
    have h2 := eq_of_isCupSquare (he ▸ hq.smul n) (hsq α z hz)
    have h3 : (n : ℚ) ^ 2 * q < 0 := h2 ▸ Int.cast_lt_zero.2 h1
    exact neg_of_mul_neg_right h3 (sq_nonneg _)

end FurtherTheory

end
