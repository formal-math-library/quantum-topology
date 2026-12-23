/-
Supported isotopies are compactly supported isotopies with support in the interior.
-/
import Canon.Lemmas.Clasper.TreeSurgery.SupportedIsotopy
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Manifold.CompactIsotopy

/-!
# Supported isotopies of a manifold with boundary

A `Clasper.SupportedIsotopy` records a smooth family of diffeomorphisms with the family of its
inverses and with a compact set of interior points outside of which the family is stationary. Such
families are the compactly supported isotopies of `Manifold.IsCompactlySupportedIsotopy` whose
support avoids the boundary. On a manifold without boundary the two notions agree.

## Main results

* `Published3.Links.exists_supportedIsotopy_iff`: the comparison on manifolds with boundary.
* `Published3.Links.exists_supportedIsotopy_iff_of_boundaryless`: the agreement on manifolds without
  boundary.
-/

open scoped Manifold ContDiff

namespace Published3.Links

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {ψ : ℝ → M ≃ₘ⟮I, I⟯ M}

/-- The supported isotopies of a manifold with boundary are its compactly supported isotopies with
a compact support in the interior. -/
theorem exists_supportedIsotopy_iff :
    (∃ φ : Clasper.SupportedIsotopy I M, φ.diffeo = ψ) ↔
      Manifold.IsCompactlySupportedIsotopy I ψ ∧
        ∃ K ⊆ I.interior M, IsCompact K ∧ ∀ t, ∀ x ∉ K, ψ t x = x := by
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨⟨φ.contMDiff_toFun, φ.diffeo_zero, φ.support, φ.isCompact_support, φ.fixed⟩,
      φ.support, φ.support_subset_interior, φ.isCompact_support, φ.fixed⟩
  · rintro ⟨⟨hψ, h0, -⟩, K, hKI, hK, hfix⟩
    have hfix' : ∀ t, ∀ x ∉ K, (ψ t).symm x = x := fun t x hx => by
      conv_lhs => rw [← hfix t x hx]
      exact (ψ t).symm_apply_apply x
    refine ⟨⟨fun t => ψ t, fun t => (ψ t).symm, K, fun t => (ψ t).symm_apply_apply,
      fun t => (ψ t).apply_symm_apply, hψ, fun p => ?_, fun x => by rw [h0]; rfl, hK, hKI, hfix⟩,
      rfl⟩
    by_cases hp : p.2 ∈ K
    · refine Manifold.contMDiffAt_symm_family hψ (hKI ?_)
      by_contra h
      exact h (by rwa [← hfix p.1 _ h, (ψ p.1).apply_symm_apply])
    · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [(hK.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hp] with q hq
      exact hfix' q.1 q.2 hq

/-- On a manifold without boundary the supported isotopies are the compactly supported
isotopies. -/
theorem exists_supportedIsotopy_iff_of_boundaryless [BoundarylessManifold I M] :
    (∃ φ : Clasper.SupportedIsotopy I M, φ.diffeo = ψ) ↔
      Manifold.IsCompactlySupportedIsotopy I ψ := by
  rw [exists_supportedIsotopy_iff, and_iff_left_iff_imp]
  rintro ⟨-, -, K, hK, hfix⟩
  exact ⟨K, fun _ _ => BoundarylessManifold.isInteriorPoint, hK, hfix⟩

end Published3.Links
