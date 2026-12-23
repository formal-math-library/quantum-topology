/-
Pushes of the proofs and ambient isotopies of the library.
-/
import Canon.Lemmas.Links2.AmbientIsotopy.Stages
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.Manifold.Push
import Canon.Published2.AmbientIsotopy.Supported

/-!
# Pushes of an oriented manifold are ends of ambient isotopies

In the proofs a diffeomorphism of an oriented manifold is a push in a set `U` when it ends a smooth
family of orientation-preserving diffeomorphisms that starts at the identity and moves points of
one compact subset of `U` only.  The orientation makes no difference, since every such family
preserves every orientation; so the pushes are the diffeomorphisms that satisfy
`Published2.AmbientIsotopy.IsIsotopicToIdIn`.

## Main statements

* `Published2.Links.Manifold.isPush_iff`
-/

open scoped Manifold ContDiff

namespace Published2.Links.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A diffeomorphism of an oriented manifold, with or without boundary, is a push in `U` exactly
when it is isotopic to the identity with compact support in `U`.  In particular the pushes are the
same for all orientations. -/
theorem isPush_iff (o : _root_.Manifold.Orientation I M) {U : Set M} {Φ : M ≃ₘ⟮I, I⟯ M} :
    _root_.Manifold.IsPush o U Φ ↔ AmbientIsotopy.IsIsotopicToIdIn I U Φ := by
  constructor
  · rintro ⟨ψ, hψ, hψ', -, h0, h1, K, hK, hKU, hfix⟩
    obtain ⟨F, hF⟩ := AmbientIsotopy.exists_stage_eq_of_symm ψ hψ hψ' h0
    exact ⟨F, ⟨K, hKU, hK, fun t x hx => by rw [hF, hfix t x hx]⟩,
      funext fun x => by rw [hF, h1]⟩
  · rintro ⟨F, ⟨K, hKU, hK, hfix⟩, h1⟩
    exact ⟨F.stage, F.contMDiff_stage, F.contMDiff_stage_symm,
      o.preserves_of_diffeomorph_family F.stage F.contMDiff_stage F.stage_zero,
      fun x => by rw [F.stage_zero]; rfl, congrFun h1, K, hK, hKU, hfix⟩

end Published2.Links.Manifold
