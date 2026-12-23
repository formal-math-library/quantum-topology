import Canon.Lasagna.Transport.Proofs

/-!
# The skein lasagna module is an invariant of 4-manifolds with links

Morrison, Walker and Wedrich, *Invariants of 4-manifolds from Khovanov–Rozansky link homology*,
announce their skein module `S₀ᴺ(W; L)` as an invariant of smooth oriented 4-manifolds `W` equipped with a
link `L` in their boundary, taking values in bigraded abelian groups. Here this is stated for the lasagna
algebras over `ℤ` given by functorial `gl_N` Khovanov–Rozansky homology, which exist.

## Main results

* `FurtherProofs.skeinModule_invariant`.
-/

open scoped Manifold ContDiff

open Lasagna

namespace FurtherProofs

/-- **The skein lasagna module is an invariant** (Morrison–Walker–Wedrich). Let `N ≥ 1`. Functorial
`gl_N` Khovanov–Rozansky homology `A` over `ℤ` exists, and for each such `A` an orientation
preserving diffeomorphism `f : W → W'` of smooth 4-manifolds that carries the link `L` in the
boundary of `W` to the link `L'` in that of `W'` gives an isomorphism `S₀ᴺ(W; L) ≅ S₀ᴺ(W'; L')` of
bigraded abelian groups. It sends the class of a lasagna filling to the class of its image under
`f` with the same labels. -/
theorem skeinModule_invariant {N : ℕ} (hN : 1 ≤ N) :
    (∃ A : Theory.{0} ℤ N, FoamCat.IsFoamKhRAlgebra A) ∧
    ∀ A : Theory.{0} ℤ N, FoamCat.IsFoamKhRAlgebra A →
    ∀ {W W' : Type} [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanHalfSpace 4) W]
      [IsManifold (𝓡∂ 4) ∞ W] [TopologicalSpace W'] [T2Space W']
      [ChartedSpace (EuclideanHalfSpace 4) W'] [IsManifold (𝓡∂ 4) ∞ W']
      (o : Manifold.Orientation (𝓡∂ 4) W) (o' : Manifold.Orientation (𝓡∂ 4) W')
      (L : OrientedFramedLink (𝓡∂ 4) W) (L' : OrientedFramedLink (𝓡∂ 4) W')
      (f : W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W'), o.Preserves o' f → L.IsMappedTo f L' →
    ∃ Φ : SkeinModule A o L ≃+ SkeinModule A o' L',
      (∀ p, Φ '' SkeinModule.gradedPiece A o L p = SkeinModule.gradedPiece A o' L' p) ∧
      ∀ F : LabelledFilling A o L, ∃ G : Filling o' L' F.link,
        IsImageUnder f F.filling.ball F.filling.surface G.ball G.surface ∧
        Φ (SkeinModule.mk F) = SkeinModule.mk ⟨F.numBalls, F.link, G, F.labelDegree, F.label⟩ := by
  obtain ⟨hA, hΦ⟩ := skeinModule_diffeomorph_invariance_proved hN
  refine ⟨hA, fun A _ W W' _ _ _ _ _ _ _ _ o o' L L' f hf hL => ?_⟩
  obtain ⟨Φ, hdeg, hex, hmk⟩ := hΦ A o o' L L' f hf hL
  refine ⟨Φ.toAddEquiv, fun p => ?_, fun F => ?_⟩
  · rw [← hdeg p]
    rfl
  · obtain ⟨G, hG⟩ := hex F
    exact ⟨G, hG, hmk F G hG⟩

end FurtherProofs
