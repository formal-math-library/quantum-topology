import Canon.Lemmas.Subfactor.ComplexConjugation

/-!
# The complex conjugate of a von Neumann algebra

The algebra `VonNeumannAlgebra.complexConjugate M` of the operators of `M` on the conjugate Hilbert
space is the complex conjugate of `M` in the official sense `Subfactor.IsComplexConjugateVia`, and
the only one up to isomorphism. The same holds for inclusions `N ⊆ M`.

## Main results

* `Published2.Links.Subfactor.exists_isComplexConjugateVia_iff`
-/

namespace Published2.Links.Subfactor

open _root_.Subfactor

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- **The complex conjugate.** An inclusion `P ⊆ Q` of von Neumann algebras is a complex conjugate
of the inclusion `N ⊆ M` in the official sense exactly when it is isomorphic to the inclusion of the
algebras of the operators of `N` and of `M` on the conjugate Hilbert space. -/
theorem exists_isComplexConjugateVia_iff {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K}
    (hNM : N ≤ M) (hPQ : P ≤ Q) :
    (∃ θ : M.toStarSubalgebra ≃+* Q.toStarSubalgebra, IsComplexConjugateVia N M P Q θ) ↔
      AreConjugate N.complexConjugate M.complexConjugate P Q := by
  refine ⟨fun ⟨_, h⟩ => areConjugate_complexConjugate_of_via h, fun ⟨ψ, hψ⟩ => ?_⟩
  obtain ⟨-, -, hstar, hsmul, hmem⟩ := isComplexConjugateVia_complexConjugateEquiv hNM
  exact ⟨M.complexConjugateEquiv.trans ψ.toRingEquiv, hNM, hPQ,
    fun x => (congrArg ψ (hstar x)).trans (map_star ψ _),
    fun c x => (congrArg ψ (hsmul c x)).trans (map_smul ψ _ _), fun x => (hψ _).trans (hmem x)⟩

end Published2.Links.Subfactor
