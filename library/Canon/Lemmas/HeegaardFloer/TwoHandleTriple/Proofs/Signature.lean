/-
The signature of a Heegaard triple and the trace of the surgery on a framed link.
-/
import Canon.Lemmas.HeegaardFloer.CobordismMap.Proofs.LinkTriple

/-!
# The signature of a Heegaard triple in its four-manifold

Let `W` be the trace of a framed link and `(a, b, c, z)` a Heegaard triple subordinate to the link.
The signature that is read from the triply periodic domains of the triple is that of the
intersection form of `W`.

## Main results

* `FloerAnalysis.IsCobordismMap.IsLinkTriple.isTripleSignature_iff_eigenvalues`: the signature of
  the triple is the number of positive less that of negative eigenvalues of the intersection form.
-/

open scoped Manifold ContDiff
open AlgebraicTopology HeegaardFloer Manifold

noncomputable section

namespace FloerAnalysis.IsCobordismMap.IsLinkTriple

variable {M N : BordismB.ClosedOrientedManifold 3} {D : AnalyticDiagram M.orientation}
  {D' : AnalyticDiagram N.orientation} {r : ℕ}
  {T : Fin r → FramedSphere.Embedding M.orientation 1 2} {W : BordismB M N}
  {c : M.carrier × unitInterval → W.carrier}
  {h : Fin r → FloerTheory.NegativeDefinite.TraceSquare.Plane ×
    FloerTheory.NegativeDefinite.TraceSquare.Plane → W.carrier}
  {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface} {hd : D.genus + 1 - 1 = D'.genus + 1 - 1}

/-- **The signature `σ(W)` of the trace `W` of a framed link**, read from a subordinate Heegaard
triple.  It is the number of positive less that of negative eigenvalues of the intersection form `Q`
of `W` in a basis of `H²(W, ∂W; ℝ)`: on the class of a cocycle `φ` the value of `Q` is that of
`φ ∪ φ` on the fundamental class of `W`. -/
theorem isTripleSignature_iff_eigenvalues (H : IsLinkTriple T W c h e hd)
    {z : singularChain W.carrier (2 + 2)} (hz : IsFundamentalCycle W.orientation z)
    {Q : QuadraticForm ℝ (relativeCohomology ℝ W.carrier ℝ ((𝓡∂ 4).boundary W.carrier) 2)}
    (hQ : ∀ φ : relativeCocycles ℝ W.carrier ℝ ((𝓡∂ 4).boundary W.carrier) 2,
      Q (Submodule.Quotient.mk φ) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 φ.1 φ.1) z)
    {n : ℕ} (b : Module.Basis (Fin n) ℝ
      (relativeCohomology ℝ W.carrier ℝ ((𝓡∂ 4).boundary W.carrier) 2)) {σ : ℤ} :
    IsTripleSignature D.lower D.upper (pull e hd D'.upper) D.basepoint σ ↔
      σ = (Q.toMatrix b).posInertia - (Q.toMatrix b).negInertia := by
  have h1 : IsSignature 1 W.orientation _ := ⟨z, Q, hz, hQ, Or.inl ⟨n, b, rfl⟩⟩
  rw [H.isTripleSignature_iff_isSignature]
  exact ⟨fun hσ => hσ.eq_of_halfSpace h1, fun hσ => hσ ▸ h1⟩

end FloerAnalysis.IsCobordismMap.IsLinkTriple
