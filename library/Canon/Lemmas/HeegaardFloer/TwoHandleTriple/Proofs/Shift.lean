/-
The degree of a class of triangles and the trace of the surgery on a framed link.
-/
import Canon.Lemmas.HeegaardFloer.TwoHandleTriple.Proofs.ChernSquare

/-!
# The degree of a class of triangles

The number `(c₁(s)² - 2 χ(W) - 3 σ(W)) / 4` of the trace `W` of a framed link and of a `Spin^c`
structure `s` of `W` is that of each class of triangles that belongs to `s`.

## Main results

* `FloerAnalysis.IsCobordismMap.IsLinkTriple.hasTriangleShift_iff_isChernSquare`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology HeegaardFloer Manifold Set

noncomputable section

namespace FloerAnalysis.IsCobordismMap.IsLinkTriple

variable {M N : BordismB.ClosedOrientedManifold 3} {D : AnalyticDiagram M.orientation}
  {D' : AnalyticDiagram N.orientation} {n : ℕ}
  {T : Fin n → FramedSphere.Embedding M.orientation 1 2} {W : BordismB M N}
  {c : M.carrier × unitInterval → W.carrier}
  {h : Fin n → FloerTheory.NegativeDefinite.TraceSquare.Plane ×
    FloerTheory.NegativeDefinite.TraceSquare.Plane → W.carrier}
  {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface} {hd : D.genus + 1 - 1 = D'.genus + 1 - 1}
  {x y v : D.SymProduct} {ψ : TriangleClass (torus (range ∘ D.lower))
    (torus (range ∘ D.upper)) (torus (range ∘ pull e hd D'.upper)) x y v}
  {s : SpinCStructure W.orientation}

/-- **The number `(c₁(s)² - 2 χ(W) - 3 σ(W)) / 4`** of the trace `W` of a framed link with `n`
components, read from a subordinate Heegaard triple and a class `ψ` of triangles that belongs to the
`Spin^c` structure `s` of `W`. -/
theorem hasTriangleShift_iff_isChernSquare (H : IsLinkTriple T W c h e hd)
    (hψ : IsOfClass s c D D' (pull e hd D'.upper) ψ) {r : ℚ} :
    HasTriangleShift D.basepoint n ψ r ↔
      ∃ (q : ℚ) (σ : ℤ), IsChernSquare W.orientation s q ∧ IsSignature 1 W.orientation σ ∧
        r = (q - 2 * eulerCharacteristic W.carrier - 3 * σ) / 4 := by
  simp only [HasTriangleShift, H.isTwoHandleTriple, H.hasTriangleChernSquare_iff hψ,
    H.isTripleSignature_iff_isSignature, true_and,
    BordismB.eulerCharacteristic_of_isLinkTraceWith H.isLinkBordism]
  norm_num

end FloerAnalysis.IsCobordismMap.IsLinkTriple
