/-
The first Chern class of the Spin^c structure of a class of triangles.
-/
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.Proofs.CommonSurface
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.Proofs.LinkPlacement
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.Proofs.SheetValue
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.Proofs.TriangleValue
import Canon.Lemmas.HeegaardFloer.TwoHandleTriple.Proofs.Shift

/-!
# The first Chern class of the `Spin^c` structure of a class of triangles

A Heegaard triple subordinate to a framed link has the trace of the surgery as its four-manifold.
The combinatorial Chern numbers of a class `ψ` of triangles, and its Chern square, are those of the
first Chern class of the `Spin^c` structure `s_z(ψ)` that Ozsváth and Szabó construct from the flow
lines through the points of a triangle.

## Main results

* `FloerAnalysis.IsCobordismMap.IsLinkTriple.isOfClass_of_isTriangleSpinClass`: the values on the
  triply periodic domains.
* `FloerAnalysis.IsCobordismMap.IsLinkTriple.hasTriangleChernSquare_iff_of_isTriangleSpinClass`: the
  square.
* `FloerAnalysis.IsCobordismMap.IsLinkTriple.hasTriangleShift_iff_of_isTriangleSpinClass`: the
  degree of the map of the trace.
-/

open scoped Manifold ContDiff Real
open AlgebraicTopology HeegaardFloer Manifold Set
open FloerAnalysis.IND FloerAnalysis.TransverseField FloerAnalysis.TriangleSpinClass

noncomputable section

namespace FloerAnalysis.IsCobordismMap.IsLinkTriple

open FloerTheory.NegativeDefinite.TraceSquare (Plane)

variable {M N : BordismB.ClosedOrientedManifold 3} {D : AnalyticDiagram M.orientation}
  {D' : AnalyticDiagram N.orientation} {r : ℕ}
  {T : Fin r → FramedSphere.Embedding M.orientation 1 2} {W : BordismB M N}
  {c : M.carrier × unitInterval → W.carrier} {h : Fin r → Plane × Plane → W.carrier}
  {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface} {hd : D.genus + 1 - 1 = D'.genus + 1 - 1}
  (H : IsLinkTriple T W c h e hd) {x y v : D.SymProduct}
  {ψ : TriangleClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
    (torus (range ∘ pull e hd D'.upper)) x y v}
  {s : SpinCStructure W.orientation} {q : ℚ}

include H in
/-- **The structure of a class of triangles** has on the class of every triply periodic domain the
value of the class. -/
theorem isOfClass_of_isTriangleSpinClass
    (hs : IsTriangleSpinClass M.orientation N.orientation s c W.outEnd D.lowerBody D.upperBody
      D'.lowerBody D'.upperBody D.inclusion (D'.inclusion ∘ e) D.lower D.upper
      (pull e hd D'.upper) D.basepoint ψ) :
    IsOfClass s c D D' (pull e hd D'.upper) ψ := by
  intro P ja jb jc l ζ hP hl hζ
  have hT := H.isTwoHandleTriple.1
  obtain ⟨β, γ, J, φ, rfl, hφ, hp, hval⟩ := H.isPlacement.exists_hasCirclePrimitives
    D.isDiagram.complexStructure H.isSurfaceComplexStructure hT hs
  rw [hval P ja jb jc l hP hl]
  exact H.hasChernValue_of_hasCirclePrimitives hφ hp (fun k => (hT.2.2.1.1 k).contMDiff.continuous)
    (fun k => (hT.2.2.2.1.1 k).contMDiff.continuous) hζ

include H in
/-- **The square of a class of triangles** is that of the first Chern class of its `Spin^c`
structure. -/
theorem hasTriangleChernSquare_iff_of_isTriangleSpinClass
    (hs : IsTriangleSpinClass M.orientation N.orientation s c W.outEnd D.lowerBody D.upperBody
      D'.lowerBody D'.upperBody D.inclusion (D'.inclusion ∘ e) D.lower D.upper
      (pull e hd D'.upper) D.basepoint ψ) :
    HasTriangleChernSquare D.basepoint ψ q ↔ IsChernSquare W.orientation s q :=
  H.hasTriangleChernSquare_iff (H.isOfClass_of_isTriangleSpinClass hs)

include H in
/-- **The degree of a class of triangles** is the number `(c₁(s)² - 2 χ(W) - 3 σ(W)) / 4` of the
trace `W` of the framed link and of the `Spin^c` structure `s` of the class. -/
theorem hasTriangleShift_iff_of_isTriangleSpinClass
    (hs : IsTriangleSpinClass M.orientation N.orientation s c W.outEnd D.lowerBody D.upperBody
      D'.lowerBody D'.upperBody D.inclusion (D'.inclusion ∘ e) D.lower D.upper
      (pull e hd D'.upper) D.basepoint ψ) :
    HasTriangleShift D.basepoint r ψ q ↔
      ∃ (p : ℚ) (σ : ℤ), IsChernSquare W.orientation s p ∧ IsSignature 1 W.orientation σ ∧
        q = (p - 2 * eulerCharacteristic W.carrier - 3 * σ) / 4 :=
  H.hasTriangleShift_iff_isChernSquare (H.isOfClass_of_isTriangleSpinClass hs)

end FloerAnalysis.IsCobordismMap.IsLinkTriple

end
