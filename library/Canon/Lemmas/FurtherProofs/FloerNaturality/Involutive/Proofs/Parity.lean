/-
The correction terms of a rational homology sphere agree modulo two.
-/
import Canon.Lemmas.HeegaardFloer.Involutive.Parity
import Canon.Lemmas.FurtherProofs.FloerNaturality.Involutive.Proofs.Sandwich

/-!
# The parity of the correction terms over a rational homology sphere

The lower and the upper involutive correction term differ from the correction term by even integers.

## Main results

* `FurtherProofs.FloerNaturality.correctionTerms_sub_eq`
-/

open scoped Manifold
open HeegaardFloer FloerAnalysis

namespace FurtherProofs.FloerNaturality

/-- **The three correction terms agree modulo two**: over a rational homology sphere, for every
chain map `ι` of degree zero whose square is homotopic to the identity. -/
theorem correctionTerms_sub_eq {X : BasedThreeManifold} {s : X.SpinClass}
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier)
    {deg : DegreeFamily} {n : FloerVertex X Flavour.minus s}
    {gr : n.diagram.spinGenerators s × Flavour.minus.levels → ℤ} {c : ℚ}
    (h : n.IsMinusGrading deg gr c)
    {ι : Module.End (ZMod 2) (n.diagram.spinGenerators s × Flavour.minus.levels →₀ ZMod 2)}
    (hι : n.HasDegree deg n 0 ι) (hh : n.AreHomotopic n (ι ∘ₗ ι) LinearMap.id)
    (hc : IsEquivariantChainMap n.chainU n.chainDifferential n.chainU n.chainDifferential ι)
    {dl d du : ℚ}
    (hdl : Involutive.IsLowerCorrectionTerm n.chainU n.chainDifferential gr ι (c + 2) dl)
    (hd : HeegaardFloer.IsCorrectionTerm n.chainU n.chainDifferential gr (c + 2) d)
    (hdu : Involutive.IsUpperCorrectionTerm n.chainU n.chainDifferential gr ι (c + 2) du) :
    ∃ a b : ℤ, d - dl = 2 * a ∧ du - d = 2 * b := by
  have : Finite n.diagram.Generator := AnalyticBridge.finite_generator n.diagram
  obtain ⟨M, rfl, H, hsq, he, hinv⟩ := exists_isHomotopyInvolution hY h hι hh hc
  exact InvolutiveCone.exists_levelTerms_sub_eq hsq H he hinv hdl hd hdu

end FurtherProofs.FloerNaturality
