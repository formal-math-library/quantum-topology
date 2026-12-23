/-
The structure of a nice diagram behind a type D invariant.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.UpperArcs
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.BorderedBordism
import Canon.Lemmas.BorderedFloer.DiagramTransport
import Canon.Lemmas.BorderedFloer.Transport.Represents
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Analytic.Proofs.Export
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Assembly.Proofs.NiceAdmissible
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Assembly.Proofs.SmallModel
import Canon.Lemmas.FloerTheory.BorderedUniqueness.NiceCode.Proofs.Rectangles
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Orientation
import Canon.Lemmas.FloerTheory.BorderedUniqueness.ReadCode
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Taming.Exists
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Taming.Splitting

/-!
# Nice structures of type D invariants

A type D invariant of a parametrised manifold comes from a nice bordered diagram.  Tamed and
drawn analytically, this is an admissible diagram of the torus circle, nice in its own sense,
whose code is the given one.

These are lemmas of `Canon.Lemmas.FloerTheory.BorderedUniqueness.Assembly.Proofs.NiceStructure`,
over fewer files.

## Main results

* `FloerTheory.BorderedUniqueness.exists_niceStructure`: the analytic diagram and its structure.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Topology BorderedFloer BorderedFloer.CodeGluing BorderedFloer.Gluing HeegaardFloer
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open FloerTheory.BorderedUniqueness

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace FloerTheory.BorderedUniqueness

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [ConnectedSpace M]

/-- The structure for manifolds in the lowest universe. -/
private theorem exists_niceStructure_small {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    [ConnectedSpace M] (ho : Nonempty (Manifold.Orientation (𝓡∂ 3) M)) {φ : ℝ × ℝ → M}
    {n : ℕ} {N : TypeD (Fin n)} (h : IsCFD ((𝓡∂ 3).boundary M) φ N) :
    ∃ (o : Manifold.Orientation (𝓡∂ 3) M) (H : AnalyticBorderedDiagram torusCircle),
      H.Represents o (torusParametrisation φ) ∧ H.angle = AnalyticDiagramTest.directions ∧
        H.IsProvinciallyAdmissible ∧ HasNiceStructure H N := by
  obtain ⟨hφ, g, C, U, a, b, l, m, p₀, edge, low, up, P, X, hd, hn, hc, hi, hδ, hN⟩ := h
  obtain ⟨o, hbm⟩ := exists_isBorderedManifold ho hφ
  obtain ⟨C', U', k, a', b', l', ht, hka, hkb, hkl⟩ := exists_isTameDiagram hφ hd
  obtain ⟨pt, c, w, hcode⟩ := hc
  obtain ⟨e, Hα, Hβ, hs⟩ := exists_isTopologicalSplitting hφ ht hka hkb hkl hcode
  obtain ⟨H, hg, γ, hR, hA, hγ, hcH, -, hnice⟩ :=
    exists_analytic_of_isBorderedCode hbm hd hcode hs
  subst hg
  have hnH := hnice hn
  have hnB := isNiceBordered_of_isNiceBorderedDiagram hγ hnH
  have hsmall : HasSmallFaces p₀ edge P := hasSmallFaces_of_isNiceBorderedDiagram hγ hcH hnH
  refine ⟨o, H, hR, hA, fun v hv _ hpos => isAdmissible_of_isNiceBordered H hnB v hv hpos,
    γ, m, p₀, edge, low, up, P, X, ?_, hi, hδ, hN⟩
  exact
    { loops := hγ
      code := hcH
      smallFaces := hsmall
      loopCode := isLoopCode_of_isBorderedCodeAt hcode hd.isBorderedDiagram hsmall
      up_edge := up_edge hcode hd.isBorderedDiagram
      nice := hnB }

omit [CompactSpace M] [ConnectedSpace M] in
/-- **The structure of a nice diagram.**  A type D invariant of a parametrised manifold is the
structure of a code read off an admissible nice analytic diagram with the standard directions. -/
theorem exists_niceStructure (ho : Nonempty (Manifold.Orientation (𝓡∂ 3) M)) {φ : ℝ × ℝ → M}
    {n : ℕ} {N : TypeD (Fin n)} (h : IsCFD ((𝓡∂ 3).boundary M) φ N) :
    ∃ (o : Manifold.Orientation (𝓡∂ 3) M) (H : AnalyticBorderedDiagram torusCircle),
      H.Represents o (torusParametrisation φ) ∧ H.angle = AnalyticDiagramTest.directions ∧
        H.IsProvinciallyAdmissible ∧ HasNiceStructure H N := by
  obtain ⟨o, hbm⟩ := exists_isBorderedManifold ho h.1
  obtain ⟨Q, _, _, _, _, oQ, ψ, G, hQ, hloc, hint, hpres, hGψ⟩ := hbm.exists_smallModel
  have := hQ.compactSpace
  have := hQ.connectedSpace
  have hψ : ψ = torusParametrisation (G.symm ∘ φ) :=
    funext fun x => G.injective ((hGψ x).trans (G.apply_symm_apply _).symm)
  subst hψ
  obtain ⟨o', H, hR, hA, hP, hN⟩ := exists_niceStructure_small ⟨oQ⟩
    (DiagramTransport.isCFD_of_homeomorph G.symm
      (isBorderedStructure_of_homeomorph G.symm h.1) (fun _ => rfl) h)
  obtain rfl : o' = oQ := orientation_eq_of_isBorderedManifold hR.1 hQ
  exact ⟨o, H, hR.comp_homeomorph G hint (fun y _ => hloc y) (fun y _ => hpres y) hGψ hbm,
    hA, hP, hN⟩

end FloerTheory.BorderedUniqueness

end FurtherProofs.ImmersedCurves
