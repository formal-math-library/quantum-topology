import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Generators
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.GradingAgreement.Realised
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.GradingDefect.Proofs.Relocation

/-!
# Realised pointed diagrams

A pointed diagram with one basepoint whose circles and basepoint a diagram of an oriented manifold
realises with the sign one is a pointed diagram of that manifold.  No condition on holomorphic
spheres is needed, so the windings of a frame are pointed diagrams of the manifolds that realise
them.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.isDiagramOf_of_isRealisedBy`: the
  bridge.
*
  `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.IsSmallTranslate.isDiagramOf_diagram`:
  for windings. -/

open scoped Manifold ContDiff

open Set Function HeegaardFloer FloerAnalysis FurtherProofs.DInvariant.FloerTheory.GradingAgreement

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

open _root_.FloerTheory.TorsionNonvanishing

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- **A realised pair is a pointed diagram of the manifold.** -/
theorem isDiagramOf_of_isRealisedBy {P : PointedDiagram} (hk : P.k = 1) (i : Fin P.k)
    {D : AnalyticDiagram o} (h : IsRealisedBy P.lower P.upper (P.w i) 1 D) : P.IsDiagramOf o := by
  obtain ⟨g, k, d, hd₁, hd, S, hS, a, b, w, ha, hb, hA, hB, htr, hw, hwm, hla, hub⟩ := P
  obtain rfl : k = 1 := hk
  obtain rfl : g = d := by omega
  obtain ⟨hg, e, he, hl, hu, hz⟩ := h
  refine ⟨D.lowerBody, D.upperBody, D.inclusion ∘ e, ?_⟩
  have key := GradingDefect.isComplexHeegaardDiagram_of_range_eq (g := g) (a := a) (b := b) hg
    (fun x => by simpa using he x) ha hb hl hu hz
  have hwi : (fun _ : Fin 1 => (D.inclusion ∘ e) (w i)) = (D.inclusion ∘ e) ∘ w :=
    funext fun m => congrArg _ (congrArg w (@Subsingleton.elim (Fin 1) _ i m))
  exact hwi ▸ key

namespace WindFrame.IsSmallTranslate

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d k : ℕ}
  {F : WindFrame X d k} {n : ℤ} {h : Fin d → ℝ → ℝ} {A : Finset (Fin k)}

/-- **A realised winding is a pointed diagram of the manifold.** -/
theorem isDiagramOf_diagram (hh : F.IsSmallTranslate n h) (hd : 0 < d)
    (hA : IsPreconnected (Manifold3.circleSet (F.family A n h))ᶜ) {p : X}
    (hp : p ∉ Manifold3.circleSet F.lower ∪ Manifold3.circleSet (F.family A n h))
    {D : AnalyticDiagram o} (hD : IsRealisedBy F.lower (F.family A n h) p 1 D) :
    (hh.diagram hd A hA p hp).IsDiagramOf o :=
  isDiagramOf_of_isRealisedBy (P := hh.diagram hd A hA p hp) rfl ⟨0, Nat.one_pos⟩ hD

end WindFrame.IsSmallTranslate

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

end
