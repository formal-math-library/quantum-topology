import Canon.Bridge.Proofs.WRT.WittenValueUnique
import Canon.Lemmas.ComplementaryLemmas.PlumbingInvariant
import Canon.Lemmas.Kirby.PositiveCores.Reorient
import Canon.Lemmas.Kirby.SurgeryExamples

/-!
# The invariant of Witten, Reshetikhin and Turaev of a plumbed manifold

The quotient `Plumbing.Graph.wrtValue` of the surgery sums of a plumbing tree is the only value of
the invariant, at the root `WRT.wittenRoot k`, of the link of the tree and of the plumbed manifold.

## Main results

* `FurtherNotions.PlumbingWRT.isLinkValue_wittenRoot_iff`: the value of the link of a tree.
* `FurtherNotions.PlumbingWRT.isValue_wittenRoot_iff`: the value of the plumbed manifold.
-/

open Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.PlumbingWRT

variable {s : ℕ} {Γ : Plumbing.Graph s}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) s}

/-- **The value of the link of a plumbing tree** is the quotient of its surgery sums. -/
theorem isLinkValue_wittenRoot_iff (hL : Plumbing.IsChainedLink Γ.graph L)
    (hM : L.linkingMatrix Γ.weight = Γ.linkingMatrix) {k : ℕ} (hk : 2 ≤ k) {τ : ℂ} :
    WRT.IsLinkValue k (WRT.wittenRoot k) ⟨L, Γ.weight⟩ τ ↔ τ = Γ.wrtValue k := by
  rw [WRT.isLinkValue_iff_of_two_le hk]
  refine ⟨?_, ?_⟩
  · rintro ⟨D, o, f, hD, rfl⟩
    exact ComplementaryLemmas.PlumbingInvariant.diagramInvariant_wittenRoot hL hM hk hD
  · rintro rfl
    obtain ⟨D, o, f, hD⟩ := WRT.exists_isFramedDiagramOfSphere ⟨L, Γ.weight⟩
    exact ⟨D, o, f, hD,
      (ComplementaryLemmas.PlumbingInvariant.diagramInvariant_wittenRoot hL hM hk hD).symm⟩

/-- **The invariant of a plumbed manifold** is the quotient of the surgery sums of its tree. -/
theorem isValue_wittenRoot_iff {T : Knot.Tube L} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    {o : Manifold.Orientation (𝓡 3) M} {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (h : Γ.IsPlumbingPresentation T o φ) {k : ℕ} (hk : 2 ≤ k) {τ : ℂ} :
    WRT.IsValue k (WRT.wittenRoot k) M o τ ↔ τ = Γ.wrtValue k := by
  obtain ⟨hf, ⟨e, he⟩, hg, ho⟩ := h.2.2.isSurgeryExterior h.1.2
  have hs : Kirby.IsSurgery ⟨L, Γ.weight⟩ M o := ⟨inferInstance, T, hf, e, φ, he, hg, ho⟩
  have : CompactSpace M := hs.compactSpace
  have hv : WRT.IsValue k (WRT.wittenRoot k) M o (Γ.wrtValue k) :=
    ⟨s, _, hs, (isLinkValue_wittenRoot_iff h.1.1 h.2.1 hk).2 rfl⟩
  obtain ⟨a, ha, hka⟩ := WRT.exists_wittenRoot_eq_neg hk
  rw [hka] at hv ⊢
  let N : BordismB.ClosedOrientedManifold 3 := { carrier := M, orientation := o }
  exact ⟨fun hτ => WRT.IsValue.eq_of_areOrientedHomeomorphic (M := N) (M' := N)
    (Or.inr ⟨hk, ha⟩) hτ hv (Canon.AreOrientedHomeomorphic.refl _), fun hτ => hτ ▸ hv⟩

end FurtherNotions.PlumbingWRT
