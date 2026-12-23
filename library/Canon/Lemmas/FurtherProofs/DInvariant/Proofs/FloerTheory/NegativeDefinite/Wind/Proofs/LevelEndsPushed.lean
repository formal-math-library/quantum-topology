import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.AdmissibleInside
import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.GenericFamilies
import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.MarkedData
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Plus.Proofs.Assembly

/-!
# The identities of ends at all inner basepoints

With data in which every basepoint is marked, and admissible quadruples at the inner ones, for
generic paths and families the triangles of the first three families obey the identities of ends
in every multiplicity at each inner basepoint.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.holdsForGenericPaths_levelEnds_pushPoints`:
  all inner basepoints. -/

open scoped Manifold ContDiff

open Set Function Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.Surgery
  FloerAnalysis.Surgery.Plus FurtherProofs.DInvariant.FloerAnalysis.Surgery.Plus
  FloerAnalysis.Winding

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} {F : TriangleFrame S t} {a : ℕ} {w : ℝ} {h : IsPush F a w} {ha : 0 < a} {k : ℕ}
  {hk : k ≤ a} {Q K' : Set S} {circ : S → Fin (t + 1)} {lo up : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S} {ε : ℝ} {hε : 0 < ε}
  {hε' : ε ≤ 1} {hs : (h.frame ha hk).IsSmall Q K' circ lo up ch q hε hε'}
  {hS : _root_.Surface.IsOfType S (t + 1) 0 0}
  {hc : ∀ l, l ≠ 0 → IsPreconnected (circleSet ((h.frame ha hk).families hε hε' l))ᶜ}
  {Δ : MultiAnalyticData ((h.frame ha hk).quadruple hs hS hc)}

/-- **The identities of ends at every inner basepoint**, for generic paths and families. -/
theorem holdsForGenericPaths_levelEnds_pushPoints [CompactSpace S]
    (hall : ∀ i (hi : i ≤ a), (h.frame ha hi).IsSmall Q K' circ lo up ch q hε hε')
    (hmarked : ∀ i ≤ a, pushPoint F w a i ∈ Δ.marked) (hfacts : HasPlusTriangleFacts)
    (hadm : IsAdmissibleInside hall hS hc) :
    Δ.HoldsForGenericPaths fun J => Δ.HoldsForGenericTriangleFamilies J fun L _ =>
      ∀ i, 0 < i → i < a → MinusTriangle.LevelEnds (((h.frame ha hk).quadruple hs hS hc).curve 0)
        (((h.frame ha hk).quadruple hs hS hc).curve 1)
        (((h.frame ha hk).quadruple hs hS hc).curve 2) (pushPoint (S := S) F w a i)
        (J 0 1) (J 1 2) (J 0 2) (L 0 1 2) := by
  have hone : ∀ j : {j : Fin a // 0 < (j : ℕ)}, Δ.HoldsForGenericPaths fun J =>
      Δ.HoldsForGenericTriangleFamilies J fun L _ => MinusTriangle.LevelEnds
        (((h.frame ha hk).quadruple hs hS hc).curve 0)
        (((h.frame ha hk).quadruple hs hS hc).curve 1)
        (((h.frame ha hk).quadruple hs hS hc).curve 2)
        (pushPoint (S := S) F w a j.1) (J 0 1) (J 1 2) (J 0 2) (L 0 1 2) := fun j => by
    obtain ⟨P, hP, hQ⟩ := hfacts _ (pushData (hi := j.1.2.le) Δ (hall _ j.1.2.le)
      (hmarked _ j.1.2.le)) rfl (hadm _ j.2 j.1.2)
    refine ⟨P, hP, fun J hJ => ?_⟩
    obtain ⟨G, hG, hK⟩ := hQ J hJ
    exact ⟨G, hG, fun L L' hL hL' => Weighted.TriangleEnds.levelEnds fun N =>
      (hK L L' hL hL' ⟨0, Nat.one_pos⟩).1 0 1 2 (by decide) (by decide) N⟩
  obtain ⟨P, hP, hQ⟩ := holdsForGenericPaths_families_forall hone
  refine ⟨P, hP, fun J hJ => ?_⟩
  obtain ⟨G, hG, hK⟩ := hQ J hJ
  exact ⟨G, hG, fun L L' hL hL' i hi hia => hK L L' hL hL' ⟨⟨i, hia⟩, hi⟩⟩

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
