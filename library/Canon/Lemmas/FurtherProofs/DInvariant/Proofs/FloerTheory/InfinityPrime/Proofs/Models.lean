import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxPentagonData
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityPrime.Proofs.CopyRegions
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityPrime.Proofs.ModelTriangle
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Proofs.TriangleModels

/-!
# Signed inequalities of frames from models

A frame in general position with admissible coarse picture has far data, finitely many weighted
points and a bound on the width below which its quadruples, with data shared with the auxiliary
family, are admissible models of the surgery triangle with regions at the copies.  So the weighted
counts of these models give the signed inequality at all small widths of the frame.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.hasSignedTriangles_of_modelCounts`: the
  passage from models to frames.
-/

open scoped Manifold ContDiff Topology ENNReal

open Set Function Manifold3 HeegaardFloer FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.DInvariant.FloerAnalysis.Surgery

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.InfinityPrime

open _root_.FloerTheory.InfinityPrime

/-- **The signed inequality of a frame from its models**: it suffices to find their weighted
counts at the admissible models of small width whose data come from the five families and whose
copies are joined by regions of small translates. -/
theorem hasSignedTriangles_of_modelCounts {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] [CompactSpace S] {t : ℕ} [Fact (1 ≤ (3 : ℝ≥0∞))]
    [Fact (1 ≤ (4 : ℝ≥0∞))]
    (F : TriangleFrame S t) {q : ℕ} (hq : q.Prime)
    (hmodel : ∀ (hS : _root_.Surface.IsOfType S (t + 1) 0 0) (Q K : Set S)
      (circ : S → Fin (t + 1)) (lo hi : S → ℝ)
      (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q' : S → ZMod 4 → S),
      HS.IsFarData F.lower F.coarseSystem Q K circ lo hi ch q' →
      ∀ (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1), ε < 1 / 32 → ε ≤ F.radius / 2 →
      ∀ (h : F.IsAuxSmall Q K circ lo hi ch q' hε hε')
        (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)
        (P : MultiAnalyticData (TriangleFrame.auxPentagon h hS hc)) (z : Finset S)
        (O : Set (EndomorphismPath 𝓘(ℝ, Fin (F.quadruple h.isSmall hS hc).d → ℂ)
          (SymmetricProductSpace (F.quadruple h.isSmall hS hc).Surface
            (F.quadruple h.isSmall hS hc).d)))
        (g : (F.quadruple h.isSmall hS hc).Generator 0 1 ⊕
            (F.quadruple h.isSmall hS hc).Generator 0 3 ≃
          (F.quadruple h.isSmall hS hc).Generator 0 2),
        (F.quadruple h.isSmall hS hc).IsAdmissible →
        (∀ φ, (F.quadruple h.isSmall hS hc).IsMultiPeriodicDomain φ → ∑ p ∈ z, φ p = 0) →
        TriangleModel (h.quadrupleData P) F.coarseSystem Q K circ lo hi ch q' z O
          (h.isSmall.topFirst hS hc) (h.isSmall.topSecond hS hc) g →
        (∀ x, HasCopyRegions x (h.isSmall.topFirst hS hc) (g (Sum.inl x))) →
        (∀ y, HasCopyRegions (g (Sum.inr y)) (h.isSmall.topSecond hS hc) y) →
        (∀ j (hj : (0 : Fin 4) ≠ j), ∃ M : BordismB.ClosedOrientedManifold 3,
          IsRationalHomologySphere (𝓡 3) M.carrier ∧
            ((F.quadruple h.isSmall hS hc).pair 0 j hj).IsDiagramOf M.orientation) →
        HasModelCounts (h.quadrupleData P) (h.isSmall.topFirst hS hc) (h.isSmall.topSecond hS hc) g
          ⟨0, Nat.one_pos⟩ q) :
    HasSignedTriangles F q := fun haux hS hcoarse => by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨z, hzoff, hzmeet, hzsum⟩ := F.exists_weighted_points hcoarse
  obtain ⟨Q, K, circ, lo, hi, ch, q', hEQ, hfar, ε₁, hε₁, hsmall⟩ :=
    F.exists_isSmall (z.finite_toSet.insert F.base) (mem_insert _ _)
      (insert_subset ⟨mem_univ _, fun hm => hm.elim F.base_notMem F.base_notMem_coarse⟩ hzoff)
  obtain ⟨ε₂, hε₂, hmodels⟩ := hasTriangleModels_of_fredholm F hp hp'
    (fun _ Δ _ _ _ hij hjl hil =>
      Δ.hasTriangleFredholm_and_index_complexStructurePath hp hp' hij hjl hil 1)
    hS hcoarse Q K circ lo hi ch q' hfar z ((subset_insert _ _).trans hEQ) hzmeet hzsum
  obtain ⟨ε₃, hε₃, hauxsmall⟩ := F.exists_isAuxSmall_of_farData haux hfar
  obtain ⟨ε₄, hε₄, hregions⟩ := exists_copyRegions F hS hfar hcoarse
  refine ⟨Q, K, circ, lo, hi, ch, q',
    min (min ε₁ ε₂) (min (min ε₃ ε₄) (min (1 / 32) (F.radius / 2))),
    lt_min (lt_min hε₁ hε₂)
      (lt_min (lt_min hε₃ hε₄) (lt_min (by norm_num) (half_pos F.radius_pos))),
    fun ε hε hε' hlt => ?_⟩
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₆⟩, h₄, h₅⟩ := hlt
  have h := hsmall ε hε hε' h₁
  refine ⟨h, fun hc hpairs => ?_⟩
  obtain ⟨hadm, hvan, hO⟩ := hmodels ε hε hε' h₂ h hc
  have h' := hauxsmall ε hε hε' h₃ h
  obtain ⟨P⟩ := MultiDiagram.nonempty_multiAnalyticData (TriangleFrame.auxPentagon h' hS hc)
  obtain ⟨g, hgw, hgs⟩ := h.exists_matching hS hc
  obtain ⟨O, H⟩ := hO (h'.quadrupleData P) g hgw hgs
  obtain ⟨hfirst, hsecond⟩ := hregions ε hε hε' h₆ h hc
  refine ⟨h'.quadrupleData P, hasSignedTriangle_of_counts H rfl hadm ⟨0, Nat.one_pos⟩ hpairs hq
    (hmodel hS Q K circ lo hi ch q' hfar ε hε hε' h₄ h₅.le h' hc P z O g hadm hvan H
      (fun x => ?_) (fun y => ?_) hpairs)⟩
  · obtain ⟨s, hs⟩ := exists_reading x
    obtain ⟨u, hu⟩ := exists_reading (g (Sum.inl x))
    exact hfirst x _ s u hs hu (hgw (Sum.inl x) s u hs hu)
  · obtain ⟨s, hs⟩ := exists_reading y
    obtain ⟨u, hu⟩ := exists_reading (g (Sum.inr y))
    exact hsecond y _ s u hs hu (hgw (Sum.inr y) s u hs hu)

end FurtherProofs.DInvariant.FloerTheory.InfinityPrime

end
