/-
Lemmas only: the hat inequality modulo a prime at the quadruples of a generic surgery frame.
-/
import Canon.Lemmas.FloerTheory.InfinityPrime.Proofs.CopyRegions
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleModels
import Canon.Lemmas.FurtherProofs.LensSpaceIntegral.Proofs.HatModel
import Canon.Lemmas.FurtherProofs.SignedTriangle.Proofs.FrameLaws
import Canon.Lemmas.FurtherProofs.SignedTriangle.Proofs.TopCounts

/-!
# The hat inequality of a surgery frame

The quadruples of a generic frame of the surgery triangle are models with weighted counts modulo a
prime, so their hat complexes with signs satisfy the inequality of the triangle.

## Main results

* `FurtherProofs.LensSpaceIntegral.exists_hatTriangles`: the inequality at small widths.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.Surgery
open FloerTheory.InfinityPrime FurtherProofs.SignedTriangle

noncomputable section

namespace FurtherProofs.LensSpaceIntegral

/-- **The hat inequality of a frame**: for some far data and all small widths the quadruples of a
generic frame with admissible coarse picture, with pairs of the lower circles diagrams of rational
homology spheres, have data with the hat inequality modulo a prime. -/
theorem exists_hatTriangles {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] [CompactSpace S] {t : ℕ} (F : TriangleFrame S t) (haux : F.IsAuxGeneric)
    (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
    (hcoarse : ∀ φ,
      IsPeriodicDomain univ (circleSet F.lower) (circleSet F.coarseSystem) {F.base} φ →
      (∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), 0 ≤ φ v) →
      ∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), φ v = 0) {q : ℕ} (hq : q.Prime) :
    ∃ (Q K : Set S) (circ : S → Fin (t + 1)) (lo hi : S → ℝ)
      (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q' : S → ZMod 4 → S) (ε₀ : ℝ),
      0 < ε₀ ∧ ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ →
        ∃ h : F.IsSmall Q K circ lo hi ch q' hε hε',
          ∀ hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ,
            (∀ j (hj : (0 : Fin 4) ≠ j), ∃ M : BordismB.ClosedOrientedManifold 3,
              IsRationalHomologySphere (𝓡 3) M.carrier ∧
                ((F.quadruple h hS hc).pair 0 j hj).IsDiagramOf M.orientation) →
            ∃ Δ : MultiAnalyticData (F.quadruple h hS hc), HasHatTriangle Δ q := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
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
  obtain ⟨hadm, -, hO⟩ := hmodels ε hε hε' h₂ h hc
  have h' := hauxsmall ε hε hε' h₃ h
  obtain ⟨P⟩ := nonempty_multiAnalyticData (TriangleFrame.auxPentagon h' hS hc)
  obtain ⟨g, hgw, hgs⟩ := h.exists_matching hS hc
  obtain ⟨O, H⟩ := hO (h'.quadrupleData P) g hgw hgs
  obtain ⟨hfirst, hsecond⟩ := hregions ε hε hε' h₆ h hc
  have hε8 : ε < 1 / 8 := h₄.trans (by norm_num)
  -- transported signs in common frames
  obtain ⟨f, T, hT⟩ := exists_multiDiagramFrames (TriangleFrame.auxPentagon h' hS hc)
  obtain ⟨s, hs, hins⟩ :=
    FloerAnalysis.Orientation.exists_isSignSystem_insertion (F.quadruple h hS hc).d
  obtain ⟨sgn, hsgn⟩ := FarFloer.Signs.exists_isTriangleSignSystem hs hins
  refine ⟨h'.quadrupleData P, hasHatTriangle_of_counts H rfl hadm ⟨0, Nat.one_pos⟩ hpairs hq
    (hasModelCounts_of_topCounts (h'.quadrupleData P) sgn (extendsLocally_modelFrames h' hS hc T hT)
      hs hins rfl hadm hsgn (hasTopCounts_model (hε8 := hε8) h' h₄ h₅.le P T hT hs hins hsgn
        (hasPlumbedSums_quadruple (h'.auxQuadrupleData hε8 P) sgn _ hs hins _ _ _ rfl
          (F.auxQuadruple_isAdmissible hS hε hε' hε8 h.le_radius hc) hsgn) q)
      (hasPlumbedSums_quadruple _ sgn _ hs hins _ _ _ rfl hadm hsgn) (fun x => ?_) fun y => ?_)⟩
  · obtain ⟨s, hs⟩ := exists_reading x
    obtain ⟨u, hu⟩ := exists_reading (g (Sum.inl x))
    exact hfirst x _ s u hs hu (hgw (Sum.inl x) s u hs hu)
  · obtain ⟨s, hs⟩ := exists_reading y
    obtain ⟨u, hu⟩ := exists_reading (g (Sum.inr y))
    exact hsecond y _ s u hs hu (hgw (Sum.inr y) s u hs hu)

end FurtherProofs.LensSpaceIntegral
