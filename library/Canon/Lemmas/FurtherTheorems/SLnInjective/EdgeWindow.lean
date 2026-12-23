/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.GermMove
import Canon.Lemmas.FurtherTheorems.SLnInjective.PlacedPoints

/-!
# The coordinates of a face on both sides of an edge

The half-plane chart of a face is a chart of the surface on the half-plane together with the window
across an interior edge at the port, as long as one stays away from the ports of the other sides.

## Main definitions and results

* `FurtherTheorems.SLnInjective.edgeWindow k`: the half-plane with the window at the port.
* `FurtherTheorems.SLnInjective.IsFaceCharts.isOrientedChart_edgeWindow`: the thickened coordinates are
  a chart there.
* `FurtherTheorems.SLnInjective.IsFaceCharts.mem_edgeSet_iff`: the edges are the line in the window.
-/

open scoped Manifold ContDiff Topology
open Set Function Skein

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The part of the plane next to the port of the side `k`: the open half-plane and a window across
the line. -/
def edgeWindow (k : Fin 3) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | 0 < q 0 ∧ |q 1 - portPlace k| < 3 / 2} ∪ {q | |q 0| < 1 / 2 ∧ |q 1 - portPlace k| < 1 / 2}

theorem isOpen_edgeWindow (k : Fin 3) : IsOpen (edgeWindow k) := by
  have h : ∀ i : Fin 2, Continuous fun q : EuclideanSpace ℝ (Fin 2) => q i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
  exact ((isOpen_lt continuous_const (h 0)).inter
    (isOpen_lt ((h 1).sub continuous_const).abs continuous_const)).union
    ((isOpen_lt (h 0).abs continuous_const).inter
      (isOpen_lt ((h 1).sub continuous_const).abs continuous_const))

/-- The squeezed plane keeps the line. -/
theorem toPort_zero_iff {k : Fin 3} {v : EuclideanSpace ℝ (Fin 2)} : toPort k v 0 = 0 ↔ v 0 = 0 :=
  ⟨fun h => strictMono_squeeze.injective (h.trans squeeze_zero.symm),
    fun h => (congrArg squeeze h).trans squeeze_zero⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : Surface.IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S}

namespace IsFaceCharts

variable (hk : IsFaceCharts o lam κ) {f : F} {k : Fin 3}
  (hb : ¬ lam.IsBoundaryEdge (lam.side f k)) {q : EuclideanSpace ℝ (Fin 2)}
include hk hb

/-- In the window the edges are the line, which is the side itself. -/
theorem mem_edgeSet_iff (hq : q ∈ edgeWindow k) {e : E} :
    κ f q ∈ lam.edgeSet e ↔ q 0 = 0 ∧ lam.side f k = e := by
  by_cases h : 0 < q 0
  · exact iff_of_false (hk.notMem_edgeSet f h e) fun h' => h.ne' h'.1
  obtain ⟨h0, h1⟩ := hq.resolve_left fun h' => h h'.1
  obtain ⟨v, rfl⟩ := exists_toPort_eq (abs_lt.1 h0) (abs_lt.1 h1)
  have hmem : ∀ {e'}, κ f (toPort k v) ∈ lam.edgeSet e' → v 0 = 0 := fun {e'} he => by
    refine (hk.toPort_mem_interiorEdgeSet_iff hb v).1 (lam.mem_interiorEdgeSet_iff.2 ⟨⟨e', he⟩, ?_⟩)
    exact disjoint_left.1 ((𝓡∂ 2).disjoint_interior_boundary (M := S))
      (hk.isInteriorPoint_toPort hb v)
  constructor
  · intro he
    have h2 := hmem he
    refine ⟨toPort_zero_iff.2 h2, by_contra fun hne => ?_⟩
    exact disjoint_left.1 (lam.edgeSet_disjoint hne) (hk.toPort_mem_edgeSet h2) he
  · rintro ⟨h2, rfl⟩
    exact hk.toPort_mem_edgeSet (toPort_zero_iff.1 h2)

/-- The chart of the face is injective on the half-plane with the window. -/
theorem injOn_edgeWindow : InjOn (κ f) (edgeWindow k) := by
  have hmix : ∀ {p q : EuclideanSpace ℝ (Fin 2)}, 0 < p 0 → |p 1 - portPlace k| < 3 / 2 →
      |q 0| < 1 / 2 → |q 1 - portPlace k| < 1 / 2 → κ f p = κ f q → 0 < q 0 := by
    intro p q hp hp1 hq0 hq1 h
    by_contra hq
    rcases eq_or_lt_of_le (not_lt.1 hq) with h0 | h0
    · exact hk.notMem_edgeSet f hp _ (h ▸ (hk.mem_edgeSet_iff hb (Or.inr ⟨hq0, hq1⟩)).2 ⟨h0, rfl⟩)
    · obtain ⟨g, l, hne, hs⟩ := exists_second_side hb
      have hg := hk.glued f k g l hne hs (q 0) (abs_lt.1 hq0) (q 1 - portPlace k) (abs_lt.1 hq1)
      have hqe : (!₂[q 0, portPlace k + (q 1 - portPlace k)] : EuclideanSpace ℝ (Fin 2)) = q := by
        ext i
        fin_cases i <;> simp
      rw [hqe] at hg
      obtain ⟨rfl, rfl⟩ := hk.eq_of_pos hp (q := !₂[-q 0, portPlace l - (q 1 - portPlace k)])
        (by simpa using h0) (h.trans hg)
      have h3 : |portPlace l - (q 1 - portPlace k) - portPlace k| < 3 / 2 := hp1
      rw [abs_lt] at h3 hq1
      refine hne (Prod.ext rfl ?_)
      show k = l
      obtain ⟨a, b⟩ := h3
      obtain ⟨c, d⟩ := hq1
      fin_cases k <;> fin_cases l <;>
        first | rfl | (norm_num [portPlace] at a b c d; linarith)
  rintro p (hp | hp) q (hq | hq) h
  · exact hk.injOn f hp.1 hq.1 h
  · exact hk.injOn f hp.1 (hmix hp.1 hp.2 hq.1 hq.2 h) h
  · exact hk.injOn f (hmix hq.1 hq.2 hp.1 hp.2 h.symm) hq.1 h
  · exact hk.injOn_window hb hp hq h

/-- The chart of the face is smooth and preserves orientation on the half-plane with the window. -/
theorem contMDiffAt_edgeWindow (hq : q ∈ edgeWindow k) :
    ContMDiffAt (𝓡 2) (𝓡∂ 2) ∞ (κ f) q ∧
      (Manifold.Orientation.euclidean 2).PreservesAt o (κ f) q := by
  by_cases h : 0 < q 0
  · exact ⟨hk.contMDiffAt f q h, hk.preservesAt f q h⟩
  obtain ⟨h0, h1⟩ := hq.resolve_left fun h' => h h'.1
  rcases eq_or_lt_of_le (not_lt.1 h) with h2 | h2
  · have h3 := hk.interior_port f k hb (q 1 - portPlace k) (abs_lt.1 h1)
    rwa [show (!₂[0, portPlace k + (q 1 - portPlace k)] : EuclideanSpace ℝ (Fin 2)) = q by
      ext i
      fin_cases i <;> simp [h2]] at h3
  · obtain ⟨g, l, hne, hs⟩ := exists_second_side hb
    let τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun q =>
      !₂[0, portPlace k + portPlace l] + -q
    have hτ : κ f =ᶠ[𝓝 q] κ g ∘ τ := by
      have hw := ((isOpen_lt
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.abs
        continuous_const).inter (isOpen_lt (((EuclideanSpace.proj (1 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.sub continuous_const).abs)
        continuous_const)).mem_nhds (show q ∈ {q : EuclideanSpace ℝ (Fin 2) | |q 0| < 1 / 2} ∩
          {q | |q 1 - portPlace k| < 1 / 2} from ⟨h0, h1⟩)
      filter_upwards [hw] with p hp
      have hg := hk.glued f k g l hne hs (p 0) (abs_lt.1 hp.1) (p 1 - portPlace k) (abs_lt.1 hp.2)
      rw [show (!₂[p 0, portPlace k + (p 1 - portPlace k)] : EuclideanSpace ℝ (Fin 2)) = p by
        ext i
        fin_cases i <;> simp] at hg
      refine hg.trans (congrArg (κ g) ?_)
      ext i
      fin_cases i
      · simp [τ]
      · simp [τ]
        ring
    have hτs : ContDiff ℝ ∞ τ := contDiff_const.add contDiff_neg
    have hpos : 0 < τ q 0 := by simpa [τ] using h2
    have hd := (hk.contMDiffAt g _ hpos)
    refine ⟨(hd.comp q hτs.contMDiff.contMDiffAt).congr_of_eventuallyEq hτ, ?_⟩
    refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_ hτ.symm
    refine Manifold.Orientation.PreservesAt.comp (hk.preservesAt g _ hpos) ?_
      (hd.mdifferentiableAt (by simp)) (hτs.contMDiff.mdifferentiableAt (by simp))
    exact Manifold.Orientation.PreservesAt.comp (g := fun p => !₂[0, portPlace k + portPlace l] + p)
      (f := fun p : EuclideanSpace ℝ (Fin 2) => -p)
      (Manifold.Orientation.euclidean_preserves_add_left _ _)
      ((Manifold.Orientation.euclidean_preserves_neg_iff 2).2 even_two q)
      ((contDiff_const.add contDiff_id).contMDiff.mdifferentiableAt (n := ∞) (by simp))
      (contDiff_neg.contMDiff.mdifferentiableAt (n := ∞) (by simp))

/-- **The chart across an interior edge.** -/
theorem isOrientedChart_edgeWindow (ε : Fin 3 → ℝ) :
    IsOrientedChart o (thickChart (κ f) ε) {p | !₂[p 0, p 1] ∈ edgeWindow k} where
  isOpen := (isOpen_edgeWindow k).preimage planeCoordinates.continuous
  contMDiffOn := fun _ hp =>
    (contMDiffAt_thickChart (hk.contMDiffAt_edgeWindow hb hp).1).contMDiffWithinAt
  preservesAt := fun _ hp => preservesAt_thickChart (hk.contMDiffAt_edgeWindow hb hp).1
    (hk.contMDiffAt_edgeWindow hb hp).2
  injOn := SLnInjective.injOn_thickChart (hk.injOn_edgeWindow hb) ε

end IsFaceCharts

end FurtherTheorems.SLnInjective
