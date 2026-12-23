import Canon.Lemmas.FloerAnalysis.NICE.SurfaceHarmonic
import Canon.Published2.RiemannSurface.Harmonic

/-!
# Harmonic and subharmonic functions on a Riemann surface

The proofs read a real function on a Riemann surface in the preferred charts, as the official notion
does.  Their subharmonic functions are tested on relatively compact open sets, which may have
several components and may have no boundary; the official ones are tested on relatively compact
domains with a boundary.  The two notions differ only on open sets that contain a whole compact
component of the surface: there the first one never holds.

## Main results

* `Published2.Links.RiemannSurface.harmonicInCharts_iff`: harmonic functions.
* `Published2.Links.RiemannSurface.belowHarmonic_iff`: subharmonic functions.
* `Published2.Links.RiemannSurface.belowHarmonic_iff_isSubharmonicOn`: the case of a connected
  surface.
-/

open Set TopologicalSpace

namespace Published2.Links.RiemannSurface

open Published2.RiemannSurface (IsHarmonicOn IsSubharmonicOn)
open FloerAnalysis (HarmonicInCharts BelowHarmonic)

/-- The boundary of a component of an open set in a locally connected space lies in the boundary of
the set. -/
theorem frontier_connectedComponentIn_subset {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] {V : Set X} (hV : IsOpen V) (x : X) :
    frontier (connectedComponentIn V x) ⊆ frontier V := by
  intro y hy
  rw [hV.connectedComponentIn.frontier_eq] at hy
  rw [hV.frontier_eq]
  refine ⟨closure_mono (connectedComponentIn_subset V x) hy.1, fun hyV => hy.2 ?_⟩
  obtain ⟨z, hzy, hzx⟩ := mem_closure_iff.1 hy.1 _ (hV.connectedComponentIn (x := y))
    (mem_connectedComponentIn hyV)
  rw [connectedComponentIn_eq hzx, ← connectedComponentIn_eq hzy]
  exact mem_connectedComponentIn hyV

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [_root_.RiemannSurface S]

/-- **Harmonic functions agree**: on every set of points of a Riemann surface a real function is
harmonic in the charts of the proofs exactly when it is harmonic in the official sense. -/
theorem harmonicInCharts_iff (h : S → ℝ) (W : Set S) : HarmonicInCharts h W ↔ IsHarmonicOn h W :=
  Iff.rfl

/-- **Subharmonic functions.**  On an open subset `O` of a Riemann surface a function is subharmonic
in the sense of the proofs exactly when it is so in the official sense and `O` contains no compact
component of the surface. -/
theorem belowHarmonic_iff (O : Opens S) (v : S → ℝ) :
    BelowHarmonic (O : Set S) v ↔
      IsSubharmonicOn v O ∧ ∀ C : Set S, IsClopen C → IsCompact C → C ⊆ O → C = ∅ := by
  constructor
  · refine fun hv => ⟨⟨hv.1, fun V hV _ hc hO _ h hh hV' hf => hv.2 V h hV hc hO hh hV' hf⟩,
      fun C hC hc hO => eq_empty_of_forall_notMem fun x hx => ?_⟩
    have hcl := hC.1.closure_eq
    have := hv.2 C (fun _ => v x - 1) hC.2 (hcl.symm ▸ hc) (hcl.symm ▸ hO) continuousOn_const
      (FloerAnalysis.harmonicInCharts_const _) (by simp [hC.frontier_eq]) x hx
    linarith
  · rintro ⟨hv, hO⟩
    refine ⟨hv.1, fun V h hV hc hVO hh hhV hf x hx => ?_⟩
    have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
    set C := connectedComponentIn V x
    have hxC : x ∈ C := mem_connectedComponentIn hx
    have hCV : C ⊆ V := connectedComponentIn_subset V x
    have hCc : IsCompact (closure C) := hc.of_isClosed_subset isClosed_closure (closure_mono hCV)
    have hfr : frontier C ⊆ frontier V := frontier_connectedComponentIn_subset hV x
    refine hv.2 C hV.connectedComponentIn (isConnected_connectedComponentIn_iff.2 hx) hCc
      ((closure_mono hCV).trans hVO) (nonempty_iff_ne_empty.2 fun he => ?_) h
      (hh.mono (closure_mono hCV)) (hhV.mono hCV) (fun y hy => hf y (hfr hy)) x hxC
    have hclopen : IsClopen C := isClopen_iff_frontier_eq_empty.2 he
    exact (hO C hclopen (hclopen.1.closure_eq ▸ hCc)
      (hCV.trans (subset_closure.trans hVO))).subset hxC

/-- **Subharmonic functions on a connected surface.**  On an open subset of a connected Riemann
surface, other than the whole of a compact one, the two notions agree. -/
theorem belowHarmonic_iff_isSubharmonicOn [ConnectedSpace S] (O : Opens S) (v : S → ℝ)
    (hO : (O : Set S) = univ → ¬ CompactSpace S) :
    BelowHarmonic (O : Set S) v ↔ IsSubharmonicOn v O := by
  refine (belowHarmonic_iff O v).trans (and_iff_left fun C hC hc hCO => ?_)
  refine (isClopen_iff.1 hC).resolve_right fun he => ?_
  subst he
  exact hO (univ_subset_iff.1 hCO) ⟨hc⟩

end Published2.Links.RiemannSurface
