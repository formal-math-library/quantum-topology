/-
Square integrable functions which correspond to each other along a map.
-/
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Corresponding square integrable functions

Square integrable functions on two spaces are compared along a map and a field of linear maps.  The
elements whose functions correspond to each other almost everywhere form a closed set.
-/

open Filter Topology MeasureTheory

namespace FurtherProofs.InstantonKnot

/-- Square integrable functions which correspond almost everywhere form a closed set. -/
theorem isClosed_setOf_ae_eq {X Y V W E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {ν : Measure Y}
    (a : E →L[ℝ] Lp V 2 μ) (b : E →L[ℝ] Lp W 2 ν) {r : Y → X} (hr : Tendsto r (ae ν) (ae μ))
    (L : Y → V →L[ℝ] W) : IsClosed {J | b J =ᵐ[ν] fun y => L y (a J (r y))} := by
  refine IsSeqClosed.isClosed fun J J₀ hJ hJJ₀ => ?_
  have h1 := tendstoInMeasure_of_tendsto_Lp ((a.continuous.tendsto J₀).comp hJJ₀)
  obtain ⟨k, hk, hak⟩ := h1.exists_seq_tendsto_ae
  have h2 := tendstoInMeasure_of_tendsto_Lp
    (((b.continuous.tendsto J₀).comp hJJ₀).comp hk.tendsto_atTop)
  obtain ⟨m, hm, hbm⟩ := h2.exists_seq_tendsto_ae
  filter_upwards [hr.eventually hak, hbm, ae_all_iff.2 hJ] with y h3 h4 h5
  refine tendsto_nhds_unique h4 (Tendsto.congr (fun i => (h5 (k (m i))).symm) ?_)
  exact ((L y).continuous.tendsto _).comp (h3.comp hm.tendsto_atTop)

end FurtherProofs.InstantonKnot
