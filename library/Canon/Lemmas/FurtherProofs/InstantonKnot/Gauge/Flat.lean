/-
Flat Riemannian manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderRiemann
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Isometry
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ParallelFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ProductConnection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.RegaugeDivergence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.CurvatureTerm

/-!
# Flat manifolds

A Riemannian manifold is flat if its Riemannian curvature is zero.  Its frames need not be parallel.

## Main definition

* `FurtherProofs.InstantonKnot.MetricFrame.IsFlat`: flat manifolds.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsParallel.isFlat`: parallel frames.
* `FurtherProofs.InstantonKnot.MetricFrame.IsFlat.cylinder`: cylinders.
* `FurtherProofs.InstantonKnot.MetricFrame.IsIsometry.isFlat`: isometries.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **A flat manifold**: its Riemannian curvature is zero. -/
def MetricFrame.IsFlat {n : ℕ} (T : MetricFrame I M n) : Prop :=
  ∀ ⦃k : T.Index⦄ ⦃x : M⦄, x ∈ T.source k → ∀ i j, T.riemann k i j x = 0

omit [FiniteDimensional ℝ E] in
/-- A manifold with a parallel frame is flat. -/
theorem MetricFrame.IsParallel.isFlat {n : ℕ} {T : MetricFrame I M n} (hT : T.IsParallel) :
    T.IsFlat := fun _ _ hk => T.riemann_eq_zero hk fun _ hy i j l => by rw [hT.connection hy]; rfl

variable [BoundarylessManifold I M]

/-- **The cylinder over a flat manifold** is flat. -/
theorem MetricFrame.IsFlat.cylinder {n : ℕ} {T : MetricFrame I M n} (hT : T.IsFlat) :
    T.cylinder.IsFlat := by
  intro (k : T.Index) p (hk : p.2 ∈ T.source k) i j
  ext m l
  rw [T.cylinder_riemann hk]
  exact Fin.cases rfl (fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun m => Fin.cases rfl
    (fun l => congrFun (congrFun (hT hk i j) m) l) l) m) j) i

/-- A manifold is flat if there is no curvature on real one-forms. -/
theorem MetricFrame.isFlat_iff {n : ℕ} {T : MetricFrame I M n} :
    T.IsFlat ↔ ∀ i j x, (MetricBundle.trivial T ℝ).forms.curvatureMap i j x = 0 := by
  set G := (MetricBundle.trivial T ℝ).forms
  have h0 {k : T.Index} {x : M} (hk : x ∈ T.source k) (i j : Fin n)
      (a : PiLp 2 fun _ : Fin n => ℝ) (m : Fin n) :
      G.gaugeCurvature k i j x a m = ∑ l, T.riemann k i j x m l • a l := by
    rw [MetricBundle.forms_gaugeCurvature_apply _ hk, MetricBundle.gaugeCurvature_trivial hk]
    exact zero_add _
  refine ⟨fun h i j x => ?_, fun h k x hk i j => ?_⟩
  · have h1 (i j : Fin n) : G.gaugeCurvature (T.index x) i j x = 0 :=
      ContinuousLinearMap.ext fun a => PiLp.ext fun m => by
        rw [h0 (T.mem_source_index x), h (T.mem_source_index x)]
        simp
    simp [MetricBundle.curvatureMap, h1]
  · ext m l
    have h2 := h0 hk i j (WithLp.toLp 2 (Pi.single l 1)) m
    obtain ⟨p, hp⟩ := (G.turn k x).surjective (WithLp.toLp 2 (Pi.single l 1))
    rw [← hp, ← MetricBundle.sum_turn_curvatureMap hk, hp] at h2
    simpa [h, Pi.single_apply] using h2.symm

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [BoundarylessManifold I' N]

/-- **Isometric manifolds** are flat. -/
theorem MetricFrame.IsIsometry.isFlat {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
    {j : OpenPartialHomeomorph N M} (hj : T'.IsIsometry T j) (ht : j.target = univ)
    (hT' : T'.IsFlat) : T.IsFlat := by
  obtain ⟨S, hS, hm, h, -⟩ := hj.exists_regauge
  have h1 : (T.regauge S hS hm).IsFlat := MetricFrame.isFlat_iff.2 fun i l y => by
    have hy : y ∈ j.target := ht ▸ mem_univ y
    have h2 := (h.trivial (V := ℝ)).forms.curvatureMap_eq (j.map_target hy) i l
    rw [j.right_inv hy] at h2
    exact h2.symm.trans (MetricFrame.isFlat_iff.1 hT' i l _)
  intro k x hk i l
  refine Eq.trans ?_ (h1 (k := k) hk i l)
  ext m p
  have h2 (i j m : Fin n) : (T.regauge S hS hm).leviCivita k i j m = T.leviCivita k i j m := by
    funext y
    simp only [MetricFrame.leviCivita, T.bracket_regauge hS hm]
  simp only [MetricFrame.riemann, h2, T.bracket_regauge hS hm, T.gauge_regauge hS hm]

end FurtherProofs.InstantonKnot
