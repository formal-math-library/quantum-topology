/-
The Riemannian curvature of a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderConnection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Riemann

/-!
# The curvature of a cylinder

The Riemannian curvature of a cylinder is that of its slice.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.cylinder_riemann`.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- **The Riemannian curvature of a cylinder** is that of its slice. -/
theorem cylinder_riemann {n : ℕ} (T : MetricFrame I M n) {k : T.Index} {p : ℝ × M}
    (hk : p.2 ∈ T.source k) (i j m l : Fin (n + 1)) :
    T.cylinder.riemann k i j p m l = Fin.cases 0 (fun i => Fin.cases 0 (fun j =>
      Fin.cases 0 (fun m => Fin.cases 0 (T.riemann k i j p.2 m) l) m) j) i := by
  -- the brackets and the connection come from the slice
  let B (i j m : Fin (n + 1)) : M → ℝ := Fin.cases 0 (fun i => Fin.cases 0 (fun j =>
    Fin.cases 0 (fun m => T.bracket k i j m) m) j) i
  let Γ (i j m : Fin (n + 1)) : M → ℝ := Fin.cases 0 (fun i => Fin.cases 0 (fun j =>
    Fin.cases 0 (fun m => T.leviCivita k i j m) m) j) i
  have h1 {q : ℝ × M} (hq : q.2 ∈ T.source k) (i j m : Fin (n + 1)) :
      T.cylinder.bracket k i j m q = B i j m q.2 := by
    refine Fin.cases (T.cylinder_bracket_zero hq j m) (fun i => ?_) i
    refine Fin.cases ?_ (fun j => ?_) j
    · exact (T.cylinder.bracket_swap k _ 0 m q).trans
        (neg_eq_zero.2 (T.cylinder_bracket_zero hq _ m))
    · exact Fin.cases (T.cylinder_bracket_right_zero hq _ _)
        (fun m => T.cylinder_bracket_succ hq i j m) m
  have h2 {q : ℝ × M} (hq : q.2 ∈ T.source k) (i j m : Fin (n + 1)) :
      T.cylinder.leviCivita k i j m q = Γ i j m q.2 := by
    show (T.cylinder.bracket k i j m q - T.cylinder.bracket k j m i q +
      T.cylinder.bracket k m i j q) / 2 = _
    rw [h1 hq, h1 hq, h1 hq]
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      refine Fin.cases ?_ (fun m => ?_) m <;> simp [B, Γ, leviCivita]
  have h3 (i m l : Fin (n + 1)) : MDifferentiableAt I 𝓘(ℝ, ℝ) (Γ i m l) p.2 := by
    refine Fin.cases mdifferentiableAt_const (fun i => ?_) i
    refine Fin.cases mdifferentiableAt_const (fun m => ?_) m
    refine Fin.cases mdifferentiableAt_const (fun l => ?_) l
    exact (T.contMDiffAt_leviCivita hk i m l).mdifferentiableAt (by simp)
  have h4 (a i m l : Fin (n + 1)) :
      frameDeriv (T.cylinder.gauge k) a (T.cylinder.leviCivita k i m l) p =
        Fin.cases (0 : ℝ) (fun a => frameDeriv (T.gauge k) a (Γ i m l) p.2) a := by
    have h5 : T.cylinder.leviCivita k i m l =ᶠ[𝓝 p] fun q => Γ i m l q.2 := by
      filter_upwards [continuousAt_snd.eventually ((T.isOpen_source k).mem_nhds hk)] with q hq
        using h2 hq i m l
    rw [cylinder_gauge, frameDeriv, h5.mfderiv_eq]
    exact Fin.cases (frameDeriv_cylinderFrame_zero_comp_snd (h3 i m l))
      (fun a => frameDeriv_cylinderFrame_succ_comp_snd (h3 i m l) a) a
  have h5 (a : Fin n) : frameDeriv (T.gauge k) a (0 : M → ℝ) p.2 = 0 :=
    frameDeriv_fun_const _ _ _ _
  simp only [riemann, h4, h1 hk, h2 hk]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    refine Fin.cases ?_ (fun m => ?_) m <;> refine Fin.cases ?_ (fun l => ?_) l <;>
    simp [B, Γ, riemann, Fin.sum_univ_succ, h5]

end FurtherProofs.InstantonKnot.MetricFrame
