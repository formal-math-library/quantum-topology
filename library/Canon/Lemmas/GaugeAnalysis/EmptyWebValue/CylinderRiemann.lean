/-
The curvature of a cylinder from that of its slices.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderConnection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Riemann

/-!
# The curvature of a cylinder

In the frames of a cylinder the Riemannian curvature has the components of the slice, and those with
the direction of the line vanish.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.cylinder_riemann`
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] {n : ℕ} (T : MetricFrame I N n) {k : T.Index} {p : ℝ × N}

/-- The Levi-Civita connection of the slice with zero components in the direction of the line. -/
private def slice (k : T.Index) (i j m : Fin (n + 1)) (y : N) : ℝ :=
  Fin.cases 0 (fun i => Fin.cases 0 (fun j => Fin.cases 0 (fun m => T.leviCivita k i j m y) m) j) i

private theorem mdifferentiableAt_slice {y : N} (hk : y ∈ T.source k) (i j m : Fin (n + 1)) :
    MDifferentiableAt I 𝓘(ℝ, ℝ) (T.slice k i j m) y := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h0 : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun _ : N => (0 : ℝ)) y := mdifferentiableAt_const
  refine Fin.cases h0 (fun i => Fin.cases h0 (fun j => Fin.cases h0 (fun m => ?_) m) j) i
  exact (T.contMDiffAt_leviCivita hk i j m).mdifferentiableAt (by simp)

variable [BoundarylessManifold I N]

private theorem leviCivita_cylinder (hk : p.2 ∈ T.source k) (i j m : Fin (n + 1)) :
    T.cylinder.leviCivita k i j m p = T.slice k i j m p.2 := by
  have h1 (i m : Fin (n + 1)) : T.cylinder.bracket k i 0 m p = 0 :=
    (T.cylinder.bracket_swap k i 0 m p).trans (neg_eq_zero.2 (T.cylinder_bracket_zero hk i m))
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.cases ?_ (fun m => ?_) m) j) i <;>
    simp [leviCivita, slice, h1, T.cylinder_bracket_zero hk, T.cylinder_bracket_right_zero hk,
      T.cylinder_bracket_succ hk]

private theorem eventually_leviCivita_cylinder (hk : p.2 ∈ T.source k) (i j m : Fin (n + 1)) :
    T.cylinder.leviCivita k i j m =ᶠ[𝓝 p] fun q => T.slice k i j m q.2 := by
  filter_upwards [(T.cylinder.isOpen_source k).mem_nhds hk] with q hq using
    T.leviCivita_cylinder hq i j m

private theorem frameDeriv_leviCivita_cylinder (hk : p.2 ∈ T.source k) (i j m l : Fin (n + 1)) :
    frameDeriv (T.cylinder.gauge k) j (T.cylinder.leviCivita k i m l) p =
      Fin.cases 0 (fun j => frameDeriv (T.gauge k) j (T.slice k i m l) p.2) j := by
  have h1 : frameDeriv (T.cylinder.gauge k) j (T.cylinder.leviCivita k i m l) p =
      frameDeriv (T.cylinder.gauge k) j (fun q => T.slice k i m l q.2) p :=
    congrArg (fun L : TangentSpace (𝓘(ℝ, ℝ).prod I) p →L[ℝ] ℝ => L (T.cylinder.gauge k j p))
      (T.eventually_leviCivita_cylinder hk i m l).mfderiv_eq
  rw [h1, cylinder_gauge]
  refine Fin.cases ?_ (fun j => ?_) j
  · exact frameDeriv_cylinderFrame_zero_comp_snd (T.mdifferentiableAt_slice hk i m l)
  · exact frameDeriv_cylinderFrame_succ_comp_snd (T.mdifferentiableAt_slice hk i m l) j

/-- **The curvature of a cylinder.** -/
theorem cylinder_riemann (hk : p.2 ∈ T.source k) (i j m l : Fin (n + 1)) :
    T.cylinder.riemann k i j p m l = Fin.cases 0 (fun i => Fin.cases 0 (fun j => Fin.cases 0
      (fun m => Fin.cases 0 (fun l => T.riemann k i j p.2 m l) l) m) j) i := by
  have h1 (i m : Fin (n + 1)) : T.cylinder.bracket k i 0 m p = 0 :=
    (T.cylinder.bracket_swap k i 0 m p).trans (neg_eq_zero.2 (T.cylinder_bracket_zero hk i m))
  have h2 (i m l : Fin (n + 1)) (j : Fin n) (h : T.slice k i m l = fun _ => 0) :
      frameDeriv (T.gauge k) j (T.slice k i m l) p.2 = 0 := by
    rw [h]
    exact frameDeriv_fun_const _ _ _ _
  simp only [riemann, frameDeriv_leviCivita_cylinder T hk, leviCivita_cylinder T hk]
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.cases ?_ (fun m => Fin.cases ?_
    (fun l => ?_) l) m) j) i <;>
    simp only [slice, h1, T.cylinder_bracket_zero hk, T.cylinder_bracket_right_zero hk,
      T.cylinder_bracket_succ hk, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, zero_mul,
      mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_eq_zero,
      Finset.sum_const_zero]
  · exact Fin.cases rfl (fun j => h2 0 m l j rfl) j
  · exact h2 0 m l i rfl
  · exact (congrArg₂ (· - ·) (h2 i.succ 0 l j rfl) (h2 j.succ 0 l i rfl)).trans (sub_zero 0)
  · exact (congrArg₂ (· - ·) (h2 i.succ m.succ 0 j rfl) (h2 j.succ m.succ 0 i rfl)).trans
      (sub_zero 0)
  · rfl

end FurtherProofs.InstantonKnot.MetricFrame

end
