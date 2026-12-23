/-
The bounds of a family of holonomy perturbations along lines of connections.
-/
import Canon.InstantonFloer.Closed.Perturbation

/-!
# Bounds along lines

* `InstantonFloer.Closed.PerturbationFamily.smooth_along`: cylinder functions and gradients are
  smooth along lines of connections.
* `InstantonFloer.Closed.PerturbationFamily.bound_grad`: the weights dominate all derivatives of
  the gradients along lines in the supremum norm, uniformly in the connection.
-/

open scoped Manifold ContDiff Quaternion

noncomputable section

namespace InstantonFloer.Closed

namespace PerturbationFamily

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)

/-- Cylinder functions and gradients are smooth along lines of connections. -/
theorem smooth_along (i : ℕ) (A b : Form M) (hA : IsConnection A) (hb : IsConnection b) :
    ContDiff ℝ ∞ (fun s : ℝ => (P.data i).eval e (A + s • b)) ∧
      ∀ a x, ContDiff ℝ ∞ fun s : ℝ => P.grad i (A + s • b) a x := by
  have hc : ContDiff ℝ ∞ fun s : ℝ => fun _ : Fin 1 => s := contDiff_pi.2 fun _ => contDiff_id
  obtain ⟨h1, h2⟩ := P.smooth i 1 A (fun _ => b) hA fun _ => hb
  refine ⟨by simpa [Function.comp_def] using h1.comp hc, fun a x => ?_⟩
  have h3 : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 3)) ∞
      fun s : ℝ => ((fun _ : Fin 1 => s), x) := hc.contMDiff.prodMk contMDiff_const
  simpa [Function.comp_def] using ((h2 a).comp h3).contDiff

/-- The weights dominate all derivatives of the gradients along lines in the supremum norm,
uniformly in the connection. -/
theorem bound_grad (j : ℕ) : ∃ K, ∀ i A b, IsConnection A → IsConnection b → HasCBound e 0 1 b →
    HasCBound e 0 (K * P.weight i)
      fun a x => _root_.iteratedDeriv j (fun s : ℝ => P.grad i (A + s • b) a x) 0 := by
  obtain ⟨K, hK⟩ := P.bound_grad_smooth j 0
  refine ⟨K, fun i A b hA hb hb1 => ?_⟩
  have := P.compactSpace
  choose C hC using fun a => isCompact_univ.exists_bound_of_continuousOn
    (hA a).1.continuous.continuousOn
  have h := hK i A b (∑ a, |C a|) hA hb (Finset.sum_nonneg fun a _ => abs_nonneg _)
    (fun w hw a x => by
      obtain rfl : w = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hw)
      exact ((hC a x (Set.mem_univ x)).trans (le_abs_self _)).trans
        (Finset.single_le_sum (f := fun a => |C a|) (fun a _ => abs_nonneg _)
          (Finset.mem_univ a))) hb1
  rw [pow_zero, mul_one] at h
  exact h

end PerturbationFamily

end InstantonFloer.Closed
