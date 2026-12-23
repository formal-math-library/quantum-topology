/-
Perturbations with non-degenerate critical connections.
-/
import Canon.InstantonFloer.Admissible.FloerData
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.OffKnot
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.Nondegenerate

/-!
# Non-degenerate critical connections

If no flat marked connection has parallel sections, then for some perturbation of the Chern-Simons
function all critical connections are non-degenerate.  Its loops can avoid a given knot.

## Main results

* `FurtherProofs.InstantonKnot.exists_frequently_isNondegenerate`: small coefficients.
* `FurtherProofs.InstantonKnot.exists_allAvoid_isNondegenerate`: loops off a knot.
* `FurtherProofs.InstantonKnot.exists_forall_isNondegenerate`: the perturbation.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory InstantonWeb
open InstantonFloer.Admissible (IsTransverseCurve IsPositiveAtlas)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {θ θ' : M → ℂ} {w K : Set M}
  {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} (e : InstantonFloer.Closed.OrientedFrame o)
  (g : BifoldMetric A)
include e

/-- **For some combinations of cylinder functions with small coefficients all critical connections
are non-degenerate.**  Their loops avoid a knot. -/
theorem exists_frequently_isNondegenerate (hA : IsPositiveAtlas o A) (hA' : A.IsOriented)
    (hwθ : IsTransverseCurve (𝓡 3) θ w) (hK : IsTransverseCurve (𝓡 3) θ' (w ∪ K))
    (hodd : ∀ c : MarkedConnection A univ w, c.form ∈ criticalForms g [] c.spin →
      HasNoParallel c.bundle c.form) :
    ∃ (N : ℕ) (D : Fin N → CylinderDatum A univ w), (∀ j, Avoids (D j) K) ∧
      ∃ᶠ a in 𝓝 0, ∀ c : MarkedConnection A univ w,
        c.form ∈ criticalForms g (combination D a) c.spin →
          IsNondegenerate g (combination D a) c.spin c.form := by
  obtain ⟨N, D, hD, r, hr, h⟩ := exists_ae_isNondegenerate hA' (fun i => (hA i).1) hwθ hodd
    (F := {D | Avoids D K}) fun c hc b hb hslice h0 =>
      eq_zero_of_deriv_eval_of_avoids e g hA' hK c.isConnection (hodd c hc) hb hslice h0
  refine ⟨N, D, hD, ((mem_closure_iff_frequently.1 (Measure.dense_of_ae h 0)).and_eventually
    (Metric.closedBall_mem_nhds 0 hr)).mono fun a ha => ha.1 (mem_closedBall_zero_iff.1 ha.2)⟩

/-- **For some perturbation with loops off a knot all critical connections are non-degenerate.** -/
theorem exists_allAvoid_isNondegenerate (hA : IsPositiveAtlas o A) (hA' : A.IsOriented)
    (hwθ : IsTransverseCurve (𝓡 3) θ w) (hK : IsTransverseCurve (𝓡 3) θ' (w ∪ K))
    (hodd : ∀ c : MarkedConnection A univ w, c.form ∈ criticalForms g [] c.spin →
      HasNoParallel c.bundle c.form) :
    ∃ π : InstantonWeb.Perturbation A univ w, AllAvoid π K ∧ ∀ c : MarkedConnection A univ w,
      c.form ∈ criticalForms g π c.spin → IsNondegenerate g π c.spin c.form := by
  obtain ⟨N, D, hD, h⟩ := exists_frequently_isNondegenerate e g hA hA' hwθ hK hodd
  obtain ⟨a, ha⟩ := h.exists
  exact ⟨combination D a, List.forall_iff_forall_mem.2 (List.forall_mem_ofFn_iff.2 hD), ha⟩

/-- **For some perturbation all critical connections are non-degenerate.** -/
theorem exists_forall_isNondegenerate (hA : IsPositiveAtlas o A) (hA' : A.IsOriented)
    (hwθ : IsTransverseCurve (𝓡 3) θ w)
    (hodd : ∀ c : MarkedConnection A univ w, c.form ∈ criticalForms g [] c.spin →
      HasNoParallel c.bundle c.form) :
    ∃ π : InstantonWeb.Perturbation A univ w, ∀ c : MarkedConnection A univ w,
      c.form ∈ criticalForms g π c.spin → IsNondegenerate g π c.spin c.form :=
  let ⟨π, _, h⟩ := exists_allAvoid_isNondegenerate (K := ∅) e g hA hA' hwθ (by rwa [union_empty])
    hodd
  ⟨π, h⟩

end FurtherProofs.InstantonKnot
