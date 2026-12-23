/-
The metrics of the translated cobordisms of a cube of resolutions.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.PairMetric

/-!
# The metrics of the translated cobordisms

The cobordisms between two vertices of a cube of resolutions differ by the times of their pieces.
At the times at which no piece near a point is changing, the metric is a product.

## Main result

* `FurtherProofs.SingularCube.exists_pairMetrics_eq`: the metric where no piece is changing.
-/

open Set Filter SingularInstanton TranslationFamily
open scoped Quaternion Manifold ContDiff Topology
open Metric (sphere)

noncomputable section

namespace FurtherProofs.SingularCube

variable {P : Diagram.PD} {o : P.Orientation} (X : ResolutionCubeData P o)
  {v u : P.Crossing → Fin 2} (h : u < v) (τ : P.Crossing → ℝ)

/-- **Where no piece is changing** the metric does not depend on the time. -/
theorem exists_pairMetrics_eq {q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hq : ∀ i ∈ differing v u, toQuaternion q.2 ∈ pieceBall X i → q.1 < τ i ∨ τ i + 1 < q.1) :
    ∃ g : Gram, ∀ᶠ p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 in 𝓝 q,
      toQuaternion p.2 ∈ pairSlices X h τ p.1 →
        pairMetrics X h τ p.1 (toQuaternion p.2) = productGram (g (toQuaternion p.2)) := by
  obtain ⟨ε, hε, hX⟩ := exists_isProduct_pair X
  let w (i : P.Crossing) : Fin 2 := if τ i + 1 < q.1 then u i else v i
  have h1 : ∀ᶠ x in 𝓝 (toQuaternion q.2), ∀ i, x ∈ pieceBall X i →
      toQuaternion q.2 ∈ pieceBall X i := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : toQuaternion q.2 ∈ pieceBall X i
    · exact .of_forall fun _ _ => hi
    · filter_upwards [(isClosed_crossingBall X i).isOpen_compl.mem_nhds hi] with x hx hx'
      exact absurd hx' hx
  have h2 : ∀ᶠ t in 𝓝 q.1, ∀ i, (q.1 < τ i → t < τ i + ε) ∧ (τ i + 1 < q.1 → τ i + 1 - ε < t) := by
    filter_upwards [Ioo_mem_nhds (sub_lt_self _ hε) (lt_add_of_pos_right _ hε)] with t ht i
    constructor <;> intro <;> linarith [ht.1, ht.2]
  refine ⟨(X.aux w).metric, ?_⟩
  have h3 : ContinuousAt (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      toQuaternion p.2) q :=
    (continuous_toQuaternion.comp (continuous_subtype_val.comp continuous_snd)).continuousAt
  filter_upwards [h3.eventually h1, continuousAt_fst.eventually h2] with p h4 h5 hp
  have h6 := hX h τ w p.1 (toQuaternion p.2) fun i hi => ?_
  · exact h6.2 hp.1 (mt h6.1.2 hp.2.1)
  refine ⟨fun e => by simp [w, e], fun e => ?_⟩
  have h7 : v i = 1 ∧ u i = 0 := by
    have := Fin.le_def.1 (h.le i)
    omega
  rcases hq i (by simpa [differing] using e) (h4 i hi) with h8 | h8
  · have h9 : w i = 1 := (if_neg (by linarith)).trans h7.1
    exact ⟨fun _ => (h5 i).1 h8, fun h10 => absurd (h9.symm.trans h10) one_ne_zero⟩
  · have h9 : w i = 0 := (if_pos h8).trans h7.2
    exact ⟨fun h10 => absurd (h9.symm.trans h10) zero_ne_one, fun _ => (h5 i).2 h8⟩

end FurtherProofs.SingularCube
