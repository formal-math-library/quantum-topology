/-
The unit ball of a von Neumann algebra with a trace is complete for the 2-norm.
-/
import Canon.Subfactor.Factor
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# The unit ball of a von Neumann algebra with a trace

Let `τ x = ∑ ⟪ξ n, x (ξ n)⟫` be a trace on the von Neumann algebra `M`.  The vectors `y (ξ n)`,
for `y` in the commutant of `M`, span a dense subspace, because `τ` is faithful.  Hence a bounded
sequence in `M` that converges on the vectors `ξ n` converges strongly, and the unit ball of `M` is
complete for the 2-norm of `τ`.

## Main results

* `Published2.VonNeumann.dense_span_commutant`
* `Published2.VonNeumann.exists_tendsto_of_cauchy`
-/

open scoped InnerProductSpace Topology
open Filter Submodule

namespace Published2.VonNeumann

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} {ξ : ℕ → H}

/-- If only the zero operator of `M` kills all the vectors `ξ n`, the vectors `y (ξ n)` for `y` in
the commutant of `M` span a dense subspace. -/
theorem dense_span_commutant (h : ∀ x ∈ M, (∀ n, x (ξ n) = 0) → x = 0) :
    (span ℂ {v | ∃ y ∈ M.commutant, ∃ n, y (ξ n) = v}).topologicalClosure = ⊤ := by
  set S := span ℂ {v | ∃ y ∈ M.commutant, ∃ n, y (ξ n) = v} with hS
  have hinv : ∀ y ∈ M.commutant, ∀ v ∈ S.topologicalClosure, y v ∈ S.topologicalClosure := by
    intro y hy v hv
    refine map_mem_closure y.continuous hv fun w hw => ?_
    induction hw using span_induction with
    | mem w hw =>
      obtain ⟨z, hz, n, rfl⟩ := hw
      exact subset_span ⟨y * z, mul_mem hy hz, n, rfl⟩
    | zero => simp
    | add a b _ _ ha hb => simpa using S.add_mem ha hb
    | smul c a _ ha => simpa using S.smul_mem c ha
  have hp : S.topologicalClosure.starProjection ∈ M := by
    rw [VonNeumannAlgebra.IsStarProjection.mem_iff isStarProjection_starProjection]
    intro y hy v hv
    rw [range_starProjection] at hv ⊢
    exact hinv y hy v hv
  have h0 := h _ (sub_mem (one_mem M) hp) fun n => by
    have hn : ξ n ∈ S.topologicalClosure :=
      subset_closure (subset_span ⟨1, one_mem _, n, rfl⟩)
    simp [starProjection_eq_self_iff.2 hn]
  have h1 : S.topologicalClosure.starProjection = 1 := (sub_eq_zero.1 h0).symm
  rw [← range_starProjection S.topologicalClosure, h1]
  exact LinearMap.range_id

/-- A sequence in the unit ball of `M` that converges on the vectors `ξ n`, for vectors that are
separating for `M`, converges strongly to an operator in the unit ball of `M`. -/
theorem exists_tendsto_of_cauchy (h : ∀ x ∈ M, (∀ n, x (ξ n) = 0) → x = 0)
    {u : ℕ → H →L[ℂ] H} (hu : ∀ i, u i ∈ M) (hb : ∀ i, ‖u i‖ ≤ 1)
    (hc : ∀ n, CauchySeq fun i => u i (ξ n)) :
    ∃ x ∈ M, ‖x‖ ≤ 1 ∧ ∀ v, Tendsto (fun i => u i v) atTop (𝓝 (x v)) := by
  have hle : ∀ i v, ‖u i v‖ ≤ ‖v‖ := fun i v => by
    simpa using (u i).le_of_opNorm_le (hb i) v
  have hspan : ∀ v ∈ span ℂ {v | ∃ y ∈ M.commutant, ∃ n, y (ξ n) = v},
      CauchySeq fun i => u i v := fun v hv => by
    induction hv using span_induction with
    | mem w hw =>
      obtain ⟨y, hy, n, rfl⟩ := hw
      have h1 : (fun i => u i (y (ξ n))) = y ∘ fun i => u i (ξ n) := funext fun i =>
        congrArg (fun T : H →L[ℂ] H => T (ξ n)) (VonNeumannAlgebra.mem_commutant_iff.1 hy _ (hu i))
      rw [h1]
      exact y.uniformContinuous.comp_cauchySeq (hc n)
    | zero => simpa using cauchySeq_const (0 : H)
    | add a b _ _ ha hb =>
      simp only [map_add]
      exact ha.add hb
    | smul c a _ ha =>
      simp only [map_smul]
      exact (uniformContinuous_const_smul c).comp_cauchySeq ha
  have hall : ∀ v, CauchySeq fun i => u i v := fun v => by
    have hv : v ∈ (span ℂ {v | ∃ y ∈ M.commutant, ∃ n, y (ξ n) = v}).topologicalClosure := by
      rw [dense_span_commutant h]
      trivial
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨w, hw, hvw⟩ := Metric.mem_closure_iff.1 hv (ε / 3) (by positivity)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (hspan w hw) (ε / 3) (by positivity)
    refine ⟨N, fun i hi j hj => ?_⟩
    have h1 : ∀ k, dist (u k v) (u k w) ≤ dist v w := fun k => by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact hle k _
    calc dist (u i v) (u j v)
        ≤ dist (u i v) (u i w) + dist (u i w) (u j w) + dist (u j w) (u j v) :=
          dist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by
          have h2 := h1 j
          rw [dist_comm] at h2
          exact add_lt_add (add_lt_add ((h1 i).trans_lt hvw) (hN i hi j hj)) (h2.trans_lt hvw)
      _ = ε := by ring
  choose f hf using fun v => cauchySeq_tendsto_of_complete (hall v)
  let x : H →L[ℂ] H := continuousLinearMapOfTendsto u (tendsto_pi_nhds.2 hf)
  have hx : ∀ v, Tendsto (fun i => u i v) atTop (𝓝 (x v)) := hf
  refine ⟨x, ?_, ?_, hx⟩
  · rw [← VonNeumannAlgebra.commutant_commutant M, VonNeumannAlgebra.mem_commutant_iff]
    intro y hy
    ext v
    have h1 : Tendsto (fun i => y (u i v)) atTop (𝓝 (y (x v))) :=
      (y.continuous.tendsto _).comp (hx v)
    refine tendsto_nhds_unique h1 ((hx (y v)).congr fun i => ?_)
    exact congrArg (fun T : H →L[ℂ] H => T v) (VonNeumannAlgebra.mem_commutant_iff.1 hy _ (hu i))
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    exact le_of_tendsto (hx v).norm (Eventually.of_forall fun i => hle i v)

end Published2.VonNeumann
