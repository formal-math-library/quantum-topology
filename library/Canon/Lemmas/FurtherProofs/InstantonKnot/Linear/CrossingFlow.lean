/-
The spectral flow across a degenerate operator of a slice.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.EndIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.SliceShift
import Canon.Lemmas.FurtherProofs.PropertyP.Index.CrossingFlow

/-!
# The flow across a degenerate operator of a slice

Let `D` be a symmetric operator on the smooth sections over a closed manifold, and let `P` be a
bounded symmetric operator without negative values.  If the operators `D + c P` are onto for all
numbers `c` from `-1` to `1` but zero, then the spectral flow from `D - P` to `D + P` is the
dimension of the kernel of `D`.

## Main results

* `FurtherProofs.InstantonKnot.IsSliceFlow.eq_finrank_ker`: the theorem.
* `FurtherProofs.InstantonKnot.IsSliceFlow.eq_finrank_ker_add`: the flow along a ray.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Manifold MeasureTheory
open FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {β : Fin n → V →L[ℝ] V} {m : ℤ}

/-- **The flow across a degenerate operator** `D` is the dimension of its kernel. -/
theorem IsSliceFlow.eq_finrank_ker {D P : Module.End ℝ (SmoothSection F)}
    (hβ : IsParallelSymbol F F β) (hβ' : PropertyP.IsDiracSymbol β)
    (hβs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫) (hD : SpectralFlow.SolvableOperator D)
    (hDs : D.IsSymmetric) (hPs : P.IsSymmetric) {C : ℝ} (hC : ∀ u, ‖P u‖ ≤ C * ‖u‖)
    (hP : ∀ u, 0 ≤ ⟪P u, u⟫)
    (hs : ∀ c ∈ Icc (-1 : ℝ) 1, c ≠ 0 → Function.Surjective (D + c • P))
    (h : IsSliceFlow β (D - P) (D + P) m) : m = Module.finrank ℝ (LinearMap.ker D) := by
  obtain ⟨K, K', hK, hK', rfl⟩ := h
  obtain ⟨L, hL⟩ := hK.exists_of_norm_sub_le hβ (D' := D) (C := C) fun v => by simpa using hC v
  have hF := hβ.compactResolvent_zero hβ' hβs
  have hLs := hL.mem_symmOps hF hDs
  let t := SmoothSection.toLp F
  have ht : DenseRange t := SmoothSection.denseRange_toLp
  have h1 (u) : (K' - L) (t u) = t (P u) := by
    have h2 := congrArg₂ (· - ·) (hK'.perturbed_jet u) (hL.perturbed_jet u)
    simpa [perturbed_apply, SmoothSection.jetValue_jet, t] using h2
  have h2 (u) : (L - K) (t u) = t (P u) := by
    have h2 := congrArg₂ (· - ·) (hL.perturbed_jet u) (hK.perturbed_jet u)
    simpa [perturbed_apply, SmoothSection.jetValue_jet, t] using h2
  have h3 : L - K = K' - L := DFunLike.coe_injective <| ht.equalizer (L - K).continuous
    (K' - L).continuous <| funext fun u => (h2 u).trans (h1 u).symm
  set Q := K' - L
  have hQ : Q ∈ symmOps _ := fun v w => by
    simp only [Q, _root_.sub_apply, inner_sub_left, inner_sub_right, hLs v w,
      hK'.mem_symmOps hF (hDs.add hPs) v w]
  have hA := compactResolvent_perturbed hF hLs
  rw [show K = L + -Q by rw [← h3]; abel, show K' = L + Q from (add_sub_cancel _ _).symm,
    ← PropertyP.boundedFlow_perturbed_eq, PropertyP.boundedFlow_neg_eq_finrank_ker hA hQ]
  · exact congrArg _ (PropertyP.finrank_ker_of_solvableOperator hA hD t ht
      SmoothSection.jetValue_jet hL.perturbed_jet)
  · intro v
    refine ht.induction_on (p := fun v => 0 ≤ ⟪Q v, v⟫) v (isClosed_le continuous_const
      (by fun_prop)) fun u => ?_
    rw [h1, t.inner_map_map]
    exact hP u
  · intro c hc hc0
    refine MonopoleKnot.injective_of_denseRange t ht (hs c hc hc0)
      (compactResolvent_perturbed hA (smul_mem_symmOps hQ c)) (J := fun u => u.jet) fun u => ?_
    rw [perturbed_apply, hL.perturbed_jet, SmoothSection.jetValue_jet, _root_.smul_apply]
    exact (congrArg (t (D u) + c • ·) (h1 u)).trans (by simp)

/-- **The flow along a ray**: if only the operator `D + P` on the ray has a kernel, then the flow
across it is the dimension of the kernel. -/
theorem IsSliceFlow.eq_finrank_ker_add {D P : Module.End ℝ (SmoothSection F)}
    (hβ : IsParallelSymbol F F β) (hβ' : PropertyP.IsDiracSymbol β)
    (hβs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hD : ∀ s : ℝ, SpectralFlow.SolvableOperator (D + s • P)) (hDs : D.IsSymmetric)
    (hPs : P.IsSymmetric) {C : ℝ} (hC : ∀ u, ‖P u‖ ≤ C * ‖u‖) (hP : ∀ u, 0 ≤ ⟪P u, u⟫) {r : ℝ}
    (hr : 1 < r) (hi : ∀ s ∈ Icc (0 : ℝ) r, s ≠ 1 → Function.Injective (D + s • P))
    (h : IsSliceFlow β D (D + r • P) m) : m = Module.finrank ℝ (LinearMap.ker (D + P)) := by
  have hs (s : ℝ) : (D + s • P).IsSymmetric := hDs.add (hPs.smul (RCLike.conj_to_real (x := s)))
  have hflow (s t : ℝ) : ∃ m, IsSliceFlow β (D + s • P) (D + t • P) m := by
    obtain ⟨K, -, hK, -, -⟩ := id h
    have h1 (s : ℝ) : ∃ K', IsExtension β K' (D + s • P) :=
      hK.exists_of_norm_sub_le hβ (C := |s| * C) fun v => by
        rw [LinearMap.add_apply, add_sub_cancel_left, LinearMap.smul_apply, norm_smul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hC v) (norm_nonneg _)
    obtain ⟨K₁, h2⟩ := h1 s
    obtain ⟨K₂, h3⟩ := h1 t
    exact ⟨_, K₁, K₂, h2, h3, rfl⟩
  have hstep {s p : ℝ} (hp : 0 ≤ p) (hsp : p ≤ s) (hsr : s + p ≤ r)
      (hne : ∀ t ∈ Icc (-1 : ℝ) 1, t ≠ 0 → s + t * p ≠ 1) {m : ℤ}
      (hm : IsSliceFlow β (D + (s - p) • P) (D + (s + p) • P) m) :
      m = Module.finrank ℝ (LinearMap.ker (D + s • P)) := by
    refine IsSliceFlow.eq_finrank_ker (P := p • P) (C := p * C) hβ hβ' hβs (hD s) (hs s)
      (hPs.smul (RCLike.conj_to_real (x := p))) (fun u => ?_) (fun u => ?_) (fun t ht ht0 => ?_) ?_
    · rw [LinearMap.smul_apply, norm_smul, mul_assoc, Real.norm_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left (hC u) hp
    · rw [LinearMap.smul_apply, real_inner_smul_left]
      exact mul_nonneg hp (hP u)
    · have h1 : D + s • P + t • p • P = D + (s + t * p) • P := by module
      rw [h1]
      exact surjective_of_injective (hD _)
        (hi _ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩ (hne t ht ht0))
    · rwa [sub_smul, add_smul, ← add_sub_assoc, ← add_assoc] at hm
  have hker {s : ℝ} (h0 : 0 ≤ s) (hr : s ≤ r) (h1 : s ≠ 1) :
      Module.finrank ℝ (LinearMap.ker (D + s • P)) = 0 := by
    rw [LinearMap.ker_eq_bot.2 (hi s ⟨h0, hr⟩ h1), finrank_bot]
  set p := min 1 (r - 1)
  have hp : 0 < p := lt_min one_pos (by linarith)
  have hp1 : p ≤ 1 := min_le_left _ _
  have hpr : p ≤ r - 1 := min_le_right _ _
  obtain ⟨m₁, h1⟩ := hflow ((1 - p) / 2 - (1 - p) / 2) ((1 - p) / 2 + (1 - p) / 2)
  obtain ⟨m₂, h2⟩ := hflow (1 - p) (1 + p)
  obtain ⟨m₃, h3⟩ := hflow ((r + 1 + p) / 2 - (r - 1 - p) / 2) ((r + 1 + p) / 2 + (r - 1 - p) / 2)
  have e1 := hstep (by linarith) le_rfl (by linarith)
    (fun t ht _ => by nlinarith [ht.1, ht.2]) h1
  have e2 := hstep hp.le hp1 (by linarith) (fun t _ ht => by simpa using ⟨ht, hp.ne'⟩) h2
  have e3 := hstep (by linarith) (by linarith) (by linarith)
    (fun t ht _ => by nlinarith [ht.1, ht.2]) h3
  rw [hker (by linarith) (by linarith) (by linarith)] at e1
  rw [hker (by linarith) (by linarith) (by linarith)] at e3
  rw [sub_self, zero_smul, add_zero, add_halves] at h1
  rw [show (r + 1 + p) / 2 - (r - 1 - p) / 2 = 1 + p by ring,
    show (r + 1 + p) / 2 + (r - 1 - p) / 2 = r by ring] at h3
  have h4 := ((h1.add hβ hβ' hβs hDs (hs _) (hs _) h2).add hβ hβ' hβs hDs (hs _) (hs _) h3).unique h
  rw [one_smul] at e2
  rw [← h4, e1, e2, e3]
  simp

end FurtherProofs.InstantonKnot
