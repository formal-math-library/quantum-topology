/-
Trajectories near their ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Basic

/-!
# The ends of a trajectory

A trajectory of a perturbed Chern-Simons function over a closed orbifold tends uniformly to its
limits, and it is bounded with all its derivatives.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.IsTrajectory.tendstoUniformly_ends`: the limits.
* `FurtherProofs.Orbifold.SliceTerm.IsTrajectory.exists_orderSize_path_le`: the bounds.
-/

open scoped Quaternion NNReal Topology
open Module Filter
open FurtherProofs.InstantonKnot (tendsto_mul_exp)

noncomputable section

namespace FurtherProofs.Orbifold.SliceTerm.IsTrajectory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*} [TopologicalSpace N]
  [OrbifoldSpace I N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F}
  {X Y : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace N] [BorelSpace N]
  [T2Space N] [CompactSpace N] in
/-- A path which approaches a connection exponentially does so uniformly. -/
private theorem tendstoUniformly {l : Filter ℝ} {Z : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hl : Tendsto (fun t : ℝ => |t|) l atTop) {δ : ℝ} (hδ : 0 < δ) {C : ℝ≥0}
    (h : ∀ᶠ t in l, ∀ x, F.forms.cylinder.orderSize 0 (fun p => a p.1 p.2 - Z p.2) (t, x) ≤
      C * ENNReal.ofReal (Real.exp (-δ * |t|))) : TendstoUniformly a Z l := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have h1 : Tendsto (fun t : ℝ => C * Real.exp (-δ * |t|)) l (𝓝 0) :=
    (tendsto_mul_exp hδ C).comp hl
  filter_upwards [h, h1.eventually_lt_const hε] with t ht ht' x
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt ?_ ht'
  have h2 := ht x
  rwa [MetricBundle.orderSize_zero, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2

/-- **A trajectory tends uniformly to its limits.** -/
theorem tendstoUniformly_ends (h : S.IsTrajectory X Y a) (hE : finrank ℝ E = 3) :
    TendstoUniformly a X atBot ∧ TendstoUniformly a Y atTop := by
  obtain ⟨-, δ, hδ, hl⟩ := h.exists_orderSize_left_le hE
  obtain ⟨-, δ', hδ', hr⟩ := h.exists_orderSize_right_le hE
  obtain ⟨C, hC⟩ := hl 0
  obtain ⟨C', hC'⟩ := hr 0
  exact ⟨tendstoUniformly tendsto_abs_atBot_atTop hδ
      ((eventually_le_atBot 0).mono fun t ht x => hC (t, x) ht),
    tendstoUniformly tendsto_abs_atTop_atTop hδ'
      ((eventually_ge_atTop 0).mono fun t ht x => hC' (t, x) ht)⟩

/-- **A trajectory is bounded** with all its derivatives. -/
theorem exists_orderSize_path_le (h : S.IsTrajectory X Y a) (hE : finrank ℝ E = 3) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ p : ℝ × N, F.forms.cylinder.orderSize m (fun p => a p.1 p.2) p ≤ C := by
  have hX := (h.exists_orderSize_left_le hE).1
  obtain ⟨δ, hδ, h3⟩ := h.exists_orderSize_sub_left_le hE
  obtain ⟨C, hC⟩ := h3 m
  obtain ⟨D, hD⟩ := hX.1.1.exists_orderSize_le m
  refine ⟨C + D, fun p => ?_⟩
  have h4 := MetricBundle.orderSize_add_le m
    (h.isFlowLine.isConnectionPath.isSmooth.sub hX.1.1.comp_snd) hX.1.1.comp_snd p
  simp only [sub_add_cancel] at h4
  rw [ENNReal.coe_add]
  refine h4.trans (add_le_add ((hC p).trans (mul_le_of_le_one_right zero_le ?_))
    ((F.forms.orderSize_cylinder m hX.1.1 p).trans_le (hD p.2)))
  rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff, neg_mul, neg_nonpos]
  positivity

end FurtherProofs.Orbifold.SliceTerm.IsTrajectory
