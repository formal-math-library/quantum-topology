/-
The covariant derivative of a trajectory bounds sections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.CalmEnd
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.ClassGap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.EndGap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Trajectory.Basic

/-!
# The gap of a trajectory

A trajectory of the perturbed Chern-Simons function tends uniformly to critical connections, which
have no parallel sections.  So its covariant derivative over the cylinder bounds test sections in
`L²`.

## Main results

* `FurtherProofs.InstantonKnot.SliceTerm.IsTrajectory.exists_norm_sub_le`: uniform limits.
* `FurtherProofs.InstantonKnot.SliceTerm.IsTrajectory.exists_hasGap`: the bound.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- All components of a cylinder have points far out. -/
private theorem exists_lt_of_isClopen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] [CompactSpace N] [T2Space N] {n : ℕ}
    {T : MetricFrame I N n} {τ : ℝ × N → ℝ} (hτ : IsEndSystem τ fun b : Bool =>
      T.cylinderEnd (bif b then 1 else -1) (by cases b <;> norm_num)) {U : Set (ℝ × N)}
    (hU : IsClopen U) (hne : U.Nonempty) (t : ℝ) : ∃ p ∈ U, t < τ p := by
  obtain ⟨p, hp⟩ := hne
  have hc : Continuous fun s : ℝ => (s, p.2) := by fun_prop
  have h1 : (fun s : ℝ => (s, p.2)) ⁻¹' U = univ := (hU.preimage hc).eq_univ ⟨p.1, hp⟩
  refine hτ.exists_lt hU ⟨(2, p.2), h1.ge (mem_univ 2), ?_⟩ t
  refine hτ.iUnion_target.le (mem_iUnion.2 ⟨true, ?_⟩)
  rw [MetricFrame.mem_target_cylinderEnd]
  norm_num

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} {S : SliceTerm F} {X Y : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

namespace SliceTerm.IsTrajectory

/-- The limits of a trajectory are uniform. -/
theorem exists_norm_sub_le (hA : S.IsTrajectory X Y A) (hE : finrank ℝ E = 3) {η : ℝ} (hη : 0 < η) :
    ∃ R, ∀ t x, (t < -R → ‖A t x - X x‖ ≤ η) ∧ (R < t → ‖A t x - Y x‖ ≤ η) := by
  obtain ⟨-, δ, hδ, h1⟩ := hA.exists_orderSize_left_le hE
  obtain ⟨-, δ', hδ', h2⟩ := hA.exists_orderSize_right_le hE
  obtain ⟨C, hC⟩ := h1 0
  obtain ⟨C', hC'⟩ := h2 0
  have h3 {δ : ℝ} (hδ : 0 < δ) (C : ℝ≥0) : ∀ᶠ t in atTop, C * Real.exp (-δ * t) ≤ η := by
    have h4 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hδ)).const_mul (C : ℝ)
    rw [mul_zero] at h4
    filter_upwards [h4.eventually_le_const hη] with t ht
    rw [neg_mul]
    exact ht
  have h4 {t : ℝ} {x : N} {Z : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {C : ℝ≥0} {δ : ℝ}
      (h : F.forms.cylinder.orderSize 0 (fun p => A p.1 p.2 - Z p.2) (t, x) ≤
        C * ENNReal.ofReal (Real.exp (-δ * |t|))) : ‖A t x - Z x‖ ≤ C * Real.exp (-δ * |t|) := by
    rw [MetricBundle.orderSize_zero, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul
      C.coe_nonneg, ← ofReal_norm] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
  obtain ⟨R, hR⟩ := eventually_atTop.1 ((h3 hδ C).and ((h3 hδ' C').and (eventually_ge_atTop 0)))
  refine ⟨R, fun t x => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · have h5 : t ≤ 0 := by linarith [(hR R le_rfl).2.2]
    refine (h4 (hC (t, x) h5)).trans ((hR |t| ?_).1)
    rw [abs_of_nonpos h5]
    linarith
  · have h5 : 0 ≤ t := by linarith [(hR R le_rfl).2.2]
    refine (h4 (hC' (t, x) h5)).trans ((hR |t| ?_).2.1)
    rw [abs_of_nonneg h5]
    exact ht.le

/-- **Trajectories have a gap.** -/
theorem exists_hasGap (hA : S.IsTrajectory X Y A) (hE : finrank ℝ E = 3) (hS : S.IsRegular) :
    ∃ C, F.cylinder.HasGap (pathForm A) C := by
  obtain ⟨hX, -⟩ := hA.exists_orderSize_left_le hE
  obtain ⟨hY, -⟩ := hA.exists_orderSize_right_le hE
  obtain ⟨τ, hτ⟩ := T.exists_isEndSystem_cylinder
  have hZ (b : Bool) : S.IsCritical (bif b then Y else X) := by cases b <;> assumption
  obtain ⟨η, hη, h⟩ := hτ.exists_hasGap_of_near (F := F.cylinder) (F' := fun _ => F)
    (𝓧 := fun b => {bif b then Y else X}) (fun t U hU hne => exists_lt_of_isClopen hτ hU hne t)
    (fun b => (F.toMetricBundle.isIdentification_translate _).restrOpen
      (isOpen_lt continuous_const (continuous_const.mul continuous_fst)))
    (fun b => finite_singleton _) fun b x hx => by
      rw [mem_singleton_iff.1 hx]
      exact ⟨(hZ b).1, fun φ hφ h => hS.eq_zero_of_covForm (hZ b) hφ h⟩
  obtain ⟨R, hR⟩ := hA.exists_norm_sub_le hE (η := η) (by exact_mod_cast hη)
  obtain ⟨C, hC⟩ := h R
  refine ⟨C, hC _ hA.isFlowLine.isConnectionPath.isConnection_pathForm fun b s hs =>
    ⟨_, rfl, 1, one_mem _, fun y => ?_⟩⟩
  refine (congrArg (fun a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => ‖a - (bif b then Y else X) y‖)
    (congrFun (QuaternionBundle.gaugeTransform_one (F := F) _) y)).trans_le ?_
  cases b
  · refine (hR (s + -1) y).1 ?_
    have hs' : R < -1 * s := hs
    linarith
  · refine (hR (s + 1) y).2 ?_
    have hs' : R < 1 * s := hs
    linarith

end SliceTerm.IsTrajectory

end FurtherProofs.InstantonKnot
