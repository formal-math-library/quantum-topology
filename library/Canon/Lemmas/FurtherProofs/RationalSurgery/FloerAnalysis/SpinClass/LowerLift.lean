/-
Every field without zeros lifts to spinors over the lower handlebody.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LowerBand
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Spinors over the lower handlebody

The core of the handlebody lies in finitely many zeros and the images of the stable segments
under the flow at whole times, so the directions of a smooth map to `ℝ × ℂ` without zeros miss a
direction there.  Off that direction spinors are given by a formula, and the flow carries the
handlebody into a neighbourhood of the core.

## Main results

* `FloerAnalysis.SpinClass.LowerFlow.exists_lift_below`
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Function PoleDegree EulerVect ComplexConjugate

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

open _root_.FloerAnalysis.SpinClass
open FurtherProofs.RationalSurgery

/-- The projection of a fixed spinor of `-u` is zero only over the direction of `u`. -/
theorem exists_pos_smul_of_project_eq_zero {u v : ℝ × ℂ} {t : ℂ × ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (ht : IsSpinor (-u) t) (ht0 : t ≠ 0) (h : project v t = 0) : ∃ c : ℝ, 0 < c ∧ v = c • u := by
  have hlv : len (-v) = len v := by simp [len]
  have h1 : ((len v + v.1 : ℝ) : ℂ) * t.1 + conj v.2 * t.2 = 0 := congrArg Prod.fst h
  have h2 : v.2 * t.1 + ((len v - v.1 : ℝ) : ℂ) * t.2 = 0 := congrArg Prod.snd h
  have hs : IsSpinor (-v) t := by
    refine ⟨?_, ?_⟩ <;> rw [hlv] <;> simp only [Prod.fst_neg, Prod.snd_neg, map_neg] <;>
      push_cast at h1 h2 ⊢
    · linear_combination -h1
    · linear_combination -h2
  have hN := normSq_add_pos ht0
  have a := spinorRotation_north hs
  have b := spinorRotation_north ht
  have hlu := len_pos (neg_ne_zero.2 hu)
  have hlv' := len_pos (neg_ne_zero.2 hv)
  refine ⟨len (-v) / len (-u), div_pos hlv' hlu, neg_injective ?_⟩
  rw [← smul_neg]
  refine smul_right_injective (ℝ × ℂ) hN.ne' ?_
  show _ • -v = _ • (_ • -u)
  rw [← a, smul_comm _ (len (-v) / len (-u)) (-u), ← b, smul_smul, div_mul_cancel₀ _ hlu.ne']

namespace LowerFlow

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q}
  (F : LowerFlow w g)

/-- A point of the core which is no zero is flowed to a stable segment in whole time. -/
theorem exists_axis_point {R : Fin g → ℝ} (hR : ∀ i, F.IsRadius i (R i)) {q : M}
    (hq : q ∈ F.core) (h0 : w q ≠ 0) :
    ∃ (i : Fin g) (k : ℕ) (x : ℝ), |x| < 3 * R i ∧ q = F.Θ (-k) (F.point i (x, 0)) := by
  obtain ⟨i, hlim⟩ := F.exists_saddle_atTop hq h0
  obtain ⟨T, hT0, hT⟩ := exists_ray_atTop (F.linear i) (fun k => by fin_cases k <;> simp)
    (F.mem_e i) (F.e_a i) (F.integral q) hlim
  set y := F.e i (F.Θ T q)
  have hy1 : y 1 = 0 := hT0 1 rfl
  have hy2 : y 2 = 0 := hT0 2 rfl
  have hl : Tendsto (fun k : ℕ => Real.exp (T - k) * |y 0|) atTop (𝓝 0) := by
    simpa [sub_eq_add_neg] using ((Real.tendsto_exp_atBot.comp
      (tendsto_atBot_add_const_left atTop T
        (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ))))).mul_const |y 0|)
  obtain ⟨k, hk, hkT⟩ := ((hl.eventually
    (gt_mem_nhds (show (0 : ℝ) < 3 * R i by linarith [(hR i).1]))).and
      ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop T))).exists
  refine ⟨i, k, Real.exp (T - k) * y 0, by rwa [abs_mul, Real.abs_exp], ?_⟩
  obtain ⟨hs, he⟩ := hT k hkT
  have e : F.point i (Real.exp (T - k) * y 0, 0) = F.Θ k q := by
    rw [point, ← (F.e i).left_inv hs, he]
    congr 1
    ext j
    fin_cases j <;> simp [axes, y, hy1, hy2]
  rw [e, F.flow_neg]

/-- **Lifts over the handlebody.** -/
theorem exists_lift_below {n : M → ℝ × ℂ} (hn : Continuous n) (h0 : ∀ q, n q ≠ 0) :
    ∃ s : M → ℂ × ℂ, ContinuousOn s F.below ∧ ∀ q ∈ F.below, IsSpinor (n q) (s q) ∧ s q ≠ 0 := by
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact R3 M
  let : PseudoMetricSpace M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric M
  obtain ⟨m, hm, -⟩ := Continuous.exists_contMDiff_approx (𝓡 3) ⊤ hn hn.norm
    fun q => norm_pos_iff.2 (h0 q)
  have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q, (1 - τ) • n q + τ • m q ≠ 0 := fun τ hτ q e => by
    have h1 : ‖τ • (m q - n q)‖ = ‖n q‖ := by
      rw [show τ • (m q - n q) = -n q by
        rw [smul_sub, eq_neg_iff_add_eq_zero, ← e]
        module, norm_neg]
    have h2 := hm q
    rw [dist_eq_norm] at h2
    rw [norm_smul, Real.norm_of_nonneg hτ.1] at h1
    nlinarith [norm_nonneg ((m q : ℝ × ℂ) - n q), hτ.2]
  have hm0 : ∀ q, m q ≠ 0 := fun q e => hseg 1 (right_mem_Icc.2 zero_le_one) q (by simp [e])
  choose R hR using fun i => F.exists_isRadius i
  -- a missed direction
  let G : Fin g × ℕ → ℝ × ℝ → ℝ × ℂ := fun j p =>
    p.2 • m (F.Θ (-(j.2 : ℝ)) (F.point j.1 (p.1, 0)))
  have hGd : ∀ j, ContDiffOn ℝ 1 (G j) (Ioo (-(3 * R j.1)) (3 * R j.1) ×ˢ univ) := fun j p hp => by
    have hb : axes (p.1, (0 : ℂ)) ∈ (F.e j.1).target := ((hR j.1).2 _ (mem_ball_zero_iff.2
      ((norm_axes_le _).trans_lt (by simpa using abs_lt.2 hp.1)))).1
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞
        (fun p : ℝ × ℝ => F.Θ (-(j.2 : ℝ)) (F.point j.1 (p.1, 0))) p :=
      (F.contMDiff_flow_at _).contMDiffAt.comp p
        (((contMDiffOn_symm_of_mem_maximalAtlas (F.linear j.1).1).contMDiffAt
          ((F.e j.1).open_target.mem_nhds hb)).comp p
          (f := fun p : ℝ × ℝ => axes (p.1, (0 : ℂ)))
          (axes.toContinuousLinearMap.contDiff.comp
            (contDiff_fst.prodMk contDiff_const)).contMDiff.contMDiffAt)
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℂ) ∞ (G j) p :=
      (contDiffAt_snd (𝕜 := ℝ)).contMDiffAt.smul ((m.contMDiff.contMDiffAt).comp p h1)
    exact ((h2.contDiffAt).of_le (by simp)).contDiffWithinAt
  set S : Set (ℝ × ℂ) := (⋃ a ∈ {q | w q = 0}, range fun r : ℝ => r • m a) ∪
    ⋃ j : Fin g × ℕ, G j '' (Ioo (-(3 * R j.1)) (3 * R j.1) ×ˢ univ)
  have hS : dimH S ≤ 2 := by
    rw [dimH_union, dimH_bUnion F.finite.countable, dimH_iUnion]
    refine max_le (iSup₂_le fun a _ => ?_) (iSup_le fun j => ?_)
    · exact ((contDiff_id.smul contDiff_const : ContDiff ℝ 1 fun r : ℝ =>
        r • m a).dimH_range_le).trans
        (by simp)
    · refine ((hGd j).dimH_image_le ((convex_Ioo _ _).prod convex_univ) Subset.rfl).trans
        ((dimH_mono (subset_univ _)).trans ?_)
      rw [Real.dimH_univ_eq_finrank]
      simp
  obtain ⟨u, hu⟩ : ∃ u, u ∉ S := by
    refine (dense_compl_of_dimH_lt_finrank (hS.trans_lt ?_)).nonempty
    simp [Module.finrank_prod, Complex.finrank_real_complex]
    norm_num
  have hu0 : u ≠ 0 := fun e =>
    hu (e ▸ Or.inl (mem_biUnion (show F.a₀ ∈ {q | w q = 0} from F.field_a₀)
    ⟨0, by simp⟩))
  obtain ⟨σ, -, hσ⟩ := exists_hasPoleDegree_lift (f := fun _ : ℂ => -u) continuousOn_const
    fun _ _ => neg_ne_zero.2 hu0
  obtain ⟨ht, ht0⟩ := hσ 0 (mem_closedBall_self zero_le_one)
  set W : Set M := {q | m q ≠ (‖m q‖ / ‖u‖) • u}
  have hW : IsOpen W := isOpen_ne_fun m.contMDiff.continuous
    ((m.contMDiff.continuous.norm.div_const _).smul continuous_const)
  have hWs : ∀ q ∈ W, project (m q) (σ 0) ≠ 0 := fun q hq h => by
    obtain ⟨c, hc, e⟩ := exists_pos_smul_of_project_eq_zero hu0 (hm0 q) ht ht0 h
    refine hq ?_
    rw [e, norm_smul, Real.norm_of_nonneg hc.le, mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 hu0)]
  have hcore : F.core ⊆ W := fun q hq e => hu ?_
  swap
  · have hq0 : ‖m q‖ ≠ 0 := norm_ne_zero_iff.2 (hm0 q)
    have e' : u = (‖u‖ / ‖m q‖) • m q := by
      rw [congrArg ((‖u‖ / ‖m q‖) • ·) e]
      rw [smul_smul, div_mul_div_cancel₀ hq0, div_self (norm_ne_zero_iff.2 hu0), one_smul]
    by_cases hw : w q = 0
    · exact Or.inl (mem_biUnion (show q ∈ {q | w q = 0} from hw) ⟨_, e'.symm⟩)
    · obtain ⟨i, k, x, hx, hqe⟩ := F.exists_axis_point hR hq hw
      exact Or.inr (mem_iUnion.2 ⟨(i, k), (x, ‖u‖ / ‖m q‖), ⟨abs_lt.1 hx, mem_univ _⟩, by
        show _ • m (F.Θ _ _) = u
        rw [← hqe]
        exact e'.symm⟩)
  obtain ⟨T, hT0, hT⟩ := F.exists_time_mapsTo hW hcore
  have hK : IsCompact F.below := F.isClosed_below.isCompact
  have hmc := m.contMDiff.continuous
  have hlift : ∃ s : M → ℂ × ℂ, ContinuousOn s F.below ∧
      ∀ q ∈ F.below, IsSpinor (m (F.Θ (-T) q)) (s q) ∧ s q ≠ 0 := by
    refine ⟨fun q => project (m (F.Θ (-T) q)) (σ 0), Continuous.continuousOn ?_,
      fun q hq => ⟨isSpinor_project _ _, hWs _ (hT q hq)⟩⟩
    have hp : Continuous fun v : ℝ × ℂ => project v (σ 0) := by
      have := continuous_len
      unfold project
      fun_prop
    exact hp.comp (hmc.comp (F.continuous_flow_at _))
  obtain ⟨s₁, hs₁, hs₁'⟩ := hlift
  obtain ⟨s₂, hs₂, hs₂', -⟩ := exists_lift_rel hK (f := fun p : ℝ × M => m (F.Θ (-(p.1 * T)) p.2))
    (hmc.comp (F.continuous_flow.comp
      (((continuous_fst.mul continuous_const).neg).prodMk continuous_snd))).continuousOn
    (fun p _ => hm0 _) hs₁ fun q hq => by simpa using hs₁' q hq
  obtain ⟨s, hs, hs', -⟩ := exists_lift_rel hK
    (f := fun p : ℝ × M => (1 - p.1) • n p.2 + p.1 • m p.2)
    (((continuous_const.sub continuous_fst).smul (hn.comp continuous_snd)).add
      (continuous_fst.smul (hmc.comp continuous_snd))).continuousOn
    (fun p hp => hseg p.1 hp.1 p.2) hs₂ fun q hq => by simpa [F.flow_zero] using hs₂' q hq
  exact ⟨s, hs, fun q hq => by simpa using hs' q hq⟩

end LowerFlow

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass
