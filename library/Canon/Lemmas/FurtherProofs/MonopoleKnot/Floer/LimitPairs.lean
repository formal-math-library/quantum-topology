/-
Limits of the pairs on trajectories of monopole Floer theory.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Regular
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.BrokenLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.FiniteClasses
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Limits of pairs on trajectories

The pairs at time zero of flow lines between monopoles are compact modulo gauge, as long as the flow
between the ends is bounded: the limits lie on flow lines with the same or a smaller flow.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.flow_nonneg`: the flow along flow lines.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.exists_limitPair`: the limit.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- Times which move apart have a subsequence for which one of them converges, or they tend to minus
infinity before some index and to infinity from there on. -/
private theorem exists_subseq_tendsto {N : ℕ} {τ : Fin N → ℕ → ℝ}
    (h : ∀ i j, i < j → Tendsto (fun n => τ j n - τ i n) atTop atTop) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ((∃ i t, Tendsto (fun n => τ i (ψ n)) atTop (𝓝 t)) ∨
      ∃ i : Fin (N + 1), (∀ j : Fin N, j.castSucc < i → Tendsto (fun n => τ j (ψ n)) atTop atBot) ∧
        ∀ j : Fin N, i ≤ j.castSucc → Tendsto (fun n => τ j (ψ n)) atTop atTop) := by
  obtain ⟨a, ψ, hψ, ha⟩ := CompactSpace.tendsto_subseq fun n (i : Fin N) => (τ i n : EReal)
  rw [tendsto_pi_nhds] at ha
  refine ⟨ψ, hψ, ?_⟩
  by_cases h1 : ∃ i, ∃ t : ℝ, a i = t
  · obtain ⟨i, t, ht⟩ := h1
    exact .inl ⟨i, t, EReal.tendsto_coe.1 (ht ▸ ha i)⟩
  have h2 (i : Fin N) : a i = ⊥ ∨ a i = ⊤ := by
    induction h3 : a i with
    | bot => exact .inl rfl
    | coe t => exact absurd ⟨i, t, h3⟩ h1
    | top => exact .inr rfl
  refine .inr ⟨(Finset.univ.filter fun j => a j = ⊥).sup Fin.succ, fun j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨i, hi, hij⟩ := Finset.lt_sup_iff.1 hj
    have h3 : a j ≤ a i := by
      rcases (Fin.castSucc_lt_succ_iff.1 hij).eq_or_lt with rfl | h4
      · rfl
      · exact le_of_tendsto_of_tendsto (ha j) (ha i)
          (((h j i h4).comp hψ.tendsto_atTop).eventually_ge_atTop 0 |>.mono fun n hn =>
            EReal.coe_le_coe_iff.2 (sub_nonneg.1 hn))
    rw [(Finset.mem_filter.1 hi).2, le_bot_iff] at h3
    exact EReal.tendsto_coe_nhds_bot_iff.1 (h3 ▸ ha j)
  · have h3 : a j = ⊤ := (h2 j).resolve_left fun h3 => (Fin.castSucc_lt_succ (i := j)).not_ge
      ((Finset.le_sup (f := Fin.succ) (Finset.mem_filter.2 ⟨Finset.mem_univ j, h3⟩)).trans hj)
    exact EReal.tendsto_coe_nhds_top_iff.1 (h3 ▸ ha j)

section Lines

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {x y : MonopoleFloer.Field Y}

/-- Monopoles are constant flow lines. -/
theorem IsMonopole.isFlowLine (hx : IsMonopole he u q x) : IsFlowLine he u q x x fun _ => x := by
  have h1 (l : Filter ℝ) : TendsToField e l (fun _ => x) x :=
    (tendsToField_iff he (fun _ => hx.smooth) hx.smooth).2 fun k => by
      simp only [sub_self, fieldNorm_zero_right, tendsto_const_nhds]
  refine ⟨isSmoothFamily_const hx.smooth, fun t => ?_, h1 _, h1 _⟩
  rw [hx.gradient_eq_zero, neg_zero, timeDeriv_one]
  exact Prod.ext (funext fun _ => deriv_const _ _) (funext fun _ => deriv_const _ _)

/-- Flow lines moved in time. -/
theorem IsFlowLine.shift {z : ℝ → MonopoleFloer.Field Y} (hz : IsFlowLine he u q x y z)
    (hx : IsSmoothField x) (hy : IsSmoothField y) (t : ℝ) :
    IsFlowLine he u q x y fun s => z (s + t) := by
  have hs := isSmoothField_slice hz.smooth
  refine ⟨isSmoothFamily_shift hz.smooth t, fun s => (timeDeriv_shift z t s).trans (hz.flow _),
    (tendsToField_iff he (fun s => hs _) hx).2 fun k =>
      ((tendsToField_iff he hs hx).1 hz.tendsto_atBot k).comp
        (tendsto_atBot_add_const_right _ t tendsto_id),
    (tendsToField_iff he (fun s => hs _) hy).2 fun k =>
      ((tendsToField_iff he hs hy).1 hz.tendsto_atTop k).comp
        (tendsto_atTop_add_const_right _ t tendsto_id)⟩

end Lines

namespace SliceDatum.IsRegular

variable {D : SliceDatum} (hD : D.IsRegular)
include hD

/-- **The flow along a flow line** is not negative. -/
theorem flow_nonneg {x y : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice}
    (hx : D.IsGenerator x) (hy : D.IsGenerator y)
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z) : 0 ≤ D.flow x y := by
  by_cases h : ∃ t, z t ≠ z 0
  · exact (hD.flow_pos hx hy hz h).le
  have h1 : z = fun _ => z 0 := funext fun t => not_not.1 fun ht => h ⟨t, ht⟩
  have h2 {l : Filter ℝ} [l.NeBot] {p : MonopoleFloer.Field D.Slice}
      (hp : TendsToField D.frame l z p) : z 0 = p := by
    rw [h1] at hp
    exact Prod.ext (funext fun y => tendsto_nhds_unique tendsto_const_nhds
      (tendsto_of_tendsSmoothly hp.1 y)) (funext fun y => tendsto_nhds_unique tendsto_const_nhds
        (tendsto_of_tendsSmoothly hp.2 y))
  rw [← h2 hz.tendsto_atBot, ← h2 hz.tendsto_atTop, flow_self (isSmoothField_slice hz.smooth 0)]

/-- **Limits of the pairs on trajectories.**  If the flows are bounded, a subsequence of the pairs
at time zero tends, modulo gauge, to a pair on a flow line with the same or a smaller flow. -/
theorem exists_limitPair {m : ℤ} {x y : ℕ → MonopoleFloer.Field D.Slice}
    {z : ℕ → ℝ → MonopoleFloer.Field D.Slice}
    (hx : ∀ n, D.IsGenerator (x n)) (hy : ∀ n, D.IsGenerator (y n))
    (hz : ∀ n, IsFlowLine D.isLocalFrameOn D.field D.perturbation (x n) (y n) (z n))
    (hm : ∀ n, D.flow (x n) (y n) ≤ m) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℕ → D.Slice → ℂ, (∀ n, g n ∈ gaugeGroup D.Slice) ∧
      ∃ (x' y' : MonopoleFloer.Field D.Slice) (z' : ℝ → MonopoleFloer.Field D.Slice),
        D.IsGenerator x' ∧ D.IsGenerator y' ∧
        IsFlowLine D.isLocalFrameOn D.field D.perturbation x' y' z' ∧
        (∀ n, D.flow x' y' ≤ D.flow (x (φ n)) (y (φ n))) ∧
        ∀ k, Tendsto (fun n => fieldNorm D.frame k
          (gaugeField D.isLocalFrameOn D.field (g n) (z (φ n) 0) - z' 0)) atTop (𝓝 0) := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
    D.field_ne_zero
  have := hD.finite_criticalClass
  choose a ha using fun n => (hx n).exists_isRepresentedBy
  choose b hb using fun n => (hy n).exists_isRepresentedBy
  obtain ⟨⟨s, t, d⟩, hd⟩ := Finite.exists_infinite_fiber fun n => (a n, b n,
    (⟨D.flow (x n) (y n), hD.flow_nonneg (hx n) (hy n) (hz n), hm n⟩ : Icc 0 m))
  obtain ⟨ψ, hψ, hψ'⟩ := extraction_of_frequently_atTop
    (Nat.frequently_atTop_iff_infinite.2 (infinite_coe_iff.1 hd))
  simp only [mem_singleton_iff, Prod.mk.injEq, Subtype.ext_iff] at hψ'
  obtain ⟨φ, hφ, g, hg, N, τ, w, p, hp, -, -, hpd, hw, hlim⟩ := hD.exists_tendsToBroken
    (fun n => (hψ' n).1 ▸ ha (ψ n)) (fun n => (hψ' n).2.1 ▸ hb (ψ n)) (fun n => hz (ψ n))
    fun n => (hψ' n).2.2
  obtain ⟨ρ, hρ, h⟩ := exists_subseq_tendsto hlim.tendsto_sub
  refine ⟨ψ ∘ φ ∘ ρ, hψ.comp (hφ.comp hρ), g ∘ ρ, fun n => hg _, ?_⟩
  have hmono : Monotone fun i => D.flow (p 0) (p i) := Fin.monotone_iff_le_succ.2 fun i => by
    have h1 := flow_add (hp 0).smooth (hp i.castSucc).smooth (hp i.succ).smooth
    have h2 := hD.flow_nonneg (hp _) (hp _) (hw i).1
    omega
  have h0 : D.flow (p 0) (p 0) = 0 := flow_self (hp 0).smooth
  have hd0 (n : ℕ) : D.flow (x (ψ (φ (ρ n)))) (y (ψ (φ (ρ n)))) = d := (hψ' _).2.2
  have hzg (n : ℕ) : IsSmoothFamily fun t => gaugeField D.isLocalFrameOn D.field (g n)
      (z (ψ (φ n)) t) := ((hz _).gaugeField D.contMDiff_field D.field_ne_zero D.isTame
    (hx _).smooth (hy _).smooth (hg n)).smooth
  rcases h with ⟨i, t, ht⟩ | ⟨i, h1, h2⟩
  · have hws := (hw i).1.smooth
    refine ⟨p i.castSucc, p i.succ, fun s => w i (s + -t), hp _, hp _,
      (hw i).1.shift (hp _).smooth (hp _).smooth _, fun n => ?_, fun k =>
        tendsto_fieldNorm_zero fun ε hε => ?_⟩
    · have h1 := flow_add (hp 0).smooth (hp i.castSucc).smooth (hp i.succ).smooth
      have h2 := hmono (Fin.zero_le i.castSucc)
      have h3 := hmono (Fin.le_last i.succ)
      exact le_of_le_of_eq (by dsimp only at h2 h3; omega) (hd0 n).symm
    · have hJ (s : ℝ) : s ∈ {s | ∀ᶠ n in atTop, τ i n + s ∈ (univ : Set ℝ)} :=
        .of_forall fun _ => mem_univ _
      have h1 := ((hlim.tendsToPath i).comp hρ.tendsto_atTop).eventually_fieldNorm_le
        D.isLocalFrameOn (fun n => isSmoothFamily_comp (hzg _) (contDiff_const.add contDiff_id)) hws
        (hJ (-t - 1)) (hJ (-t + 1)) (by linarith) k (half_pos hε)
      have h2 : IsSmoothFamily fun s => w i s - w i (-t) :=
        ⟨hws.1.sub ((isSmoothField_slice hws (-t)).1.comp contMDiff_snd),
          hws.2.sub ((isSmoothField_slice hws (-t)).2.comp contMDiff_snd)⟩
      have h3 := ((continuous_fieldNorm_family D.isLocalFrameOn h2 k).tendsto (-t)).comp ht.neg
      rw [sub_self, fieldNorm_zero_right] at h3
      filter_upwards [h1, h3.eventually_le_const (half_pos hε),
        ht.neg.eventually (Icc_mem_nhds (sub_one_lt (-t)) (lt_add_one (-t)))] with n h4 h5 h6
      have h7 := h4 _ h6
      simp only [add_neg_cancel] at h7
      have h8 := fieldNorm_sub_le D.isLocalFrameOn (isSmoothField_slice (hzg (ρ n)) 0)
        (isSmoothField_slice hws (-τ i (ρ n))) (isSmoothField_slice hws (-t)) k
      rw [zero_add]
      exact h8.trans ((add_le_add h7 h5).trans (add_halves ε).le)
  · refine ⟨p i, p i, fun _ => p i, hp i, hp i, (hp i).isFlowLine, fun n => ?_, fun k =>
      tendsto_fieldNorm_zero fun ε hε => ?_⟩
    · exact (flow_self (hp i).smooth).trans_le ((h0.ge.trans (hmono (Fin.le_last 0))).trans_eq
        (hpd.trans (hd0 n).symm))
    · obtain ⟨R, hR⟩ := hlim.tendsto_between k ε hε
      filter_upwards [hρ.tendsto_atTop.eventually hR, eventually_all.2 fun j =>
        eventually_imp_distrib_left.2 fun hj => (h1 j hj).eventually_le_atBot (-R),
        eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hj =>
          (h2 j hj).eventually_ge_atTop R] with n h3 h4 h5
      exact h3 i 0 (mem_univ _) (fun j hj => by linarith [h4 j hj]) fun j hj => by
        linarith [h5 j hj]

end SliceDatum.IsRegular

end FurtherProofs.MonopoleKnot
