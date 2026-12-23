/-
Flow lines which are near a given one at time zero are near it on the whole cylinder.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.SmallerDimension
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.CylinderEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Velocity

/-!
# Flow lines near a flow line

Flow lines between monopoles, along which the spectral flow has one value, have broken limits.  If
they tend to a flow line `z` with the same flow at time zero, after gauge transformations of the
slice, then the limit is gauge equivalent to `z`.  As it has the same dimension, nothing is lost at
the ends, and they tend to `z` in `L²_2`.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.exists_isGaugedPath`: flow lines near `z`.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Turn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T}

local instance : NormedSpace ℝ S.pairs.secondJets := Submodule.normedSpace _

/-- **Pairs near `u`** are near each pair which is gauge equivalent to `u`. -/
private theorem exists_isSecondJet_turn {u u' : M → PairSpace} (hu : S.pairs.IsBounded u)
    (hu' : S.pairs.IsBounded u') (h : IsGaugeEquivalent T u u') :
    ∃ K : ℝ, 0 < K ∧ ∀ (v : M → PairSpace) (J : S.pairs.secondJets),
      S.pairs.IsSecondJet J.1 (fun p => v p - u p) →
        ∃ (J' : S.pairs.secondJets) (w : M → PairSpace), S.pairs.IsSecondJet J'.1 w ∧
          IsGaugeEquivalent T v (u' + w) ∧ ‖J'‖ ≤ K * ‖J‖ := by
  have hf {u : M → PairSpace} (hu : S.pairs.IsBounded u) : S.theory.IsField u := by
    obtain ⟨C, hC⟩ := hu.2
    exact ⟨hu.1, C, fun x => (hC x).1⟩
  obtain ⟨g, rfl⟩ := exists_turn_eq (hf hu) (hf hu') h
  have hg : g ∈ secondGaugeGroup T := by
    have h1 : gaugeForm T (fun y => (g.1 y : ℂ)) = fun x => (u x).fst - (turn g u x).fst :=
      funext fun x => (sub_sub_cancel _ _).symm
    exact (congrArg _ h1).mpr ((MetricBundle.isBounded_prod.1 hu).1.sub
      (MetricBundle.isBounded_prod.1 hu').1)
  have h2 := (turnSecondJets S ⟨g, hg⟩ : S.pairs.secondJets →L[ℝ] S.pairs.secondJets).bound
  refine h2.imp fun K h2 => ⟨h2.1, fun v J hJ => ⟨turnSecondJets S ⟨g, hg⟩ J, _,
    isSecondJet_turnSecondJets ⟨g, hg⟩ hJ, ⟨fun x => (g.1 x : ℂ), g.2.1, fun x =>
      (g.1 x).norm_coe, ?_⟩, h2.2 J⟩⟩
  funext x
  change turn g v x = turn g u x + turnPair (g.1 x) (v x - u x)
  rw [turn_apply, turn_apply, map_sub]
  abel

end Turn

namespace SliceDatum

variable {D : SliceDatum} {x y : MonopoleFloer.Field D.Slice}
  {z : ℝ → MonopoleFloer.Field D.Slice}

/-- Gauge transformations are isometries of order zero. -/
theorem fieldNorm_gaugeField_sub {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice)
    (x y : MonopoleFloer.Field D.Slice) :
    fieldNorm D.frame 0 (gaugeField D.isLocalFrameOn D.field g x -
      gaugeField D.isLocalFrameOn D.field g y) = fieldNorm D.frame 0 (x - y) := by
  have h1 := gaugeField_add_smul (he := D.isLocalFrameOn) (u := D.field) (g := g) y (x - y) 1
  rw [one_smul, one_smul, add_sub_cancel] at h1
  rw [h1, add_sub_cancel_left, fieldNorm_zero_turnField D.field_ne_zero hg]

/-- Two limits of gauge transforms of the same pairs are gauge equivalent. -/
private theorem exists_gaugeField_eq {v : ℕ → MonopoleFloer.Field D.Slice}
    (hv : ∀ n, IsSmoothField (v n)) (hx : IsSmoothField x) (hy : IsSmoothField y)
    {g h : ℕ → D.Slice → ℂ} (hg : ∀ n, g n ∈ gaugeGroup D.Slice)
    (hh : ∀ n, h n ∈ gaugeGroup D.Slice)
    (hgx : Tendsto (fun n => fieldNorm D.frame 0
      (gaugeField D.isLocalFrameOn D.field (g n) (v n) - x)) atTop (𝓝 0))
    (hhy : Tendsto (fun n => fieldNorm D.frame 0
      (gaugeField D.isLocalFrameOn D.field (h n) (v n) - y)) atTop (𝓝 0)) :
    ∃ k ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field k x = y := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
    D.field_ne_zero
  have hi (n : ℕ) := inv_mem_gaugeGroup (hg n)
  refine exists_gaugeField_eq_of_tendsto (he := D.isLocalFrameOn) D.contMDiff_field D.field_ne_zero
    hy hx (k := 0) (fun n => mul_mem_gaugeGroup (hi n) (hh n)) ?_
  refine squeeze_zero (fun n => Real.sqrt_nonneg _) (fun n => ?_) (by simpa using hgx.add hhy)
  rw [← gaugeField_gaugeField D.field_ne_zero (hh n) (hi n)]
  refine (fieldNorm_sub_le D.isLocalFrameOn (isSmoothField_gaugeField hn (hh n)
    (isSmoothField_gaugeField hn (hi n) hx)) (isSmoothField_gaugeField hn (hh n) (hv n)) hy 0).trans
      (add_le_add (le_of_eq ?_) le_rfl)
  have h1 := gaugeField_inv_gaugeField (he := D.isLocalFrameOn) D.field_ne_zero (hg n) (v n)
  rw [fieldNorm_gaugeField_sub (hh n), ← h1, fieldNorm_gaugeField_sub (hi n), h1]
  exact fieldNorm_sub_comm D.isLocalFrameOn hx (isSmoothField_gaugeField hn (hg n) (hv n)) 0

/-- The slices of a gauge transform of a path. -/
private theorem symm_gauge {g : ℝ × D.Slice → ℂ}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ g) (t : ℝ) :
    (D.pathEquiv.symm (gauge D.metric.cylinder g (D.pathEquiv (0, z)))).2 t =
      gaugeField D.isLocalFrameOn D.field (fun y => g (t, y)) (z t) := by
  rw [D.gauge_pathEquiv hg, D.pathEquiv.symm_apply_apply]

/-- Gauge transforms of a path which do not depend on the time. -/
private theorem isGaugeEquivalent_gaugeField {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice) :
    IsGaugeEquivalent D.metric.cylinder (D.pathEquiv (0, z))
      (D.pathEquiv (0, fun t => gaugeField D.isLocalFrameOn D.field g (z t))) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun q : ℝ × D.Slice => g q.2 :=
    hg.1.comp contMDiff_snd
  refine ⟨_, h1, fun q => hg.2 q.2, (D.gauge_pathEquiv h1 0 z).trans
    (congrArg (fun c => D.pathEquiv (c, _)) ?_)⟩
  funext t y
  simp

private theorem mem_between_iff {a b : D.CriticalClass} {v : ℝ × D.Slice → PairSpace} :
    v ∈ D.cylinder.between (fun _ => a) (fun _ => b) ↔
      v ∈ withLimits D.cylinder.toEnd (limits a b) := by
  refine iff_of_eq (congrArg (v ∈ withLimits D.cylinder.toEnd ·) ?_)
  funext k
  rcases k with k | k <;> rfl

namespace IsRegular

variable (hD : D.IsRegular)
include hD

/-- **The limit of flow lines** which tend to the flow line `z` at time zero is equivalent to it. -/
private theorem isGaugeEquivalent_of_tendsto
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z)
    {w : ℕ → ℝ → MonopoleFloer.Field D.Slice} (hw : ∀ n, IsSmoothFamily (w n))
    {g : ℕ → D.Slice → ℂ} (hg : ∀ n, g n ∈ gaugeGroup D.Slice)
    (hl : Tendsto (fun n => fieldNorm D.frame 0
      (gaugeField D.isLocalFrameOn D.field (g n) (w n 0) - z 0)) atTop (𝓝 0))
    {h : ℕ → ℝ × D.Slice → ℂ} {u : ℝ × D.Slice → PairSpace}
    (hh : D.spinc.TendstoGauge (fun n => D.pathEquiv (0, w n)) h u)
    (hu : ((D.family Unit).problem fun _ _ => ()).IsSolution ((), u)) {a b : D.CriticalClass}
    (hab : u ∈ D.cylinder.between (fun _ => a) fun _ => b) :
    IsGaugeEquivalent D.metric.cylinder u (D.pathEquiv (0, z)) := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
    D.field_ne_zero
  obtain ⟨x', y', ζ, hx', hy', hζ, huζ⟩ := hD.exists_isFlowLine hu.isField hu.equation_eq_zero hab
  obtain ⟨k, hk, hk1, rfl⟩ := (equivalence_isGaugeEquivalent _).symm huζ
  have h0 {g : ℝ × D.Slice → ℂ} (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ g)
      (hg1 : ∀ p, ‖g p‖ = 1) : (fun y => g (0, y)) ∈ gaugeGroup D.Slice :=
    ⟨hg.comp (contMDiff_const.prodMk contMDiff_id), fun y => hg1 _⟩
  have hk0 := h0 hk hk1
  have hs (n : ℕ) : D.spinc.pairs.IsSmooth
      (gauge D.metric.cylinder (h n) (D.pathEquiv (0, w n))) :=
    SpincBundle.isSmooth_gauge (isSmooth_path.2 ⟨contMDiff_const, hw n⟩) (hh.contMDiff n)
      (hh.norm_eq_one n)
  have h1 := D.neck.tendsto_fieldNorm_slice (t := 0) (mem_univ 0) hs hh.isSmooth (fun y =>
    (MetricBundle.convergesSmoothly_iff isOpen_univ (fun n x _ => (hs n).isSmoothAt x)
      fun x _ => hh.isSmooth.isSmoothAt x).1 hh.convergesSmoothly _ trivial) 0
  have h2 (n : ℕ) : D.neck.slice (gauge D.metric.cylinder (h n) (D.pathEquiv (0, w n))) 0 =
      gaugeField D.isLocalFrameOn D.field (fun y => h n (0, y)) (w n 0) :=
    symm_gauge (hh.contMDiff n) 0
  have h3 : D.neck.slice (gauge D.metric.cylinder k (D.pathEquiv (0, ζ))) 0 =
      gaugeField D.isLocalFrameOn D.field (fun y => k (0, y)) (ζ 0) := symm_gauge hk 0
  simp only [h2, h3] at h1
  obtain ⟨k', hk', h4⟩ := exists_gaugeField_eq (fun n => isSmoothField_slice (hw n) 0)
    (isSmoothField_gaugeField hn hk0 (isSmoothField_slice hζ.smooth 0))
    (isSmoothField_slice hz.smooth 0) (fun n => h0 (hh.contMDiff n) (hh.norm_eq_one n)) hg h1 hl
  rw [gaugeField_gaugeField D.field_ne_zero hk' hk0] at h4
  have hkk := mul_mem_gaugeGroup hk0 hk'
  have h5 := hζ.gaugeField D.contMDiff_field D.field_ne_zero D.isTame
    hx'.isMonopole.smooth hy'.isMonopole.smooth hkk
  have h6 := eq_of_flow D.contMDiff_field D.field_ne_zero D.isTame h5.smooth hz.smooth h5.flow
    hz.flow h4
  exact (equivalence_isGaugeEquivalent _).trans huζ (h6 ▸ isGaugeEquivalent_gaugeField hkk)

variable (hx : D.IsGenerator x) (hy : D.IsGenerator y)
  (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z)
  {a b : ℕ → MonopoleFloer.Field D.Slice} {w : ℕ → ℝ → MonopoleFloer.Field D.Slice}
  {g : ℕ → D.Slice → ℂ} (ha : ∀ n, D.IsGenerator (a n)) (hb : ∀ n, D.IsGenerator (b n))
  (hw : ∀ n, IsFlowLine D.isLocalFrameOn D.field D.perturbation (a n) (b n) (w n))
  (hf : ∀ n, D.flow (a n) (b n) = D.flow x y) (hg : ∀ n, g n ∈ gaugeGroup D.Slice)
  (hl : Tendsto (fun n => fieldNorm D.frame 0
    (gaugeField D.isLocalFrameOn D.field (g n) (w n 0) - z 0)) atTop (𝓝 0))
include hx hy hz ha hb hw hf hg hl

/-- **Flow lines which tend to the flow line `z` at time zero** have a subsequence which tends to it
on the cylinder, if the flow along them is the same. -/
private theorem exists_tendstoGauge : ∃ φ : ℕ → ℕ, ∃ u h t₀ m,
    D.spinc.TendstoGauge (fun n => D.pathEquiv (0, w (φ n))) h u ∧
      (∃ r, ∀ n, D.pathEquiv (0, w (φ n)) ∈ withLimits D.cylinder.toEnd r) ∧
      D.cylinder.IsBrokenLimit t₀ (fun n =>
        gauge D.metric.cylinder (h n) (D.pathEquiv (0, w (φ n)))) u m ∧ (∀ k, m k = 0) ∧
      IsGaugeEquivalent D.metric.cylinder u (D.pathEquiv (0, z)) := by
  have := hD.finite_criticalClass
  choose s hs using fun n => (ha n).exists_isRepresentedBy
  choose s' hs' using fun n => (hb n).exists_isRepresentedBy
  obtain ⟨⟨c, c'⟩, hc⟩ := Finite.exists_infinite_fiber fun n => (s n, s' n)
  obtain ⟨ψ, hψ, hψc⟩ := extraction_of_frequently_atTop
    (Nat.frequently_atTop_iff_infinite.2 (infinite_coe_iff.1 hc))
  have hC := D.spinc.theory.isCondition_of_contDiff (contDiff_const (𝕜 := ℝ) (E := Unit) (c := ()))
  have h0 {x} (hx : D.IsGenerator x) : D.IsNondegenerate x := hD.isNondegenerate hx.toIsMonopole
  have hd {x y z} (hx : D.IsGenerator x) (hy : D.IsGenerator y)
      (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z) :
      ((D.family Unit).problem fun _ _ => ()).HasDimension ((), D.pathEquiv (0, z))
        (D.flow x y) := by
    simpa using hasDimension_family (l := ()) hC (h0 hx) (h0 hy)
      (isAsymptotic_flowLine hz (h0 hx) (h0 hy))
  obtain ⟨B, hB⟩ := hD.exists_isFlowBound
  have h1 (n : ℕ) : ((), D.pathEquiv (0, w (ψ n))) ∈
      ((D.family Unit).problem fun _ _ => ()).solutions
        (D.cylinder.ofDimension ((D.family Unit).problem fun _ _ => ()) (limits c c')
          (D.flow x y)) := by
    obtain ⟨h3, h4, h5⟩ := hD.mem_between (l := ()) (C := fun _ _ => ()) (hs (ψ n)) (hs' (ψ n))
      (hw (ψ n))
    have h6 : s (ψ n) = c ∧ s' (ψ n) = c' := Prod.ext_iff.1 (hψc n)
    rw [h6.1, h6.2] at h5
    exact ⟨⟨h3, h4, rfl⟩, mem_between_iff.1 h5, hf (ψ n) ▸ hd (ha _) (hb _) (hw _)⟩
  obtain ⟨φ, hφ, ⟨⟨⟩, u⟩, h, t₀, m, r, d, -, hh, hbr, hu, -, -, hd'⟩ :=
    (hD.hasRegularEnds_family hC).exists_isBrokenLimit_le isCompact_univ (B := fun _ => B)
      (fun k => by rcases k with k | k <;> exact hB) fun n => ⟨h1 n, mem_univ _⟩
  have hr : r = limits (r (.inl ())) (r (.inr ())) := by
    funext k
    rcases k with k | k <;> rfl
  rw [hr] at hu
  have h2 := hD.isGaugeEquivalent_of_tendsto hz (fun n => (hw (ψ (φ n))).smooth)
    (fun n => hg (ψ (φ n))) (hl.comp (hψ.comp hφ).tendsto_atTop) hh hu.1 (mem_between_iff.2 hu.2.1)
  refine ⟨ψ ∘ φ, u, h, t₀, m, hh, ⟨_, fun n => (h1 (φ n)).2.1⟩, hbr, (hd' ?_).2, h2⟩
  obtain ⟨e, he⟩ := hx.exists_isRepresentedBy
  obtain ⟨e', he'⟩ := hy.exists_isRepresentedBy
  have h3 := hD.mem_between (l := ()) (C := fun _ _ => ()) he he' hz
  obtain ⟨L, hL, -, h4⟩ := ((D.family Unit).isGaugeInvariant_problem hC).hasDimension hu.1.isField
    h3.1 h2 hu.2.2
  obtain ⟨L', hL', -, h5⟩ := hd hx hy hz
  rw [← h4, ← h5, hL.eq hL']

/-- **Flow lines which tend to the flow line `z` at time zero** are near it in `L²_2` on the
cylinder, after gauge transformations, if the flow along them is the same. -/
theorem exists_isGaugedPath {c : ℝ → MonopoleFloer.Field D.Slice} {J : D.spinc.pairs.secondJets}
    {v : ℝ × D.Slice → PairSpace} (hJ : D.spinc.pairs.IsSecondJet J.1 v)
    (hcz : D.pathEquiv (0, c) + v = D.pathEquiv (0, z))
    (hzb : D.spinc.pairs.IsBounded (D.pathEquiv (0, z))) {ε : ℝ} (hε : 0 < ε) :
    ∃ n J' v', D.IsGaugedPath c (w n) J' v' ∧ ‖J' - J‖ ≤ ε := by
  have h0 := hD.exists_tendstoGauge hx hy hz ha hb hw hf hg hl
  obtain ⟨φ, u, h, t₀, m, hh, ⟨r, hr⟩, hbr, hm, h0⟩ := h0
  have hN (k : Unit ⊕ Unit) : (Sum.elim (fun _ : Unit => D) (fun _ : Unit => D) k).IsRegular := by
    rcases k with k | k <;> exact hD
  have hs (n : ℕ) : D.spinc.pairs.IsSmooth
      (gauge D.metric.cylinder (h n) (D.pathEquiv (0, w (φ n)))) :=
    SpincBundle.isSmooth_gauge (isSmooth_path.2 ⟨contMDiff_const, (hw (φ n)).smooth⟩)
      (hh.contMDiff n) (hh.norm_eq_one n)
  have h1 := exists_isSecondJet_turn (hbr.isBounded hN hs) hzb h0
  obtain ⟨K, hK, h1⟩ := h1
  have hgr (n : ℕ) : gauge D.metric.cylinder (h n) (D.pathEquiv (0, w (φ n))) ∈
      withLimits D.cylinder.toEnd r :=
    IsGaugeEquivalent.mem_withLimits ⟨h n, hh.contMDiff n, hh.norm_eq_one n, rfl⟩ (hr n)
  have h2 := hbr.exists_isSecondJet_le hN hs hgr hm
  obtain ⟨v₁, hv₁, h2⟩ := h2
  have h3 := (h2 (ε / K) (by positivity)).exists
  obtain ⟨n, J₁, hJ₁, hle⟩ := h3
  have h4 := h1 _ _ hJ₁
  obtain ⟨J', v', hJ', h4, h5⟩ := h4
  refine ⟨φ n, J + J', v + v', ⟨hJ.add hJ', ?_⟩, ?_⟩
  · rw [← add_assoc, hcz]
    exact (equivalence_isGaugeEquivalent _).trans ⟨h n, hh.contMDiff n, hh.norm_eq_one n, rfl⟩
      ((equivalence_isGaugeEquivalent _).trans (hv₁ n).2 h4)
  · rw [add_sub_cancel_left]
    exact h5.trans ((mul_le_mul_of_nonneg_left hle hK.le).trans_eq (mul_div_cancel₀ ε hK.ne'))

end IsRegular

end SliceDatum

end FurtherProofs.MonopoleKnot
