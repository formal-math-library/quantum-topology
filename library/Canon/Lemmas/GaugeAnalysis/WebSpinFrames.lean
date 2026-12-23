/-
The pieces of a lift of a bifold bundle as a system of frames, and holonomy in the lift as its
transport.
-/
import Canon.Lemmas.GaugeAnalysis.WebLiftCalculus
import Canon.Lemmas.GaugeAnalysis.WebRotationFrames

/-!
# The quaternion frames of a lift

The pieces of a lift of a bifold bundle, with its quaternions, form a system of frames, which are
smooth as they lie over smooth rotations.  A connection gives a potential on it, and holonomy in
the lift is its transport over `[0, 2π]`.

## Main results

* `GaugeAnalysis.spinFrames`: the system of frames.
* `GaugeAnalysis.isPotential_spinPotential`: connections give potentials.
* `GaugeAnalysis.isSpinHolonomy_iff`: holonomy in the lift as transport.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb InstantonWeb.FlatModel FarTopology.Excision

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {S R : Set M} {A : BifoldAtlas n I M S}
  {P : BifoldBundle A}

/-- The quaternions of a lift along a change of charts are smooth at the pairs of points of
pieces. -/
theorem exists_change_lift (L : SpinLift P R) {p q : A.Index × Set (Coord n)} (hp : p ∈ L.pieces)
    (hq : q ∈ L.pieces) {x y : Coord n} (hx : x ∈ p.2) (hy : y ∈ q.2)
    (hc : A.chart p.1 x = A.chart q.1 y) :
    ∃ (ψ : Coord n → Coord n) (h : Coord n → ℍ[ℝ]), ContDiffAt ℝ ∞ ψ x ∧ ContDiffAt ℝ ∞ h x ∧
      ψ x = y ∧ (∀ᶠ r in 𝓝 x, ψ r ∈ q.2 ∧ A.chart q.1 (ψ r) = A.chart p.1 r) ∧
      ∀ᶠ z in 𝓝 (x, y), z.1 ∈ p.2 → z.2 ∈ q.2 → A.chart p.1 z.1 = A.chart q.1 z.2 →
        z.2 = ψ z.1 ∧ L.lift p q z.1 z.2 = h z.1 := by
  obtain ⟨hpo, hpr⟩ := L.isOpen_piece p hp
  obtain ⟨hqo, hqr⟩ := L.isOpen_piece q hq
  obtain ⟨hxr, -⟩ := hpr x hx
  obtain ⟨ψ, f, hψ, hf, hψx, hlift, hev⟩ :=
    (rotationFrames P).exists_change p.1 q.1 x hxr y (hqr y hy).1 hc
  have hψq : ∀ᶠ r in 𝓝 x, ψ r ∈ q.2 ∧ A.chart q.1 (ψ r) = A.chart p.1 r := by
    filter_upwards [hlift, hψ.continuousAt.preimage_mem_nhds
      (hqo.mem_nhds (show ψ x ∈ q.2 by rwa [hψx]))] with r hr hr' using ⟨hr', hr.2⟩
  have hlr : ∀ᶠ r in 𝓝 x, LiftsRotation (L.lift p q r (ψ r)) (f r) := by
    have hpair : Tendsto (fun r => (r, ψ r)) (𝓝 x) (𝓝 (x, y)) := by
      rw [← hψx]
      exact continuousAt_id.prodMk hψ.continuousAt
    filter_upwards [hψq, hpo.mem_nhds hx, hpair.eventually hev] with r hr hrp hr'
    have h := L.liftsRotation p hp q hq r hrp (ψ r) hr.1 hr.2.symm
    rwa [show P.transition p.1 q.1 r (ψ r) = f r from
      (hr' (hpr r hrp).1 (hqr _ hr.1).1 hr.2.symm).2] at h
  obtain ⟨W, φ, hφ, hxW, hφx, -⟩ := exists_lift_regular hxr (hqr y hy).1.1 hc
  have hφs := hφ.2.2.2.1.contDiffAt (hφ.1.mem_nhds hxW)
  have hψφ : ψ =ᶠ[𝓝 x] φ := by
    have hpair : Tendsto (fun r => (r, φ r)) (𝓝 x) (𝓝 (x, y)) := by
      rw [← hφx]
      exact continuousAt_id.prodMk hφs.continuousAt
    filter_upwards [hpair.eventually hev, hφ.1.mem_nhds hxW,
      (isOpen_isRegularPoint A p.1).mem_nhds hxr] with r hr hrW hrr
    exact (hr hrr (isRegularPoint_of_chart_eq hrr (hφ.2.2.1 hrW) (hφ.2.2.2.2 r hrW).symm)
      (hφ.2.2.2.2 r hrW).symm).1.symm
  have hcont : ContinuousAt (fun r => L.lift p q r (ψ r)) x := by
    have hset : {r ∈ W ∩ p.2 | φ r ∈ q.2} ∈ 𝓝 x :=
      inter_mem ((hφ.1.inter hpo).mem_nhds ⟨hxW, hx⟩) (hφs.continuousAt.preimage_mem_nhds
        (hqo.mem_nhds (show φ x ∈ q.2 by rwa [hφx])))
    exact ((L.continuousOn_lift p hp q hq W φ hφ).continuousAt hset).congr
      (hψφ.mono fun r hr => by simp only [hr])
  refine ⟨ψ, fun r => L.lift p q r (ψ r), hψ, contDiffAt_of_liftsRotation hcont hf hlr, hψx, hψq,
    ?_⟩
  filter_upwards [hev] with z hz h1 h2 h3
  have he := (hz (hpr _ h1).1 (hqr _ h2).1 h3).1
  exact ⟨he, by rw [← he]⟩

/-- The pieces of a lift with its quaternions, as a system of frames. -/
def spinFrames (L : SpinLift P R) : FrameSystem n I M L.pieces ℍ[ℝ] where
  dom p := p.1.2
  chart p := A.chart p.1.1
  trans p q := L.lift p.1 q.1
  exists_inverse p x hx := by
    obtain ⟨hpo, hpr⟩ := L.isOpen_piece p.1 p.2
    obtain ⟨V, τ, hVo, hxV, hVreg, -, hτ, hτs⟩ := exists_chartInverse A (hpr x hx).1
    exact ⟨V ∩ p.1.2, τ, hVo.inter hpo, ⟨hxV, hx⟩, inter_subset_right,
      A.isOpen_image _ _ (hVo.inter hpo) fun r hr => (hpr r hr.2).1.1, fun r hr => hτ r hr.1,
      hτs.mono (image_mono inter_subset_left)⟩
  star_mul_trans p q x hx y hy h :=
    (ParallelFrame.unit_mul_star (L.liftsRotation p.1 p.2 q.1 q.2 x hx y hy h).1).2
  trans_comp p q o x hx y hy z hz :=
    L.lift_comp p.1 p.2 q.1 q.2 o.1 o.2 x hx y hy z hz
  exists_change p q _ hx _ hy hc := exists_change_lift L p.2 q.2 hx hy hc

/-- The coefficients of a connection in the lift. -/
def spinPotential (L : SpinLift P R) (B : FrameOneForm A) (p : L.pieces) (x : Coord n) :
    Coord n →L[ℝ] ℍ[ℝ] :=
  ParallelFrame.spinCLM.comp (formPotential B p.1.1 x)

omit [IsManifold I ∞ M] in
/-- The value of the coefficients. -/
theorem spinPotential_apply (L : SpinLift P R) (B : FrameOneForm A) (p : L.pieces)
    (x v : Coord n) :
    spinPotential L B p x v = spinValue (formPotential B p.1.1 x v) := rfl

omit [IsManifold I ∞ M] in
/-- The coefficients are linear in the form. -/
theorem spinPotential_add_smul (L : SpinLift P R) (B b : FrameOneForm A) (s : ℝ) (p : L.pieces)
    (x : Coord n) :
    spinPotential L (B + s • b) p x = spinPotential L B p x + s • spinPotential L b p x := by
  simp [spinPotential, formPotential_add_smul, ContinuousLinearMap.comp_add]

/-- **A connection gives a potential in the lift.** -/
theorem isPotential_spinPotential (L : SpinLift P R) {B : FrameOneForm A}
    (hB : P.IsConnection B) : (spinFrames L).IsPotential (spinPotential L B) := by
  have hP := isPotential_formPotential hB
  refine ⟨fun p => (contDiff_const (c := ParallelFrame.spinCLM)).contDiffOn.clm_comp
    ((hP.1 p.1.1).mono fun x hx => ((L.isOpen_piece p.1 p.2).2 x hx).1),
    fun p x _ v => Quaternion.star_eq_neg.2 (spin_re _),
    fun p q x hx y hy ψ h hψ hh hψx hl heq v => ?_⟩
  obtain ⟨hpo, hpr⟩ := L.isOpen_piece p.1 p.2
  obtain ⟨hqo, hqr⟩ := L.isOpen_piece q.1 q.2
  have hc : A.chart p.1.1 x = A.chart q.1.1 y := by
    have := hl.self_of_nhds.2
    rw [hψx] at this
    exact this.symm
  obtain ⟨ψ', f, hψ', hf, hψx', hlift', hev⟩ :=
    (rotationFrames P).exists_change p.1.1 q.1.1 x (hpr x hx).1 y (hqr y hy).1 hc
  have hpair : Tendsto (fun r => (r, ψ r)) (𝓝 x) (𝓝 (x, y)) := by
    rw [← hψx]
    exact continuousAt_id.prodMk hψ.continuousAt
  have hboth : ∀ᶠ r in 𝓝 x, LiftsRotation (h r) (f r) ∧ P.transition p.1.1 q.1.1 r (ψ r) = f r := by
    filter_upwards [hl, hpo.mem_nhds hx, hpair.eventually hev, heq] with r hr hrp hr' hr''
    have hT := (hr' (hpr r hrp).1 (hqr _ hr.1).1 hr.2.symm).2
    have hLR := L.liftsRotation p.1 p.2 q.1 q.2 r hrp (ψ r) hr.1 hr.2.symm
    refine ⟨?_, hT⟩
    rw [← hr'' hrp]
    rw [show P.transition p.1.1 q.1.1 r (ψ r) = f r from hT] at hLR
    exact hLR
  have hd := hP.2.2 p.1.1 q.1.1 x (hpr x hx).1 y (hqr y hy).1 ψ f hψ hf hψx
    (hl.mono fun r hr => ⟨(hqr _ hr.1).1, hr.2⟩) (hboth.mono fun r hr _ => hr.2) v
  simp only [spinPotential_apply]
  exact fderiv_of_liftsRotation (hh.differentiableAt (by simp)) (hf.differentiableAt (by simp))
    (hboth.mono fun r hr => hr.1) (hP.2.1 _ _ (hpr x hx).1 v) (hP.2.1 _ _ (hqr y hy).1 _) hd

omit [IsManifold I ∞ M] in
/-- The velocity value of the coefficients is the expression in the definition of holonomy. -/
theorem spinPotential_deriv (L : SpinLift P R) (B : FrameOneForm A) (p : L.pieces)
    (γ : ℝ → Coord n) (t : ℝ) :
    spinPotential L B p (γ t) (deriv γ t) =
      ∑ μ, deriv γ t μ • spinValue (B p.1.1 (γ t) μ) := by
  simp only [spinPotential, ContinuousLinearMap.comp_apply, formPotential_deriv, map_sum,
    map_smul, ParallelFrame.spinCLM_apply]

/-- **Holonomy in the lift is transport over a period.** -/
theorem isSpinHolonomy_iff {L : SpinLift P R} {B : FrameOneForm A} {c : ℝ → M}
    {p : A.Index × Set (Coord n)} (hp : p ∈ L.pieces) {x : Coord n} {v : ℍ[ℝ]} :
    IsSpinHolonomy L B c p x v ↔ ∃ u : ℝ → L.pieces → Coord n → ℍ[ℝ],
      (spinFrames L).IsTransport (spinPotential L B) c 0 (2 * Real.pi) u ∧
        u 0 ⟨p, hp⟩ x = 1 ∧ u (2 * Real.pi) ⟨p, hp⟩ x = v := by
  constructor
  · rintro ⟨u, h0, h1, hc, hd⟩
    refine ⟨fun t q z => u t q.1 z, ⟨fun t ht j k y hy z hz => hc t ht j.1 j.2 k.1 k.2 y hy z hz,
      fun a b q γ ha hb hγ hl => ?_⟩, h0, h1⟩
    simp only [spinPotential_deriv]
    exact hd a b q.1 γ q.2 ha hb hγ hl
  · classical
    rintro ⟨u, ⟨hc, hd⟩, h0, h1⟩
    refine ⟨fun t q z => if hq : q ∈ L.pieces then u t ⟨q, hq⟩ z else 0, by simp [hp, h0],
      by simp [hp, h1], fun t ht q hq o ho y hy z hz hqy hoz => ?_,
      fun a b q γ hq ha hb hγ hl => ?_⟩
    · simp only [dif_pos hq, dif_pos ho]
      exact hc t ht ⟨q, hq⟩ ⟨o, ho⟩ y hy z hz hqy hoz
    · simp only [dif_pos hq]
      simpa only [spinPotential_deriv] using hd a b ⟨q, hq⟩ γ ha hb hγ hl

end GaugeAnalysis

end
