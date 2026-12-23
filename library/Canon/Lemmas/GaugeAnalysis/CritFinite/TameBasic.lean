/-
The properties of order zero of the gradient of a perturbation on a manifold.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.PerturbationClauses
import Canon.Lemmas.GaugeAnalysis.CritFinite.PushBounds
import Canon.Lemmas.GaugeAnalysis.CritFinite.TameBasicField
import Canon.Lemmas.GaugeAnalysis.CritFinite.TameFieldPush
import Canon.Lemmas.GaugeAnalysis.CritFinite.TransportReading
import Canon.Lemmas.GaugeAnalysis.WebGradientPlane

/-!
# The gradient of a perturbation is bounded and Lipschitz

For an empty singular set the gradient of a perturbation exists, is differentiable along lines and,
on patches that cover the manifold, is bounded independently of the connection and Lipschitz in the
uniform norms of the forms: it is the push forward of weight fields with these properties.

## Main results

* `GaugeAnalysis.isGradient_gradient_tame`, `GaugeAnalysis.differentiableAt_gradient_line`.
* `GaugeAnalysis.isBoundedFamily_gradient`, `GaugeAnalysis.isBoundedFamily_gradient_sub`.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {A : BifoldAtlas 3 I M (∅ : Set M)} {U w : Set M} {ι : Type*}
  {P : ι → BifoldBundle A} {s : Set (Patch A)}

/-- The velocity of the lift of a curve to a patch, in the potential of a form. -/
theorem Patch.formPotential_deriv_lift (a : Patch A) (B : FrameOneForm A)
    {q : ℝ × Coord 2 → M} (hq : ContMDiff 𝓘(ℝ, ℝ × Coord 2) I ∞ q) {p : ℝ × Coord 2}
    (hp : q p ∈ a.point '' a.source) :
    formPotential B a.index (a.toFun (a.pointInv (q p)))
        (deriv (fun t => a.toFun (a.pointInv (q (t, p.2)))) p.1) =
      pullCoeff (a.pullForm B) (fun z => a.pointInv (q z)) p (1, 0) := by
  obtain ⟨t, y⟩ := p
  set γ : ℝ × Coord 2 → Coord 3 := fun z => a.pointInv (q z)
  have hline : HasDerivAt (fun r : ℝ => (r, y)) ((1 : ℝ), (0 : Coord 2)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
  have hγ : DifferentiableAt ℝ γ (t, y) :=
    (a.contDiffAt_pointInv_comp hq hp).differentiableAt (by simp)
  have ha : DifferentiableAt ℝ a.toFun (γ (t, y)) :=
    (a.contDiffOn_toFun.differentiableOn (by simp)).differentiableAt
      (a.isOpen_source.mem_nhds (a.point_pointInv hp).1)
  have hd : deriv (fun r => a.toFun (γ (r, y))) t =
      fderiv ℝ a.toFun (γ (t, y)) (fderiv ℝ γ (t, y) (1, 0)) :=
    (ha.hasFDerivAt.comp_hasDerivAt t
      (hγ.hasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (r, y)) t hline)).deriv
  rw [pullCoeff_apply]
  show formPotential B a.index (a.toFun (γ (t, y))) (deriv (fun r => a.toFun (γ (r, y))) t) = _
  rw [hd]
  set z := fderiv ℝ γ (t, y) (1, 0)
  conv_lhs => rw [show z = ∑ ν, z ν • EuclideanSpace.single ν (1 : ℝ) by
    ext i; simp [Pi.single_apply], map_sum, map_sum]
  exact Finset.sum_congr rfl fun ν _ => by rw [map_smul, map_smul]; rfl

/-- **Velocities over a compact set.**  Where the scaled differences of the forms on the patches of
a cover are bounded, so are those of the potentials on lifts of the velocities of curves. -/
theorem exists_norm_potential_sub_le {q : ℝ × Coord 2 → M}
    (hq : ContMDiff 𝓘(ℝ, ℝ × Coord 2) I ∞ q)
    (hs : ∀ m : M, ∃ a ∈ s, m ∈ a.point '' cube 3 (1 / 2)) {B B' : ι → FrameOneForm A}
    {c : ι → ℝ} (hdB : ∀ a ∈ s, ∀ μ, ∀ r < 1, IsBoundedFamily 0
      (fun n x => c n • (a.pullForm (B' n) μ x - a.pullForm (B n) μ x)) (cube 3 r))
    {K : Set (ℝ × Coord 2)} (hK : IsCompact K) :
    ∃ D₀, ∀ n, ∀ p ∈ K, ∃ (i : A.Index) (δ : ℝ → Coord 3), ContDiffAt ℝ 1 δ p.1 ∧
      (∀ᶠ r in 𝓝 p.1, A.IsRegularPoint i (δ r) ∧ A.chart i (δ r) = q (r, p.2)) ∧
      ‖c n • (formPotential (B' n) i (δ p.1) (deriv δ p.1) -
        formPotential (B n) i (δ p.1) (deriv δ p.1))‖ ≤ D₀ := by
  set Q : ι → ℝ × Coord 2 → ℝ → Prop := fun n p D₀ =>
    ∃ (i : A.Index) (δ : ℝ → Coord 3), ContDiffAt ℝ 1 δ p.1 ∧
      (∀ᶠ r in 𝓝 p.1, A.IsRegularPoint i (δ r) ∧ A.chart i (δ r) = q (r, p.2)) ∧
      ‖c n • (formPotential (B' n) i (δ p.1) (deriv δ p.1) -
        formPotential (B n) i (δ p.1) (deriv δ p.1))‖ ≤ D₀
  refine hK.induction_on (p := fun S => ∃ D₀ : ℝ, ∀ n, ∀ p ∈ S, Q n p D₀)
    ⟨0, fun _ _ h => h.elim⟩
    (fun S T hST ⟨D₀, h⟩ => ⟨D₀, fun n p hp => h n p (hST hp)⟩) (fun S T ⟨D₁, h₁⟩ ⟨D₂, h₂⟩ => ?_)
    fun p _ => ?_
  · refine ⟨max D₁ D₂, fun n p hp => ?_⟩
    rcases hp with hp | hp
    · obtain ⟨i, δ, h, h', hb⟩ := h₁ n p hp
      exact ⟨i, δ, h, h', hb.trans (le_max_left _ _)⟩
    · obtain ⟨i, δ, h, h', hb⟩ := h₂ n p hp
      exact ⟨i, δ, h, h', hb.trans (le_max_right _ _)⟩
  obtain ⟨a, ha, hap⟩ := hs (q p)
  set O : Set (ℝ × Coord 2) := q ⁻¹' (a.point '' cube 3 (1 / 2))
  have hO : IsOpen O :=
    (a.isOpen_image (isOpen_cube _) (a.cube_subset (by norm_num))).preimage hq.continuous
  have hOs : ∀ z ∈ O, q z ∈ a.point '' a.source := fun z hz =>
    image_mono (a.cube_subset (by norm_num)) hz
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hap)
  obtain ⟨D₀, -, hD⟩ := (IsBoundedFamily.pullCoeff
    (c := fun n μ x => c n • (a.pullForm (B' n) μ x - a.pullForm (B n) μ x))
    (fun μ => hdB a ha μ (1 / 2) (by norm_num)) Metric.isOpen_ball hO
    (γ := fun z => a.pointInv (q z))
    (fun z hz => (a.contDiffAt_pointInv_comp hq (hOs z hz)).contDiffWithinAt)
    (isCompact_closedBall p ε) Metric.ball_subset_closedBall hball
    (fun z hz => a.pointInv_mem (by norm_num) (hball (Metric.ball_subset_closedBall hz)))
    ((1 : ℝ), (0 : Coord 2))).exists_norm_le
  refine ⟨Metric.ball p ε, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hε), D₀,
    fun n z hz => ⟨a.index, fun r => a.toFun (a.pointInv (q (r, z.2))), ?_, ?_, ?_⟩⟩
  · exact ((a.contDiffAt_toFun_pointInv hq
      (hOs z (hball (Metric.ball_subset_closedBall hz)))).comp z.1 (f := fun r : ℝ => (r, z.2))
        (contDiffAt_id.prodMk contDiffAt_const)).of_le (by simp)
  · filter_upwards [(((a.isOpen_image a.isOpen_source subset_rfl).preimage hq.continuous).preimage
      (continuous_id.prodMk continuous_const)).mem_nhds (show z.1 ∈ _ from
        hOs z (hball (Metric.ball_subset_closedBall hz)))] with r hr
    exact ⟨a.mapsTo (a.point_pointInv hr).1, (a.point_pointInv hr).2⟩
  · have hzs := hOs z (hball (Metric.ball_subset_closedBall hz))
    rw [show (fun r => a.toFun (a.pointInv (q (r, z.2)))) z.1 = a.toFun (a.pointInv (q z)) from rfl,
      a.formPotential_deriv_lift _ hq hzs, a.formPotential_deriv_lift _ hq hzs]
    refine le_of_eq_of_le (congrArg norm ?_) (hD n z hz)
    simp only [pullCoeff_apply, Finset.smul_sum, ← Finset.sum_sub_distrib, smul_sub,
      smul_comm (c n)]

variable (D : CylinderDatum A U w) {L : ∀ n, SpinLift (P n) (U \ (∅ ∪ w))}
  {B B' : ι → FrameOneForm A}

/-- The field of a connection is a weight along its torus over the open disc. -/
theorem isTorusWeight_carriedField {P : BifoldBundle A} {L : SpinLift P (U \ (∅ ∪ w))}
    {B : FrameOneForm A} (hB : P.IsConnection B) (k : Fin D.l) :
    IsTorusWeight P (fun p => D.q k p.1 p.2) (univ ×ˢ Metric.ball 0 1)
      (carriedField D L B k) :=
  ⟨fun _ _ _ _ _ _ => star_carriedField D L B k _ _ _,
    fun _ hp _ _ _ _ hx hy hix hjy =>
      carriedField_change hB k (mem_ball_zero_iff.1 hp.2) hx hy hix hjy,
    fun _ _ _ hp hγ hl => contDiffAt_carriedField_const hB k (mem_ball_zero_iff.1 hp.2) hγ hl⟩

/-- The fields of connections on boxes of the torus are bounded. -/
theorem isBoundedFamily_carriedField {k : Fin D.l}
    (b : TorusBox A fun p : ℝ × Coord 2 => D.q k p.1 p.2)
    (hbO : b.set ⊆ univ ×ˢ Metric.ball 0 1) (hB : ∀ n, (P n).IsConnection (B n)) :
    IsBoundedFamily 0 (fun n p => carriedField D (L n) (B n) k p b.patch.index
      (b.patch.toFun (b.lift p))) b.set := by
  obtain ⟨C, hC⟩ := exists_norm_carriedField_le D
  exact .of_norm_le b.isOpen_set
    (fun n => b.contDiffOn_weight (isTorusWeight_carriedField D (hB n) k) hbO)
    (C := C) fun n p hp => hC (P n) (L n) (B n) (hB n) k p (mem_ball_zero_iff.1 (hbO hp).2) _ _
      (b.toFun_lift_spec hp).1 (b.toFun_lift_spec hp).2

/-- Their scaled differences are bounded where those of the forms on the patches of a cover are. -/
theorem isBoundedFamily_carriedField_sub
    (hs : ∀ m : M, ∃ a ∈ s, m ∈ a.point '' cube 3 (1 / 2)) {k : Fin D.l}
    (b : TorusBox A fun p : ℝ × Coord 2 => D.q k p.1 p.2) {K : Set (ℝ × Coord 2)}
    (hK : IsCompact K) (hbK : b.set ⊆ K) (hKO : K ⊆ univ ×ˢ Metric.ball 0 1)
    (hB : ∀ n, (P n).IsConnection (B n)) (hB' : ∀ n, (P n).IsConnection (B' n)) (c : ι → ℝ)
    (hdB : ∀ a ∈ s, ∀ μ, ∀ r < 1, IsBoundedFamily 0
      (fun n x => c n • (a.pullForm (B' n) μ x - a.pullForm (B n) μ x)) (cube 3 r)) :
    IsBoundedFamily 0 (fun n p => c n •
      (carriedField D (L n) (B' n) k p b.patch.index (b.patch.toFun (b.lift p)) -
        carriedField D (L n) (B n) k p b.patch.index (b.patch.toFun (b.lift p)))) b.set := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  set T := max (2 * Real.pi) R
  obtain ⟨C, hC0, hC⟩ := exists_norm_carriedField_sub_le D (le_max_left (2 * Real.pi) R)
  choose D₀ hD₀ using fun j : Fin D.l => exists_norm_potential_sub_le
    (q := fun p : ℝ × Coord 2 => D.q j p.1 p.2) (D.contMDiff_q j) hs hdB
    ((isCompact_Icc (a := -T) (b := T)).prod (hK.image continuous_snd))
  have hbO := hbK.trans hKO
  refine .of_norm_le b.isOpen_set (fun n =>
    ((b.contDiffOn_weight (isTorusWeight_carriedField D (hB' n) k) hbO).sub
      (b.contDiffOn_weight (isTorusWeight_carriedField D (hB n) k) hbO)).const_smul (c n))
    (C := C * ∑ j, |D₀ j|) fun n p hp => ?_
  obtain ⟨t, y⟩ := p
  rcases eq_or_ne (c n) 0 with hc | hc
  · simp only [hc, zero_smul, norm_zero]
    exact mul_nonneg hC0 (Finset.sum_nonneg fun j _ => abs_nonneg _)
  have hcp : 0 < |c n| := abs_pos.2 hc
  have ht : t ∈ Icc (-T) T :=
    abs_le.1 (((norm_fst_le _).trans (hR _ (hbK hp))).trans (le_max_right _ _))
  have hb := hC (P n) (L n) (B n) (B' n) (hB n) (hB' n) y (mem_ball_zero_iff.1 (hbO hp).2)
    ((∑ j, |D₀ j|) / |c n|) (fun j r hr => by
      obtain ⟨o, δ, h1, h2, h3⟩ := hD₀ j n (r, y) ⟨hr, _, hbK hp, rfl⟩
      rw [norm_smul, Real.norm_eq_abs] at h3
      refine ⟨o, δ, h1, h2, (le_div_iff₀' hcp).2 ((h3.trans (le_abs_self _)).trans ?_)⟩
      exact Finset.single_le_sum (f := fun j => |D₀ j|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ j)) k t ht _ _ (b.toFun_lift_spec hp).1 (b.toFun_lift_spec hp).2
  rw [norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left hb hcp.le).trans_eq ?_
  field_simp

variable (hs : ∀ m : M, ∃ a ∈ s, m ∈ a.point '' cube 3 (1 / 2)) (g : BifoldMetric A)

include hs in
/-- **Boxes of a torus over the support of a cut.** -/
theorem exists_carriedBoxes (k : Fin D.l) {ρ : ℝ × Coord 2 → ℝ} (hρc : HasCompactSupport ρ)
    (hρO : tsupport ρ ⊆ univ ×ˢ Metric.ball 0 1) :
    ∃ (K : Set (ℝ × Coord 2)) (m : ℕ)
      (b : Fin m → TorusBox A fun p : ℝ × Coord 2 => D.q k p.1 p.2),
      IsCompact K ∧ K ⊆ univ ×ˢ Metric.ball 0 1 ∧ tsupport ρ ⊆ (⋃ i, (b i).set) ∧
        ∀ i, (b i).set ⊆ K := by
  obtain ⟨K, hK, hCK, hKO⟩ :=
    exists_compact_between hρc (isOpen_univ.prod Metric.isOpen_ball) hρO
  obtain ⟨m, b, hcov, hb⟩ := exists_torusBoxes (q := fun p : ℝ × Coord 2 => D.q k p.1 p.2)
    (D.contMDiff_q k) hs hρc
    (fun p hp => D.immersion_q k p.1 p.2 (mem_ball_zero_iff.1 (hρO hp).2).le)
    (N := fun _ => interior K) fun p hp => isOpen_interior.mem_nhds (hCK hp)
  exact ⟨K, m, b, hK, hKO, hcov, fun i =>
    let ⟨_, _, _, _, _, h⟩ := (hb i).2; h.trans interior_subset⟩

variable [T2Space M] (k : Fin D.l) {ρ : ℝ × Coord 2 → ℝ} (hρ : ContDiff ℝ ∞ ρ)
  (hρc : HasCompactSupport ρ)
  (hρO : tsupport ρ ⊆ univ ×ˢ Metric.ball 0 1) (hB : ∀ n, (P n).IsConnection (B n))
  {ν ν' : ι → FrameOneForm A}
  (hν : ∀ n, IsPushForm g (P n) (fun p => D.q k p.1 p.2) ρ (carriedField D (L n) (B n) k) (ν n))
  (a : Patch A) {r : ℝ} (hr : r ≤ 1) (l : Fin 3)

include hs hρ hρc hρO hB hν hr in
/-- **The pushed fields of one loop are bounded.** -/
theorem isBoundedFamily_carriedPush :
    IsBoundedFamily 0 (fun n x => ν n a.index (a.toFun x) l) (cube 3 r) := by
  obtain ⟨K, m, b, -, hKO, hcov, hbK⟩ := exists_carriedBoxes D hs k hρc hρO
  exact isBoundedFamily_push g b hρ hρc hcov (fun i => (hbK i).trans hKO)
    (fun n => isTorusWeight_carriedField D (hB n) k) hν a hr
    (fun i => isBoundedFamily_carriedField D (b i) ((hbK i).trans hKO) hB) l

include hs hρ hρc hρO hB hν hr in
/-- **The pushed fields of one loop are Lipschitz in the connection.** -/
theorem isBoundedFamily_carriedPush_sub (hB' : ∀ n, (P n).IsConnection (B' n))
    (hν' : ∀ n,
      IsPushForm g (P n) (fun p => D.q k p.1 p.2) ρ (carriedField D (L n) (B' n) k) (ν' n))
    (c : ι → ℝ) (hdB : ∀ b ∈ s, ∀ μ, ∀ r < 1, IsBoundedFamily 0
      (fun n x => c n • (b.pullForm (B' n) μ x - b.pullForm (B n) μ x)) (cube 3 r)) :
    IsBoundedFamily 0
      (fun n x => c n • (ν' n a.index (a.toFun x) l - ν n a.index (a.toFun x) l)) (cube 3 r) := by
  obtain ⟨K, m, b, hK, hKO, hcov, hbK⟩ := exists_carriedBoxes D hs k hρc hρO
  have hw : ∀ {B : ι → FrameOneForm A}, (∀ n, (P n).IsConnection (B n)) → ∀ n,
      IsTorusWeight (P n) (fun p => D.q k p.1 p.2) (univ ×ˢ Metric.ball 0 1)
        (carriedField D (L n) (B n) k) := fun hB n => isTorusWeight_carriedField D (hB n) k
  exact isBoundedFamily_push_sub g b hρ hρc hcov (fun i => (hbK i).trans hKO) (hw hB) hν a hr
    (hw hB') hν' c (fun i => isBoundedFamily_carriedField D (b i) ((hbK i).trans hKO) hB)
    (fun i => isBoundedFamily_carriedField D (b i) ((hbK i).trans hKO) hB')
    (fun i => isBoundedFamily_carriedField_sub D hs (b i) hK (hbK i) hKO hB hB' c hdB) l

variable (π : Perturbation A U w)

/-- **The gradient exists** at every connection. -/
theorem isGradient_gradient_tame : ∀ (P : BifoldBundle A) (L : SpinLift P (U \ (∅ ∪ w)))
    (B : FrameOneForm A), P.IsConnection B → π.IsGradient g L B (π.gradient g L B) :=
  fun _ L _ hB => isGradient_gradient π g L hB

/-- **The gradient is differentiable along lines.** -/
theorem differentiableAt_gradient_line : ∀ (P : BifoldBundle A)
    (L : SpinLift P (U \ (∅ ∪ w))) (B b : FrameOneForm A), P.IsConnection B → P.IsOneForm b →
      ∀ i, ∀ x ∈ A.domain i, ∀ μ,
        DifferentiableAt ℝ (fun t : ℝ => π.gradient g L (B + t • b) i x μ) 0 := by
  intro P L B b hB hb i x hx μ
  exact (((contDiffOn_gradient (isConnection_line hB hb) (isSmoothFormFamily_line hB hb) π g L
    i μ).contDiffAt ((isOpen_univ.prod (A.isOpen_domain i)).mem_nhds
      (⟨mem_univ _, hx⟩ : ((0 : ℝ), x) ∈ univ ×ˢ A.domain i))).comp (0 : ℝ)
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)

/-- The cut of the time axis of each datum, the same for every connection. -/
theorem exists_gradientTerms : ∃ ρ : CylinderDatum A U w → ℝ × Coord 2 → ℝ,
    (∀ D, ContDiff ℝ ∞ (ρ D) ∧ HasCompactSupport (ρ D) ∧
      tsupport (ρ D) ⊆ univ ×ˢ Metric.ball 0 1) ∧
    ∀ (P : BifoldBundle A) (L : SpinLift P (U \ (∅ ∪ w))) (B : FrameOneForm A),
      P.IsConnection B → ∃ ν : ∀ D : CylinderDatum A U w, Fin D.l → FrameOneForm A,
        π.gradient g L B = (π.map fun e => e.1 • ∑ k, ν e.2 k).sum ∧
        ∀ D k, IsPushForm g P (fun p => D.q k p.1 p.2) (ρ D) (carriedField D L B k) (ν D k) := by
  choose η η₀ hη hηπ hηη₀ hη₀ using fun D : CylinderDatum A U w => exists_timeBand D
  refine ⟨fun D p => timeCut (η D) p.1 * D.μ p.2, fun D => exists_compact_cut D (hη D),
    fun P L B hB => ?_⟩
  choose ν hν hνi hνd using fun D : CylinderDatum A U w =>
    exists_carriedPush g (L := L) hB D (hη₀ D) (hη D) (hηπ D) (hηη₀ D)
  refine ⟨ν, gradient_eq_sum_push g hB π (fun D => ∑ k, ν D k) fun e _ =>
    ⟨isOneForm_finsetSum _ (fun k _ => hν e.2 k) (by simpa using isOneForm_sub hB hB),
      hνd e.2⟩, fun D k => ⟨hν D k, hνi D k⟩⟩

include hs in
/-- **The gradient is bounded**, uniformly in the connection. -/
theorem isBoundedFamily_gradient : ∀ (P : ℕ → BifoldBundle A)
    (L : ∀ t, SpinLift (P t) (U \ (∅ ∪ w))) (B : ℕ → FrameOneForm A),
    (∀ t, (P t).IsConnection (B t)) → ∀ a ∈ s, ∀ l, ∀ r < 1,
      IsBoundedFamily 0 (fun t x => π.gradient g (L t) (B t) a.index (a.toFun x) l)
        (cube 3 r) := by
  intro P L B hB a _ l r hr
  obtain ⟨ρ, hρ, h⟩ := exists_gradientTerms g π
  choose ν hν hνp using fun t => h (P t) (L t) (B t) (hB t)
  have hterm : ∀ D k, IsBoundedFamily 0 (fun t x => ν t D k a.index (a.toFun x) l) (cube 3 r) :=
    fun D k => isBoundedFamily_carriedPush D hs g k (hρ D).1 (hρ D).2.1 (hρ D).2.2 hB
      (fun t => hνp t D k) a hr.le l
  simp only [hν]
  clear hν h
  induction π with
  | nil => simpa using IsBoundedFamily.const (isOpen_cube r) (0 : End3)
  | cons e π ih =>
    refine (((IsBoundedFamily.sum Finset.univ (isOpen_cube r) fun k _ => hterm e.2 k).clm
      (e.1 • ContinuousLinearMap.id ℝ End3)).add ih).congr fun t x _ => ?_
    simp [Finset.sum_apply, Finset.smul_sum]

include hs in
/-- **The gradient is Lipschitz** in the uniform norms of the forms. -/
theorem isBoundedFamily_gradient_sub : ∀ (P : ℕ → BifoldBundle A)
    (L : ∀ t, SpinLift (P t) (U \ (∅ ∪ w))) (B B' : ℕ → FrameOneForm A) (c : ℕ → ℝ),
    (∀ t, (P t).IsConnection (B t)) → (∀ t, (P t).IsConnection (B' t)) →
    (∀ a ∈ s, ∀ μ, ∀ r < 1, IsBoundedFamily 0
      (fun t x => c t • (a.pullForm (B' t) μ x - a.pullForm (B t) μ x)) (cube 3 r)) →
    ∀ a ∈ s, ∀ l, ∀ r < 1, IsBoundedFamily 0 (fun t x =>
      c t • (π.gradient g (L t) (B' t) a.index (a.toFun x) l -
        π.gradient g (L t) (B t) a.index (a.toFun x) l)) (cube 3 r) := by
  intro P L B B' c hB hB' hdB a _ l r hr
  obtain ⟨ρ, hρ, h⟩ := exists_gradientTerms g π
  choose ν hν hνp using fun t => h (P t) (L t) (B t) (hB t)
  choose ν' hν' hνp' using fun t => h (P t) (L t) (B' t) (hB' t)
  have hterm : ∀ D k, IsBoundedFamily 0 (fun t x =>
      c t • (ν' t D k a.index (a.toFun x) l - ν t D k a.index (a.toFun x) l)) (cube 3 r) :=
    fun D k => isBoundedFamily_carriedPush_sub D hs g k (hρ D).1 (hρ D).2.1 (hρ D).2.2 hB
      (fun t => hνp t D k) a hr.le l hB' (fun t => hνp' t D k) c hdB
  simp only [hν, hν']
  clear hν hν' h
  induction π with
  | nil => simpa using IsBoundedFamily.const (isOpen_cube r) (0 : End3)
  | cons e π ih =>
    refine (((IsBoundedFamily.sum Finset.univ (isOpen_cube r) fun k _ => hterm e.2 k).clm
      (e.1 • ContinuousLinearMap.id ℝ End3)).add ih).congr fun t x _ => ?_
    simp only [List.map_cons, List.sum_cons, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
      ← Finset.smul_sum, Finset.sum_sub_distrib, _root_.smul_apply, ContinuousLinearMap.id_apply,
      smul_sub, smul_add, smul_comm e.1 (c t)]
    abel

end GaugeAnalysis

end
