/-
The weight fields of cylinder data in gauges are bounded of one order more than the forms.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.TameChange
import Canon.Lemmas.GaugeAnalysis.CritFinite.TameTransport
import Canon.Lemmas.GaugeAnalysis.CritFinite.PushBounds

/-!
# Weight fields in gauges

Let gauged forms on covering patches and their curvatures be bounded of order `k`.  The transports
around the loops of a datum, read in the gauges, are bounded of order `k + 1`, hence so are the
holonomies read in a gauge, their quaternions, and the weight field read in the gauges on boxes of
the tori; likewise for quotients of differences of two connections by scalars.

## Main results

* `GaugeAnalysis.exists_gaugedBoxes`: small boxes over patches where this holds.
* `GaugeAnalysis.isBoundedFamily_gaugedWeight`, `GaugeAnalysis.isBoundedFamily_gaugedWeight_sub`.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb InstantonWeb.FlatModel FarTopology.Excision

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

attribute [local instance] starModule_quaternion_real

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {U w : Set M} {A : BifoldAtlas 3 I M (∅ : Set M)}
  {s : Set (Patch A)} {ι : Type*}

/-- A patch holds the starts of all loops of a datum near a point of the disc. -/
def IsBaseRegion (D : CylinderDatum A U w) (a : Patch A) (y : Coord 2) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ z ∈ Metric.closedBall y (5 * δ), ‖z‖ < 1 ∧ ∀ j, D.q j 0 z ∈ a.point '' cube 3 1

/-- The boxes on which the gauged field is bounded: the patch is one of the cover and the box
stays where one patch holds the starts of the loops. -/
def IsGaugedBox (D : CylinderDatum A U w) (s : Set (Patch A)) (k : Fin D.l)
    (b : TorusBox A fun p : ℝ × Coord 2 => D.q k p.1 p.2) : Prop :=
  b.patch ∈ s ∧ ∃ a ∈ s, ∃ (y : Coord 2) (δ T : ℝ), IsBaseRegion D a y δ ∧
    b.set ⊆ Icc (-T) T ×ˢ Metric.ball y δ

omit [T2Space M] in
/-- **Small boxes over the support of a cut.** -/
theorem exists_gaugedBoxes (D : CylinderDatum A U w)
    (hs : ∀ m : M, ∃ a ∈ s, m ∈ a.point '' cube 3 (1 / 2)) (k : Fin D.l) {ρ : ℝ × Coord 2 → ℝ}
    (hρc : HasCompactSupport ρ) (hρO : tsupport ρ ⊆ univ ×ˢ Metric.ball 0 1) :
    ∃ (m : ℕ) (b : Fin m → TorusBox A fun p : ℝ × Coord 2 => D.q k p.1 p.2),
      tsupport ρ ⊆ (⋃ i, (b i).set) ∧
        ∀ i, IsGaugedBox D s k (b i) ∧ (b i).set ⊆ univ ×ˢ Metric.ball 0 1 := by
  have hreg : ∀ y : Coord 2, ‖y‖ < 1 → ∃ a ∈ s, ∃ δ, IsBaseRegion D a y δ := fun y hy => by
    obtain ⟨a, ha, hay⟩ := hs (D.q k 0 y)
    have hq : Continuous fun z : Coord 2 => D.q k 0 z :=
      (D.contMDiff_q k).continuous.comp (continuous_const.prodMk continuous_id)
    obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem
      ((Metric.isOpen_ball (x := (0 : Coord 2)) (ε := 1)).mem_nhds (mem_ball_zero_iff.2 hy))
      (((a.isOpen_image (isOpen_cube _) (a.cube_subset (by norm_num))).preimage hq).mem_nhds
        (show y ∈ (fun z => D.q k 0 z) ⁻¹' (a.point '' cube 3 (1 / 2)) from hay)))
    refine ⟨a, ha, ε / 5, by positivity, fun z hz => ?_⟩
    obtain ⟨h1, h2⟩ := hsub (Metric.closedBall_subset_closedBall (by linarith) hz)
    refine ⟨mem_ball_zero_iff.1 h1, fun j => ?_⟩
    rw [loop_base D j k (mem_ball_zero_iff.1 h1).le]
    exact image_mono (cube_mono (by norm_num)) h2
  choose a ha δ hδ using hreg
  obtain ⟨m, b, hcov, hb⟩ := exists_torusBoxes (q := fun p : ℝ × Coord 2 => D.q k p.1 p.2)
    (D.contMDiff_q k) hs hρc
    (fun p hp => D.immersion_q k p.1 p.2 (mem_ball_zero_iff.1 (hρO hp).2).le)
    (N := fun p => if h : ‖p.2‖ < 1 then Icc (p.1 - 1) (p.1 + 1) ×ˢ Metric.ball p.2 (δ p.2 h)
      else univ)
    fun p hp => by
      rw [dif_pos (mem_ball_zero_iff.1 (hρO hp).2)]
      exact prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
        (Metric.ball_mem_nhds _ (hδ _ _).1)
  refine ⟨m, b, hcov, fun i => ?_⟩
  obtain ⟨hbs, p, hp, ε, -, -, hbN⟩ := hb i
  have hy := mem_ball_zero_iff.1 (hρO hp).2
  rw [dif_pos hy] at hbN
  refine ⟨⟨hbs, a p.2 hy, ha p.2 hy, p.2, δ p.2 hy, |p.1| + 1, hδ p.2 hy, fun z hz =>
    ⟨⟨by linarith [(hbN hz).1.1, neg_abs_le p.1], by linarith [(hbN hz).1.2, le_abs_self p.1]⟩,
      (hbN hz).2⟩⟩, fun z hz => ⟨trivial, mem_ball_zero_iff.2 ((hδ p.2 hy).2 z.2
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball
          (by linarith [(hδ p.2 hy).1]) (hbN hz).2))).1⟩⟩

omit [IsManifold I ∞ M] in
/-- The closure of a box lies over the cube of its patch. -/
theorem TorusBox.closure_subset_preimage {q : ℝ × Coord 2 → M} (hq : Continuous q)
    (b : TorusBox A q) : closure b.set ⊆ q ⁻¹' (b.patch.point '' cube 3 1) := by
  have hc : closure (cube 3 (1 / 2)) ⊆ cube 3 1 := closure_cube_subset (by norm_num)
  have hK : IsCompact (b.patch.point '' closure (cube 3 (1 / 2))) :=
    (Patch.isCompact_closure_cube _).image_of_continuousOn
      (b.patch.continuousOn_point.mono (hc.trans (b.patch.cube_subset le_rfl)))
  exact (closure_minimal (t := q ⁻¹' (b.patch.point '' closure (cube 3 (1 / 2)))) (fun p hp =>
    ⟨b.lift p, subset_closure (b.mapsTo hp), b.point_eq p hp⟩) (hK.isClosed.preimage hq)).trans
      (preimage_mono (image_mono hc))

omit [IsManifold I ∞ M] [T2Space M] in
/-- The lift of a box is the inverse of the patch. -/
theorem TorusBox.pointInv_eq_lift {q : ℝ × Coord 2 → M} (b : TorusBox A q) {p : ℝ × Coord 2}
    (hp : p ∈ b.set) : b.patch.pointInv (q p) = b.lift p := by
  rw [← b.point_eq p hp]
  exact b.patch.pointInv_point (b.patch.cube_subset (by norm_num) (b.mapsTo hp))

/-- A map on a space of pairs composed with the second projection. -/
theorem IsBoundedFamily.exists_nhds_comp_snd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ι → Coord 2 → F} {k : ℕ} {Y : Set (Coord 2)} (hf : IsBoundedFamily k f Y)
    {p : ℝ × Coord 2} (hp : p.2 ∈ Y) :
    ∃ N ∈ 𝓝 p, IsBoundedFamily k (fun n z => f n z.2) N :=
  hf.exists_nhds_comp isOpen_univ (mem_univ p) contDiff_snd.contDiffOn (hf.isOpen.mem_nhds hp)

variable {P : ι → BifoldBundle A} (D : CylinderDatum A U w)
  {L : ∀ n, SpinLift (P n) (U \ (∅ ∪ w))} {B B' : ι → FrameOneForm A}
  {u u' : ι → Patch A → Coord 3 → End3} {k : ℕ}
  (hs : ∀ m : M, ∃ a ∈ s, m ∈ a.point '' cube 3 (1 / 2))
  (hB : ∀ n, (P n).IsConnection (B n)) (hu : ∀ n, ∀ a ∈ s, a.IsGauge (B n) (u n a))
  (hform : ∀ a ∈ s, ∀ μ, ∀ r < 1,
    IsBoundedFamily k (fun n => a.gaugedForm (B n) (u n a) μ) (cube 3 r))
  (hcurv : ∀ a ∈ s, ∀ μ d, ∀ r < 1,
    IsBoundedFamily k (fun n => formCurvature (a.gaugedForm (B n) (u n a)) μ d) (cube 3 r))
  {a : Patch A} (ha : a ∈ s) {y : Coord 2} {δ : ℝ} (hreg : IsBaseRegion D a y δ)
  {t₁ t₂ : ℝ} (h₁ : t₁ < 0) (h₂ : 2 * Real.pi < t₂)
  {v v' : ι → Fin D.l → Coord 2 → ℝ → A.Index → Coord 3 → End3}
  (hv : ∀ n j, (rotationFrames (P n)).IsTransportFamily (fun _ => formPotential (B n))
    (fun p : ℝ × Coord 2 => D.q j p.1 p.2) t₁ t₂ (Metric.ball y (4 * δ)) (v n j))
  (hv0 : ∀ n j, ∀ z ∈ Metric.ball y (4 * δ),
    v n j z 0 a.index (a.baseLift (D.q j 0 z)) = a.baseGauge (u n a) (D.q j 0 z))

include hu hv0 ha hreg in
omit [IsManifold I ∞ M] [T2Space M] in
/-- The readings at time zero are one. -/
theorem transportReading_zero (n : ι) (j : Fin D.l) {z : Coord 2}
    (hz : z ∈ Metric.ball y (4 * δ)) :
    a.transportReading (u n a) (fun p => D.q j p.1 p.2) (v n j) (0, z) = 1 := by
  have h := (hreg.2 z (Metric.ball_subset_closedBall (Metric.ball_subset_ball
    (by linarith [hreg.1]) hz))).2 j
  show star (a.baseGauge (u n a) (D.q j 0 z)) * v n j z 0 a.index (a.baseLift (D.q j 0 z)) = 1
  rw [hv0 n j z hz]
  exact (Patch.isRotation_baseGauge (hu n a ha).2.1 h).1

include hs hB hu hform hcurv ha hreg h₁ h₂ hv hv0

omit [T2Space M] in
/-- The readings are bounded of order `k + 1` near each point over a patch. -/
theorem exists_nhds_reading (j : Fin D.l) {b : Patch A} (hb : b ∈ s) {p : ℝ × Coord 2}
    (hp : p ∈ Ioo t₁ t₂ ×ˢ Metric.ball y (4 * δ)) (hpb : D.q j p.1 p.2 ∈ b.point '' cube 3 1) :
    ∃ N ∈ 𝓝 p, IsBoundedFamily (k + 1)
      (fun n => b.transportReading (u n b) (fun z => D.q j z.1 z.2) (v n j)) N := by
  have hq : ContMDiff 𝓘(ℝ, ℝ × Coord 2) I ∞ fun z : ℝ × Coord 2 => D.q j z.1 z.2 :=
    D.contMDiff_q j
  obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (((isOpen_Ioo.prod Metric.isOpen_ball).inter (b.isOpen_preimage_cube hq)).mem_nhds ⟨hp, hpb⟩)
  have hcl : closure (Metric.ball p ε) ⊆ Metric.closedBall p ε := Metric.closure_ball_subset_closedBall
  refine ⟨_, Metric.ball_mem_nhds p hε, isBoundedFamily_transportReading hq
    (fun z _ => (hs _).imp fun _ h => ⟨h.1, image_mono (cube_mono (by norm_num)) h.2⟩)
    Metric.isOpen_ball (t₀ := 0) ⟨h₁, Real.two_pi_pos.trans h₂⟩ (fun n => hv n j) hB hu hform hcurv
    (fun z hz => ⟨a, ha, (hreg.2 z (Metric.ball_subset_closedBall (Metric.ball_subset_ball
      (by linarith [hreg.1]) hz))).2 j, _, Metric.isOpen_ball.mem_nhds hz,
      (IsBoundedFamily.const Metric.isOpen_ball (1 : End3)).congr fun n z' hz' =>
        transportReading_zero D hu ha hreg hv0 n j hz'⟩)
    hb Metric.isOpen_ball ((isCompact_closedBall p ε).of_isClosed_subset isClosed_closure hcl)
    (hcl.trans hsub)⟩

omit [T2Space M] in
/-- The holonomies read in the gauge are bounded of order `k + 1`. -/
theorem isBoundedFamily_holonomy :
    IsBoundedFamily (k + 1) (fun n z j =>
      a.transportReading (u n a) (fun p => D.q j p.1 p.2) (v n j) (2 * Real.pi, z))
      (Metric.ball y (3 * δ)) := by
  refine .pi Metric.isOpen_ball fun j => ?_
  have hc : closure (Metric.ball y (3 * δ)) ⊆ Metric.closedBall y (3 * δ) :=
    Metric.closure_ball_subset_closedBall
  refine IsBoundedFamily.of_locally Metric.isOpen_ball
    ((isCompact_closedBall y (3 * δ)).of_isClosed_subset isClosed_closure hc) fun z hz => ?_
  have hz' : z ∈ Metric.ball y (4 * δ) :=
    Metric.closedBall_subset_ball (by linarith [hreg.1]) (hc hz)
  have hpb : D.q j (2 * Real.pi) z ∈ a.point '' cube 3 1 := by
    rw [loop_closed D j z]
    exact (hreg.2 z (Metric.closedBall_subset_closedBall (by linarith [hreg.1]) (hc hz))).2 j
  obtain ⟨N, hN, hT⟩ := exists_nhds_reading D hs hB hu hform hcurv ha hreg h₁ h₂ hv hv0 j ha
    (p := (2 * Real.pi, z)) ⟨⟨by linarith [Real.two_pi_pos], h₂⟩, hz'⟩ hpb
  exact hT.exists_nhds_comp isOpen_univ (mem_univ z) (γ := fun z : Coord 2 => (2 * Real.pi, z))
    (contDiff_const.prodMk contDiff_id).contDiffOn hN

omit hs hform hcurv [T2Space M] in
/-- The gauged weight at time zero near a point, at quaternions lifting the holonomies read in the
gauge. -/
theorem exists_baseLifts (L : ∀ n, SpinLift (P n) (U \ (∅ ∪ w))) (kl : Fin D.l) (n : ι)
    {z : Coord 2} (hz : z ∈ Metric.ball y (4 * δ)) :
    ∃ g : Coord 2 → Fin D.l → ℍ[ℝ], ContinuousAt g z ∧
      (∀ᶠ x in 𝓝 z, IsLoopLift D (g x) (fun j => a.transportReading (u n a)
          (fun p => D.q j p.1 p.2) (v n j) (2 * Real.pi, x)) ∧
        a.baseWeight (u n a) D (L n) (B n) kl x = loopWeight D kl (g x,
          fun j => a.transportReading (u n a) (fun p => D.q j p.1 p.2) (v n j) (2 * Real.pi, x))) ∧
      ∀ j, D.marked j = true → IsGaugedSpin a (u n a) D (L n) (B n) j z (g z j) :=
  exists_gaugedSpin (hu n a ha).1 (hu n a ha).2.1 (hB n)
    (fun z hz => (hreg.2 z (Metric.ball_subset_closedBall (Metric.ball_subset_ball
      (by linarith [hreg.1]) hz))).1)
    (fun j z hz => (hreg.2 z (Metric.ball_subset_closedBall (Metric.ball_subset_ball
      (by linarith [hreg.1]) hz))).2 j)
    h₁ h₂ (fun j z hz => ((hv n j).1 z hz).1) (fun j => hv0 n j) (L n) Metric.isOpen_ball kl hz

omit [T2Space M] in
/-- The gauged weight at time zero is bounded of order `k + 1`. -/
theorem isBoundedFamily_baseWeight (L : ∀ n, SpinLift (P n) (U \ (∅ ∪ w))) (kl : Fin D.l) :
    IsBoundedFamily (k + 1) (fun n => a.baseWeight (u n a) D (L n) (B n) kl)
      (Metric.ball y (2 * δ)) := by
  have hsub : Metric.ball y (3 * δ) ⊆ Metric.ball y (4 * δ) :=
    Metric.ball_subset_ball (by linarith [hreg.1])
  refine isBoundedFamily_weight_of_lifts D (fun n z hz j hj => ?_) Metric.isOpen_ball
    (δ := δ / 2) (half_pos hreg.1) (fun z hz x hx => ?_)
    (isBoundedFamily_holonomy D hs hB hu hform hcurv ha hreg h₁ h₂ hv hv0) kl fun n z hz => ?_
  · obtain ⟨g, -, hg, -⟩ := exists_baseLifts D hB hu ha hreg h₁ h₂ hv hv0 L kl n (hsub hz)
    exact ⟨_, ((hg.self_of_nhds).1 j).1 hj⟩
  · rw [Metric.mem_ball] at hz ⊢
    rw [Metric.mem_closedBall] at hx
    linarith [dist_triangle x z y, hreg.1]
  · obtain ⟨g, hgc, hg, -⟩ := exists_baseLifts D hB hu ha hreg h₁ h₂ hv hv0 L kl n
      (Metric.ball_subset_ball (by linarith [hreg.1]) hz)
    exact ⟨g, hgc, hg⟩

omit hs hform hcurv [T2Space M] in
/-- The gauged field on a box through the readings and the weight at time zero. -/
theorem gaugedWeight_eq (n : ι) (kl : Fin D.l)
    (b : TorusBox A fun p : ℝ × Coord 2 => D.q kl p.1 p.2) {p : ℝ × Coord 2}
    (hp : p ∈ b.set) (hpt : p.1 ∈ Icc t₁ t₂) (hpy : p.2 ∈ Metric.ball y (4 * δ)) :
    b.gaugedWeight (carriedField D (L n) (B n) kl) (u n b.patch) p =
      b.patch.transportReading (u n b.patch) (fun z => D.q kl z.1 z.2) (v n kl) p *
        a.baseWeight (u n a) D (L n) (B n) kl p.2 *
          star (b.patch.transportReading (u n b.patch) (fun z => D.q kl z.1 z.2) (v n kl) p) := by
  have hx := b.patch.cube_subset (show (1 / 2 : ℝ) ≤ 1 by norm_num) (b.mapsTo hp)
  rw [TorusBox.gaugedWeight, carriedField_eq_transport (hu n a ha).2.1 (hB n)
    (fun z hz => (hreg.2 z (Metric.ball_subset_closedBall (Metric.ball_subset_ball
      (by linarith [hreg.1]) hz))).1)
    (fun j z hz => (hreg.2 z (Metric.ball_subset_closedBall (Metric.ball_subset_ball
      (by linarith [hreg.1]) hz))).2 j)
    h₁ h₂ (fun j z hz => ((hv n j).1 z hz).1) (fun j => hv0 n j) (L n) kl (y := p.2) hpy
    (t := p.1) hpt (b.patch.mapsTo hx) (b.point_eq p hp)]
  simp only [Patch.transportReading, b.pointInv_eq_lift hp, star_mul, star_star, mul_assoc]

omit hv hv0 a ha hreg h₁ h₂ in
/-- **The gauged weight field is bounded of one order more than the forms.** -/
theorem isBoundedFamily_gaugedWeight (kl : Fin D.l)
    (b : TorusBox A fun p : ℝ × Coord 2 => D.q kl p.1 p.2) (hb : IsGaugedBox D s kl b) :
    IsBoundedFamily (k + 1)
      (fun n => b.gaugedWeight (carriedField D (L n) (B n) kl) (u n b.patch)) b.set := by
  obtain ⟨hbs, a, ha, y, δ, T, hreg, hbT⟩ := hb
  set t₂ := max |T| (2 * Real.pi) + 1
  have ht₂ : 2 * Real.pi < t₂ := lt_add_of_le_of_pos (le_max_right _ _) one_pos
  have ht₁ : -t₂ < 0 := by linarith [Real.two_pi_pos]
  have hT : |T| < t₂ := lt_add_of_le_of_pos (le_max_left _ _) one_pos
  have hball : Metric.ball y (4 * δ) ⊆ Metric.closedBall y (5 * δ) :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith [hreg.1]))
  choose v hv hv0 using fun n j => exists_normalTransport (t₁ := -t₂) (t₂ := t₂) (hu n a ha).1
    (hB n) (fun z hz => (hreg.2 z (hball hz)).1)
    (fun j z hz => (hreg.2 z (hball hz)).2 j) ht₁ ht₂ (L n) Metric.isOpen_ball j
  have hsub : closure b.set ⊆ Icc (-T) T ×ˢ Metric.closedBall y δ :=
    closure_minimal (hbT.trans (prod_mono subset_rfl Metric.ball_subset_closedBall))
      (isClosed_Icc.prod Metric.isClosed_closedBall)
  have hX := isBoundedFamily_baseWeight D hs hB hu hform hcurv ha hreg ht₁ ht₂ hv hv0 L kl
  have hmem : ∀ p ∈ closure b.set,
      p.1 ∈ Ioo (-t₂) t₂ ∧ p.2 ∈ Metric.ball y (2 * δ) := fun p hp => by
    obtain ⟨hpT, hpy⟩ := hsub hp
    exact ⟨⟨by linarith [hpT.1, le_abs_self T], by linarith [hpT.2, le_abs_self T]⟩,
      Metric.closedBall_subset_ball (by linarith [hreg.1]) hpy⟩
  refine (IsBoundedFamily.of_locally (f := fun n p =>
      b.patch.transportReading (u n b.patch) (fun z => D.q kl z.1 z.2) (v n kl) p *
        a.baseWeight (u n a) D (L n) (B n) kl p.2 *
          star (b.patch.transportReading (u n b.patch) (fun z => D.q kl z.1 z.2) (v n kl) p))
    b.isOpen_set ((isCompact_Icc.prod (isCompact_closedBall y δ)).of_isClosed_subset
      isClosed_closure hsub) fun p hp => ?_).congr fun n p hp =>
        gaugedWeight_eq D hB hu ha hreg ht₁ ht₂ hv hv0 n kl b hp
          (Ioo_subset_Icc_self (hmem p (subset_closure hp)).1)
          (Metric.ball_subset_ball (by linarith [hreg.1]) (hmem p (subset_closure hp)).2)
  obtain ⟨N₁, hN₁, h₁⟩ := exists_nhds_reading D hs hB hu hform hcurv ha hreg ht₁ ht₂ hv hv0 kl
    hbs (p := p) ⟨(hmem p hp).1, Metric.ball_subset_ball (by linarith [hreg.1]) (hmem p hp).2⟩
    (b.closure_subset_preimage (D.contMDiff_q kl).continuous hp)
  obtain ⟨N₂, hN₂, h₂⟩ := hX.exists_nhds_comp_snd (hmem p hp).2
  obtain ⟨O, hO, hOo, hpO⟩ := mem_nhds_iff.1 (inter_mem hN₁ hN₂)
  have h₁' := h₁.mono hOo fun x hx => (hO hx).1
  exact ⟨O, hOo.mem_nhds hpO, (h₁'.mul (h₂.mono hOo fun x hx => (hO hx).2)).mul
    (h₁'.clm (starL' ℝ : End3 ≃L[ℝ] End3).toContinuousLinearMap)⟩

variable (hB' : ∀ n, (P n).IsConnection (B' n)) (hu' : ∀ n, ∀ a ∈ s, a.IsGauge (B' n) (u' n a))
  (hform' : ∀ a ∈ s, ∀ μ, ∀ r < 1,
    IsBoundedFamily k (fun n => a.gaugedForm (B' n) (u' n a) μ) (cube 3 r))
  (hcurv' : ∀ a ∈ s, ∀ μ d, ∀ r < 1,
    IsBoundedFamily k (fun n => formCurvature (a.gaugedForm (B' n) (u' n a)) μ d) (cube 3 r))
  (hv' : ∀ n j, (rotationFrames (P n)).IsTransportFamily (fun _ => formPotential (B' n))
    (fun p : ℝ × Coord 2 => D.q j p.1 p.2) t₁ t₂ (Metric.ball y (4 * δ)) (v' n j))
  (hv0' : ∀ n j, ∀ z ∈ Metric.ball y (4 * δ),
    v' n j z 0 a.index (a.baseLift (D.q j 0 z)) = a.baseGauge (u' n a) (D.q j 0 z))
  (c : ι → ℝ) (hdu : ∀ a ∈ s, ∀ r < 1,
    IsBoundedFamily 0 (fun n x => c n • (u' n a x - u n a x)) (cube 3 r))
  (hdform : ∀ a ∈ s, ∀ μ, ∀ r < 1, IsBoundedFamily k (fun n x =>
    c n • (a.gaugedForm (B' n) (u' n a) μ x - a.gaugedForm (B n) (u n a) μ x)) (cube 3 r))
  (hdcurv : ∀ a ∈ s, ∀ μ d, ∀ r < 1, IsBoundedFamily k (fun n x =>
    c n • (formCurvature (a.gaugedForm (B' n) (u' n a)) μ d x -
      formCurvature (a.gaugedForm (B n) (u n a)) μ d x)) (cube 3 r))

include hB' hu' hform' hcurv' hv' hv0' hdu hdform hdcurv

omit [T2Space M] in
/-- Quotients of differences of the readings are bounded of order `k + 1` near each point over a
patch. -/
theorem exists_nhds_reading_sub (j : Fin D.l) {b : Patch A} (hb : b ∈ s) {p : ℝ × Coord 2}
    (hp : p ∈ Ioo t₁ t₂ ×ˢ Metric.ball y (4 * δ)) (hpb : D.q j p.1 p.2 ∈ b.point '' cube 3 1) :
    ∃ N ∈ 𝓝 p, IsBoundedFamily (k + 1) (fun n x => c n •
      (b.transportReading (u' n b) (fun z => D.q j z.1 z.2) (v' n j) x -
        b.transportReading (u n b) (fun z => D.q j z.1 z.2) (v n j) x)) N := by
  have hq : ContMDiff 𝓘(ℝ, ℝ × Coord 2) I ∞ fun z : ℝ × Coord 2 => D.q j z.1 z.2 :=
    D.contMDiff_q j
  obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (((isOpen_Ioo.prod Metric.isOpen_ball).inter (b.isOpen_preimage_cube hq)).mem_nhds ⟨hp, hpb⟩)
  have hcl : closure (Metric.ball p ε) ⊆ Metric.closedBall p ε :=
    Metric.closure_ball_subset_closedBall
  refine ⟨_, Metric.ball_mem_nhds p hε, isBoundedFamily_transportReading_sub hq
    (fun z _ => (hs _).imp fun _ h => ⟨h.1, image_mono (cube_mono (by norm_num)) h.2⟩)
    Metric.isOpen_ball (t₀ := 0) ⟨h₁, Real.two_pi_pos.trans h₂⟩ (fun n => hv n j)
    (fun n => hv' n j) hB hB' hu hu' hform hform' hcurv hcurv' c hdu hdform hdcurv
    (fun z hz => ⟨a, ha, (hreg.2 z (Metric.ball_subset_closedBall (Metric.ball_subset_ball
      (by linarith [hreg.1]) hz))).2 j, _, Metric.isOpen_ball.mem_nhds hz,
      (IsBoundedFamily.const Metric.isOpen_ball (1 : End3)).congr fun n z' hz' =>
        transportReading_zero D hu' ha hreg hv0' n j hz',
      (IsBoundedFamily.const Metric.isOpen_ball (0 : End3)).congr fun n z' hz' => by
        beta_reduce
        rw [transportReading_zero D hu' ha hreg hv0' n j hz',
          transportReading_zero D hu ha hreg hv0 n j hz', sub_self, smul_zero]⟩)
    hb Metric.isOpen_ball ((isCompact_closedBall p ε).of_isClosed_subset isClosed_closure hcl)
    (hcl.trans hsub)⟩

omit [T2Space M] in
/-- Quotients of differences of the holonomies read in the gauge are bounded of order `k + 1`. -/
theorem isBoundedFamily_holonomy_sub :
    IsBoundedFamily (k + 1) (fun n z => c n •
      ((fun j => a.transportReading (u' n a) (fun p => D.q j p.1 p.2) (v' n j) (2 * Real.pi, z)) -
        fun j => a.transportReading (u n a) (fun p => D.q j p.1 p.2) (v n j) (2 * Real.pi, z)))
      (Metric.ball y (3 * δ)) := by
  refine .pi Metric.isOpen_ball fun j => ?_
  have hc : closure (Metric.ball y (3 * δ)) ⊆ Metric.closedBall y (3 * δ) :=
    Metric.closure_ball_subset_closedBall
  refine (IsBoundedFamily.of_locally (f := fun n z => c n •
      (a.transportReading (u' n a) (fun p => D.q j p.1 p.2) (v' n j) (2 * Real.pi, z) -
        a.transportReading (u n a) (fun p => D.q j p.1 p.2) (v n j) (2 * Real.pi, z)))
    Metric.isOpen_ball ((isCompact_closedBall y (3 * δ)).of_isClosed_subset isClosed_closure hc)
    fun z hz => ?_).congr fun n z _ => rfl
  have hz' : z ∈ Metric.ball y (4 * δ) :=
    Metric.closedBall_subset_ball (by linarith [hreg.1]) (hc hz)
  have hpb : D.q j (2 * Real.pi) z ∈ a.point '' cube 3 1 := by
    rw [loop_closed D j z]
    exact (hreg.2 z (Metric.closedBall_subset_closedBall (by linarith [hreg.1]) (hc hz))).2 j
  obtain ⟨N, hN, hT⟩ := exists_nhds_reading_sub D hs hB hu hform hcurv ha hreg h₁ h₂ hv hv0 hB'
    hu' hform' hcurv' hv' hv0' c hdu hdform hdcurv j ha
    (p := (2 * Real.pi, z)) ⟨⟨by linarith [Real.two_pi_pos], h₂⟩, hz'⟩ hpb
  exact hT.exists_nhds_comp isOpen_univ (mem_univ z) (γ := fun z : Coord 2 => (2 * Real.pi, z))
    (contDiff_const.prodMk contDiff_id).contDiffOn hN

omit [T2Space M] in
/-- Quotients of differences of the transports are bounded in all frames over a period. -/
theorem exists_norm_transport_sub_le :
    ∃ C, 0 ≤ C ∧ ∀ n j, ∀ t ∈ Icc 0 (2 * Real.pi), ∀ z ∈ Metric.closedBall y (2 * δ),
      ∀ i x, A.IsRegularPoint i x → A.chart i x = D.q j t z →
        |c n| * ‖v' n j z t i x - v n j z t i x‖ ≤ C := by
  set Q : Set (ℝ × Coord 2) → Fin D.l → Prop := fun O j => ∃ C, ∀ n, ∀ p ∈ O,
    ∀ i x, A.IsRegularPoint i x → A.chart i x = D.q j p.1 p.2 →
      |c n| * ‖v' n j p.2 p.1 i x - v n j p.2 p.1 i x‖ ≤ C
  have hK : ∀ j, Q (Icc 0 (2 * Real.pi) ×ˢ Metric.closedBall y (2 * δ)) j := fun j => by
    refine (isCompact_Icc.prod (isCompact_closedBall y (2 * δ))).induction_on (p := fun O => Q O j)
      ⟨0, fun _ _ h => h.elim⟩ (fun O O' hOO ⟨C, h⟩ => ⟨C, fun n p hp => h n p (hOO hp)⟩)
      (fun O O' ⟨C, h⟩ ⟨C', h'⟩ => ⟨max C C', fun n p hp i x hx hix => hp.elim
        (fun hp => (h n p hp i x hx hix).trans (le_max_left _ _))
        fun hp => (h' n p hp i x hx hix).trans (le_max_right _ _)⟩) fun p hp => ?_
    obtain ⟨b, hb, hpb⟩ := hs (D.q j p.1 p.2)
    have hpb1 : D.q j p.1 p.2 ∈ b.point '' cube 3 1 := image_mono (cube_mono (by norm_num)) hpb
    have hp' : p ∈ Ioo t₁ t₂ ×ˢ Metric.ball y (4 * δ) :=
      ⟨⟨h₁.trans_le hp.1.1, hp.1.2.trans_lt h₂⟩,
        Metric.closedBall_subset_ball (by linarith [hreg.1]) hp.2⟩
    obtain ⟨N₁, hN₁, hT⟩ := exists_nhds_reading D hs hB' hu' hform' hcurv' ha hreg h₁ h₂ hv' hv0'
      j hb hp' hpb1
    obtain ⟨N₂, hN₂, hdT⟩ := exists_nhds_reading_sub D hs hB hu hform hcurv ha hreg h₁ h₂ hv hv0
      hB' hu' hform' hcurv' hv' hv0' c hdu hdform hdcurv j hb hp' hpb1
    obtain ⟨C₁, hC₁0, hC₁⟩ := hT.exists_norm_le
    obtain ⟨C₂, hC₂0, hC₂⟩ := hdT.exists_norm_le
    obtain ⟨C₃, hC₃0, hC₃⟩ := (hdu b hb (1 / 2) (by norm_num)).exists_norm_le
    have hO : (fun z : ℝ × Coord 2 => D.q j z.1 z.2) ⁻¹' (b.point '' cube 3 (1 / 2)) ∈ 𝓝 p :=
      ((b.isOpen_image (isOpen_cube _) (b.cube_subset (by norm_num))).preimage
        (D.contMDiff_q j).continuous).mem_nhds hpb
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (inter_mem (inter_mem (inter_mem hN₁ hN₂) hO)
      ((isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds hp')), C₂ + C₃ * C₁,
      fun n z hz i x hx hix => ?_⟩
    obtain ⟨⟨⟨hz₁, hz₂⟩, hzO⟩, hzt, hzy⟩ := hz
    have hzs : D.q j z.1 z.2 ∈ b.point '' b.source :=
      image_mono (b.cube_subset (by norm_num)) hzO
    set x₀ := b.toFun (b.pointInv (D.q j z.1 z.2))
    have hx₀ : A.IsRegularPoint b.index x₀ := b.mapsTo (b.point_pointInv hzs).1
    have hc₀ : A.chart b.index x₀ = D.q j z.1 z.2 := (b.point_pointInv hzs).2
    have hT0 := mem_unitary_of_isRotation
      ((P n).isRotation b.index i x₀ x hx₀ hx (hc₀.trans hix.symm))
    rw [((hv n j).1 z.2 hzy).1.1 z.1 (Ioo_subset_Icc_self hzt) b.index i x₀ hx₀ x hx hc₀ hix,
      ((hv' n j).1 z.2 hzy).1.1 z.1 (Ioo_subset_Icc_self hzt) b.index i x₀ hx₀ x hx hc₀ hix,
      ← mul_sub]
    show |c n| * ‖(P n).transition _ _ _ _ * _‖ ≤ _
    rw [CStarRing.norm_mem_unitary_mul _ hT0, ← Real.norm_eq_abs, ← norm_smul]
    set U₀ := u n b (b.pointInv (D.q j z.1 z.2))
    set U₀' := u' n b (b.pointInv (D.q j z.1 z.2))
    have hxc : b.pointInv (D.q j z.1 z.2) ∈ cube 3 (1 / 2) := b.pointInv_mem (by norm_num) hzO
    have hU := mem_unitary_of_isRotation ((hu n b hb).2.1 _ (cube_mono (by norm_num) hxc))
    have hU' := mem_unitary_of_isRotation ((hu' n b hb).2.1 _ (cube_mono (by norm_num) hxc))
    have e : c n • (v' n j z.2 z.1 b.index x₀ - v n j z.2 z.1 b.index x₀) =
        U₀ * (c n • (star U₀' * v' n j z.2 z.1 b.index x₀ -
          star U₀ * v n j z.2 z.1 b.index x₀)) +
          (c n • (U₀' - U₀)) * (star U₀' * v' n j z.2 z.1 b.index x₀) := by
      rw [mul_smul_comm, smul_mul_assoc, ← smul_add, mul_sub, sub_mul, ← mul_assoc U₀,
        ← mul_assoc U₀, ← mul_assoc U₀', (Unitary.mem_iff.1 hU).2, (Unitary.mem_iff.1 hU').2,
        one_mul, one_mul]
      congr 1
      abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [CStarRing.norm_mem_unitary_mul _ hU]
      exact hC₂ n z hz₂
    · exact (norm_mul_le _ _).trans
        (mul_le_mul (hC₃ n _ hxc) (hC₁ n z hz₁) (norm_nonneg _) hC₃0)
  choose C hC using hK
  refine ⟨∑ j, |C j|, Finset.sum_nonneg fun j _ => abs_nonneg _,
    fun n j t ht z hz i x hx hix => ?_⟩
  exact ((hC j n (t, z) ⟨ht, hz⟩ i x hx hix).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j))

omit [T2Space M] in
/-- Quotients of differences of the gauged weights at time zero are bounded of order `k + 1`. -/
theorem isBoundedFamily_baseWeight_sub (L : ∀ n, SpinLift (P n) (U \ (∅ ∪ w))) (kl : Fin D.l) :
    IsBoundedFamily (k + 1) (fun n z => c n • (a.baseWeight (u' n a) D (L n) (B' n) kl z -
      a.baseWeight (u n a) D (L n) (B n) kl z)) (Metric.ball y (2 * δ)) := by
  have hsub : Metric.ball y (3 * δ) ⊆ Metric.ball y (4 * δ) :=
    Metric.ball_subset_ball (by linarith [hreg.1])
  obtain ⟨K, hK0, hK⟩ := exists_norm_gaugedSpin_sub_le D
  obtain ⟨C, hC0, hC⟩ := exists_norm_transport_sub_le D hs hB hu hform hcurv ha hreg h₁ h₂ hv hv0
    hB' hu' hform' hcurv' hv' hv0' c hdu hdform hdcurv
  refine isBoundedFamily_weight_sub_of_lifts D
    (R := fun n z j => a.transportReading (u n a) (fun p => D.q j p.1 p.2) (v n j) (2 * Real.pi, z))
    (R' := fun n z j =>
      a.transportReading (u' n a) (fun p => D.q j p.1 p.2) (v' n j) (2 * Real.pi, z))
    (fun n z hz j hj => ?_) Metric.isOpen_ball (δ := δ / 2) (half_pos hreg.1)
    (fun z hz x hx => ?_) (isBoundedFamily_holonomy D hs hB hu hform hcurv ha hreg h₁ h₂ hv hv0)
    kl (fun n z hz j hj => ?_)
    (isBoundedFamily_holonomy D hs hB' hu' hform' hcurv' ha hreg h₁ h₂ hv' hv0') c
    (isBoundedFamily_holonomy_sub D hs hB hu hform hcurv ha hreg h₁ h₂ hv hv0 hB' hu' hform'
      hcurv' hv' hv0' c hdu hdform hdcurv) (C := K * C) fun n z hz => ?_
  · obtain ⟨g, -, hg, -⟩ := exists_baseLifts D hB hu ha hreg h₁ h₂ hv hv0 L kl n (hsub hz)
    exact ⟨_, ((hg.self_of_nhds).1 j).1 hj⟩
  · rw [Metric.mem_ball] at hz ⊢
    rw [Metric.mem_closedBall] at hx
    linarith [dist_triangle x z y, hreg.1]
  · obtain ⟨g, -, hg, -⟩ := exists_baseLifts D hB' hu' ha hreg h₁ h₂ hv' hv0' L kl n (hsub hz)
    exact ⟨_, ((hg.self_of_nhds).1 j).1 hj⟩
  · have hz4 : z ∈ Metric.ball y (4 * δ) := Metric.ball_subset_ball (by linarith [hreg.1]) hz
    obtain ⟨g, hgc, hg, hgs⟩ := exists_baseLifts D hB hu ha hreg h₁ h₂ hv hv0 L kl n hz4
    obtain ⟨g', hgc', hg', hgs'⟩ := exists_baseLifts D hB' hu' ha hreg h₁ h₂ hv' hv0' L kl n hz4
    refine ⟨g, g', hgc, hgc', hg.and hg', fun j => ?_⟩
    cases hj : D.marked j
    · rw [((hg.self_of_nhds).1 j).2 hj, ((hg'.self_of_nhds).1 j).2 hj, sub_self, norm_zero,
        mul_zero]
      exact mul_nonneg hK0 hC0
    rcases eq_or_ne (c n) 0 with hc | hc
    · rw [hc, abs_zero, zero_mul]
      exact mul_nonneg hK0 hC0
    have hc' : 0 < |c n| := abs_pos.2 hc
    obtain ⟨hy1, hm⟩ := hreg.2 z
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [hreg.1]) hz4))
    have h2π := Real.two_pi_pos
    have hzc : z ∈ Metric.closedBall y (2 * δ) := Metric.ball_subset_closedBall hz
    obtain ⟨hr, hc0⟩ := a.baseLift_spec (hm j)
    have hd : ‖a.baseGauge (u' n a) (D.q j 0 z) - a.baseGauge (u n a) (D.q j 0 z)‖ ≤ C / |c n| := by
      rw [le_div_iff₀ hc', mul_comm, ← hv0 n j z hz4, ← hv0' n j z hz4]
      exact hC n j 0 ⟨le_rfl, h2π.le⟩ z hzc _ _ hr hc0
    have h := hK (P n) (L n) (B n) (B' n) (hB n) (hB' n) a (u n a) (u' n a) (hu n a ha).2.1
      (hu' n a ha).2.1 j hj z t₁ t₂ hy1 h₁.le h₂.le (hm j) _ _ ((hv n j).1 z hz4).1
      ((hv' n j).1 z hz4).1 (hv0 n j z hz4) (hv0' n j z hz4) _ _ (hgs j hj) (hgs' j hj)
      (C / |c n|) hd fun t ht i x hx hix => by
        rw [le_div_iff₀ hc', mul_comm]
        exact hC n j t ht z hzc i x hx hix
    refine (mul_le_mul_of_nonneg_left h hc'.le).trans_eq ?_
    field_simp

omit hv hv0 hv' hv0' a ha hreg h₁ h₂ in
/-- **Quotients of differences of the gauged weight fields** are bounded of one order more than
those of the forms. -/
theorem isBoundedFamily_gaugedWeight_sub (kl : Fin D.l)
    (b : TorusBox A fun p : ℝ × Coord 2 => D.q kl p.1 p.2) (hb : IsGaugedBox D s kl b) :
    IsBoundedFamily (k + 1) (fun n p => c n •
      (b.gaugedWeight (carriedField D (L n) (B' n) kl) (u' n b.patch) p -
        b.gaugedWeight (carriedField D (L n) (B n) kl) (u n b.patch) p)) b.set := by
  obtain ⟨hbs, a, ha, y, δ, T, hreg, hbT⟩ := hb
  set t₂ := max |T| (2 * Real.pi) + 1
  have ht₂ : 2 * Real.pi < t₂ := lt_add_of_le_of_pos (le_max_right _ _) one_pos
  have ht₁ : -t₂ < 0 := by linarith [Real.two_pi_pos]
  have hT : |T| < t₂ := lt_add_of_le_of_pos (le_max_left _ _) one_pos
  have hball : Metric.ball y (4 * δ) ⊆ Metric.closedBall y (5 * δ) :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith [hreg.1]))
  choose v hv hv0 using fun n j => exists_normalTransport (t₁ := -t₂) (t₂ := t₂) (hu n a ha).1
    (hB n) (fun z hz => (hreg.2 z (hball hz)).1)
    (fun j z hz => (hreg.2 z (hball hz)).2 j) ht₁ ht₂ (L n) Metric.isOpen_ball j
  choose v' hv' hv0' using fun n j => exists_normalTransport (t₁ := -t₂) (t₂ := t₂) (hu' n a ha).1
    (hB' n) (fun z hz => (hreg.2 z (hball hz)).1)
    (fun j z hz => (hreg.2 z (hball hz)).2 j) ht₁ ht₂ (L n) Metric.isOpen_ball j
  have hsub : closure b.set ⊆ Icc (-T) T ×ˢ Metric.closedBall y δ :=
    closure_minimal (hbT.trans (prod_mono subset_rfl Metric.ball_subset_closedBall))
      (isClosed_Icc.prod Metric.isClosed_closedBall)
  have hX := isBoundedFamily_baseWeight D hs hB hu hform hcurv ha hreg ht₁ ht₂ hv hv0 L kl
  have hX' := isBoundedFamily_baseWeight D hs hB' hu' hform' hcurv' ha hreg ht₁ ht₂ hv' hv0' L kl
  have hdX := isBoundedFamily_baseWeight_sub D hs hB hu hform hcurv ha hreg ht₁ ht₂ hv hv0 hB'
    hu' hform' hcurv' hv' hv0' c hdu hdform hdcurv L kl
  have hmem : ∀ p ∈ closure b.set,
      p.1 ∈ Ioo (-t₂) t₂ ∧ p.2 ∈ Metric.ball y (2 * δ) := fun p hp => by
    obtain ⟨hpT, hpy⟩ := hsub hp
    exact ⟨⟨by linarith [hpT.1, le_abs_self T], by linarith [hpT.2, le_abs_self T]⟩,
      Metric.closedBall_subset_ball (by linarith [hreg.1]) hpy⟩
  set R := fun n => b.patch.transportReading (u n b.patch) (fun z => D.q kl z.1 z.2) (v n kl)
  set R' := fun n => b.patch.transportReading (u' n b.patch) (fun z => D.q kl z.1 z.2) (v' n kl)
  refine (IsBoundedFamily.of_locally (f := fun n p => c n •
      (R' n p * a.baseWeight (u' n a) D (L n) (B' n) kl p.2 * star (R' n p) -
        R n p * a.baseWeight (u n a) D (L n) (B n) kl p.2 * star (R n p)))
    b.isOpen_set ((isCompact_Icc.prod (isCompact_closedBall y δ)).of_isClosed_subset
      isClosed_closure hsub) fun p hp => ?_).congr fun n p hp => ?_
  · have hpp : p ∈ Ioo (-t₂) t₂ ×ˢ Metric.ball y (4 * δ) :=
      ⟨(hmem p hp).1, Metric.ball_subset_ball (by linarith [hreg.1]) (hmem p hp).2⟩
    have hpb := b.closure_subset_preimage (D.contMDiff_q kl).continuous hp
    obtain ⟨N₁, hN₁, g₁⟩ := exists_nhds_reading D hs hB hu hform hcurv ha hreg ht₁ ht₂ hv hv0 kl
      hbs hpp hpb
    obtain ⟨N₂, hN₂, g₂⟩ := exists_nhds_reading D hs hB' hu' hform' hcurv' ha hreg ht₁ ht₂ hv'
      hv0' kl hbs hpp hpb
    obtain ⟨N₃, hN₃, g₃⟩ := exists_nhds_reading_sub D hs hB hu hform hcurv ha hreg ht₁ ht₂ hv hv0
      hB' hu' hform' hcurv' hv' hv0' c hdu hdform hdcurv kl hbs hpp hpb
    obtain ⟨N₄, hN₄, g₄⟩ := hX.exists_nhds_comp_snd (hmem p hp).2
    obtain ⟨N₅, hN₅, g₅⟩ := hX'.exists_nhds_comp_snd (hmem p hp).2
    obtain ⟨N₆, hN₆, g₆⟩ := hdX.exists_nhds_comp_snd (hmem p hp).2
    obtain ⟨O, hO, hOo, hpO⟩ := mem_nhds_iff.1
      (inter_mem (inter_mem (inter_mem hN₁ hN₂) (inter_mem hN₃ hN₄)) (inter_mem hN₅ hN₆))
    have m₁ := g₁.mono hOo fun x hx => (hO hx).1.1.1
    have m₂ := g₂.mono hOo fun x hx => (hO hx).1.1.2
    have m₃ := g₃.mono hOo fun x hx => (hO hx).1.2.1
    have m₄ := g₄.mono hOo fun x hx => (hO hx).1.2.2
    have m₅ := g₅.mono hOo fun x hx => (hO hx).2.1
    have m₆ := g₆.mono hOo fun x hx => (hO hx).2.2
    refine ⟨O, hOo.mem_nhds hpO, (m₁.mul m₄).mul_sub
      (m₂.clm (starL' ℝ : End3 ≃L[ℝ] End3).toContinuousLinearMap) c (m₁.mul_sub m₅ c m₃ m₆)
      ((m₃.clm (starL' ℝ : End3 ≃L[ℝ] End3).toContinuousLinearMap).congr fun n x _ => ?_)⟩
    show c n • (star (R' n x) - star (R n x)) = star (c n • (R' n x - R n x))
    rw [star_smul, star_trivial (c n), star_sub]
  · have h1 := Metric.ball_subset_ball (show 2 * δ ≤ 4 * δ by linarith [hreg.1])
      (hmem p (subset_closure hp)).2
    beta_reduce
    rw [gaugedWeight_eq D hB hu ha hreg ht₁ ht₂ hv hv0 n kl b hp
        (Ioo_subset_Icc_self (hmem p (subset_closure hp)).1) h1,
      gaugedWeight_eq D hB' hu' ha hreg ht₁ ht₂ hv' hv0' n kl b hp
        (Ioo_subset_Icc_self (hmem p (subset_closure hp)).1) h1]

end GaugeAnalysis

end
