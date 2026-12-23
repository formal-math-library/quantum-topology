/-
Bounds on transports along a loop read in the gauges of covering patches.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.BundleStep
import Canon.Lemmas.GaugeAnalysis.CritFinite.Propagation
import Canon.Lemmas.GaugeAnalysis.CritFinite.ScaledBounds
import Canon.Lemmas.GaugeAnalysis.CritFinite.TransportReading

/-!
# Transports in the gauges of a cover by patches

For connections whose forms in gauges on covering patches and their curvatures are bounded of order
`k`, smooth families of transports along `q (·, y)` that are bounded of order `k + 1` in some gauge
near one time are so in every gauge on relatively compact sets, and so are the scaled differences
for two such sequences.  Without gauges the scaled differences are uniformly bounded where those of
the forms are.

## Main results

* `GaugeAnalysis.isBoundedFamily_transportReading`: the gain of one order.
* `GaugeAnalysis.isBoundedFamily_transportReading_sub`: the same for scaled differences.
* `GaugeAnalysis.isBoundedFamily_frameValue_sub`: the uniform bound.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb Gauge.RadialGauge

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

/-- A compact subset of the open unit cube lies in a smaller one. -/
theorem exists_lt_one_subset_cube {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsCompact C)
    (hsub : C ⊆ cube n 1) : ∃ r < 1, C ⊆ cube n r := by
  have : Nonempty (Iio (1 : ℝ)) := ⟨⟨0, mem_Iio.2 zero_lt_one⟩⟩
  obtain ⟨r, hr⟩ := hC.elim_directed_cover (fun r : Iio (1 : ℝ) => cube n r)
    (fun r => isOpen_cube _)
    (fun x hx => by
      obtain ⟨r, hr, hxr⟩ := exists_lt_one_mem_cube (hsub hx)
      exact mem_iUnion.2 ⟨⟨r, hr⟩, hxr⟩)
    fun r r' => ⟨⟨max r r', mem_Iio.2 (max_lt r.2 r'.2)⟩, cube_mono (le_max_left _ _),
      cube_mono (le_max_right _ _)⟩
  exact ⟨r, r.2, hr⟩

/-- A bounded family composed with a fixed map that is smooth near a point. -/
theorem IsBoundedFamily.exists_nhds_comp {ι : Type*} {k : ℕ} {X : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ι → E → F} {γ : X → E} {O : Set X} {p : X}
    (hO : IsOpen O) (hp : p ∈ O) (hγ : ContDiffOn ℝ ∞ γ O) {N : Set E} (hN : N ∈ 𝓝 (γ p))
    (hf : IsBoundedFamily k f N) : ∃ N' ∈ 𝓝 p, IsBoundedFamily k (fun n x => f n (γ x)) N' := by
  have : ProperSpace X := FiniteDimensional.proper_real X
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem (hO.mem_nhds hp)
    ((hγ.continuousOn.continuousAt (hO.mem_nhds hp)).preimage_mem_nhds hN))
  exact ⟨_, Metric.ball_mem_nhds p hε, hf.comp_right Metric.isOpen_ball hO hγ
    (isCompact_closedBall p ε) Metric.ball_subset_closedBall (fun x hx => (hball hx).1)
    fun x hx => (hball (Metric.ball_subset_closedBall hx)).2⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {A : BifoldAtlas 3 I M (∅ : Set M)} {ι : Type*} {P : ι → BifoldBundle A}
  {B B' : ι → FrameOneForm A} {u u' : ι → Patch A → Coord 3 → End3} {s : Set (Patch A)} {k : ℕ}
  {q : ℝ × Coord 2 → M} {v v' : ι → Coord 2 → ℝ → A.Index → Coord 3 → End3} {t₀ t₁ t₂ : ℝ}
  {Ω : Set (Coord 2)}

/-- The changes of gauge along the lift to a patch are bounded of one order more than the forms. -/
theorem exists_isBoundedFamily_change_comp (hq : ContMDiff 𝓘(ℝ, ℝ × Coord 2) I ∞ q)
    (hB : ∀ n, (P n).IsConnection (B n)) (hu : ∀ n, ∀ a ∈ s, a.IsGauge (B n) (u n a))
    (hform : ∀ a ∈ s, ∀ μ, ∀ r < 1,
      IsBoundedFamily k (fun n => a.gaugedForm (B n) (u n a) μ) (cube 3 r))
    {a b : Patch A} (ha : a ∈ s) (hb : b ∈ s) {p : ℝ × Coord 2}
    (hpa : q p ∈ a.point '' cube 3 1) (hpb : q p ∈ b.point '' cube 3 1) :
    ∃ N ∈ 𝓝 p, IsBoundedFamily (k + 1) (fun n z =>
      (a.overlap b 1 le_rfl).change (P n) (u n a) (u n b) (a.pointInv (q z))) N := by
  set l := a.overlap b 1 le_rfl
  have hx : a.pointInv (q p) ∈ l.set := by
    refine ⟨a.pointInv_mem le_rfl hpa, ?_⟩
    show a.point _ ∈ b.point '' cube 3 1
    rwa [(a.point_pointInv (image_mono (a.cube_subset le_rfl) hpa)).2]
  obtain ⟨r, hr, hxr⟩ := exists_lt_one_mem_cube (l.subset_cube hx)
  obtain ⟨r', hr', hxr'⟩ := exists_lt_one_mem_cube (l.mapsTo hx)
  obtain ⟨N, hN, hb'⟩ := l.exists_isBoundedFamily_change hB (fun n => hu n a ha)
    (fun n => hu n b hb) hx ((isOpen_cube r).mem_nhds hxr) ((isOpen_cube r').mem_nhds hxr')
    (fun μ => hform a ha μ r hr) (fun μ => hform b hb μ r' hr')
  exact hb'.exists_nhds_comp (a.isOpen_preimage_cube hq) hpa (fun z hz =>
    (a.contDiffAt_pointInv_comp hq (image_mono (a.cube_subset le_rfl) hz)).contDiffWithinAt) hN

/-- The scaled differences of changes of gauge are bounded near each point of one order more
than those of the forms. -/
theorem exists_isBoundedFamily_change_sub {a b : Patch A} (l : PatchLink a b)
    (hB : ∀ n, (P n).IsConnection (B n)) (hB' : ∀ n, (P n).IsConnection (B' n))
    (hu : ∀ n, ∀ a ∈ s, a.IsGauge (B n) (u n a)) (hu' : ∀ n, ∀ a ∈ s, a.IsGauge (B' n) (u' n a))
    (hform : ∀ a ∈ s, ∀ μ, ∀ r < 1,
      IsBoundedFamily k (fun n => a.gaugedForm (B n) (u n a) μ) (cube 3 r))
    (hform' : ∀ a ∈ s, ∀ μ, ∀ r < 1,
      IsBoundedFamily k (fun n => a.gaugedForm (B' n) (u' n a) μ) (cube 3 r))
    (c : ι → ℝ) (hdu : ∀ a ∈ s, ∀ r < 1,
      IsBoundedFamily 0 (fun n x => c n • (u' n a x - u n a x)) (cube 3 r))
    (hdform : ∀ a ∈ s, ∀ μ, ∀ r < 1, IsBoundedFamily k (fun n x =>
      c n • (a.gaugedForm (B' n) (u' n a) μ x - a.gaugedForm (B n) (u n a) μ x)) (cube 3 r))
    (ha : a ∈ s) (hb : b ∈ s) {x : Coord 3} (hx : x ∈ l.set) :
    ∃ N ∈ 𝓝 x, IsBoundedFamily (k + 1) (fun n y =>
      c n • (l.change (P n) (u' n a) (u' n b) y - l.change (P n) (u n a) (u n b) y)) N := by
  obtain ⟨r, hr, hxr⟩ := exists_lt_one_mem_cube (l.subset_cube hx)
  obtain ⟨r', hr', hxr'⟩ := exists_lt_one_mem_cube (l.mapsTo hx)
  obtain ⟨N₁, hN₁, h₁⟩ := l.exists_isBoundedFamily_change hB (fun n => hu n a ha)
    (fun n => hu n b hb) hx ((isOpen_cube r).mem_nhds hxr) ((isOpen_cube r').mem_nhds hxr')
    (fun μ => hform a ha μ r hr) (fun μ => hform b hb μ r' hr')
  obtain ⟨N₂, hN₂, h₂⟩ := l.exists_isBoundedFamily_change hB' (fun n => hu' n a ha)
    (fun n => hu' n b hb) hx ((isOpen_cube r).mem_nhds hxr) ((isOpen_cube r').mem_nhds hxr')
    (fun μ => hform' a ha μ r hr) (fun μ => hform' b hb μ r' hr')
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem (inter_mem hN₁ hN₂)
    (inter_mem (inter_mem (l.isOpen_set.mem_nhds hx) ((isOpen_cube r).mem_nhds hxr))
      ((l.contDiffOn_map.continuousOn.continuousAt (l.isOpen_set.mem_nhds hx)).preimage_mem_nhds
        ((isOpen_cube r').mem_nhds hxr'))))
  set O := Metric.ball x ε
  have hOl : ∀ y ∈ O, y ∈ l.set ∧ y ∈ cube 3 r ∧ l.map y ∈ cube 3 r' := fun y hy =>
    ⟨(hball (Metric.ball_subset_closedBall hy)).2.1.1,
      (hball (Metric.ball_subset_closedBall hy)).2.1.2,
      (hball (Metric.ball_subset_closedBall hy)).2.2⟩
  have hKl : Metric.closedBall x ε ⊆ l.set := fun y hy => (hball hy).2.1.1
  have hd := l.contDiffOn_map.fderiv_of_isOpen l.isOpen_set (m := ∞) le_rfl
  have hpull : ∀ {C : ι → Fin 3 → Coord 3 → End3},
      (∀ ν, IsBoundedFamily k (fun n => C n ν) (cube 3 r')) → ∀ μ,
        IsBoundedFamily k (fun n y => l.pullBack (C n) μ y) O := fun hC μ =>
    IsBoundedFamily.sum Finset.univ Metric.isOpen_ball fun ν _ =>
      (IsBoundedFamily.of_smooth (ψ := fun y => fderiv ℝ l.map y (EuclideanSpace.single μ 1) ν)
        Metric.isOpen_ball l.isOpen_set ((EuclideanSpace.proj (𝕜 := ℝ) ν).contDiff.comp_contDiffOn
          (hd.clm_apply contDiffOn_const)) (isCompact_closedBall x ε)
          Metric.ball_subset_closedBall hKl).bilinear
        ((hC ν).comp_right Metric.isOpen_ball l.isOpen_set l.contDiffOn_map
          (isCompact_closedBall x ε) Metric.ball_subset_closedBall hKl fun y hy => (hOl y hy).2.2)
        (ContinuousLinearMap.lsmul ℝ ℝ (E := End3))
  obtain ⟨D, hD0, hD⟩ := (hdu a ha r hr).exists_norm_le
  obtain ⟨D', hD'0, hD'⟩ := (hdu b hb r' hr').exists_norm_le
  have hdg : IsBoundedFamily 0
      (fun n y => c n • (l.change (P n) (u' n a) (u' n b) y - l.change (P n) (u n a) (u n b) y))
      O := by
    refine IsBoundedFamily.of_norm_le Metric.isOpen_ball (fun n =>
      (((l.contDiffOn_change (hu' n a ha).1 (hu' n b hb).1).sub
        (l.contDiffOn_change (hu n a ha).1 (hu n b hb).1)).const_smul (c n)).mono
          fun y hy => (hOl y hy).1) (C := D' + D) fun n y hy => ?_
    obtain ⟨hyl, hyr, hyr'⟩ := hOl y hy
    have hya := l.subset_cube hyl
    have hyb := l.mapsTo hyl
    have hT := mem_unitary_of_isRotation ((P n).isRotation a.index b.index (a.toFun y)
      (b.toFun (l.map y)) (a.mapsTo (a.cube_subset le_rfl hya))
      (b.mapsTo (b.cube_subset le_rfl hyb)) (l.point_eq y hyl).symm)
    set T := (P n).transition a.index b.index (a.toFun y) (b.toFun (l.map y))
    have e : c n • (l.change (P n) (u' n a) (u' n b) y - l.change (P n) (u n a) (u n b) y) =
        star (c n • (u' n b (l.map y) - u n b (l.map y))) * T * u' n a y +
          star (u n b (l.map y)) * T * (c n • (u' n a y - u n a y)) := by
      simp only [PatchLink.change, star_smul, star_trivial, star_sub, mul_smul_comm,
        smul_mul_assoc, mul_sub, sub_mul, smul_sub]
      abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [mul_assoc, CStarRing.norm_mul_mem_unitary _
        (mul_mem hT (mem_unitary_of_isRotation ((hu' n a ha).2.1 y hya))), norm_star]
      exact hD' n _ hyr'
    · rw [CStarRing.norm_mem_unitary_mul _ (mul_mem (Unitary.star_mem
        (mem_unitary_of_isRotation ((hu n b hb).2.1 _ hyb))) hT)]
      exact hD n y hyr
  have hsub : ∀ y ∈ O, y ∈ N₁ ∩ N₂ := fun y hy =>
    (hball (Metric.ball_subset_closedBall hy)).1
  have hres := IsBoundedFamily.of_gaugeChange_sub (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (g := fun n => l.change (P n) (u n a) (u n b))
    (g₁ := fun n => l.change (P n) (u' n a) (u' n b))
    (a' := fun μ n => a.gaugedForm (B n) (u n a) μ)
    (a := fun μ n => l.pullBack (b.gaugedForm (B n) (u n b)) μ)
    (a₁' := fun μ n => a.gaugedForm (B' n) (u' n a) μ)
    (a₁ := fun μ n => l.pullBack (b.gaugedForm (B' n) (u' n b)) μ)
    (h₁.mono Metric.isOpen_ball fun y hy => (hsub y hy).1)
    (h₂.mono Metric.isOpen_ball fun y hy => (hsub y hy).2) c
    (fun μ => hpull (fun ν => hform b hb ν r' hr') μ)
    (fun μ => (hform' a ha μ r hr).mono Metric.isOpen_ball fun y hy => (hOl y hy).2.1)
    (fun μ => (hpull (C := fun n ν y => c n • (b.gaugedForm (B' n) (u' n b) ν y -
        b.gaugedForm (B n) (u n b) ν y)) (fun ν => hdform b hb ν r' hr') μ).congr fun n y _ => by
      simp only [PatchLink.pullBack, Finset.smul_sum, ← Finset.sum_sub_distrib, smul_sub,
        smul_comm (c n)])
    (fun μ => (hdform a ha μ r hr).mono Metric.isOpen_ball fun y hy => (hOl y hy).2.1)
    (fun n μ y hy => by
      rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      exact l.fderiv_change (hB n) (hu n a ha) (hu n b hb) (hOl y hy).1 μ)
    (fun n μ y hy => by
      rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      exact l.fderiv_change (hB' n) (hu' n a ha) (hu' n b hb) (hOl y hy).1 μ) hdg
  exact ⟨O, Metric.ball_mem_nhds x hε, hres⟩

/-- The scaled differences of changes of gauge along the lift to a patch are bounded of one order
more than those of the forms. -/
theorem exists_isBoundedFamily_change_sub_comp (hq : ContMDiff 𝓘(ℝ, ℝ × Coord 2) I ∞ q)
    (hB : ∀ n, (P n).IsConnection (B n)) (hB' : ∀ n, (P n).IsConnection (B' n))
    (hu : ∀ n, ∀ a ∈ s, a.IsGauge (B n) (u n a)) (hu' : ∀ n, ∀ a ∈ s, a.IsGauge (B' n) (u' n a))
    (hform : ∀ a ∈ s, ∀ μ, ∀ r < 1,
      IsBoundedFamily k (fun n => a.gaugedForm (B n) (u n a) μ) (cube 3 r))
    (hform' : ∀ a ∈ s, ∀ μ, ∀ r < 1,
      IsBoundedFamily k (fun n => a.gaugedForm (B' n) (u' n a) μ) (cube 3 r))
    (c : ι → ℝ) (hdu : ∀ a ∈ s, ∀ r < 1,
      IsBoundedFamily 0 (fun n x => c n • (u' n a x - u n a x)) (cube 3 r))
    (hdform : ∀ a ∈ s, ∀ μ, ∀ r < 1, IsBoundedFamily k (fun n x =>
      c n • (a.gaugedForm (B' n) (u' n a) μ x - a.gaugedForm (B n) (u n a) μ x)) (cube 3 r))
    {a b : Patch A} (ha : a ∈ s) (hb : b ∈ s) {p : ℝ × Coord 2}
    (hpa : q p ∈ a.point '' cube 3 1) (hpb : q p ∈ b.point '' cube 3 1) :
    ∃ N ∈ 𝓝 p, IsBoundedFamily (k + 1) (fun n z => c n •
      ((a.overlap b 1 le_rfl).change (P n) (u' n a) (u' n b) (a.pointInv (q z)) -
        (a.overlap b 1 le_rfl).change (P n) (u n a) (u n b) (a.pointInv (q z)))) N := by
  set l := a.overlap b 1 le_rfl
  set x := a.pointInv (q p)
  have hx : x ∈ l.set := by
    refine ⟨a.pointInv_mem le_rfl hpa, ?_⟩
    show a.point _ ∈ b.point '' cube 3 1
    rwa [(a.point_pointInv (image_mono (a.cube_subset le_rfl) hpa)).2]
  obtain ⟨N, hN, hres⟩ :=
    exists_isBoundedFamily_change_sub l hB hB' hu hu' hform hform' c hdu hdform ha hb hx
  exact hres.exists_nhds_comp (a.isOpen_preimage_cube hq) hpa (fun z hz =>
    (a.contDiffAt_pointInv_comp hq (image_mono (a.cube_subset le_rfl) hz)).contDiffWithinAt) hN

variable (hq : ContMDiff 𝓘(ℝ, ℝ × Coord 2) I ∞ q)
  (hs : ∀ p ∈ Ioo t₁ t₂ ×ˢ Ω, ∃ a ∈ s, q p ∈ a.point '' cube 3 1) (hΩ : IsOpen Ω)
  (ht₀ : t₀ ∈ Ioo t₁ t₂)
  (hv : ∀ n,
    (rotationFrames (P n)).IsTransportFamily (fun _ => formPotential (B n)) q t₁ t₂ Ω (v n))

include hq hs hΩ ht₀ hv in
/-- **Transports gain one order in the gauges.**  If the gauged forms and their curvatures are
bounded of order `k` and near each point of the slice at `t₀` the reading in some patch is bounded
of order `k + 1`, the readings in all patches are bounded of order `k + 1` on relatively compact
sets. -/
theorem isBoundedFamily_transportReading (hB : ∀ n, (P n).IsConnection (B n))
    (hu : ∀ n, ∀ a ∈ s, a.IsGauge (B n) (u n a))
    (hform : ∀ a ∈ s, ∀ μ, ∀ r < 1,
      IsBoundedFamily k (fun n => a.gaugedForm (B n) (u n a) μ) (cube 3 r))
    (hcurv : ∀ a ∈ s, ∀ μ d, ∀ r < 1,
      IsBoundedFamily k (fun n => formCurvature (a.gaugedForm (B n) (u n a)) μ d) (cube 3 r))
    (h0 : ∀ y ∈ Ω, ∃ a ∈ s, q (t₀, y) ∈ a.point '' cube 3 1 ∧ ∃ N ∈ 𝓝 y,
      IsBoundedFamily (k + 1) (fun n z => a.transportReading (u n a) q (v n) (t₀, z)) N)
    {a : Patch A} (ha : a ∈ s) {W : Set (ℝ × Coord 2)} (hW : IsOpen W)
    (hWc : IsCompact (closure W))
    (hWD : closure W ⊆ Ioo t₁ t₂ ×ˢ Ω ∩ q ⁻¹' (a.point '' cube 3 1)) :
    IsBoundedFamily (k + 1) (fun n => a.transportReading (u n a) q (v n)) W := by
  refine IsBoundedFamily.of_propagation (D := fun b : Patch A => q ⁻¹' (b.point '' cube 3 1))
    (f := fun b n => b.transportReading (u n b) q (v n)) hΩ ht₀
    (fun b _ => b.isOpen_preimage_cube hq) hs ?_ ?_ h0 ha hW hWc hWD
  · rintro b hb b' hb' p hp hpb hpb' ⟨N, hN, hbd⟩
    obtain ⟨N', hN', hg⟩ := exists_isBoundedFamily_change_comp hq hB hu hform hb hb' hpb hpb'
    have hO : IsOpen (Ioo t₁ t₂ ×ˢ Ω ∩ q ⁻¹' (b.point '' cube 3 1) ∩
        q ⁻¹' (b'.point '' cube 3 1) ∩ (N ∩ N')) :=
      (((isOpen_Ioo.prod hΩ).inter (b.isOpen_preimage_cube hq)).inter
        (b'.isOpen_preimage_cube hq)).inter (hbd.isOpen.inter hg.isOpen)
    refine ⟨_, hO.mem_nhds ⟨⟨⟨hp, hpb⟩, hpb'⟩, mem_of_mem_nhds hN, mem_of_mem_nhds hN'⟩,
      ((hg.mono hO fun z hz => hz.2.2).mul (hbd.mono hO fun z hz => hz.2.1)).congr
        fun n z hz => ?_⟩
    exact b.transportReading_eq_change b' (hv n) (hu n b hb).2.1
      ⟨Ioo_subset_Icc_self hz.1.1.1.1, hz.1.1.1.2⟩ hz.1.1.2 hz.1.2
  · intro b hb σ₁ σ₂ τ O hO hOc hτ hsub hslice
    have hsub' : Ioo σ₁ σ₂ ×ˢ O ⊆ Icc σ₁ σ₂ ×ˢ closure O :=
      Set.prod_mono Ioo_subset_Icc_self subset_closure
    set γ : ℝ × Coord 2 → Coord 3 := fun z => b.pointInv (q z)
    have hγ : ContDiffOn ℝ ∞ γ (q ⁻¹' (b.point '' cube 3 1)) := fun z hz =>
      (b.contDiffAt_pointInv_comp hq (image_mono (b.cube_subset le_rfl) hz)).contDiffWithinAt
    have hK : IsCompact (Icc σ₁ σ₂ ×ˢ closure O) := isCompact_Icc.prod hOc
    obtain ⟨r, hr, hγr⟩ := exists_lt_one_subset_cube
      (hK.image_of_continuousOn (hγ.continuousOn.mono fun z hz => (hsub hz).2))
      (image_subset_iff.2 fun z hz => b.pointInv_mem le_rfl (hsub hz).2)
    have hmap : MapsTo γ (Ioo σ₁ σ₂ ×ˢ O) (cube 3 r) := fun z hz =>
      hγr (mem_image_of_mem γ (hsub' hz))
    have hmem : ∀ z ∈ Ioo σ₁ σ₂ ×ˢ O, z ∈ Ioo t₁ t₂ ×ˢ Ω ∧ q z ∈ b.point '' cube 3 1 :=
      fun z hz => hsub (hsub' hz)
    refine IsBoundedFamily.of_transport hO hτ (fun n => (b.contDiffOn_transportReading hq (hv n)
        (hu n b hb).1).mono fun z hz => hsub (hsub' hz))
      (α := fun n => pullCoeff (b.gaugedForm (B n) (u n b)) γ)
      (fun w => IsBoundedFamily.pullCoeff (fun ν => hform b hb ν r hr) (isOpen_Ioo.prod hO)
        (b.isOpen_preimage_cube hq) hγ hK hsub' (fun z hz => (hsub hz).2) hmap w)
      (fun y => (IsBoundedFamily.pullPair (fun μ d => hcurv b hb μ d r hr) (isOpen_Ioo.prod hO)
        (b.isOpen_preimage_cube hq) hγ hK hsub' (fun z hz => (hsub hz).2) hmap (1, 0)
          (0, y)).congr fun n z hz => ?_) hslice
      fun n z hz => b.fderiv_transportReading hq (hv n) (hu n b hb) (hmem z hz).1 (hmem z hz).2
    exact transportCurvature_pullCoeff (hγ.contDiffAt
      ((b.isOpen_preimage_cube hq).mem_nhds (hmem z hz).2))
      (fun ν => ((hform b hb ν r hr).contDiffAt n (hmap hz)).differentiableAt (by simp)) _ _

include hq hs hΩ ht₀ hv in
/-- **Scaled differences of transports gain one order in the gauges.** -/
theorem isBoundedFamily_transportReading_sub
    (hv' : ∀ n,
      (rotationFrames (P n)).IsTransportFamily (fun _ => formPotential (B' n)) q t₁ t₂ Ω (v' n))
    (hB : ∀ n, (P n).IsConnection (B n)) (hB' : ∀ n, (P n).IsConnection (B' n))
    (hu : ∀ n, ∀ a ∈ s, a.IsGauge (B n) (u n a)) (hu' : ∀ n, ∀ a ∈ s, a.IsGauge (B' n) (u' n a))
    (hform : ∀ a ∈ s, ∀ μ, ∀ r < 1,
      IsBoundedFamily k (fun n => a.gaugedForm (B n) (u n a) μ) (cube 3 r))
    (hform' : ∀ a ∈ s, ∀ μ, ∀ r < 1,
      IsBoundedFamily k (fun n => a.gaugedForm (B' n) (u' n a) μ) (cube 3 r))
    (hcurv : ∀ a ∈ s, ∀ μ d, ∀ r < 1,
      IsBoundedFamily k (fun n => formCurvature (a.gaugedForm (B n) (u n a)) μ d) (cube 3 r))
    (hcurv' : ∀ a ∈ s, ∀ μ d, ∀ r < 1,
      IsBoundedFamily k (fun n => formCurvature (a.gaugedForm (B' n) (u' n a)) μ d) (cube 3 r))
    (c : ι → ℝ) (hdu : ∀ a ∈ s, ∀ r < 1,
      IsBoundedFamily 0 (fun n x => c n • (u' n a x - u n a x)) (cube 3 r))
    (hdform : ∀ a ∈ s, ∀ μ, ∀ r < 1, IsBoundedFamily k (fun n x =>
      c n • (a.gaugedForm (B' n) (u' n a) μ x - a.gaugedForm (B n) (u n a) μ x)) (cube 3 r))
    (hdcurv : ∀ a ∈ s, ∀ μ d, ∀ r < 1, IsBoundedFamily k (fun n x =>
      c n • (formCurvature (a.gaugedForm (B' n) (u' n a)) μ d x -
        formCurvature (a.gaugedForm (B n) (u n a)) μ d x)) (cube 3 r))
    (h0 : ∀ y ∈ Ω, ∃ a ∈ s, q (t₀, y) ∈ a.point '' cube 3 1 ∧ ∃ N ∈ 𝓝 y,
      IsBoundedFamily (k + 1) (fun n z => a.transportReading (u' n a) q (v' n) (t₀, z)) N ∧
      IsBoundedFamily (k + 1) (fun n z => c n • (a.transportReading (u' n a) q (v' n) (t₀, z) -
        a.transportReading (u n a) q (v n) (t₀, z))) N)
    {a : Patch A} (ha : a ∈ s) {W : Set (ℝ × Coord 2)} (hW : IsOpen W)
    (hWc : IsCompact (closure W))
    (hWD : closure W ⊆ Ioo t₁ t₂ ×ˢ Ω ∩ q ⁻¹' (a.point '' cube 3 1)) :
    IsBoundedFamily (k + 1) (fun n z => c n • (a.transportReading (u' n a) q (v' n) z -
      a.transportReading (u n a) q (v n) z)) W := by
  have hprimed : ∀ b ∈ s, ∀ W : Set (ℝ × Coord 2), IsOpen W → IsCompact (closure W) →
      closure W ⊆ Ioo t₁ t₂ ×ˢ Ω ∩ q ⁻¹' (b.point '' cube 3 1) →
      IsBoundedFamily (k + 1) (fun n => b.transportReading (u' n b) q (v' n)) W :=
    fun b hb W hW hWc hWD => isBoundedFamily_transportReading hq hs hΩ ht₀ hv' hB' hu' hform'
      hcurv' (fun y hy => by
        obtain ⟨e, he, hey, N, hN, h, -⟩ := h0 y hy
        exact ⟨e, he, hey, N, hN, h⟩) hb hW hWc hWD
  refine IsBoundedFamily.of_propagation (D := fun b : Patch A => q ⁻¹' (b.point '' cube 3 1))
    (f := fun b n z => c n • (b.transportReading (u' n b) q (v' n) z -
      b.transportReading (u n b) q (v n) z)) hΩ ht₀
    (fun b _ => b.isOpen_preimage_cube hq) hs ?_ ?_ (fun y hy => by
      obtain ⟨e, he, hey, N, hN, -, h⟩ := h0 y hy
      exact ⟨e, he, hey, N, hN, h⟩) ha hW hWc hWD
  · rintro b hb b' hb' p hp hpb hpb' ⟨N, hN, hbd⟩
    obtain ⟨N₁, hN₁, hg⟩ := exists_isBoundedFamily_change_comp hq hB hu hform hb hb' hpb hpb'
    obtain ⟨N₂, hN₂, hdg⟩ := exists_isBoundedFamily_change_sub_comp hq hB hB' hu hu' hform hform'
      c hdu hdform hb hb' hpb hpb'
    obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (((((isOpen_Ioo.prod hΩ).inter (b.isOpen_preimage_cube hq)).inter
        (b'.isOpen_preimage_cube hq))).mem_nhds ⟨⟨hp, hpb⟩, hpb'⟩)
    have hO : IsOpen (Metric.ball p ε ∩ (N ∩ (N₁ ∩ N₂))) :=
      Metric.isOpen_ball.inter (hbd.isOpen.inter (hg.isOpen.inter hdg.isOpen))
    have hT' : IsBoundedFamily (k + 1) (fun n => b.transportReading (u' n b) q (v' n))
        (Metric.ball p ε) := hprimed b hb _ Metric.isOpen_ball
      ((isCompact_closedBall p ε).of_isClosed_subset isClosed_closure
        Metric.closure_ball_subset_closedBall)
      fun z hz => (hball (Metric.closure_ball_subset_closedBall hz)).1
    refine ⟨_, hO.mem_nhds ⟨Metric.mem_ball_self hε, mem_of_mem_nhds hN, mem_of_mem_nhds hN₁,
      mem_of_mem_nhds hN₂⟩, (((hdg.mono hO fun z hz => hz.2.2.2).mul
        (hT'.mono hO fun z hz => hz.1)).add ((hg.mono hO fun z hz => hz.2.2.1).mul
          (hbd.mono hO fun z hz => hz.2.1))).congr fun n z hz => ?_⟩
    have hz' := hball (Metric.ball_subset_closedBall hz.1)
    have hp' : z.1 ∈ Icc t₁ t₂ ∧ z.2 ∈ Ω := ⟨Ioo_subset_Icc_self hz'.1.1.1, hz'.1.1.2⟩
    rw [b.transportReading_eq_change b' (hv' n) (hu' n b hb).2.1 hp' hz'.1.2 hz'.2,
      b.transportReading_eq_change b' (hv n) (hu n b hb).2.1 hp' hz'.1.2 hz'.2]
    simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, smul_sub]
    abel
  · intro b hb σ₁ σ₂ τ O hO hOc hτ hsub hslice
    have hsub' : Ioo σ₁ σ₂ ×ˢ O ⊆ Icc σ₁ σ₂ ×ˢ closure O :=
      Set.prod_mono Ioo_subset_Icc_self subset_closure
    set γ : ℝ × Coord 2 → Coord 3 := fun z => b.pointInv (q z)
    have hγ : ContDiffOn ℝ ∞ γ (q ⁻¹' (b.point '' cube 3 1)) := fun z hz =>
      (b.contDiffAt_pointInv_comp hq (image_mono (b.cube_subset le_rfl) hz)).contDiffWithinAt
    have hK : IsCompact (Icc σ₁ σ₂ ×ˢ closure O) := isCompact_Icc.prod hOc
    obtain ⟨r, hr, hγr⟩ := exists_lt_one_subset_cube
      (hK.image_of_continuousOn (hγ.continuousOn.mono fun z hz => (hsub hz).2))
      (image_subset_iff.2 fun z hz => b.pointInv_mem le_rfl (hsub hz).2)
    have hmap : MapsTo γ (Ioo σ₁ σ₂ ×ˢ O) (cube 3 r) := fun z hz =>
      hγr (mem_image_of_mem γ (hsub' hz))
    have hmem : ∀ z ∈ Ioo σ₁ σ₂ ×ˢ O, z ∈ Ioo t₁ t₂ ×ˢ Ω ∧ q z ∈ b.point '' cube 3 1 :=
      fun z hz => hsub (hsub' hz)
    have hcoef : ∀ {C : ι → Fin 3 → Coord 3 → End3},
        (∀ ν, IsBoundedFamily k (fun n => C n ν) (cube 3 r)) → ∀ w,
          IsBoundedFamily k (fun n z => pullCoeff (C n) γ z w) (Ioo σ₁ σ₂ ×ˢ O) :=
      fun hC => IsBoundedFamily.pullCoeff hC (isOpen_Ioo.prod hO) (b.isOpen_preimage_cube hq) hγ hK
        hsub' (fun z hz => (hsub hz).2) hmap
    have hpair : ∀ {G : ι → Fin 3 → Fin 3 → Coord 3 → End3},
        (∀ μ d, IsBoundedFamily k (fun n => G n μ d) (cube 3 r)) → ∀ y : Coord 2,
          IsBoundedFamily k (fun n z => ∑ μ, ∑ d, (fderiv ℝ γ z (1, 0) μ *
            fderiv ℝ γ z (0, y) d) • G n μ d (γ z)) (Ioo σ₁ σ₂ ×ˢ O) :=
      fun hG y => IsBoundedFamily.pullPair hG (isOpen_Ioo.prod hO) (b.isOpen_preimage_cube hq) hγ
        hK hsub' (fun z hz => (hsub hz).2) hmap (1, 0) (0, y)
    have hF : ∀ n z, z ∈ Ioo σ₁ σ₂ ×ˢ O → ∀ (B : ι → FrameOneForm A)
        (u : ι → Patch A → Coord 3 → End3),
        (∀ ν, IsBoundedFamily k (fun n => b.gaugedForm (B n) (u n b) ν) (cube 3 r)) → ∀ y,
          transportCurvature (pullCoeff (b.gaugedForm (B n) (u n b)) γ) (1, 0) (0, y) z =
            ∑ μ, ∑ d, (fderiv ℝ γ z (1, 0) μ * fderiv ℝ γ z (0, y) d) •
              formCurvature (b.gaugedForm (B n) (u n b)) μ d (γ z) := fun n z hz B u hf y =>
      transportCurvature_pullCoeff (hγ.contDiffAt
        ((b.isOpen_preimage_cube hq).mem_nhds (hmem z hz).2))
        (fun ν => ((hf ν).contDiffAt n (hmap hz)).differentiableAt (by simp)) _ _
    have hT' : IsBoundedFamily (k + 1) (fun n => b.transportReading (u' n b) q (v' n))
        (Ioo σ₁ σ₂ ×ˢ O) := hprimed b hb _ (isOpen_Ioo.prod hO)
      (hK.of_isClosed_subset isClosed_closure
        (closure_minimal hsub' (isClosed_Icc.prod isClosed_closure)))
      ((closure_minimal hsub' (isClosed_Icc.prod isClosed_closure)).trans hsub)
    refine IsBoundedFamily.of_transport_sub hO hτ c (fun n => (b.contDiffOn_transportReading hq
        (hv n) (hu n b hb).1).mono fun z hz => hsub (hsub' hz)) hT'
      (α := fun n => pullCoeff (b.gaugedForm (B n) (u n b)) γ)
      (α' := fun n => pullCoeff (b.gaugedForm (B' n) (u' n b)) γ)
      (hcoef fun ν => hform b hb ν r hr) (hcoef fun ν => hform' b hb ν r hr)
      (fun y => (hpair (fun μ d => hcurv b hb μ d r hr) y).congr fun n z hz =>
        hF n z hz B u (fun ν => hform b hb ν r hr) y)
      (fun w => (hcoef (C := fun n ν x => c n • (b.gaugedForm (B' n) (u' n b) ν x -
        b.gaugedForm (B n) (u n b) ν x)) (fun ν => hdform b hb ν r hr) w).congr fun n z _ => by
          simp only [pullCoeff_apply, Finset.smul_sum, ← Finset.sum_sub_distrib, smul_sub,
            smul_comm (c n)])
      (fun y => (hpair (G := fun n μ d x => c n • (formCurvature (b.gaugedForm (B' n) (u' n b))
        μ d x - formCurvature (b.gaugedForm (B n) (u n b)) μ d x))
          (fun μ d => hdcurv b hb μ d r hr) y).congr fun n z hz => by
        simp only [hF n z hz B u (fun ν => hform b hb ν r hr) y,
          hF n z hz B' u' (fun ν => hform' b hb ν r hr) y, Finset.smul_sum,
          ← Finset.sum_sub_distrib, smul_sub, smul_comm (c n)]) hslice
      (fun n z hz => b.fderiv_transportReading hq (hv n) (hu n b hb) (hmem z hz).1 (hmem z hz).2)
      fun n z hz => b.fderiv_transportReading hq (hv' n) (hu' n b hb) (hmem z hz).1 (hmem z hz).2

include hq hs hΩ ht₀ hv in
/-- **The uniform bound without gauges.**  If the scaled differences of the forms on the patches
are bounded and, near each point of the slice at `t₀`, those of the transports in some patch, then
the scaled differences of the transports are bounded on relatively compact sets.  The transports
are to be unitary in some frame at `t₀`. -/
theorem isBoundedFamily_frameValue_sub
    (hv' : ∀ n,
      (rotationFrames (P n)).IsTransportFamily (fun _ => formPotential (B' n)) q t₁ t₂ Ω (v' n))
    (hB : ∀ n, (P n).IsConnection (B n)) (hB' : ∀ n, (P n).IsConnection (B' n))
    (hone : ∀ n, ∀ y ∈ Ω, ∃ i x, A.IsRegularPoint i x ∧ A.chart i x = q (t₀, y) ∧
      v n y t₀ i x ∈ unitary End3 ∧ v' n y t₀ i x ∈ unitary End3)
    (c : ι → ℝ) (hdB : ∀ a ∈ s, ∀ μ, ∀ r < 1, IsBoundedFamily 0
      (fun n x => c n • (a.pullForm (B' n) μ x - a.pullForm (B n) μ x)) (cube 3 r))
    (h0 : ∀ y ∈ Ω, ∃ a ∈ s, q (t₀, y) ∈ a.point '' cube 3 1 ∧ ∃ N ∈ 𝓝 y,
      IsBoundedFamily 0 (fun n z => c n • (v' n z t₀ a.index (a.toFun (a.pointInv (q (t₀, z)))) -
        v n z t₀ a.index (a.toFun (a.pointInv (q (t₀, z)))))) N)
    {a : Patch A} (ha : a ∈ s) {W : Set (ℝ × Coord 2)} (hW : IsOpen W)
    (hWc : IsCompact (closure W))
    (hWD : closure W ⊆ Ioo t₁ t₂ ×ˢ Ω ∩ q ⁻¹' (a.point '' cube 3 1)) :
    IsBoundedFamily 0 (fun n z => c n • (v' n z.2 z.1 a.index (a.toFun (a.pointInv (q z))) -
      v n z.2 z.1 a.index (a.toFun (a.pointInv (q z))))) W := by
  have hU : ∀ n (b : Patch A) (z : ℝ × Coord 2), z ∈ Ioo t₁ t₂ ×ˢ Ω →
      q z ∈ b.point '' cube 3 1 →
      v n z.2 z.1 b.index (b.toFun (b.pointInv (q z))) ∈ unitary End3 ∧
        v' n z.2 z.1 b.index (b.toFun (b.pointInv (q z))) ∈ unitary End3 := by
    intro n b z hz hzb
    obtain ⟨i, x, hx, hix, h1, h2⟩ := hone n z.2 hz.2
    have hb := b.point_pointInv (image_mono (b.cube_subset le_rfl) hzb)
    have hc : ContMDiff 𝓘(ℝ) I ∞ fun t => q (t, z.2) :=
      hq.comp (contDiff_id.prodMk contDiff_const).contMDiff
    have : IsArtinianRing End3 := IsArtinianRing.of_finite ℝ End3
    have key : ∀ {w : ι → Coord 2 → ℝ → A.Index → Coord 3 → End3} {C : FrameOneForm A},
        (P n).IsConnection C →
        (rotationFrames (P n)).IsTransportFamily (fun _ => formPotential C) q t₁ t₂ Ω (w n) →
        w n z.2 t₀ i x ∈ unitary End3 →
        w n z.2 z.1 b.index (b.toFun (b.pointInv (q z))) ∈ unitary End3 := by
      intro w C hC hw h
      have e := ((hw.1 z.2 hz.2).1.star_mul_eq (hw.1 z.2 hz.2).1 (isPotential_formPotential hC) hc
        (hw.1 z.2 hz.2).2 (Ioo_subset_Icc_self hz.1) (Ioo_subset_Icc_self ht₀)
        (b.mapsTo hb.1) hx hb.2 hix).trans (Unitary.mem_iff.1 h).1
      exact Unitary.mem_iff.2 ⟨e, mul_eq_one_comm.1 e⟩
    exact ⟨key (hB n) (hv n) h1, key (hB' n) (hv' n) h2⟩
  refine IsBoundedFamily.of_propagation (D := fun b : Patch A => q ⁻¹' (b.point '' cube 3 1))
    (f := fun b n z => c n • (v' n z.2 z.1 b.index (b.toFun (b.pointInv (q z))) -
      v n z.2 z.1 b.index (b.toFun (b.pointInv (q z))))) hΩ ht₀
    (fun b _ => b.isOpen_preimage_cube hq) hs ?_ ?_ h0 ha hW hWc hWD
  · rintro b hb b' hb' p hp hpb hpb' ⟨N, hN, hbd⟩
    obtain ⟨C, -, hC⟩ := hbd.exists_norm_le
    have hO : IsOpen (Ioo t₁ t₂ ×ˢ Ω ∩ q ⁻¹' (b.point '' cube 3 1) ∩
        q ⁻¹' (b'.point '' cube 3 1) ∩ N) :=
      (((isOpen_Ioo.prod hΩ).inter (b.isOpen_preimage_cube hq)).inter
        (b'.isOpen_preimage_cube hq)).inter hbd.isOpen
    refine ⟨_, hO.mem_nhds ⟨⟨⟨hp, hpb⟩, hpb'⟩, mem_of_mem_nhds hN⟩,
      IsBoundedFamily.of_norm_le hO (fun n z hz => ?_) (C := C) fun n z hz => ?_⟩
    · have hzs : q z ∈ b'.point '' b'.source := image_mono (b'.cube_subset le_rfl) hz.1.2
      exact (((b'.contDiffAt_frameValue hq (hv' n) hz.1.1.1 hzs).sub
        (b'.contDiffAt_frameValue hq (hv n) hz.1.1.1 hzs)).const_smul (c n)).contDiffWithinAt
    · have h1 := b.point_pointInv (image_mono (b.cube_subset le_rfl) hz.1.1.2)
      have h2 := b'.point_pointInv (image_mono (b'.cube_subset le_rfl) hz.1.2)
      have hI : z.1 ∈ Icc t₁ t₂ := Ioo_subset_Icc_self hz.1.1.1.1
      rw [((hv n).1 z.2 hz.1.1.1.2).1.1 z.1 hI b.index b'.index _ (b.mapsTo h1.1) _
          (b'.mapsTo h2.1) h1.2 h2.2,
        ((hv' n).1 z.2 hz.1.1.1.2).1.1 z.1 hI b.index b'.index _ (b.mapsTo h1.1) _
          (b'.mapsTo h2.1) h1.2 h2.2, ← mul_sub, ← mul_smul_comm]
      exact le_of_eq_of_le (CStarRing.norm_mem_unitary_mul _ (mem_unitary_of_isRotation
        ((P n).isRotation _ _ _ _ (b.mapsTo h1.1) (b'.mapsTo h2.1) (h1.2.trans h2.2.symm))))
        (hC n z hz.2)
  · intro b hb σ₁ σ₂ τ O hO hOc hτ hsub hslice
    have hsub' : Ioo σ₁ σ₂ ×ˢ O ⊆ Icc σ₁ σ₂ ×ˢ closure O :=
      Set.prod_mono Ioo_subset_Icc_self subset_closure
    set γ : ℝ × Coord 2 → Coord 3 := fun z => b.pointInv (q z)
    have hγ : ContDiffOn ℝ ∞ γ (q ⁻¹' (b.point '' cube 3 1)) := fun z hz =>
      (b.contDiffAt_pointInv_comp hq (image_mono (b.cube_subset le_rfl) hz)).contDiffWithinAt
    have hK : IsCompact (Icc σ₁ σ₂ ×ˢ closure O) := isCompact_Icc.prod hOc
    obtain ⟨r, hr, hγr⟩ := exists_lt_one_subset_cube
      (hK.image_of_continuousOn (hγ.continuousOn.mono fun z hz => (hsub hz).2))
      (image_subset_iff.2 fun z hz => b.pointInv_mem le_rfl (hsub hz).2)
    have hmem : ∀ z ∈ Ioo σ₁ σ₂ ×ˢ O, z ∈ Ioo t₁ t₂ ×ˢ Ω ∧ q z ∈ b.point '' cube 3 1 :=
      fun z hz => hsub (hsub' hz)
    have hps : ∀ z ∈ Ioo σ₁ σ₂ ×ˢ O, q z ∈ b.point '' b.source := fun z hz =>
      image_mono (b.cube_subset le_rfl) (hmem z hz).2
    obtain ⟨D, -, hD⟩ := (IsBoundedFamily.pullCoeff (c := fun n ν x =>
        c n • (b.pullForm (B' n) ν x - b.pullForm (B n) ν x)) (fun ν => hdB b hb ν r hr)
      (isOpen_Ioo.prod hO) (b.isOpen_preimage_cube hq) hγ hK hsub' (fun z hz => (hsub hz).2)
      (fun z hz => hγr (mem_image_of_mem γ (hsub' hz))) (1, 0)).exists_norm_le
    obtain ⟨D₀, -, hD₀⟩ := hslice.exists_norm_le
    refine IsBoundedFamily.of_unitary_transport_sub hO hτ c
      (a := fun n z => pullCoeff (b.pullForm (B n)) γ z (1, 0))
      (a' := fun n z => pullCoeff (b.pullForm (B' n)) γ z (1, 0)) (D := D)
      (fun n z hz => (b.contDiffAt_frameValue hq (hv n) (hmem z hz).1 (hps z hz)).contDiffWithinAt)
      (fun n z hz => (b.contDiffAt_frameValue hq (hv' n) (hmem z hz).1 (hps z hz)).contDiffWithinAt)
      (fun n z hz => (hU n b z (hmem z hz).1 (hmem z hz).2).1)
      (fun n z hz => (hU n b z (hmem z hz).1 (hmem z hz).2).2)
      (fun n z _ => ?_) (fun n z hz => ?_) (fun n y hy => hD₀ n y hy)
      (fun n z hz => b.fderiv_frameValue hq (hv n) (hmem z hz).1 (hps z hz))
      fun n z hz => b.fderiv_frameValue hq (hv' n) (hmem z hz).1 (hps z hz)
    · simp [pullCoeff_apply, star_sum, star_smul, b.star_pullForm (hB n)]
    · refine le_of_eq_of_le (congrArg norm ?_) (hD n z hz)
      simp only [pullCoeff_apply, Finset.smul_sum, ← Finset.sum_sub_distrib, smul_sub,
        smul_comm (c n)]

end GaugeAnalysis

end
