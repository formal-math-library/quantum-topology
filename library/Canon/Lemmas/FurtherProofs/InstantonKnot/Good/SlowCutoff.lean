/-
Slow cut-offs on a cylinder which vanish near finitely many points.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.SmallCutoff
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Cylinder

/-!
# Slow cut-offs

On a four-dimensional cylinder there are functions of the time with small derivatives which are one
for long times.  They are changed near finitely many points, where they vanish: the derivatives of
the change are small in the mean, and it takes place during a short time.

## Main definition

* `FurtherProofs.InstantonKnot.IsSlowCutoff T Z L κ ε θ J Y`: such functions.

## Main result

* `FurtherProofs.InstantonKnot.exists_isSlowCutoff`: they exist.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A bump with a bounded derivative. -/
private theorem exists_bump : ∃ (b : ℝ → ℝ) (D : ℝ≥0), ContDiff ℝ ∞ b ∧ (∀ t, b t ∈ Icc 0 1) ∧
    (∀ t, |t| ≤ 1 → b t = 1) ∧ (∀ t, 2 ≤ |t| → b t = 0) ∧ ∀ t, |deriv b t| ≤ D := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have h : ContDiff ℝ ∞ b := b.contDiff
  obtain ⟨D, hD⟩ := (h.continuous_deriv (by simp)).bounded_above_of_compact_support
    b.hasCompactSupport.deriv
  refine ⟨b, D.toNNReal, h, fun t => ⟨b.nonneg, b.le_one⟩,
    fun t ht => b.one_of_mem_closedBall (by simpa using ht),
    fun t ht => b.zero_of_le_dist (by simpa using ht), fun t => ?_⟩
  exact (hD t).trans (Real.le_coe_toNNReal D)

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {ι : Type*}
  (e : ι → (x : M) → TangentSpace I x)

/-- The derivative of a function of a function. -/
private theorem frameDeriv_comp {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {b : ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) (i : ι) (x : M) :
    frameDeriv e i (fun y => b (f y)) x = deriv b (f x) * frameDeriv e i f x := by
  have h1 := ((hasMFDerivAt_iff_hasFDerivAt.mpr
    (hb.differentiable (by simp) (f x)).hasFDerivAt).comp x
      (hf.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt).mfderiv
  refine (congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x)) h1).trans ?_
  change fderiv ℝ b (f x) (frameDeriv e i f x) = _
  rw [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]

/-- The derivative of a product of functions between zero and one. -/
private theorem abs_frameDeriv_mul_le {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hg : ContMDiff I 𝓘(ℝ) ∞ g) (i : ι) {x : M} (hfx : f x ∈ Icc 0 1) (hgx : g x ∈ Icc 0 1) :
    |frameDeriv e i (fun y => f y * g y) x| ≤ |frameDeriv e i f x| + |frameDeriv e i g x| := by
  have h1 := ((hf.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt.mul
    (hg.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt).mfderiv
  have h2 : frameDeriv e i (fun y => f y * g y) x =
      f x * frameDeriv e i g x + g x * frameDeriv e i f x := by
    refine (congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x)) h1).trans ?_
    rfl
  rw [h2]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hfx.1, abs_of_nonneg hgx.1, add_comm |frameDeriv e i f x|]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hfx.2)
    (mul_le_of_le_one_left (abs_nonneg _) hgx.2)

end Calculus

section Small

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] (T : MetricFrame I M 4)

/-- **Small cut-offs near finitely many points.** -/
private theorem exists_finite_cutoff {Z O : Set M} (hZ : Z.Finite) (hO : IsOpen O) (hZO : Z ⊆ O)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ (β : M → ℝ) (Y : M → ℝ≥0∞), ContMDiff I 𝓘(ℝ) ∞ β ∧
      (∀ x, β x ∈ Icc 0 1) ∧ (∀ z ∈ Z, β =ᶠ[𝓝 z] 0) ∧ (∀ x ∉ O, β x = 1) ∧ Measurable Y ∧
        eLpNorm Y 2 T.volume ≤ ε ∧ ∀ x i, ‖frameDeriv T.frame i β x‖ₑ ≤ Y x := by
  induction Z, hZ using Set.Finite.induction_on generalizing ε with
  | empty =>
    refine ⟨fun _ => 1, 0, contMDiff_const, fun _ => ⟨zero_le_one, le_rfl⟩, by simp, fun _ _ => rfl,
      measurable_const, by simp, fun x i => ?_⟩
    rw [frameDeriv_fun_const, enorm_zero]
    exact zero_le
  | @insert z Z hz hZ ih =>
    obtain ⟨β, Y, h1, h2, h3, h4, h5, h6, h7⟩ := ih ((subset_insert _ _).trans hZO)
      (ENNReal.half_pos hε.ne')
    obtain ⟨b, D, hb, hb01, hb1, hb0, hbD⟩ := exists_bump
    obtain ⟨X, S, c, hX, hXz, hS, hSO, hXS, hc, hXc, hSε⟩ := T.exists_small_cutoff
      (hO.mem_nhds (hZO (mem_insert _ _))) (ε := ε / 2 / (2 * D + 1 : ℝ≥0))
      (ENNReal.div_pos (ENNReal.half_pos hε.ne').ne' ENNReal.coe_ne_top)
    set g : ℝ → ℝ := fun t => b (2 - 2 * t) with hg
    have hgc : ContDiff ℝ ∞ g := hb.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
    have hgD (t : ℝ) : |deriv g t| ≤ 2 * D := by
      have h := ((hb.differentiable (by simp) (2 - 2 * t)).hasDerivAt.comp t
        (((hasDerivAt_id t).const_mul 2).const_sub 2)).deriv
      rw [show deriv g t = _ from h, abs_mul, mul_comm]
      exact mul_le_mul (by simp) (hbD _) (abs_nonneg _) zero_le_two
    have hgX : ContMDiff I 𝓘(ℝ) ∞ fun x => g (X x) := hgc.contMDiff.comp hX
    have hg01 (t : ℝ) : g t ∈ Icc 0 1 := hb01 _
    set G : M → ℝ := (2 * D : ℝ) • S.indicator fun _ => c with hG
    have hGm : Measurable G := (measurable_const.indicator hS).const_smul _
    refine ⟨fun x => β x * g (X x), fun x => Y x + ‖G x‖ₑ,
      h1.mul hgX, fun x => ⟨mul_nonneg (h2 x).1 (hg01 _).1, mul_le_one₀ (h2 x).2 (hg01 _).1
        (hg01 _).2⟩, ?_, fun x hx => ?_, ?_, ?_, fun x i => ?_⟩
    · rintro y (rfl | hy)
      · filter_upwards [hXz] with x hx
        rw [hx, Pi.zero_apply, hg]
        simp [hb0]
      · filter_upwards [h3 y hy] with x hx
        rw [hx, Pi.zero_apply, zero_mul]
    · show β x * g (X x) = 1
      rw [h4 x hx, one_mul, hXS x fun h => hx (hSO h), hg]
      exact hb1 _ (by norm_num)
    · exact h5.add hGm.enorm
    · refine (eLpNorm_add_le h5.aestronglyMeasurable hGm.enorm.aestronglyMeasurable
        one_le_two).trans ((add_le_add h6 ?_).trans_eq (ENNReal.add_halves ε))
      rw [eLpNorm_enorm]
      refine (eLpNorm_const_smul_le).trans ?_
      have h8 : ‖(2 * D : ℝ)‖ₑ ≤ ((2 * D + 1 : ℝ≥0) : ℝ≥0∞) := by
        refine enorm_le_coe.2 (NNReal.coe_le_coe.1 ?_)
        rw [coe_nnnorm, Real.norm_of_nonneg (by positivity)]
        push_cast
        exact (lt_add_one _).le
      refine (mul_le_mul' h8 (hSε 2 (by simp))).trans_eq ?_
      exact ENNReal.mul_div_cancel (by simp) ENNReal.coe_ne_top
    · refine (Real.enorm_eq_ofReal_abs _).trans_le ?_
      refine (ENNReal.ofReal_le_ofReal (abs_frameDeriv_mul_le T.frame h1 hgX i (h2 x)
        (hg01 _))).trans ?_
      rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), ← Real.enorm_eq_ofReal_abs]
      refine add_le_add (h7 x i) ?_
      rw [frameDeriv_comp T.frame hX hgc, abs_mul, Real.enorm_eq_ofReal_abs, hG, Pi.smul_apply,
        smul_eq_mul, abs_mul,
        abs_of_nonneg (a := 2 * (D : ℝ)) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul (hgD _) ((hXc x i).trans (le_abs_self _))
        (abs_nonneg _) (by positivity))

end Small

section Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N]

/-- A function `θ` on the cylinder which vanishes near the points of `Z` and from the time `2 L` on
in both directions.  At the times off `J` it is constant, and it is one at those in `[0, 1]`.  Its
derivatives are at most `κ` plus the function `Y`, and `J` and `Y` are at most `ε`. -/
structure IsSlowCutoff (T : MetricFrame I N 3) (Z : Set (ℝ × N)) (L : ℝ) (κ ε : ℝ≥0∞)
    (θ : ℝ × N → ℝ) (J : Set ℝ) (Y : ℝ × N → ℝ≥0∞) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ θ
  mem_Icc (p : ℝ × N) : θ p ∈ Icc 0 1
  eq_zero {p : ℝ × N} : 2 * L ≤ |p.1| → θ p = 0
  eventuallyEq_zero {z : ℝ × N} : z ∈ Z → θ =ᶠ[𝓝 z] 0
  measurableSet : MeasurableSet J
  subset : J ⊆ Icc (-(2 * L)) (2 * L)
  volume_le : volume J ≤ ε
  eq_of_notMem {t : ℝ} : t ∉ J → ∀ x y, θ (t, x) = θ (t, y)
  eq_one {t : ℝ} : t ∈ Icc 0 1 \ J → ∀ x, θ (t, x) = 1
  measurable : Measurable Y
  eLpNorm_le : eLpNorm Y 2 T.cylinder.volume ≤ ε
  enorm_frameDeriv_le (p : ℝ × N) (k : Fin 4) : ‖frameDeriv T.cylinder.frame k θ p‖ₑ ≤ κ + Y p

/-- The derivatives vanish outside of the support. -/
theorem IsSlowCutoff.enorm_frameDeriv_le_indicator {T : MetricFrame I N 3} {Z : Set (ℝ × N)} {L : ℝ}
    {κ ε : ℝ≥0∞} {θ : ℝ × N → ℝ} {J : Set ℝ} {Y : ℝ × N → ℝ≥0∞} (h : IsSlowCutoff T Z L κ ε θ J Y)
    (p : ℝ × N) (k : Fin 4) : ‖frameDeriv T.cylinder.frame k θ p‖ₑ ≤
      (Icc (-(2 * L)) (2 * L) ×ˢ univ).indicator (fun p => κ + Y p) p := by
  by_cases hp : p ∈ Icc (-(2 * L)) (2 * L) ×ˢ (univ : Set N)
  · rw [indicator_of_mem hp]
    exact h.enorm_frameDeriv_le p k
  · have h1 : θ =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [(isClosed_Icc.prod isClosed_univ).isOpen_compl.mem_nhds hp] with q hq
      exact h.eq_zero (le_of_not_ge fun h' => hq ⟨abs_le.1 h', mem_univ _⟩)
    have h2 : frameDeriv T.cylinder.frame k θ p = 0 := by
      rw [← frameDeriv_fun_const T.cylinder.frame k (0 : ℝ) p]
      unfold frameDeriv
      rw [h1.mfderiv_eq]
      rfl
    rw [h2, enorm_zero]
    exact zero_le

variable [I.Boundaryless] [T2Space N] [SigmaCompactSpace N]

/-- **Slow cut-offs which avoid finitely many points.** -/
theorem exists_isSlowCutoff (T : MetricFrame I N 3) : ∃ D : ℝ≥0, ∀ {Z : Set (ℝ × N)}, Z.Finite →
    ∀ {L : ℝ≥0}, 1 ≤ L → ∀ {ε : ℝ≥0∞}, 0 < ε →
      ∃ θ J Y, IsSlowCutoff T Z L (D / L : ℝ≥0) ε θ J Y := by
  obtain ⟨b, D, hb, hb01, hb1, hb0, hbD⟩ := exists_bump
  refine ⟨D, fun {Z} hZ {L} hL {ε} hε => ?_⟩
  have hL1 : (1 : ℝ) ≤ L := hL
  have hL0 : (0 : ℝ) < L := zero_lt_one.trans_le hL1
  obtain ⟨O, hZO, hO, hOε⟩ := (Prod.fst '' Z).exists_isOpen_le_add (μ := volume) hε.ne'
  rw [(hZ.image _).measure_zero, zero_add] at hOε
  obtain ⟨β, Y, h1, h2, h3, h4, h5, h6, h7⟩ := exists_finite_cutoff T.cylinder hZ
    (hO.prod isOpen_univ) (fun z hz => ⟨hZO (mem_image_of_mem _ hz), mem_univ _⟩) hε
  set g : ℝ → ℝ := fun t => b (t / L) with hg
  have hgc : ContDiff ℝ ∞ g := hb.comp (contDiff_id.div_const _)
  have hgD (t : ℝ) : |deriv g t| ≤ D / L := by
    have h := ((hb.differentiable (by simp) (t / L)).hasDerivAt.comp t
      ((hasDerivAt_id t).div_const (L : ℝ))).deriv
    rw [show deriv g t = _ from h, abs_mul, div_eq_mul_one_div (D : ℝ),
      abs_of_pos (one_div_pos.2 hL0)]
    exact mul_le_mul_of_nonneg_right (hbD _) (by positivity)
  have hg0 {t : ℝ} (ht : 2 * L ≤ |t|) : g t = 0 := by
    refine hb0 _ ?_
    rwa [abs_div, abs_of_pos hL0, le_div_iff₀ hL0]
  have hgf : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ fun p : ℝ × N => g p.1 :=
    hgc.contMDiff.comp contMDiff_fst
  refine ⟨fun p => g p.1 * β p, O ∩ Icc (-(2 * L)) (2 * L), Y, hgf.mul h1, fun p =>
    ⟨mul_nonneg (hb01 _).1 (h2 p).1, mul_le_one₀ (hb01 _).2 (h2 p).1 (h2 p).2⟩, fun {p} hp => ?_,
    fun {z} hz => ?_, hO.measurableSet.inter measurableSet_Icc, inter_subset_right,
    (measure_mono inter_subset_left).trans hOε, fun {t} ht x y => ?_, fun {t} ht x => ?_, h5, h6,
    fun p k => ?_⟩
  · show g p.1 * β p = 0
    rw [hg0 hp, zero_mul]
  · filter_upwards [h3 z hz] with p hp
    rw [hp, Pi.zero_apply, mul_zero]
  · show g t * β (t, x) = g t * β (t, y)
    by_cases h : t ∈ O
    · have h8 : 2 * L ≤ |t| := le_of_not_ge fun h' => ht ⟨h, abs_le.1 h'⟩
      rw [hg0 h8, zero_mul, zero_mul]
    · rw [h4 _ fun h' => h h'.1, h4 _ fun h' => h h'.1]
  · have h8 : |t| ≤ L := (abs_of_nonneg ht.1.1).trans_le (ht.1.2.trans hL)
    have h9 : t ∉ O := fun h => ht.2 ⟨h, abs_le.1 (h8.trans (by linarith))⟩
    show b (t / L) * β (t, x) = 1
    rw [h4 _ fun h' => h9 h'.1, mul_one]
    exact hb1 _ (by rwa [abs_div, abs_of_pos hL0, div_le_one hL0])
  · refine (Real.enorm_eq_ofReal_abs _).trans_le ?_
    refine (ENNReal.ofReal_le_ofReal (abs_frameDeriv_mul_le _ hgf h1 k (hb01 _) (h2 p))).trans ?_
    rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
      ← Real.enorm_eq_ofReal_abs (frameDeriv _ _ β _)]
    refine add_le_add (ENNReal.ofReal_le_of_le_toReal ?_) (h7 p k)
    have h8 := hgf.mdifferentiableAt (x := p) (by simp)
    have h9 : |frameDeriv (cylinderFrame T.frame) k (fun p : ℝ × N => g p.1) p| ≤ D / L := by
      refine Fin.cases ?_ (fun i => ?_) k
      · rw [frameDeriv_cylinderFrame_zero h8]
        exact hgD _
      · rw [frameDeriv_cylinderFrame_succ h8]
        refine (congrArg abs (frameDeriv_fun_const T.frame i (g p.1) p.2)).trans_le ?_
        rw [abs_zero]
        positivity
    exact h9

end Cylinder

end FurtherProofs.InstantonKnot
