/-
Automorphisms along a section of the adjoint bundle and their first order action on connections.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.CriticalLimitForms
import Canon.Lemmas.GaugeAnalysis.CritFinite.IsolationCompatible
import Canon.Lemmas.GaugeAnalysis.CritFinite.RotationRetraction
import Canon.Lemmas.GaugeAnalysis.Marking.Transport
import Canon.Lemmas.GaugeAnalysis.WebCompactForm

/-!
# Automorphisms along a section

For a skew endomorphism `v` the Cayley transform `(1 + tv/2) (1 - tv/2)⁻¹` is a rotation, natural
under rotations of the fibre, that leaves one with velocity `v`.  Along a section `γ` of the
adjoint bundle it gives automorphisms which, on a closed manifold, are eventually compatible with
every lift as `t` tends to zero, and which carry `B + t b` to `B + t (b - d_B γ) + o(t)` with all
derivatives.

## Main definitions

* `GaugeAnalysis.cayleyRate`, `GaugeAnalysis.cayleyTurn`: the Cayley transform and its difference quotient.
* `GaugeAnalysis.gaugeTurn`: the automorphism.

## Main results

* `GaugeAnalysis.isBundleIso_gaugeTurn`: it is an automorphism.
* `GaugeAnalysis.eventually_norm_gaugeTurn_sub_one_lt`: eventually it is everywhere near one.
* `GaugeAnalysis.tendstoNear_carried_quotient`: the first order action on connections.
-/

open scoped Manifold ContDiff Topology Ring
open Set Filter Metric InstantonWeb SmoothConvergence

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

/-- The difference quotient at one of the Cayley transform of `t v / 2`. -/
def cayleyRate (t : ℝ) (v : End3) : End3 :=
  v * (1 - (t / 2) • v)⁻¹ʳ

/-- The Cayley transform of `t v / 2`. -/
def cayleyTurn (t : ℝ) (v : End3) : End3 :=
  1 + t • cayleyRate t v

/-- One minus a skew endomorphism does not decrease norms. -/
theorem norm_le_norm_one_sub_apply {a : End3} (ha : star a = -a) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ≤ ‖(1 - a) x‖ := by
  have h0 : inner ℝ x (a x) = (0 : ℝ) := by
    have h := ContinuousLinearMap.adjoint_inner_left a x x
    rw [← ContinuousLinearMap.star_eq_adjoint, ha, neg_apply,
      inner_neg_left, real_inner_comm x (a x)] at h
    linarith
  have h2 := norm_sub_sq_real x (a x)
  rw [h0] at h2
  have h3 : (1 - a) x = x - a x := rfl
  rw [h3]
  nlinarith [norm_nonneg x, norm_nonneg (x - a x), sq_nonneg ‖a x‖]

/-- One minus a skew endomorphism is invertible. -/
theorem isUnit_one_sub {a : End3} (ha : star a = -a) : IsUnit (1 - a) := by
  have hinj : Function.Injective (1 - a : End3) := fun x y hxy => by
    have h := norm_le_norm_one_sub_apply ha (x - y)
    rw [map_sub, hxy, sub_self, norm_zero] at h
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h)
  exact ContinuousLinearMap.isUnit_iff_bijective.2
    ⟨hinj, LinearMap.surjective_of_injective (f := (1 - a : End3).toLinearMap) hinj⟩

/-- The inverse of one minus a skew endomorphism has norm at most one. -/
theorem norm_inverse_one_sub_le {a : End3} (ha : star a = -a) : ‖(1 - a)⁻¹ʳ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    refine (norm_le_norm_one_sub_apply ha _).trans_eq ?_
    rw [one_mul, ← mul_apply_eq_comp, Ring.mul_inverse_cancel _ (isUnit_one_sub ha),
      one_apply_eq_self]

variable {v v' : End3}

/-- Multiples of a skew endomorphism are skew. -/
theorem star_half_smul (hv : star v = -v) (t : ℝ) : star ((t / 2) • v) = -((t / 2) • v) := by
  rw [star_smul, star_trivial, hv, smul_neg]

/-- The transform is the Cayley quotient. -/
theorem cayleyTurn_eq_mul (hv : star v = -v) (t : ℝ) :
    cayleyTurn t v = (1 + (t / 2) • v) * (1 - (t / 2) • v)⁻¹ʳ := by
  set a := (t / 2) • v with ha
  have h2 : t • v = a + a := by rw [ha, ← add_smul, add_halves]
  have h := Ring.mul_inverse_cancel _ (isUnit_one_sub (star_half_smul hv t))
  rw [cayleyTurn, cayleyRate, ← GaugeAnalysis.smul_mul_end3, h2, show 1 + a = (1 - a) + (a + a) by abel,
    add_mul (1 - a), h]

/-- The transform of a skew endomorphism is a rotation. -/
theorem isRotation_cayleyTurn (hv : star v = -v) (t : ℝ) : IsRotation (cayleyTurn t v) := by
  rw [cayleyTurn_eq_mul hv]
  set a := (t / 2) • v
  have ha : star a = -a := star_half_smul hv t
  obtain ⟨w, hw⟩ := isUnit_one_sub ha
  rw [← hw, Ring.inverse_unit]
  have hu : 1 + a = star (w : End3) := by rw [hw, star_sub, star_one, ha, sub_neg_eq_add]
  have hcomm : star (1 + a) * (1 + a) = (1 + a) * star (1 + a) := by
    rw [hu, star_star, hw, star_sub, star_one, ha, sub_neg_eq_add]
    simp only [mul_add, add_mul, sub_mul, mul_sub, one_mul, mul_one]
    abel
  refine ⟨?_, ?_⟩
  · rw [star_mul, mul_assoc, ← mul_assoc (star (1 + a)), hcomm, hu, star_star,
      mul_assoc (star (w : End3)), Units.mul_inv, mul_one, ← star_mul, Units.mul_inv, star_one]
  · have hd : (w : End3).det * ((w⁻¹ : End3ˣ) : End3).det = 1 := by
      rw [← det_mul_end, Units.mul_inv, det_one_end]
    rw [hu, det_mul_end, det_star_end, hd]

/-- The transform is natural under rotations. -/
theorem cayleyTurn_mul_eq {T : End3} (hv : star v = -v) (hv' : star v' = -v') (h : v' * T = T * v)
    (t : ℝ) : cayleyTurn t v' * T = T * cayleyTurn t v := by
  rw [cayleyTurn_eq_mul hv, cayleyTurn_eq_mul hv']
  obtain ⟨w, hw⟩ := isUnit_one_sub (star_half_smul hv t)
  obtain ⟨w', hw'⟩ := isUnit_one_sub (star_half_smul hv' t)
  have h2 : (t / 2) • v' * T = T * (t / 2) • v := by
    rw [GaugeAnalysis.smul_mul_end3, GaugeAnalysis.mul_smul_end3, h]
  have hu : (1 + (t / 2) • v') * T = T * (1 + (t / 2) • v) := by
    rw [add_mul, mul_add, one_mul, mul_one, h2]
  have hd : (w' : End3) * T = T * (w : End3) := by
    rw [hw, hw', sub_mul, mul_sub, one_mul, mul_one, h2]
  have hi : ((w'⁻¹ : End3ˣ) : End3) * T = T * ((w⁻¹ : End3ˣ) : End3) :=
    calc ((w'⁻¹ : End3ˣ) : End3) * T
        = ((w'⁻¹ : End3ˣ) : End3) * (T * (w : End3)) * ((w⁻¹ : End3ˣ) : End3) := by
          rw [mul_assoc, mul_assoc T, Units.mul_inv, mul_one]
      _ = T * ((w⁻¹ : End3ˣ) : End3) := by rw [← hd, ← mul_assoc, Units.inv_mul, one_mul]
  rw [← hw, ← hw', Ring.inverse_unit, Ring.inverse_unit, mul_assoc, hi, ← mul_assoc, hu, mul_assoc]

/-- The transform is near one for small multiples. -/
theorem norm_cayleyTurn_sub_one_le (hv : star v = -v) (t : ℝ) :
    ‖cayleyTurn t v - 1‖ ≤ |t| * ‖v‖ := by
  rw [cayleyTurn, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, cayleyRate]
  refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (abs_nonneg t)
  exact mul_le_of_le_one_right (norm_nonneg v) (norm_inverse_one_sub_le (star_half_smul hv t))

/-- The pairs at which the quotient of the transform is given by a formula form an open set. -/
theorem isOpen_cayleyDomain : IsOpen {p : ℝ × End3 | IsUnit (1 - (p.1 / 2) • p.2)} :=
  Units.isOpen.preimage (continuous_const.sub ((continuous_fst.div_const 2).smul continuous_snd))

/-- The difference quotient is smooth there. -/
theorem contDiffOn_cayleyRate : ContDiffOn ℝ ∞ (fun p : ℝ × End3 => cayleyRate p.1 p.2)
    {p | IsUnit (1 - (p.1 / 2) • p.2)} := by
  rintro p ⟨w, hw⟩
  have h : ContDiffAt ℝ ∞ Ring.inverse (1 - (p.1 / 2) • p.2) := hw ▸ contDiffAt_ringInverse ℝ w
  exact (contDiff_snd.contDiffAt.mul (h.comp p
    (f := fun q : ℝ × End3 => 1 - (q.1 / 2) • q.2)
    (contDiff_const.sub
      ((contDiff_fst.div_const 2).smul contDiff_snd)).contDiffAt)).contDiffWithinAt

/-- Constants that converge do so with all derivatives. -/
theorem tendstoNear_of_tendsto {ι : Type*} {l : Filter ι} {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {t : ι → F} {t₀ : F} (h : Tendsto t l (𝓝 t₀)) (x : Coord 3) :
    TendstoNear l (fun i (_ : Coord 3) => t i) (fun _ => t₀) x :=
  ⟨univ, isOpen_univ, mem_univ x, Eventually.of_forall fun _ => contDiffOn_const,
    contDiffOn_const, fun _ j _ ε hε => by
      filter_upwards [Metric.tendsto_nhds.1 h ε hε] with i hi y _
      rw [show ((fun _ => t i) - fun _ => t₀ : Coord 3 → F) = fun _ => t i - t₀ from rfl]
      cases j with
      | zero => rwa [norm_iteratedFDeriv_zero, ← dist_eq_norm]
      | succ j => simpa [iteratedFDeriv_const_of_ne j.succ_ne_zero] using hε⟩

/-- The first order expansion of a carried component. -/
theorem carried_expansion (t : ℝ) (q B β D : End3) :
    ((1 + t • q) * (B + t • β) - t • D) * star (1 + t • q) - B =
      t • ((1 + t • q) * β * star (1 + t • q) +
        (q * B + B * star q + t • (q * B * star q) - D * star (1 + t • q))) := by
  simp only [star_add, star_one, star_smul, star_trivial, mul_add, add_mul, sub_mul,
    mul_smul_comm, smul_mul_assoc, smul_add, smul_sub, smul_smul, one_mul, mul_one, mul_assoc]
  abel

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  {A : BifoldAtlas 3 I M S} {Q : BifoldBundle A} {γ : FrameZeroForm A}

/-- The Cayley transforms along a section. -/
def gaugeTurn (γ : FrameZeroForm A) (t : ℝ) : FrameZeroForm A :=
  fun i x => cayleyTurn t (γ i x)

/-- The law of a section at two regular points over one point. -/
theorem zeroForm_mul_transition (hγ : Q.IsZeroForm γ) {i j : A.Index} {x y : Coord 3}
    (hx : A.IsRegularPoint i x) (hy : A.IsRegularPoint j y) (h : A.chart i x = A.chart j y) :
    γ j y * Q.transition i j x y = Q.transition i j x y * γ i x := by
  obtain ⟨U, ψ, hψ, hxU, rfl, -⟩ := exists_lift_regular hx hy.1 h
  exact hγ.2.2.2 i j U ψ hψ x hxU hx.2

/-- **The transforms along a section are automorphisms.** -/
theorem isBundleIso_gaugeTurn (hγ : Q.IsZeroForm γ) (t : ℝ) :
    Q.IsBundleIso Q (gaugeTurn γ t) := by
  refine ⟨fun i => ?_, fun i x _ => isRotation_cayleyTurn (hγ.2.2.1 i x) t,
    fun i j x y hx hy h => (cayleyTurn_mul_eq (hγ.2.2.1 i x) (hγ.2.2.1 j y)
      (zeroForm_mul_transition hγ hx hy h) t).symm⟩
  exact contDiffOn_const.add ((contDiffOn_cayleyRate.comp (contDiffOn_const.prodMk (hγ.1 i))
    fun x _ => isUnit_one_sub (star_half_smul (hγ.2.2.1 i x) t)).const_smul t)

/-- A section is bounded on the charts if finitely many patches cover the regular part. -/
theorem exists_norm_zeroForm_le {s : Finset (Patch A)}
    (hcov : ∀ p, p ∉ S → ∃ a ∈ s, p ∈ a.point '' cube 3 (1 / 2)) (hγ : Q.IsZeroForm γ) :
    ∃ C, ∀ i x, A.IsRegularPoint i x → ‖γ i x‖ ≤ C := by
  choose C hC using fun a : Patch A => (Patch.isCompact_closure_cube (1 : ℝ)
    ).exists_bound_of_continuousOn ((hγ.1 a.index).continuousOn.comp
      (a.contDiffOn_toFun.continuousOn.mono a.closure_subset) fun z hz =>
        (a.mapsTo (a.closure_subset hz)).1)
  refine ⟨∑ a ∈ s, |C a|, fun i x hx => ?_⟩
  obtain ⟨a, ha, z, hz, hzp⟩ := hcov (A.chart i x) fun h => (A.chart_mem_iff i x hx.1).1 h hx.2
  have hz1 : z ∈ closure (cube 3 1) := subset_closure (cube_mono (by norm_num) hz)
  have hy := a.mapsTo (a.closure_subset hz1)
  rw [norm_eq_of_conj (Q.isRotation _ _ _ _ hx hy hzp.symm)
    (zeroForm_mul_transition hγ hx hy hzp.symm).symm]
  exact ((hC a z hz1).trans (le_abs_self _)).trans
    (Finset.single_le_sum (fun b _ => abs_nonneg (C b)) ha)

/-- **For small parameters the automorphisms are everywhere near one.** -/
theorem eventually_norm_gaugeTurn_sub_one_lt {s : Finset (Patch A)}
    (hcov : ∀ p, p ∉ S → ∃ a ∈ s, p ∈ a.point '' cube 3 (1 / 2)) (hγ : Q.IsZeroForm γ)
    {ι : Type*} {l : Filter ι} {t : ι → ℝ} (ht : Tendsto t l (𝓝 0)) :
    ∀ᶠ n in l, ∀ i x, A.IsRegularPoint i x → ‖gaugeTurn γ (t n) i x - 1‖ < 1 := by
  obtain ⟨C, hC⟩ := exists_norm_zeroForm_le hcov hγ
  have h : Tendsto (fun n => |t n| * C) l (𝓝 0) := by simpa using ht.abs.mul_const C
  filter_upwards [h.eventually (gt_mem_nhds one_pos)] with n hn i x hx
  exact ((norm_cayleyTurn_sub_one_le (hγ.2.2.1 i x) _).trans
    (mul_le_mul_of_nonneg_left (hC i x hx) (abs_nonneg _))).trans_lt hn

/-- **The first order action.**  Along a section `γ` the automorphisms carry `B + t b` to
connections whose difference quotients at `B` tend to `b - d_B γ` with all derivatives. -/
theorem tendstoNear_carried_quotient {B b₀ : FrameOneForm A} (hB : Q.IsConnection B)
    (hγ : Q.IsZeroForm γ) {ι : Type*} {l : Filter ι} {B' : ι → FrameOneForm A} {t : ι → ℝ}
    (ht : ∀ n, t n ≠ 0) (ht0 : Tendsto t l (𝓝 0)) {i : A.Index} {x : Coord 3}
    (hx : x ∈ A.domain i) (hb : ∀ μ, TendstoNear l (fun n y => (t n)⁻¹ • (B' n i y μ - B i y μ))
      (fun y => b₀ i y μ) x) (μ : Fin 3) :
    TendstoNear l
      (fun n y => ((t n)⁻¹ • (Marking.carriedForm (gaugeTurn γ (t n)) (B' n) - B)) i y μ)
      (fun y => b₀ i y μ - covDeriv B γ i y μ) x := by
  have hO := A.isOpen_domain i
  have hγn : TendstoNear l (fun (_ : ι) => γ i) (γ i) x := tendstoNear_const hO hx (hγ.1 i)
  have hBn : TendstoNear l (fun (_ : ι) y => B i y μ) (fun y => B i y μ) x :=
    tendstoNear_const hO hx (hB.1 i μ)
  have ht' : TendstoNear l (fun n (_ : Coord 3) => t n) (fun _ => (0 : ℝ)) x :=
    tendstoNear_of_tendsto ht0 x
  have hsm : ∀ {f : ι → Coord 3 → End3} {f₀ : Coord 3 → End3}, TendstoNear l f f₀ x →
      TendstoNear l (fun n y => t n • f n y) (fun _ => 0) x := fun hf =>
    ((ht'.prodMk hf).comp isOpen_univ (Φ := fun p : ℝ × End3 => p.1 • p.2)
      (contDiff_fst.smul contDiff_snd).contDiffOn (mem_univ _)).congr univ_mem
        (Eventually.of_forall fun n y _ => rfl) fun y _ => (zero_smul ℝ _).symm
  have hq : TendstoNear l (fun n y => cayleyRate (t n) (γ i y)) (γ i) x := by
    refine ((ht'.prodMk hγn).comp isOpen_cayleyDomain contDiffOn_cayleyRate ?_).congr
      univ_mem (Eventually.of_forall fun n y _ => rfl) fun y _ => ?_
    · simp
    · simp [cayleyRate]
  have hone : TendstoNear l (fun (_ : ι) (_ : Coord 3) => (1 : End3)) (fun _ => (1 : End3)) x :=
    tendstoNear_const isOpen_univ (mem_univ x) contDiffOn_const
  have hτ : TendstoNear l (fun n y => cayleyTurn (t n) (γ i y)) (fun _ => (1 : End3)) x :=
    (tendstoNear_add hone (hsm hq)).congr univ_mem (Eventually.of_forall fun n y _ => rfl)
      fun y _ => (add_zero _).symm
  have hlim := tendstoNear_add
    (tendstoNear_mul (tendstoNear_mul hτ (hb μ)) (tendstoNear_star hτ))
    (tendstoNear_sub
      (tendstoNear_add
        (tendstoNear_add (tendstoNear_mul hq hBn) (tendstoNear_mul hBn (tendstoNear_star hq)))
        (hsm (tendstoNear_mul (tendstoNear_mul hq hBn) (tendstoNear_star hq))))
      (tendstoNear_mul (tendstoNear_fderiv_apply hq (EuclideanSpace.single μ 1))
        (tendstoNear_star hτ)))
  refine hlim.congr (hO.mem_nhds hx) (Eventually.of_forall fun n y hy => ?_) fun y _ => ?_
  · have hdq : DifferentiableAt ℝ (fun z => cayleyRate (t n) (γ i z)) y :=
      ((contDiffOn_cayleyRate.comp (contDiffOn_const.prodMk (hγ.1 i))
        fun z _ => isUnit_one_sub (star_half_smul (hγ.2.2.1 i z) (t n))).contDiffAt
          (hO.mem_nhds hy)).differentiableAt (by simp)
    have hd : pderiv μ (gaugeTurn γ (t n) i) y =
        t n • fderiv ℝ (fun z => cayleyRate (t n) (γ i z)) y (EuclideanSpace.single μ 1) := by
      rw [pderiv, show gaugeTurn γ (t n) i = fun z => 1 + t n • cayleyRate (t n) (γ i z) from rfl,
        fderiv_const_add, fderiv_fun_const_smul hdq]
      rfl
    have hB' : B' n i y μ = B i y μ + t n • ((t n)⁻¹ • (B' n i y μ - B i y μ)) := by
      rw [smul_inv_smul₀ (ht n), add_sub_cancel]
    show (t n)⁻¹ • (Marking.carriedForm (gaugeTurn γ (t n)) (B' n) i y μ - B i y μ) = _
    rw [Marking.carriedForm, if_pos hy, hd]
    conv_lhs => rw [hB']
    rw [show gaugeTurn γ (t n) i y = 1 + t n • cayleyRate (t n) (γ i y) from rfl,
      carried_expansion, inv_smul_smul₀ (ht n)]
    rfl
  · beta_reduce
    rw [show B i y μ * star (γ i y) = -(B i y μ * γ i y) by
      rw [hγ.2.2.1 i y]; exact mul_neg _ _]
    simp only [covDeriv, pderiv, star_one, one_mul, mul_one, add_zero]
    abel

end GaugeAnalysis

end
