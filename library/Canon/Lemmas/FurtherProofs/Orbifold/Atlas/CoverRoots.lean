/-
Square roots of a second equation on a branched double cover.
-/
import Canon.Lemmas.Manifold.EquationSide
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.RootChange

/-!
# Square roots of a second equation

Two complex functions with the same simple zeros need not have the same branched double covers.  But
the second function has a continuous square root on the double cover of the first one, and it is
smooth off the zeros.  If it is smooth everywhere, then the branched double covers are the same.

## Main results

* `FurtherProofs.Orbifold.mfderiv_eq_zero`: the zeros have the same tangent vectors.
* `FurtherProofs.Orbifold.IsRootAt.exists_root`: the continuous square root.
* `FurtherProofs.Orbifold.IsRootAt.of_sq_eq`: smooth square roots.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter Module Manifold

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N] {y : N}

/-- A function of the form `a w² + b w̄²`, where `|b| < |a|`, has a continuous square root, which is
smooth where `w` is not zero. -/
private theorem exists_root_of_norm_lt {a b w k : N → ℂ} (ha : ContinuousAt a y)
    (hb : ContinuousAt b y) (hab : ‖b y‖ < ‖a y‖) (hw : ∀ᶠ z in 𝓝 y, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ w z)
    (hk : ∀ᶠ z in 𝓝 y, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ k z)
    (h : ∀ᶠ z in 𝓝 y, k z = a z * w z ^ 2 + b z * conj (w z) ^ 2) :
    ∃ v : N → ℂ, ∀ᶠ z in 𝓝 y, v z ^ 2 = k z ∧ ContinuousAt v z ∧
      (w z ≠ 0 → ContMDiffAt I 𝓘(ℝ, ℂ) ∞ v z) := by
  have ha0 : a y ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt hab)
  have h1 : ∀ᶠ z in 𝓝 y, ‖a z - a y‖ + ‖b z‖ < ‖a y‖ := by
    refine ((ha.sub_const (a y)).norm.add hb.norm).eventually_lt continuousAt_const ?_
    simpa using hab
  have h2 : ∀ᶠ z in 𝓝 y, w z ≠ 0 → k z / (a y * w z ^ 2) ∈ Complex.slitPlane := by
    filter_upwards [h, h1] with z h2 h3 h4
    have h5 : k z / (a y * w z ^ 2) = 1 + ((a z - a y) * w z ^ 2 + b z * conj (w z) ^ 2) /
        (a y * w z ^ 2) := by
      rw [h2]
      field_simp
      ring
    rw [h5]
    refine Complex.mem_slitPlane_of_norm_lt_one ?_
    rw [norm_div, div_lt_one (norm_pos_iff.2 (mul_ne_zero ha0 (pow_ne_zero 2 h4)))]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_conj, ← add_mul]
    exact mul_lt_mul_of_pos_right h3 (by positivity)
  set v : N → ℂ := fun z => w z *
    Complex.exp ((Complex.log (a y) + Complex.log (k z / (a y * w z ^ 2))) / 2) with hv
  have h3 : ∀ᶠ z in 𝓝 y, v z ^ 2 = k z := by
    filter_upwards [h, h2] with z h3 h4
    by_cases h5 : w z = 0
    · rw [h3, hv]
      simp [h5]
    · have h6 := Complex.slitPlane_ne_zero (h4 h5)
      rw [hv, mul_pow, ← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
        Complex.exp_add, Complex.exp_log ha0, Complex.exp_log h6]
      field_simp
  refine ⟨v, ?_⟩
  filter_upwards [h3, h3.eventually_nhds, h2, hw, hk, h] with z h3 h4 h5 h6 h7 h8
  have h9 (h0 : w z ≠ 0) : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ v z := by
    have h10 : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun z => k z * (a y * w z ^ 2)⁻¹) z := by
      refine contMDiffAt_complex_mul h7 (contMDiffAt_complex_inv ?_ (by simp [h0, ha0]))
      simp only [pow_two]
      exact contMDiffAt_complex_mul contMDiffAt_const (contMDiffAt_complex_mul h6 h6)
    have h11 : ContDiffAt ℂ ∞ (fun u : ℂ => Complex.exp ((Complex.log (a y) + Complex.log u) / 2))
        (k z * (a y * w z ^ 2)⁻¹) :=
      ((contDiffAt_const.add (Complex.contDiffAt_log (h5 h0))).div_const 2).cexp
    have h12 := ContMDiffAt.comp z (h11.restrict_scalars ℝ).contMDiffAt h10
    exact contMDiffAt_complex_mul h6 h12
  refine ⟨h3, ?_, h9⟩
  by_cases h10 : w z = 0
  · have h11 : k z = 0 := by simp [h8, h10]
    have h12 : v z = 0 := pow_eq_zero_iff two_ne_zero |>.1 (h3.trans h11)
    rw [ContinuousAt, h12, tendsto_zero_iff_norm_tendsto_zero]
    have h13 : Tendsto (fun z => Real.sqrt ‖k z‖) (𝓝 z) (𝓝 0) := by
      have h14 := h7.continuousAt.norm.sqrt
      rwa [ContinuousAt, h11, norm_zero, Real.sqrt_zero] at h14
    refine h13.congr' ?_
    filter_upwards [h4] with u hu
    rw [← hu, norm_pow, Real.sqrt_sq (norm_nonneg _)]
  · exact (h9 h10).continuousAt

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {M : Type*} [TopologicalSpace M] [ChartedSpace K M] {f g : M → ℂ}
  {x : M} [FiniteDimensional ℝ F] [J.Boundaryless] [IsManifold J ∞ M] {p : N → M} {w : N → ℂ}

/-- The zeros of two equations have the same tangent vectors. -/
theorem mfderiv_eq_zero (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt J 𝓘(ℝ, ℂ) ∞ f y) (hfx : f x = 0)
    (hfs : Surjective (mfderiv J 𝓘(ℝ, ℂ) f x)) (hg : ∀ᶠ y in 𝓝 x, ContMDiffAt J 𝓘(ℝ, ℂ) ∞ g y)
    (h0 : ∀ᶠ y in 𝓝 x, f y = 0 → g y = 0) {u : TangentSpace J x}
    (hu : mfderiv J 𝓘(ℝ, ℂ) f x u = 0) : mfderiv J 𝓘(ℝ, ℂ) g x u = 0 := by
  obtain ⟨α, β, h1, h2⟩ := exists_eq_mul_add_mul_conj hg hf hfs h0
  obtain ⟨hα, hβ⟩ := h1.self_of_nhds
  have h3 := eq_mul_add_mul_conj (hα.mdifferentiableAt (by simp)) (hβ.mdifferentiableAt (by simp))
    (hf.self_of_nhds.mdifferentiableAt (by simp)) hfx h2 u (c := (0 : ℂ)) hu rfl
  rwa [map_zero, mul_zero, mul_zero, add_zero] at h3

/-- **A second equation** has a continuous square root on the branched double cover.  It is smooth
off the zeros. -/
theorem IsRootAt.exists_root (h : IsRootAt I J p f w y)
    (hf : ∀ᶠ x in 𝓝 (p y), ContMDiffAt J 𝓘(ℝ, ℂ) ∞ f x) (hfy : f (p y) = 0)
    (hfs : Surjective (mfderiv J 𝓘(ℝ, ℂ) f (p y)))
    (hg : ∀ᶠ x in 𝓝 (p y), ContMDiffAt J 𝓘(ℝ, ℂ) ∞ g x)
    (hgs : Surjective (mfderiv J 𝓘(ℝ, ℂ) g (p y))) (h0 : ∀ᶠ x in 𝓝 (p y), f x = 0 → g x = 0) :
    ∃ v : N → ℂ, ∀ᶠ z in 𝓝 y, v z ^ 2 = g (p z) ∧ ContinuousAt v z ∧
      (w z ≠ 0 → ContMDiffAt I 𝓘(ℝ, ℂ) ∞ v z) := by
  obtain ⟨α, β, h1, h2⟩ := exists_eq_mul_add_mul_conj hg hf hfs h0
  have hp := h.eventually_contMDiffAt_proj.self_of_nhds.continuousAt
  obtain ⟨hα, hβ⟩ := h1.self_of_nhds
  have h3 := norm_ne_norm (hα.mdifferentiableAt (by simp)) (hβ.mdifferentiableAt (by simp))
    (hf.self_of_nhds.mdifferentiableAt (by simp)) hfy h2 hgs
  have h4 : ∀ᶠ z in 𝓝 y, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun z => g (p z)) z := by
    filter_upwards [hp.eventually hg, h.eventually_contMDiffAt_proj] with z h4 h5 using h4.comp z h5
  have h5 : ∀ᶠ z in 𝓝 y, g (p z) = α (p z) * w z ^ 2 + β (p z) * conj (w z) ^ 2 := by
    filter_upwards [hp.eventually h2, h.eventually_sq] with z h5 h6
    rw [h5, ← h6, map_pow]
  obtain h3 | h3 := h3.lt_or_gt
  · obtain ⟨v, hv⟩ := exists_root_of_norm_lt (w := fun z => conj (w z))
      (ContinuousAt.comp hβ.continuousAt hp)
      (ContinuousAt.comp hα.continuousAt hp) h3
      (h.eventually_contMDiffAt.mono fun z hz => contMDiffAt_complex_conj hz) h4
      (h5.mono fun z hz => by rw [hz, Complex.conj_conj, add_comm]; rfl)
    exact ⟨v, hv.mono fun z hz => ⟨hz.1, hz.2.1, fun h => hz.2.2 (by simpa)⟩⟩
  · exact exists_root_of_norm_lt (ContinuousAt.comp hα.continuousAt hp)
      (ContinuousAt.comp hβ.continuousAt hp) h3 h.eventually_contMDiffAt h4 h5

/-- **A smooth square root of a second equation** and the projection are an immersion. -/
theorem IsRootAt.of_sq_eq [I.Boundaryless] (h : IsRootAt I J p f w y)
    (hf : ∀ᶠ x in 𝓝 (p y), ContMDiffAt J 𝓘(ℝ, ℂ) ∞ f x) (hfy : f (p y) = 0)
    (hfs : Surjective (mfderiv J 𝓘(ℝ, ℂ) f (p y)))
    (hg : ∀ᶠ x in 𝓝 (p y), ContMDiffAt J 𝓘(ℝ, ℂ) ∞ g x)
    (hgs : Surjective (mfderiv J 𝓘(ℝ, ℂ) g (p y))) (h0 : ∀ᶠ x in 𝓝 (p y), f x = 0 → g x = 0)
    {v : N → ℂ} (hv : ∀ᶠ z in 𝓝 y, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ v z)
    (hvg : ∀ᶠ z in 𝓝 y, v z ^ 2 = g (p z)) : IsRootAt I J p g v y where
  eventually_contMDiffAt_proj := h.eventually_contMDiffAt_proj
  eventually_contMDiffAt := hv
  eventually_sq := hvg
  eq_zero u hu hu' := by
    obtain ⟨α, β, h1, h2⟩ := exists_eq_mul_add_mul_conj hg hf hfs h0
    have hp := h.eventually_contMDiffAt_proj.self_of_nhds.continuousAt
    obtain ⟨hα, hβ⟩ := h1.self_of_nhds
    refine h.eq_zero u hu (by_contra fun hc => ?_)
    have hw0 : w y = 0 := by simpa [hfy] using h.eventually_sq.self_of_nhds
    have hv0 : v y = 0 := by simpa [h0.self_of_nhds hfy] using hvg.self_of_nhds
    obtain ⟨l, hl, h3⟩ := exists_tendsto_slope (F := ℂ) y u
    have h4 := h3 w (h.eventually_contMDiffAt.self_of_nhds.mdifferentiableAt (by simp))
    have h5 := (h3 v (hv.self_of_nhds.mdifferentiableAt (by simp))).pow 2
    have h6 {a : M → ℂ} (ha : ContMDiffAt J 𝓘(ℝ, ℂ) ∞ a (p y)) :
        Tendsto (fun t => a (p (l t))) (𝓝[≠] 0) (𝓝 (a (p y))) :=
      (ha.continuousAt.tendsto.comp hp).comp hl
    set c := mvfderiv I w y u
    have h7 : mvfderiv I v y u = 0 := hu'
    have h8 : α (p y) * c ^ 2 + β (p y) * conj c ^ 2 = 0 := by
      refine tendsto_nhds_unique (((h6 hα).mul (h4.pow 2)).add
        ((h6 hβ).mul (((Complex.continuous_conj.tendsto c).comp h4).pow 2))) ?_
      rw [h7, zero_pow two_ne_zero] at h5
      refine h5.congr' ?_
      filter_upwards [hl.eventually h.eventually_sq, hl.eventually hvg,
        hl.eventually (hp.eventually h2)] with t h9 h10 h11
      simp only [hw0, hv0, sub_zero, smul_pow, h10, h11, ← h9, Function.comp_apply, map_pow]
      simp
      ring
    refine norm_ne_norm (hα.mdifferentiableAt (by simp)) (hβ.mdifferentiableAt (by simp))
      (hf.self_of_nhds.mdifferentiableAt (by simp)) hfy h2 hgs ?_
    have h9 := congrArg norm (eq_neg_of_add_eq_zero_left h8)
    rw [norm_neg, norm_mul, norm_mul, norm_pow, norm_pow, RCLike.norm_conj] at h9
    exact mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hc)) h9

end FurtherProofs.Orbifold
