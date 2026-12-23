/-
One-parameter groups in the image of a compact group in a Banach algebra.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.MetricSpace.Sequences

/-!
# One-parameter groups of a compact group

Let `ψ` be a continuous homomorphism from a compact group to the units of a real Banach algebra.
The elements `X` with `exp (t X)` in the image for all `t` form a linear subspace
(`FurtherNotions.flowSpace`), the limits of rescaled differences with `1` are among them
(`FurtherNotions.isTangent_of_tendsto`), and one-parameter groups lift along a second homomorphism
(`FurtherNotions.exists_isTangent_prod`).
-/

open Filter Topology NormedSpace

namespace FurtherNotions

variable {G : Type*} [Group G] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- The one-parameter group of `X` lies in the image of `ψ`. -/
def IsTangent (ψ : G →* A) (X : A) : Prop := ∀ t : ℝ, ∃ g, ψ g = exp (t • X)

theorem isTangent_zero (ψ : G →* A) : IsTangent ψ 0 := fun t => ⟨1, by simp⟩

theorem IsTangent.smul {ψ : G →* A} {X : A} (h : IsTangent ψ X) (c : ℝ) : IsTangent ψ (c • X) :=
  fun t => by simpa only [smul_smul] using h (t * c)

variable [CompleteSpace A]

/-- The inverse of an element over an exponential. -/
theorem map_inv_eq_exp {ψ : G →* A} {g : G} {Y : A} (h : ψ g = exp Y) : ψ g⁻¹ = exp (-Y) := by
  let : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have e : exp Y * exp (-Y) = (1 : A) := by
    rw [← exp_add_of_commute (Commute.refl Y).neg_right, add_neg_cancel, exp_zero]
  rw [← mul_one (ψ g⁻¹), ← e, ← h, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

/-- Conjugation carries tangents to tangents. -/
theorem IsTangent.conj {ψ : G →* A} {X : A} (h : IsTangent ψ X) (g : G) :
    IsTangent ψ (ψ g * X * ψ g⁻¹) := fun t => by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  obtain ⟨a, ha⟩ := h t
  refine ⟨g * a * g⁻¹, ?_⟩
  have := exp_units_conj (ψ.toHomUnits g) (t • X)
  rw [← map_inv, MonoidHom.coe_toHomUnits, MonoidHom.coe_toHomUnits] at this
  rw [map_mul, map_mul, ha, ← this, mul_smul_comm, smul_mul_assoc]

variable [TopologicalSpace G] [CompactSpace G]

/-- A limit of rescaled differences with `1` generates a one-parameter group of the image. -/
theorem isTangent_of_tendsto {ψ : G →* A} (hψ : Continuous ψ) {g : ℕ → G} {c : ℕ → ℝ}
    (hc : Tendsto c atTop atTop) {X : A}
    (h : Tendsto (fun k => c k • (ψ (g k) - 1)) atTop (𝓝 X)) : IsTangent ψ X := by
  let : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have h0 : Tendsto (fun k => ψ (g k) - 1) atTop (𝓝 0) := by
    have := hc.inv_tendsto_atTop.smul h
    rw [zero_smul] at this
    refine this.congr' ?_
    filter_upwards [hc.eventually_gt_atTop 0] with k hk
    rw [Pi.inv_apply, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
  have hs : HasStrictFDerivAt (exp : A → A) (ContinuousLinearEquiv.refl ℝ A : A →L[ℝ] A) 0 :=
    hasStrictFDerivAt_exp_zero
  set L := hs.localInverse exp _ 0 with hL
  have hL1 : L 1 = 0 := by
    have := hs.localInverse_apply_image
    rwa [exp_zero] at this
  have hd : HasFDerivAt L (ContinuousLinearMap.id ℝ A) 1 := by
    have := hs.to_localInverse.hasFDerivAt
    rwa [exp_zero] at this
  have hr : ∀ᶠ k in atTop, exp (L (ψ (g k))) = ψ (g k) := by
    have h1 : Tendsto (fun k => ψ (g k)) atTop (𝓝 (exp (0 : A))) := by
      simpa using h0.add_const 1
    exact h1.eventually hs.eventually_right_inverse
  have hl : Tendsto (fun k => c k • L (ψ (g k))) atTop (𝓝 X) := by
    have := (hasFDerivWithinAt_univ.2 hd).lim h0 (.of_forall fun _ => Set.mem_univ _) h
    simpa [hL1] using this
  have pos : ∀ t : ℝ, 0 ≤ t → ∃ g, ψ g = exp (t • X) := fun t ht => by
    have hm : Tendsto (fun k => (⌊t * c k⌋₊ : ℝ) • L (ψ (g k))) atTop (𝓝 (t • X)) := by
      refine (((tendsto_nat_floor_mul_div_atTop ht).comp hc).smul hl).congr' ?_
      filter_upwards [hc.eventually_gt_atTop 0] with k hk
      rw [Function.comp_apply, smul_smul, div_mul_cancel₀ _ hk.ne']
    refine (isCompact_range hψ).isClosed.mem_of_tendsto
      ((exp_continuous.tendsto _).comp hm) ?_
    filter_upwards [hr] with k hk
    exact ⟨g k ^ ⌊t * c k⌋₊, by
      rw [map_pow, Function.comp_apply, Nat.cast_smul_eq_nsmul, exp_nsmul, hk]⟩
  intro t
  rcases le_total 0 t with ht | ht
  · exact pos t ht
  · obtain ⟨g, hg⟩ := pos (-t) (neg_nonneg.2 ht)
    exact ⟨g⁻¹, by rw [map_inv_eq_exp hg, neg_smul, neg_neg]⟩

omit [TopologicalSpace G] [CompactSpace G] [Group G] in
/-- The derivative of a one-parameter group at `1`, along reciprocals. -/
theorem tendsto_smul_exp_sub_one {l : Filter ℕ} {c : ℕ → ℝ} (hc : Tendsto c l atTop) (X : A) :
    Tendsto (fun k => c k • (exp ((c k)⁻¹ • X) - 1)) l (𝓝 X) := by
  have hd : HasDerivAt (fun t : ℝ => exp (t • X)) X 0 := by
    simpa using hasDerivAt_exp_smul_const X (0 : ℝ)
  simpa [Function.comp_def] using (hd.hasFDerivAt.lim_real 1).comp hc

omit [TopologicalSpace G] [CompactSpace G] [Group G] in
/-- A one-parameter group tends to `1`, along reciprocals. -/
theorem tendsto_exp_inv_smul {l : Filter ℕ} {c : ℕ → ℝ} (hc : Tendsto c l atTop) (X : A) :
    Tendsto (fun k => exp ((c k)⁻¹ • X)) l (𝓝 1) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have := (exp_continuous.tendsto ((0 : ℝ) • X)).comp (hc.inv_tendsto_atTop.smul_const X)
  simpa [Function.comp_def] using this

/-- The tangents are closed under sums. -/
theorem IsTangent.add {ψ : G →* A} (hψ : Continuous ψ) {X Y : A} (hX : IsTangent ψ X)
    (hY : IsTangent ψ Y) : IsTangent ψ (X + Y) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  choose a ha using hX
  choose b hb using hY
  refine isTangent_of_tendsto hψ (g := fun k : ℕ => a (k : ℝ)⁻¹ * b (k : ℝ)⁻¹)
    tendsto_natCast_atTop_atTop ?_
  have h0 : Tendsto (fun k : ℕ => exp ((k : ℝ)⁻¹ • Y)) atTop (𝓝 1) :=
    tendsto_exp_inv_smul tendsto_natCast_atTop_atTop Y
  refine (((tendsto_smul_exp_sub_one tendsto_natCast_atTop_atTop X).mul h0).add
    (tendsto_smul_exp_sub_one tendsto_natCast_atTop_atTop Y)).congr' ?_ |>.trans (by simp)
  refine .of_forall fun k => ?_
  simp only [map_mul, ha, hb, smul_mul_assoc, ← smul_add]
  noncomm_ring

/-- The linear subspace of the tangents. -/
def flowSpace {ψ : G →* A} (hψ : Continuous ψ) : Submodule ℝ A where
  carrier := {X | IsTangent ψ X}
  add_mem' := .add hψ
  zero_mem' := isTangent_zero ψ
  smul_mem' c _ h := h.smul c

/-- **One-parameter groups lift.**  A one-parameter group of the image of `ρ` comes from one of the
image of the pair `(φ, ρ)`. -/
theorem exists_isTangent_prod {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    [ProperSpace A] {φ : G →* A} {ρ : G →* B} (hφ : Continuous φ) (hρ : Continuous ρ) {J : B}
    (hJ : IsTangent ρ J) : ∃ X, IsTangent (φ.prod ρ) (X, J) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  let +nondep : NormedAlgebra ℚ B := .restrictScalars ℚ ℝ B
  have hψ : Continuous (φ.prod ρ) := hφ.prodMk hρ
  -- the elements over `exp (J / k)` that are closest to `1`
  have hmin : ∀ k : ℕ, ∃ g, ρ g = exp ((k : ℝ)⁻¹ • J) ∧
      ∀ g', ρ g' = exp ((k : ℝ)⁻¹ • J) → ‖φ g - 1‖ ≤ ‖φ g' - 1‖ := fun k => by
    obtain ⟨g, hg, hm⟩ := (isClosed_eq hρ (continuous_const (y := exp ((k : ℝ)⁻¹ • J)))).isCompact
      |>.exists_isMinOn (hJ _) (hφ.sub continuous_const).norm.continuousOn
    exact ⟨g, hg, fun g' hg' => hm hg'⟩
  choose g hg hm using hmin
  have hρ1 : Tendsto (fun k => ρ (g k)) atTop (𝓝 1) := by
    simpa only [hg] using tendsto_exp_inv_smul tendsto_natCast_atTop_atTop J
  have hφ1 : Tendsto (fun k => φ (g k)) atTop (𝓝 1) := by
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨_, ⟨g₀, rfl⟩, ms, hms, hlim⟩ :=
      (isCompact_range hψ).tendsto_subseq fun n => ⟨g (ns n), rfl⟩
    refine ⟨ms, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
    have h₀ : ρ g₀ = 1 := tendsto_nhds_unique ((continuous_snd.tendsto _).comp hlim)
      (hρ1.comp (hns.comp hms.tendsto_atTop))
    have h₁ : Tendsto (fun n => ‖φ (g₀⁻¹ * g (ns (ms n))) - 1‖) atTop (𝓝 0) := by
      have := ((((continuous_fst.tendsto _).comp hlim).const_mul (φ g₀⁻¹)).sub_const 1).norm
      simpa [Function.comp_def, ← map_mul] using this
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => hm _ _ ?_) h₁
    have : ρ g₀⁻¹ = 1 := by simpa [h₀] using (map_mul ρ g₀⁻¹ g₀).symm
    rw [map_mul, this, one_mul, hg]
  set r : ℕ → ℝ := fun k => ‖φ (g k) - 1‖ with hr
  have hr0 : Tendsto r atTop (𝓝 0) := by simpa [hr] using (hφ1.sub_const 1).norm
  by_cases hb : ∃ C, ∃ᶠ k : ℕ in atTop, k * r k ≤ C
  · obtain ⟨C, hC⟩ := hb
    obtain ⟨X, -, ms, hms, hX⟩ := tendsto_subseq_of_frequently_bounded
      (Metric.isBounded_closedBall (x := (0 : A)) (r := C))
      (x := fun k : ℕ => (k : ℝ) • (φ (g k) - 1)) (hC.mono fun k hk => by simpa [norm_smul] using hk)
    have hc : Tendsto (fun n => (ms n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hms.tendsto_atTop
    refine ⟨X, isTangent_of_tendsto hψ (g := g ∘ ms) hc (hX.prodMk_nhds ?_)⟩
    simpa [hg] using tendsto_smul_exp_sub_one hc J
  · exfalso
    have hrk : Tendsto (fun k : ℕ => k * r k) atTop atTop := tendsto_atTop.2 fun C => by
      have := not_exists.1 hb C
      rw [not_frequently] at this
      exact this.mono fun k hk => (not_le.1 hk).le
    have hrp : ∀ᶠ k in atTop, 0 < r k := by
      filter_upwards [hrk.eventually_gt_atTop 0] with k hk
      exact pos_of_mul_pos_right hk k.cast_nonneg
    have hri : Tendsto (fun k => (r k)⁻¹) atTop atTop :=
      (tendsto_nhdsWithin_iff.2 ⟨hr0, hrp⟩).inv_tendsto_nhdsGT_zero
    -- the directions of these elements accumulate at a tangent of the kernel
    obtain ⟨Z, -, ms, hms, hZ⟩ := tendsto_subseq_of_bounded
      (Metric.isBounded_closedBall (x := (0 : A)) (r := 1))
      (x := fun k : ℕ => (r k)⁻¹ • (φ (g k) - 1)) fun k => by
        simpa [norm_smul, hr] using inv_mul_le_one
    have hc := hri.comp hms.tendsto_atTop
    have hρr : Tendsto (fun k => (r k)⁻¹ • (ρ (g k) - 1)) atTop (𝓝 0) := by
      have := hrk.inv_tendsto_atTop.smul (tendsto_smul_exp_sub_one tendsto_natCast_atTop_atTop J)
      rw [zero_smul] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with k hk
      rw [Pi.inv_apply, smul_smul, ← hg, mul_inv, mul_right_comm,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 hk.ne'), one_mul]
    have hZ0 : IsTangent (φ.prod ρ) (Z, 0) := isTangent_of_tendsto hψ (g := g ∘ ms) hc
      (hZ.prodMk_nhds (hρr.comp hms.tendsto_atTop))
    choose h hh using fun k => hZ0 (-r k)
    have hφh : ∀ k, φ (h k) = exp ((r k)⁻¹⁻¹ • -Z) := fun k => by
      simpa using congrArg Prod.fst (hh k)
    have hρh : ∀ k, ρ (h k) = 1 := fun k => by simpa using congrArg Prod.snd (hh k)
    -- which brings them closer to `1`
    have hlim : Tendsto (fun n => (r (ms n))⁻¹ • (φ (h (ms n) * g (ms n)) - 1)) atTop (𝓝 0) := by
      have := ((tendsto_exp_inv_smul hc (-Z)).mul hZ).add (tendsto_smul_exp_sub_one hc (-Z))
      rw [one_mul, add_neg_cancel] at this
      refine this.congr fun n => ?_
      simp only [Function.comp_apply, map_mul, hφh, mul_smul_comm, ← smul_add]
      noncomm_ring
    obtain ⟨n, hn, hp⟩ := ((hlim.norm.eventually_lt_const (by simp : ‖(0 : A)‖ < 1)).and
      (hms.tendsto_atTop.eventually hrp)).exists
    have := hm (ms n) (h (ms n) * g (ms n)) (by rw [map_mul, hρh, one_mul, hg])
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hp.le, inv_mul_lt_one₀ hp] at hn
    exact hn.not_ge this

end FurtherNotions
