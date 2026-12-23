/-
The angle along the orbits on the unit circle.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.RimOrbits

/-!
# The angle along an orbit on the unit circle

The unit circle is cut at a point, and an orbit between two zeros is followed by its angle.  The
angles of its ends, measured from the cut, differ by the way of the orbit, and by a full turn more
or less if the orbit runs over the cut.

## Main definitions

* `RimField.angleFrom`: the angle of a complex number from a given one on.

## Main results

* `RimField.IsRimOrbit.exists_eq_of_mem_arc`: an orbit covers its arc;
* `RimField.IsRimOrbit.exists_angle`: the angle along an orbit and its limits.
-/

noncomputable section

open Set Filter Topology Complex
open scoped ContDiff

namespace FurtherProofs.TautFoliation.RimField

/-- The angle of a complex number, between `α` and `α + 2π`. -/
def angleFrom (α : ℝ) (z : ℂ) : ℝ :=
  α + Real.pi + arg (z * exp ((-(α + Real.pi) : ℝ) * I))

variable {α φ : ℝ} {z : ℂ}

theorem angleFrom_mem (α : ℝ) (z : ℂ) : angleFrom α z ∈ Ioc α (α + 2 * Real.pi) := by
  obtain ⟨h1, h2⟩ := arg_mem_Ioc (z * exp ((-(α + Real.pi) : ℝ) * I))
  constructor <;> rw [angleFrom] <;> linarith

theorem exp_angleFrom (hz : ‖z‖ = 1) : exp (angleFrom α z * I) = z := by
  have h1 := norm_mul_exp_arg_mul_I (z * exp ((-(α + Real.pi) : ℝ) * I))
  rw [norm_mul, hz, norm_exp_ofReal_mul_I, mul_one, ofReal_one, one_mul] at h1
  rw [angleFrom, ofReal_add, add_mul, exp_add, h1, mul_left_comm, ← exp_add, ← add_mul,
    ← ofReal_add, add_neg_cancel, ofReal_zero, zero_mul, exp_zero, mul_one]

theorem angleFrom_exp (hφ : φ ∈ Ioc α (α + 2 * Real.pi)) : angleFrom α (exp (φ * I)) = φ := by
  rw [angleFrom, ← exp_add, ← add_mul, ← ofReal_add, arg_exp_mul_I,
    (toIocMod_eq_self Real.two_pi_pos).2 ⟨by linarith [hφ.1], by linarith [hφ.2]⟩]
  ring

theorem angleFrom_lt (hz : ‖z‖ = 1) (h : z ≠ exp (α * I)) : angleFrom α z < α + 2 * Real.pi := by
  refine (angleFrom_mem α z).2.lt_of_ne fun h1 => h ?_
  rw [← exp_angleFrom hz, h1, ofReal_add, add_mul, exp_add]
  simp

theorem continuousAt_angleFrom (hz : ‖z‖ = 1) (h : z ≠ exp (α * I)) :
    ContinuousAt (angleFrom α) z := by
  have h1 := angleFrom_lt hz h
  rw [angleFrom] at h1
  refine continuousAt_const.add (ContinuousAt.comp (f := fun z => z *
    exp ((-(α + Real.pi) : ℝ) * I)) (continuousAt_arg (mem_slitPlane_iff_arg.2 ⟨fun h2 => ?_, ?_⟩))
      (by fun_prop))
  · linarith
  · exact mul_ne_zero (norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)) (exp_ne_zero _)

variable {c : ℂ → ℝ} {u : ℝ → ℂ} {w w' : ℂ}

namespace IsRimOrbit

/-- An orbit on the unit circle stays in one arc. -/
theorem mem_arc (hc : IsTurning c) (h : IsRimOrbit c u w w') (σ τ : ℝ) : u τ ∈ arc c (u σ) := by
  refine ((isPreconnected_univ.image u h.contDiff.continuous.continuousOn)
    |>.subset_connectedComponentIn ⟨σ, mem_univ σ, rfl⟩ ?_) ⟨τ, mem_univ τ, rfl⟩
  rintro _ ⟨ρ, -, rfl⟩
  exact ⟨h.norm_eq ρ, iff_of_false (h.turning_ne_zero hc ρ) (h.turning_ne_zero hc σ)⟩

/-- **An orbit covers its arc.** -/
theorem exists_eq_of_mem_arc (hc : IsTurning c) (h : IsRimOrbit c u w w') {v : ℂ} (hv : ‖v‖ = 1)
    (h0 : c v ≠ 0) {σ : ℝ} (hσ : u σ ∈ arc c v) : ∃ τ, u τ = v := by
  have hS : ∀ x ∈ arc c v, ‖x‖ = 1 ∧ c x ≠ 0 := fun x hx => by
    have h1 := connectedComponentIn_subset _ _ hx
    exact ⟨h1.1, fun h2 => h0 (h1.2.1 h2)⟩
  have hvS : v ∈ arc c v := mem_connectedComponentIn ⟨hv, Iff.rfl⟩
  -- being on one orbit
  have hshift : ∀ {u u' : ℝ → ℂ} {w w' w₁ w₁' : ℂ}, IsRimOrbit c u w w' → IsRimOrbit c u' w₁ w₁' →
      ∀ {σ τ}, u σ = u' τ → ∀ ρ, u' ρ ∈ range u := fun {u u' w w' w₁ w₁'} h h' {σ τ} he ρ => by
    refine ⟨ρ + (σ - τ), eq_of_follows hc (u := fun ρ => u (ρ + (σ - τ)))
      (fun ρ => (h.hasDerivAt _).comp_add_const ρ _) h'.hasDerivAt (σ := τ) ?_ ρ⟩
    rwa [add_sub_cancel]
  have hloc : ∀ x ∈ arc c v, ∀ᶠ y in 𝓝[arc c v] x,
      ∃ u w w', IsRimOrbit c u w w' ∧ x ∈ range u ∧ y ∈ range u := fun x hx => by
    obtain ⟨hx1, hcx⟩ := hS x hx
    have hx0 : x ≠ 0 := norm_ne_zero_iff.1 (by rw [hx1]; exact one_ne_zero)
    obtain ⟨u, w, w', h, hu0⟩ := exists_isRimOrbit hc hx1 hcx
    set f : ℝ → ℝ := fun τ => (u τ / x).im
    have hf : HasStrictDerivAt f (c x) 0 := by
      have h1 := (Complex.imCLM.hasFDerivAt (x := u 0 / x)).comp_hasDerivAt 0
        ((h.hasDerivAt 0).div_const x)
      have h2 : HasDerivAt f (c x) 0 := h1.congr_deriv (by
        rw [hu0, mul_div_assoc, div_self hx0]
        simp)
      refine h2.deriv ▸ ContDiffAt.hasStrictDerivAt (n := ∞) (ContDiff.contDiffAt ?_) (by simp)
      exact Complex.imCLM.contDiff.comp (h.contDiff.div_const x)
    have h1 : ∀ᶠ τ in 𝓝 0, 0 < (u τ / x).re :=
      (Complex.continuous_re.comp (h.contDiff.continuous.div_const x)).continuousAt.eventually
        (lt_mem_nhds (by simp [hu0, hx0]))
    have h2 : ∀ᶠ s in 𝓝 (x / x).im, s ∈ f '' {τ | 0 < (u τ / x).re} := by
      rw [show (x / x).im = f 0 by simp [f, hu0], ← hf.map_nhds_eq hcx]
      exact image_mem_map h1
    have h4 : ContinuousAt (fun y => y / x) x := continuousAt_id.div_const x
    have h5 : ∀ᶠ y in 𝓝 x, 0 < (y / x).re ∧ (y / x).im ∈ f '' {τ | 0 < (u τ / x).re} :=
      (Complex.continuous_re.continuousAt.comp h4 |>.eventually (lt_mem_nhds (by simp [hx0]))).and
        (Complex.continuous_im.continuousAt.comp h4 |>.eventually h2)
    filter_upwards [h5.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with y ⟨hy, τ, hτ, hy'⟩ hyS
    refine ⟨u, w, w', h, ⟨0, hu0⟩, τ, (div_left_inj' hx0).1 (Complex.ext ?_ hy')⟩
    have h6 : ∀ {z : ℂ}, ‖z‖ = 1 → (z / x).re * (z / x).re + (z / x).im * (z / x).im = 1 :=
      fun {z} hz => by rw [← normSq_apply, normSq_eq_norm_sq, norm_div, hz, hx1, div_one, one_pow]
    have h7 := h6 (h.norm_eq τ)
    rw [show (u τ / x).im = (y / x).im from hy'] at h7
    refine (mul_self_inj_of_nonneg (le_of_lt hτ) hy.le).1 ?_
    linarith [h6 (hS y hyS).1]
  obtain ⟨u', w₁, w₁', h', ⟨ρ, hρ⟩, ρ', hρ'⟩ := isPreconnected_connectedComponentIn.induction₂
    (fun x y => ∃ u w w', IsRimOrbit c u w w' ∧ x ∈ range u ∧ y ∈ range u) hloc
    (fun x y z _ _ _ ⟨u, w, w', h, hx, σ, hσ⟩ ⟨u', w₁, w₁', h', ⟨τ, hτ⟩, ρ, hρ⟩ =>
      ⟨u, w, w', h, hx, hρ ▸ hshift h h' (hσ.trans hτ.symm) ρ⟩)
    (fun x y _ _ ⟨u, w, w', h, hx, hy⟩ => ⟨u, w, w', h, hy, hx⟩) hσ hvS
  exact hρ' ▸ hshift h h' hρ.symm ρ'

/-- The angle along an orbit. -/
theorem exists_angle_eq (hc : IsTurning c) (h : IsRimOrbit c u w w') {τ₀ β : ℝ}
    (hβ : u τ₀ = exp (β * I)) : ∃ φ : ℝ → ℝ, φ τ₀ = β ∧ (∀ τ, HasDerivAt φ (c (u τ)) τ) ∧
      ∀ τ, u τ = exp (φ τ * I) := by
  have hcc : Continuous fun τ => c (u τ) := hc.contDiff.continuous.comp h.contDiff.continuous
  set φ : ℝ → ℝ := fun τ => β + ∫ s in τ₀..τ, c (u s)
  have hφ : ∀ τ, HasDerivAt φ (c (u τ)) τ := fun τ =>
    (intervalIntegral.integral_hasDerivAt_right (hcc.intervalIntegrable _ _)
      (hcc.stronglyMeasurableAtFilter _ _) hcc.continuousAt).const_add β
  have h0 : φ τ₀ = β := by simp [φ]
  refine ⟨φ, h0, hφ, fun τ => ?_⟩
  have hd : ∀ τ, HasDerivAt (fun τ => u τ * exp (-(φ τ * I))) 0 τ := fun τ =>
    ((h.hasDerivAt τ).mul (((hφ τ).ofReal_comp.mul_const I).neg.cexp)).congr_deriv (by
      simp only [Pi.neg_apply]
      ring)
  have h1 := is_const_of_deriv_eq_zero (fun τ => (hd τ).differentiableAt) (fun τ => (hd τ).deriv)
    τ τ₀
  simp only [h0, hβ, ← exp_add, add_neg_cancel, exp_zero] at h1
  rw [exp_neg, ← div_eq_mul_inv, div_eq_one_iff_eq (exp_ne_zero _)] at h1
  exact h1

/-- **The angles of the ends of an orbit**, measured from a cut.  If the orbit runs over the cut,
they differ by its way and a full turn. -/
theorem exists_angle (hc : IsTurning c) (h : IsRimOrbit c u w w') (h0 : c (exp (α * I)) ≠ 0) :
    ∃ (φ : ℝ → ℝ) (k k' : ℤ), (∀ τ, HasDerivAt φ (c (u τ)) τ) ∧ (∀ τ, u τ = exp (φ τ * I)) ∧
      Tendsto φ atBot (𝓝 (angleFrom α w - k * (2 * Real.pi))) ∧
      Tendsto φ atTop (𝓝 (angleFrom α w' - k' * (2 * Real.pi))) ∧
      ((∀ τ, u τ ≠ exp (α * I)) → k = k') ∧
      ((∃ τ, u τ = exp (α * I)) → k - k' = SignType.sign (c (exp (α * I)))) := by
  have hne : ∀ {z}, c z = 0 → z ≠ exp (α * I) := fun hz h1 => h0 (h1 ▸ hz)
  have hturn : ∀ x : ℝ, ∀ k : ℤ, exp ((x + k * (2 * Real.pi) : ℝ) * I) = exp (x * I) :=
    fun x k => exp_eq_exp_iff_exists_int.2 ⟨k, by push_cast; ring⟩
  -- the limits of the angle
  have hlim : ∀ {φ : ℝ → ℝ}, (∀ τ, u τ = exp (φ τ * I)) → ∀ {l : Filter ℝ} {z : ℂ}, ‖z‖ = 1 →
      c z = 0 → Tendsto u l (𝓝 z) → ∀ k : ℤ,
      (∀ᶠ τ in l, φ τ + k * (2 * Real.pi) ∈ Ioo α (α + 2 * Real.pi)) →
        Tendsto φ l (𝓝 (angleFrom α z - k * (2 * Real.pi))) :=
    fun {φ} hφ {l z} hz hcz hu k hk => by
      refine (((continuousAt_angleFrom hz (hne hcz)).tendsto.comp hu).sub_const _).congr' ?_
      filter_upwards [hk] with τ hτ
      rw [Function.comp_apply, hφ, ← hturn (φ τ) k, angleFrom_exp (Ioo_subset_Ioc_self hτ)]
      ring
  -- an angle between two values that are not taken
  have hstay : ∀ {φ : ℝ → ℝ}, (∀ τ, HasDerivAt φ (c (u τ)) τ) → ∀ {a b τ₀ : ℝ}, φ τ₀ ∈ Ioo a b →
      (∀ τ, φ τ ≠ a ∧ φ τ ≠ b) → ∀ τ, φ τ ∈ Ioo a b := fun {φ} hφ {a b τ₀} hτ₀ hab τ => by
    have h1 : OrdConnected (range φ) := (isPreconnected_range
      (continuous_iff_continuousAt.2 fun τ => (hφ τ).continuousAt)).ordConnected
    constructor
    · by_contra! h2
      obtain ⟨σ, hσ⟩ := h1.out ⟨τ, rfl⟩ ⟨τ₀, rfl⟩ ⟨h2, hτ₀.1.le⟩
      exact (hab σ).1 hσ
    · by_contra! h2
      obtain ⟨σ, hσ⟩ := h1.out ⟨τ₀, rfl⟩ ⟨τ, rfl⟩ ⟨hτ₀.2.le, h2⟩
      exact (hab σ).2 hσ
  by_cases hcut : ∃ τ, u τ = exp (α * I)
  · obtain ⟨τ₀, hτ₀⟩ := hcut
    obtain ⟨φ, hφ0, hφ, hφu⟩ := h.exists_angle_eq hc hτ₀
    have hw := exp_angleFrom (α := α) h.source_mem.1
    have hg := angleFrom_lt h.source_mem.1 (hne (eq_zero_of_mem_rimZeros h.source_mem))
    have hg' := (angleFrom_mem α w).1
    have hint := hstay hφ (a := angleFrom α w - 2 * Real.pi) (b := angleFrom α w) (τ₀ := τ₀)
      ⟨by linarith, by linarith⟩ fun τ => by
        have h1 : exp (φ τ * I) ≠ w := fun h1 => h.turning_ne_zero hc τ (by
          rw [hφu, h1, eq_zero_of_mem_rimZeros h.source_mem])
        refine ⟨fun h2 => h1 ?_, fun h2 => h1 (by rw [h2, hw])⟩
        rw [h2, ← hturn _ 1, Int.cast_one, one_mul, sub_add_cancel, hw]
    rcases h0.lt_or_gt with h1 | h1
    · have hanti : StrictAnti φ := strictAnti_of_hasDerivAt_neg hφ fun τ =>
        neg_of_mul_pos_left (h.turning_mul_pos hc τ τ₀) (hτ₀ ▸ h1.le)
      refine ⟨φ, 0, 1, hφ, hφu, hlim hφu h.source_mem.1 (eq_zero_of_mem_rimZeros h.source_mem)
        h.tendsto_atBot 0 ?_, hlim hφu h.target_mem.1 (eq_zero_of_mem_rimZeros h.target_mem)
        h.tendsto_atTop 1 ?_, fun h2 => absurd hτ₀ (h2 τ₀), fun _ => by rw [sign_neg h1]; rfl⟩
      · filter_upwards [eventually_lt_atBot τ₀] with τ hτ
        have := hanti hτ
        simp only [Int.cast_zero, zero_mul, add_zero]
        exact ⟨by linarith, by linarith [(hint τ).2]⟩
      · filter_upwards [eventually_gt_atTop τ₀] with τ hτ
        have := hanti hτ
        simp only [Int.cast_one, one_mul]
        exact ⟨by linarith [(hint τ).1], by linarith⟩
    · have hmono : StrictMono φ := strictMono_of_hasDerivAt_pos hφ fun τ =>
        pos_of_mul_pos_left (h.turning_mul_pos hc τ τ₀) (hτ₀ ▸ h1.le)
      refine ⟨φ, 1, 0, hφ, hφu, hlim hφu h.source_mem.1 (eq_zero_of_mem_rimZeros h.source_mem)
        h.tendsto_atBot 1 ?_, hlim hφu h.target_mem.1 (eq_zero_of_mem_rimZeros h.target_mem)
        h.tendsto_atTop 0 ?_, fun h2 => absurd hτ₀ (h2 τ₀), fun _ => by rw [sign_pos h1]; rfl⟩
      · filter_upwards [eventually_lt_atBot τ₀] with τ hτ
        have := hmono hτ
        simp only [Int.cast_one, one_mul]
        exact ⟨by linarith [(hint τ).1], by linarith⟩
      · filter_upwards [eventually_gt_atTop τ₀] with τ hτ
        have := hmono hτ
        simp only [Int.cast_zero, zero_mul, add_zero]
        exact ⟨by linarith, by linarith [(hint τ).2]⟩
  · push Not at hcut
    obtain ⟨φ, hφ0, hφ, hφu⟩ := h.exists_angle_eq hc (exp_angleFrom (α := α) (h.norm_eq 0)).symm
    have hint := hstay hφ (a := α) (b := α + 2 * Real.pi) (τ₀ := 0)
      (by rw [hφ0]; exact ⟨(angleFrom_mem α _).1, angleFrom_lt (h.norm_eq 0) (hcut 0)⟩) fun τ => by
        refine ⟨fun h2 => hcut τ (by rw [hφu, h2]), fun h2 => hcut τ ?_⟩
        rw [hφu, h2, ← hturn α 1, Int.cast_one, one_mul]
    have hall : ∀ l : Filter ℝ,
        ∀ᶠ τ in l, φ τ + (0 : ℤ) * (2 * Real.pi) ∈ Ioo α (α + 2 * Real.pi) := fun l =>
      .of_forall fun τ => by simpa using hint τ
    exact ⟨φ, 0, 0, hφ, hφu, hlim hφu h.source_mem.1 (eq_zero_of_mem_rimZeros h.source_mem)
      h.tendsto_atBot 0 (hall _), hlim hφu h.target_mem.1 (eq_zero_of_mem_rimZeros h.target_mem)
      h.tendsto_atTop 0 (hall _), fun _ => rfl, fun ⟨τ, hτ⟩ => absurd hτ (hcut τ)⟩

end IsRimOrbit

end FurtherProofs.TautFoliation.RimField

end
