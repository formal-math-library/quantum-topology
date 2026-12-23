/-
Bounds for the gradients of holomorphic curves of bounded energy.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.AffineCoordinates
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.FiniteEnergy
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Rescaling

/-!
# Gradient bounds

If all bounded curves up to some energy on the plane and on the half plane are constant, then the
gradient of a curve of this energy on a ball of radius `r` is at most `C / r` at the centre:
otherwise the curves, in coordinates of the scale of their gradients, would have a limit that is not
constant.  It is enough to know the curves for all limits of the targets.

## Main results

* `KnotContact.Compactness.IsLimitSetting.exists_gradientSize_le_div`: the bound, for curves that
  are constant if their energy is small.
* `KnotContact.Compactness.IsSetting.exists_hasGradientBound`: the bound for small energies.
* `KnotContact.Compactness.IsLimitSetting.exists_gradientSize_le`,
  `KnotContact.Compactness.IsSetting.exists_gradientSize_le`: the bound for energies less than all
  actions, and for all energies off the boundary.
-/

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff ENNReal

noncomputable section

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 𝒯₀ : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {S : Set ℂ}

/-- **Gradient bounds from constant curves.**  If for all limits of the targets bounded curves on
the plane and on `S` are constant when their energy is at most every `E m`, then for some `m` and
large `n` the gradient of a curve for `T n` whose energy on a ball is at most `E m` is bounded at
the centre, relative to the radius. -/
theorem IsLimitSetting.exists_gradientSize_le_div {T : ℕ → Target}
    (h : IsLimitSetting 𝒯 𝒯₀ L R V T) (hS : S = univ ∨ S = upperHalf) {E : ℕ → ℝ≥0∞}
    (hE : Antitone E) (hc : ∀ T' ∈ 𝒯₀, ∀ S', S' = univ ∨ S' = S → ∀ w,
      IsBoundedCurve T' L R S' univ w → (∀ m, T'.energy S' univ w ≤ E m) →
        ∃ y, ∀ ζ ∈ S', w ζ = y) :
    ∃ (C : ℝ) (m : ℕ), ∀ᶠ n in atTop, ∀ (u : ℂ → Phase) (z : ℂ) (r : ℝ), z ∈ S → 0 < r →
      IsBoundedCurve (T n) L R S (ball z r) u → (T n).energy S (ball z r) u ≤ E m →
        gradientSize S u z ≤ C / r := by
  by_contra! H
  obtain ⟨ψ, hψ, H⟩ := extraction_forall_of_frequently fun n : ℕ => H n n
  choose u z r hz hr hu hEu hg using H
  obtain ⟨S', T', w, φ, σ, hS', hT', hφ, hσ, hlim, hw, ⟨ζ, hζ, h1⟩, hEw⟩ :=
    h.isFamily.exists_rescaled_energy h.isSetting.isLagrangianCone hS (fun n => h.mem (ψ n)) hz hr
      hu (tendsto_atTop_mono (fun n => ((div_lt_iff₀' (hr n)).1 (hg n)).le)
        tendsto_natCast_atTop_atTop)
  obtain ⟨y, hy⟩ := hc T' ((h.comp hψ).mem_limit φ σ T' hφ hσ hT' hlim) S' hS' w hw fun m =>
    hEw _ <| (eventually_ge_atTop m).mono fun n hn => (hEu n).trans (hE hn)
  have h2 : fderivWithin ℝ w S' ζ = 0 := by
    rw [fderivWithin_congr hy (hy ζ hζ), fderivWithin_const_apply]
  simp [gradientSize, h2] at h1

/-- A bounded curve without energy is constant. -/
theorem IsSetting.exists_eq_of_energy_eq_zero (h : IsSetting 𝒯 L R V)
    (hS : S = univ ∨ S = upperHalf) {T : Target} (hT : T ∈ 𝒯) {w : ℂ → Phase}
    (hw : IsBoundedCurve T L R S univ w) (hE : T.energy S univ w = 0) :
    ∃ y, ∀ z ∈ S, w z = y := by
  obtain ⟨hcl, hconv, hSu⟩ := isClosed_convex_uniqueDiffOn hS
  have hS' : S ⊆ closure (interior S) := by
    rcases hS with rfl | rfl
    exacts [by simp, upperHalf_subset_closure]
  refine h.exists_eq T hT S hS w hw fun z hz => h.isFamily.density_eq_zero hT
    (T := fun _ => T) ⟨tendstoSmoothlyOn_const _ _ _, tendstoSmoothlyOn_const _ _ _⟩ hw.toIsCurve
      hSu hS' hcl.measurableSet (tendstoSmoothlyOn_const _ _ _) (fun z _ => ⟨1, one_pos, ?_⟩) z
        ⟨mem_univ z, hz⟩
  have h1 : T.energy S (ball z 1) w = 0 := by
    rw [← nonpos_iff_eq_zero, ← hE]
    exact lintegral_mono_set (inter_subset_inter_left S (subset_univ _))
  simp [h1]

/-- Bounded curves of small energy have bounded gradients. -/
theorem IsSetting.exists_hasGradientBound (h : IsSetting 𝒯 L R V) :
    ∃ e > 0, ∃ C, HasGradientBound 𝒯 L R e C := by
  have hE : Antitone fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun m n hmn =>
    ENNReal.ofReal_le_ofReal (by gcongr)
  by_contra! H
  simp only [HasGradientBound, not_forall, not_le] at H
  choose T hT u z r hz hr hu hEu hg using fun n : ℕ => H (1 / ((n : ℝ) + 1)) (by positivity) n
  obtain ⟨C, m, hC⟩ := (h.isLimitSetting hT).exists_gradientSize_le_div (Or.inr rfl) hE
    fun T hT S' hS' w hw hE => h.exists_eq_of_energy_eq_zero hS' hT hw (nonpos_iff_eq_zero.1
      (ge_of_tendsto' (by
        simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp
          tendsto_one_div_add_atTop_nhds_zero_nat) hE))
  obtain ⟨n, ⟨hC, hn⟩, hCn⟩ := ((hC.and (eventually_ge_atTop m)).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop C)).exists
  exact (hg n).not_ge ((hC (u n) (z n) (r n) (hz n) (hr n) (hu n) ((hEu n).trans (hE hn))).trans
    (div_le_div_of_nonneg_right hCn (hr n).le))

/-- **Gradient bounds.**  There is one constant `C` such that for large `n` the gradient of a
bounded curve for `T n` at `z` is at most `C / r`, if the ball of radius `r` about `z` carries
energy at most `ℓ`, less than all actions of cylinders, or if it lies in the open half plane and
carries energy at most `E`. -/
theorem IsLimitSetting.exists_gradientSize_le {T : ℕ → Target} (h : IsLimitSetting 𝒯 𝒯₀ L R V T)
    {ℓ E : ℝ} (hℓ : ∀ i, ℓ < |V.action i|) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ (u : ℂ → Phase) (z : ℂ) (r : ℝ), z ∈ upperHalf → 0 < r →
      IsBoundedCurve (T n) L R upperHalf (ball z r) u →
      ((T n).energy upperHalf (ball z r) u ≤ ENNReal.ofReal ℓ ∨
        r ≤ z.im ∧ (T n).energy upperHalf (ball z r) u ≤ ENNReal.ofReal E) →
      gradientSize upperHalf u z ≤ C / r := by
  obtain ⟨e, he, C, hC⟩ := h.isSetting.exists_hasGradientBound
  obtain ⟨C₁, -, h1⟩ := h.exists_gradientSize_le_div (Or.inr rfl) (E := fun _ => ENNReal.ofReal ℓ)
    antitone_const fun T hT S' hS' w hw hE => by
      rcases hS' with rfl | rfl
      · obtain ⟨y, hy⟩ := h.isSetting.exists_eq_of_energy_ne_top he hC hT hw
          ((hE 0).trans_lt ENNReal.ofReal_lt_top).ne
        exact ⟨y, fun z _ => hy z⟩
      · exact h.isSetting.exists_eq_of_energy_le he hC hℓ hT hw (hE 0)
  obtain ⟨C₂, -, h2⟩ := h.exists_gradientSize_le_div (Or.inl rfl) (E := fun _ => ENNReal.ofReal E)
    antitone_const fun T hT S' hS' w hw hE => by
      obtain rfl := hS'.elim id id
      obtain ⟨y, hy⟩ := h.isSetting.exists_eq_of_energy_ne_top he hC hT hw
        ((hE 0).trans_lt ENNReal.ofReal_lt_top).ne
      exact ⟨y, fun z _ => hy z⟩
  refine ⟨max C₁ C₂, (h1.and h2).mono fun n ⟨h1, h2⟩ u z r hz hr hu hE => ?_⟩
  rcases hE with hE | ⟨hrz, hE⟩
  · exact (h1 u z r hz hr hu hE).trans (by gcongr; exact le_max_left _ _)
  · have hpos : ∀ y ∈ ball z r, 0 < y.im := fun y hy => by
      have h3 := (Complex.abs_im_le_norm (y - z)).trans_lt (mem_ball_iff_norm.1 hy)
      rw [Complex.sub_im, abs_lt] at h3
      linarith [h3.1]
    have h4 : ball z r ∩ upperHalf = ball z r ∩ univ := by
      rw [inter_univ, inter_eq_left]
      exact fun y hy => (hpos y hy).le
    have h5 (y : ℂ) (hy : y ∈ ball z r) :
        fderivWithin ℝ u upperHalf y = fderivWithin ℝ u univ y := by
      rw [fderivWithin_upperHalf (hpos y hy), fderivWithin_univ]
    have h6 : (T n).energy upperHalf (ball z r) u = (T n).energy univ (ball z r) u := by
      rw [Target.energy, h4]
      refine setLIntegral_congr_fun (isOpen_ball.measurableSet.inter .univ) fun y hy => ?_
      simp only [Target.density, h5 y hy.1]
    have h7 := h2 u z r (mem_univ z) hr ⟨(isCurve_upperHalf_iff hpos).1 hu.toIsCurve,
      h4 ▸ hu.norm_le⟩ (h6 ▸ hE)
    rw [gradientSize, ← h5 z (mem_ball_self hr)] at h7
    exact h7.trans (by gcongr; exact le_max_right _ _)

/-- **Gradient bounds** for one constant and all targets of a setting. -/
theorem IsSetting.exists_gradientSize_le (h : IsSetting 𝒯 L R V) {ℓ E : ℝ}
    (hℓ : ∀ i, ℓ < |V.action i|) :
    ∃ C : ℝ, ∀ T ∈ 𝒯, ∀ (u : ℂ → Phase) (z : ℂ) (r : ℝ), z ∈ upperHalf → 0 < r →
      IsBoundedCurve T L R upperHalf (ball z r) u →
      (T.energy upperHalf (ball z r) u ≤ ENNReal.ofReal ℓ ∨
        r ≤ z.im ∧ T.energy upperHalf (ball z r) u ≤ ENNReal.ofReal E) →
      gradientSize upperHalf u z ≤ C / r := by
  by_contra! H
  choose T hT u z r hz hr hu hE hg using fun n : ℕ => H n
  obtain ⟨C, hC⟩ := (h.isLimitSetting hT).exists_gradientSize_le (E := E) hℓ
  obtain ⟨n, hC, hn⟩ := (hC.and (tendsto_natCast_atTop_atTop.eventually_ge_atTop C)).exists
  exact (hg n).not_ge ((hC (u n) (z n) (r n) (hz n) (hr n) (hu n) (hE n)).trans
    (div_le_div_of_nonneg_right hn (hr n).le))

end KnotContact.Compactness
