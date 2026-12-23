/-
Symmetries that keep a disc.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.EndDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.SeenDiscs

/-!
# Symmetries that keep a disc

An affine map of the half plane together with a scaling of the covectors keeps a disc only if both
are trivial.  For otherwise their powers run to infinity, and from there only a cylinder is seen;
and a cylinder over a chord is kept by such maps only if its covectors are scaled, too.  For a
target that the scalings keep it has no energy.

## Main results

* `KnotContact.Compactness.IsEndDisc.action_le`: cylinders have no energy.
* `KnotContact.Compactness.IsEndDisc.eq_one_of_comp`: symmetries that keep a disc are trivial.
-/

open Set Filter Topology Bornology Metric MeasureTheory
open scoped ContDiff

noncomputable section

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {T : Target}
  {c : ι} {k : ℕ} {b : Fin k → ℝ} {e : Fin k → ι} {w : ℂ → Phase}

/-- Discs are smooth on the open half plane. -/
theorem IsEndDisc.contDiffAt {κ : Type*} {b : κ → ℝ} {e : κ → ι} (hw : IsEndDisc T L R V b c e w)
    {z : ℂ} (hz : 0 < z.im) : ContDiffAt ℝ ∞ w z := by
  obtain ⟨-, Z, e', -, -, hw⟩ := hw
  exact hw.contDiffOn.contDiffAt (inter_mem (hw.isOpen.mem_nhds
    fun a _ => ne_ofReal_of_im_pos hz a) (upperHalf_mem_nhds hz))

/-- A disc that is a cylinder on the open half plane has no energy for a target that the scalings
keep. -/
theorem IsEndDisc.action_le (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯)
    (hs : ∀ s : ℝ, 0 < s → (T.scale s).IsSame T) (hw : IsEndDisc T L R V b c e w)
    (hcyl : ∃ i, ∃ x₀ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ z : ℂ, 0 < z.im → w z = scaleFibre ρ₀ (V.map i (z - x₀))) :
    V.action c ≤ ∑ i, V.action (e i) := by
  obtain ⟨i, x₀, ρ₀, hρ₀, hV⟩ := hcyl
  obtain ⟨κ, hκ⟩ := h.map_mul i
  have hw' {z : ℂ} (hz : 0 < z.im) := hw.contDiffAt hz
  obtain ⟨hb, Z, e', hZ, he, hw⟩ := hw
  rw [sum_eq_sum_of_range_eq hb hZ he]
  have h0 : ∀ z : ℂ, 0 < z.im → T.density upperHalf w z = 0 := fun z hz => by
    have h1 : 0 < (z - x₀).im := by simpa using hz
    have hzZ : z ∈ {z : ℂ | ∀ a ∈ Z, z ≠ (a : ℂ)} ∩ upperHalf :=
      ⟨fun a _ => ne_ofReal_of_im_pos hz a, hz.le⟩
    have h2 : DifferentiableAt ℝ w z := (hw' hz).differentiableAt (by simp)
    have h3 : T.density upperHalf (fun ζ => w (x₀ + ζ)) (z - x₀) = 0 := by
      refine Target.density_eq_zero (κ := κ) hs (((h.isFamily.contDiffOn_weight T hT).contDiffAt
        ((isOpen_ne.preimage continuous_snd).mem_nhds ?_)).differentiableAt (by simp)) ?_
        (fun a ha => ?_) ?_ h1.le (by simpa using ne_ofReal_of_im_pos h1 0)
      · rw [add_sub_cancel]
        exact hw.mapsTo hzZ
      · rw [add_sub_cancel]
        exact hw.mapsTo hzZ
      · rw [hV _ (by simpa using mul_pos ha hz), hV _ (by simpa using hz), add_sub_cancel_left,
          add_sub_cancel_left, hκ a ha _ h1.le (by simpa using ne_ofReal_of_im_pos h1 0),
          scaleFibre_scaleFibre, scaleFibre_scaleFibre, mul_comm]
      · refine DifferentiableAt.differentiableWithinAt ?_
        exact (add_sub_cancel (x₀ : ℂ) z ▸ h2).comp _ (by fun_prop)
    rwa [Target.density, fderivWithin_upperHalf h1, fderiv_comp_add_left, add_sub_cancel,
      ← fderivWithin_upperHalf hz] at h3
  have hnull : volume {z : ℂ | z.im = 0} = 0 :=
    Measure.addHaar_submodule volume (LinearMap.ker Complex.imLm) fun h => by
      have h1 : Complex.I ∈ LinearMap.ker Complex.imLm := h ▸ Submodule.mem_top
      simp at h1
  refine sub_nonpos.1 (le_of_tendsto hw.tendsto_energy ((hw.eventually_energy_eq h hT).mono
    fun q hq => ENNReal.ofReal_eq_zero.1 (hq.2.symm.trans ?_)))
  have h1 : ∀ᵐ z ∂volume.restrict upperHalf, ENNReal.ofReal (T.density upperHalf w z) = 0 := by
    rw [ae_restrict_iff' isClosed_upperHalf.measurableSet]
    filter_upwards [compl_mem_ae_iff.2 hnull] with z hz hz'
    rw [h0 z (lt_of_le_of_ne hz' (Ne.symm hz)), ENNReal.ofReal_zero]
  exact lintegral_eq_zero_of_ae_eq_zero <|
    ae_mono (Measure.restrict_mono inter_subset_right le_rfl) h1

/-- Covectors that are not zero tell the factors of scalings apart. -/
theorem eq_of_scaleFibre_eq {x : Phase} (hx : x.2 ≠ 0) {s t : ℝ}
    (h : scaleFibre s x = scaleFibre t x) : s = t :=
  smul_left_injective ℝ hx (congrArg Prod.snd h)

/-- No affine map keeps a cylinder. -/
theorem IsSetting.eq_one_of_comp (h : IsSetting 𝒯 L R V) (i : ι) {α β : ℝ} (hα : 0 < α)
    (hV : ∀ z : ℂ, 0 < z.im → V.map i (β + α * z) = V.map i z) : α = 1 ∧ β = 0 := by
  obtain ⟨κ, hκ, hκV⟩ := h.exists_exponent i
  have hI : Complex.I ∈ upperHalf := by simp [upperHalf]
  obtain rfl : β = 0 := by
    by_contra hβ
    have hβ' : (β : ℂ) ∈ {0}ᶜ ∩ upperHalf := ⟨by simpa using hβ, by simp [upperHalf]⟩
    have h1 : Tendsto (fun t : ℝ => (β + α * (t * Complex.I) : ℂ)) (𝓝[>] 0)
        (𝓝[{0}ᶜ ∩ upperHalf] β) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using ((by fun_prop : Continuous fun t : ℝ => (β + α * (t * Complex.I) : ℂ)).tendsto
          0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        have h2 : 0 < (β + α * (t * Complex.I) : ℂ).im := by simpa using mul_pos hα ht
        exact ⟨by simpa using ne_ofReal_of_im_pos h2 0, h2.le⟩
    refine h.not_tendsto_relDist_map i (.inl tendsto_id) one_pos
      ((h.continuousOn_map i _ hβ').tendsto.comp h1) (h.map_snd_ne_zero i hβ'.2 hβ'.1) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [Function.comp_apply, hV _ (by simpa using ht), id]
    simp [relDist, scaleFibre]
  refine ⟨?_, rfl⟩
  have h1 := hV Complex.I (by simp)
  rw [Complex.ofReal_zero, zero_add, hκV α hα _ hI Complex.I_ne_zero] at h1
  have h2 := eq_of_scaleFibre_eq (h.map_snd_ne_zero i hI Complex.I_ne_zero)
    (h1.trans (by simp [scaleFibre] : V.map i Complex.I = scaleFibre 1 (V.map i Complex.I)))
  exact (Real.rpow_left_inj hα.le zero_le_one hκ).1 (h2.trans (Real.one_rpow κ).symm)

/-- **Symmetries that keep a disc are trivial.** -/
theorem IsEndDisc.eq_one_of_comp (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯)
    (hw : IsEndDisc T L R V b c e w) {α β s : ℝ} (hα : 0 < α) (hs : 0 < s)
    (hne : s = 1 ∨ (∀ s : ℝ, 0 < s → (T.scale s).IsSame T) ∧
      (k = 1 → ∑ i, V.action (e i) < V.action c))
    (hws : ∀ z : ℂ, 0 < z.im → w (β + α * z) = scaleFibre s (w z)) :
    α = 1 ∧ β = 0 ∧ s = 1 := by
  -- the places to which the powers of the symmetry carry the disc
  let y : ℕ → ℝ := fun n => β * ∑ i ∈ Finset.range n, α ^ i
  have hy : ∀ n, ∀ z : ℂ, 0 < z.im → w (y n + (α ^ n : ℝ) * z) = scaleFibre (s ^ n) (w z) := by
    intro n
    induction n with
    | zero => simp [y, scaleFibre]
    | succ n ih =>
      intro z hz
      have h1 := ih (β + α * z) (by simpa using mul_pos hα hz)
      rw [hws z hz, scaleFibre_scaleFibre, ← pow_succ] at h1
      rw [← h1]
      congr 1
      simp only [y, Finset.sum_range_succ, pow_succ]
      push_cast
      ring
  have hr : ∀ x : Phase, relDist x x = 0 := fun x => by simp [relDist]
  have hu : TendstoDisc (fun _ => {z | z ∈ upperHalf ∧ ∀ i, z ≠ b i}) (fun _ => b) (fun _ => w) b
      w :=
    ⟨fun _ => tendsto_const_nhds, fun t _ ε hε => .of_forall fun _ z _ _ => (hr _).trans_le hε.le,
      1, one_pos, fun ε hε => .of_forall fun _ i z _ _ => by
        rw [sub_add_cancel, hr]
        exact hε.le⟩
  obtain ⟨φ, hφ, h1 | ⟨i, hi, -⟩ | h1 | h1⟩ := h.exists_seen (T'' := fun _ => T) (e := e)
    (b' := b) (w' := fun _ => w) ⟨hT, hw⟩
    (fun i hi => absurd hi (notMem_empty i)) hu.tendstoStar (y := y) (σ := fun n => α ^ n)
    (ρ := fun n => (s ^ n)⁻¹) (fun n => ⟨pow_pos hα n, inv_pos.2 (pow_pos hs n)⟩) (W := w)
    (fun z hz => hw.continuousOn.2 z hz.le fun i => ne_ofReal_of_im_pos hz _) fun z hz => by
      refine tendsto_const_nhds.congr fun n => ?_
      rw [hy n z hz, scaleFibre_scaleFibre, inv_mul_cancel₀ (pow_pos hs n).ne']
      simp [scaleFibre]
  · obtain ⟨y₀, σ₀, ρ₀, hσ₀, hρ₀, hy₀, hσ, hρ, -⟩ := h1
    have h2 : ∀ a x₀ : ℝ, 0 < a → 0 < x₀ → Tendsto (fun n => a ^ φ n) atTop (𝓝 x₀) → a = 1 :=
      fun a x₀ ha hx₀ hax => by
        obtain h3 | h3 | h3 := lt_trichotomy a 1
        · exact absurd (tendsto_nhds_unique hax ((tendsto_pow_atTop_nhds_zero_of_lt_one ha.le
            h3).comp hφ.tendsto_atTop)) hx₀.ne'
        · exact h3
        · exact absurd hax (not_tendsto_nhds_of_tendsto_atTop
            ((tendsto_pow_atTop_atTop_of_one_lt h3).comp hφ.tendsto_atTop) _)
    obtain rfl := h2 α σ₀ hα hσ₀ hσ
    refine ⟨rfl, ?_, ?_⟩
    · by_contra hβ
      have h3 := hy₀.div_const β
      simp only [y, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        mul_div_cancel_left₀ _ hβ] at h3
      exact not_tendsto_nhds_of_tendsto_atTop
        (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop) _ h3
    · simp only [← inv_pow] at hρ
      exact inv_eq_one.1 (h2 s⁻¹ ρ₀ (inv_pos.2 hs) hρ₀ hρ)
  · exact absurd hi (notMem_empty i)
  · obtain rfl | ⟨hs', hlt⟩ := hne
    · obtain ⟨i, x₀, ρ₀, hρ₀, hV⟩ := h1
      obtain ⟨rfl, h2⟩ := h.eq_one_of_comp i (β := β + α * x₀ - x₀) hα fun z hz => by
        have h3 := hws (x₀ + z) (by simpa using hz)
        rw [hV _ (by simpa using mul_pos hα hz), hV _ (by simpa using hz),
          scaleFibre_scaleFibre, one_mul, add_sub_cancel_left] at h3
        have h4 := congrArg (scaleFibre ρ₀⁻¹) h3
        rw [scaleFibre_inv_scaleFibre hρ₀.ne', scaleFibre_inv_scaleFibre hρ₀.ne'] at h4
        rw [← h4]
        congr 1
        push_cast
        ring
      exact ⟨rfl, by linarith, rfl⟩
    · exact absurd (hw.action_le h hT hs' h1) (hlt ((hw.eq_one h).1 h1)).not_ge
  · exact absurd h1 (hw.eq_one h).2

end KnotContact.Compactness
