/-
The variations at the punctures of a disc, and the radial field at infinity, solve the linearised
equation up to functions that vanish near the ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Gauged
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Spaces
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Velocities

/-!
# Images of cut-off velocities

The linearised equation of a disc has added unknowns, which are velocities cut off near the
punctures.  Their images vanish near all ends, so they are admitted right-hand sides.  For the same
reason the radial field, cut off near infinity, shows that the radial vector is the limit of a
section that solves the equation there.

## Main results

* `KnotContact.mem_discTargets_of_eq_zero`: functions that vanish near the ends.
* `KnotContact.IsDisc.exists_image_eq_zero`, `KnotContact.IsDisc.image_mem_discTargets`: the images
  of the added unknowns.
* `KnotContact.IsDisc.hasRadial`: the radial field.
-/

open Set Filter Topology
open scoped ContDiff
open Bornology (cobounded)

noncomputable section

namespace KnotContact

variable {k : ℕ} {x : Fin k → ℝ}

/-- What holds near a point holds at the end of the strip there. -/
theorem exists_forall_exp {p : ℂ → Prop} {a : ℂ} (h : ∀ᶠ z in 𝓝 a, p z) :
    ∃ R : ℝ, ∀ w : ℂ, R < -1 * w.re → p (a + Complex.exp w) := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨-Real.log r, fun w hR => h ?_⟩
  rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
  exact (Real.lt_log_iff_exp_lt hr).1 (by linarith)

/-- What holds near infinity holds at the end of the strip there. -/
theorem exists_forall_exp_top {p : ℂ → Prop} (h : ∀ᶠ z in cobounded ℂ, p z) :
    ∃ R : ℝ, ∀ w : ℂ, R < 1 * w.re → p (Complex.exp w) := by
  obtain ⟨R, -, h⟩ := hasBasis_cobounded_norm.eventually_iff.1 h
  refine ⟨Real.log (max R 1), fun w hR => h ?_⟩
  rw [mem_ofPred_eq, Complex.norm_exp]
  exact (le_max_left _ _).trans ((Real.log_lt_iff_lt_exp (x := max R 1)
    (lt_max_of_lt_right one_pos)).1 (by linarith)).le

/-- A smooth function that vanishes near the ends is an admitted right-hand side. -/
theorem mem_discTargets_of_eq_zero {f : ℂ → Vec} (h0 : ∀ z ∉ puncturedHalf x, f z = 0)
    (hf : ContDiffOn ℝ ∞ f (puncturedHalf x))
    (h1 : ∀ i, ∀ᶠ z in 𝓝 (x i : ℂ), z ∈ puncturedHalf x → f z = 0)
    (h2 : ∀ᶠ z in cobounded ℂ, z ∈ puncturedHalf x → f z = 0) : f ∈ discTargets x := by
  have h {z : ℂ} (hz : z ∈ puncturedHalf x → f z = 0) : f z = 0 := by
    by_cases hzx : z ∈ puncturedHalf x
    exacts [hz hzx, h0 z hzx]
  refine ⟨h0, hf, fun i => ?_, ?_⟩
  · obtain ⟨R, hR⟩ := exists_forall_exp (h1 i)
    exact (isExpDecaying_zero _).congr fun w _ hw => by rw [h (hR w hw), smul_zero]
  · obtain ⟨R, hR⟩ := exists_forall_exp_top h2
    exact (isExpDecaying_zero _).congr fun w _ hw => by rw [h (hR w hw), smul_zero]

section Operator

variable {B : ℂ → Vec →L[ℝ] Vec} {ξ η : ℂ → Vec}

theorem contDiffOn_dbarOperator (hB : ContDiffOn ℝ ∞ B (puncturedHalf x))
    (hξ : ContDiffOn ℝ ∞ ξ (puncturedHalf x)) :
    ContDiffOn ℝ ∞ (dbarOperator x B ξ) (puncturedHalf x) := by
  have h := contDiffOn_fderivWithin hξ
  exact (((h.clm_apply (contDiffOn_const (c := (1 : ℂ)))).add ((h.clm_apply
    (contDiffOn_const (c := Complex.I))).const_smul Complex.I)).add (hB.clm_apply hξ)).congr
      fun z hz => if_pos hz

/-- The operator is local. -/
theorem dbarOperator_congr {z : ℂ} (h : ξ =ᶠ[𝓝 z] η) :
    dbarOperator x B ξ z = dbarOperator x B η z := by
  have h' : ξ =ᶠ[𝓝[upperHalf] z] η := mem_nhdsWithin_of_mem_nhds h
  rw [dbarOperator, dbarOperator, h.eq_of_nhds, h'.fderivWithin_eq h.eq_of_nhds]

end Operator

namespace FramedTarget

theorem cutoffRadius_pos (hx : Function.Injective x) : 0 < cutoffRadius x := by
  have hfin : (insert (1 : ℝ) {r | ∃ i j, i ≠ j ∧ r = |x i - x j|}).Finite :=
    .insert _ ((finite_range fun q : Fin k × Fin k => |x q.1 - x q.2|).subset
      fun r ⟨i, j, _, e⟩ => ⟨(i, j), e.symm⟩)
  refine div_pos ?_ (by norm_num)
  rcases (insert_nonempty _ _).csInf_mem hfin with h | ⟨i, j, hij, h⟩
  · rw [h]
    exact one_pos
  · rw [h]
    exact abs_pos.2 (sub_ne_zero.2 (hx.ne hij))

theorem cutoffRadius_le {i j : Fin k} (hij : i ≠ j) : 5 * cutoffRadius x ≤ |x i - x j| := by
  rw [cutoffRadius, mul_div_cancel₀ _ (by norm_num : (5 : ℝ) ≠ 0)]
  exact csInf_le ⟨0, by
    rintro r (rfl | ⟨i, j, -, rfl⟩)
    exacts [zero_le_one, abs_nonneg _]⟩ (.inr ⟨i, j, hij, rfl⟩)

end FramedTarget

section Disc

variable {T : FramedTarget} {u : ℂ → Phase} {L : Set Phase} {top : ℂ → Phase}
  {ends : Fin k → ℂ → Phase} {r : Vec}

/-- A smooth velocity is smooth in the complex frame. -/
theorem FramedTarget.IsComplex.contDiffOn_field (hT : T.IsComplex)
    (hu : ContDiffOn ℝ ∞ u (puncturedHalf x)) (h0 : ∀ z ∈ puncturedHalf x, (u z).2 ≠ 0)
    {V : ℂ → Phase} (hV : ContDiffOn ℝ ∞ V (puncturedHalf x)) :
    ContDiffOn ℝ ∞ (T.field x u V) (puncturedHalf x) :=
  ((hT.contDiffOn_inverse hu h0).clm_apply hV).congr fun _ hz => if_pos hz

namespace IsDisc

variable (hu : IsDisc L T.acs x u top ends) (hT : T.IsComplex)

include hu hT

theorem contDiffOn_radialField : ContDiffOn ℝ ∞ (T.radialField x u) (puncturedHalf x) :=
  hT.contDiffOn_field hu.contDiffOn hu.fibre_ne_zero (contDiffOn_const.prodMk hu.contDiffOn.snd)

theorem contDiffOn_translationField :
    ContDiffOn ℝ ∞ (T.translationField x u) (puncturedHalf x) :=
  hT.contDiffOn_field hu.contDiffOn hu.fibre_ne_zero
    ((contDiffOn_fderivWithin hu.contDiffOn).clm_apply contDiffOn_const)

theorem contDiffOn_endVariation (j : Fin (k * 2)) :
    ContDiffOn ℝ ∞ (T.endVariation x u j) (puncturedHalf x) := by
  refine ContDiffOn.smul (Real.smoothTransition.contDiff.comp_contDiffOn (contDiffOn_const.sub
    (((contDiffOn_id.sub contDiffOn_const).norm ℝ fun z hz =>
      sub_ne_zero.2 (hz.2 _)).div_const _))) ?_
  split_ifs
  · exact hu.contDiffOn_radialField hT
  · exact hu.contDiffOn_translationField hT

/-- **The images of the added unknowns** vanish near the ends, if near the finite punctures the
structure does not see the scale of covectors. -/
theorem exists_image_eq_zero (h : ∀ i, ∀ᶠ z in 𝓝 (x i : ℂ), z ∈ puncturedHalf x →
      ∀ᶠ c : ℝ in 𝓝 1, ∀ v, T.acs (scaleFibre c (u z)) (scaleFibre c v) =
        scaleFibre c (T.acs (u z) v)) :
    ∃ η > 0, ∀ (j : Fin (k * 2)) (z : ℂ), (1 ≤ η * ‖z‖ ∨ ∃ i, ‖z - x i‖ ≤ η) →
      (T.problem x u r).image j z = 0 := by
  have hr := FramedTarget.cutoffRadius_pos hu.strictMono.injective
  set ρ := FramedTarget.cutoffRadius x
  have h1 : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ i, (∀ z : ℂ, ‖z - x i‖ ≤ η → z ∈ puncturedHalf x →
      ∀ᶠ c : ℝ in 𝓝 1, ∀ v, T.acs (scaleFibre c (u z)) (scaleFibre c v) =
        scaleFibre c (T.acs (u z) v)) ∧ η * (|x i| + 2 * ρ) < 1 := eventually_all.2 fun i => by
    obtain ⟨ε, hε, hi⟩ := Metric.eventually_nhds_iff.1 (h i)
    have h2 : Tendsto (fun η : ℝ => η * (|x i| + 2 * ρ)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (zero_mul _))
    filter_upwards [Ioo_mem_nhdsGT hε, h2.eventually (eventually_lt_nhds one_pos)] with η hη hη'
    exact ⟨fun z hz => hi (by rw [dist_eq_norm]; exact hz.trans_lt hη.2), hη'⟩
  obtain ⟨η, h1, hη⟩ := (h1.and (Ioo_mem_nhdsGT hr)).exists
  refine ⟨η, hη.1, fun j z hz => ?_⟩
  set V : ℂ → Vec := if (j.modNat : ℕ) = 0 then T.radialField x u else T.translationField x u
  have hV : ∀ z, T.endVariation x u j z =
      Real.smoothTransition (2 - ‖z - x j.divNat‖ / ρ) • V z := fun z => by
    simp only [FramedTarget.endVariation, V]
    split_ifs <;> rfl
  have hn (i : Fin k) : Tendsto (fun w : ℂ => ‖w - x i‖) (𝓝 z) (𝓝 ‖z - x i‖) :=
    Continuous.tendsto (by fun_prop) z
  have h0 (hz : 2 * ρ < ‖z - x j.divNat‖) : (T.problem x u r).image j z = 0 := by
    refine (dbarOperator_congr (η := 0) ?_).trans (by simp [dbarOperator])
    filter_upwards [(hn _).eventually (eventually_gt_nhds hz)] with w hw
    rw [hV, Real.smoothTransition.zero_of_nonpos, zero_smul, Pi.zero_apply]
    rw [sub_nonpos, le_div_iff₀ hr]
    exact hw.le
  rcases hz with hz | ⟨i, hz⟩
  · have h2 := norm_sub_norm_le z (x j.divNat : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at h2
    have h3 := lt_of_mul_lt_mul_left ((h1 j.divNat).2.trans_le hz) hη.1.le
    exact h0 (by linarith)
  by_cases hi : j.divNat = i
  · by_cases hzx : z ∈ puncturedHalf x
    · refine (dbarOperator_congr (η := V) ?_).trans ?_
      · filter_upwards [(hn i).eventually (eventually_lt_nhds (hz.trans_lt hη.2))] with w hw
        rw [hV, hi, Real.smoothTransition.one_of_one_le, one_smul]
        have := (div_le_one hr).2 hw.le
        linarith
      · simp only [V]
        split_ifs
        · exact hu.dbarOperator_radialField hT hzx ((h1 i).1 z hz hzx)
        · exact hu.dbarOperator_velocity hT hzx (hasDerivAt_const z (1 : ℂ))
    · exact if_neg hzx
  · refine h0 ?_
    have h2 := FramedTarget.cutoffRadius_le (x := x) hi
    have h3 : |x j.divNat - x i| ≤ ‖z - x j.divNat‖ + ‖z - x i‖ := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      push_cast
      rw [norm_sub_rev z]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    linarith [hη.2]

/-- The images of the added unknowns are admitted right-hand sides. -/
theorem image_mem_discTargets (h : ∀ i, ∀ᶠ z in 𝓝 (x i : ℂ), z ∈ puncturedHalf x →
      ∀ᶠ c : ℝ in 𝓝 1, ∀ v, T.acs (scaleFibre c (u z)) (scaleFibre c v) =
        scaleFibre c (T.acs (u z) v)) (j : Fin (k * 2)) :
    (T.problem x u r).image j ∈ discTargets x := by
  obtain ⟨η, hη, h0⟩ := hu.exists_image_eq_zero hT (r := r) h
  refine mem_discTargets_of_eq_zero (fun z hz => if_neg hz) (contDiffOn_dbarOperator
    (hT.contDiffOn_potential hu.contDiffOn hu.fibre_ne_zero) (hu.contDiffOn_endVariation hT j))
    (fun i => ?_) (hasBasis_cobounded_norm.eventually_iff.2 ⟨η⁻¹, trivial, fun z hz _ => ?_⟩)
  · filter_upwards [Metric.ball_mem_nhds (x i : ℂ) hη] with z hz _
    exact h0 j z (.inr ⟨i, (mem_ball_iff_norm.1 hz).le⟩)
  · exact h0 j z (.inl ((inv_le_iff_one_le_mul₀' hη).1 hz))

/-- **The radial vector** is the limit of the radial field, cut off near infinity, if there the
structure does not see the scale of covectors. -/
theorem hasRadial (h : ∀ᶠ z in cobounded ℂ, z ∈ puncturedHalf x →
      ∀ᶠ c : ℝ in 𝓝 1, ∀ v, T.acs (scaleFibre c (u z)) (scaleFibre c v) =
        scaleFibre c (T.acs (u z) v))
    (hb : ∀ s : ℝ, (∀ i, s ≠ x i) → ((0 : Space), (u s).2) ∈ range (T.boundary (u s)))
    (hr0 : r ≠ 0) (hr : IsExpDecaying 1 fun w => T.radialField x u (Complex.exp w) - r) :
    (T.problem x u r).HasRadial := by
  obtain ⟨R, hR0, hR⟩ : ∃ R > 0, ∀ i, |x i| < R := by
    obtain ⟨M, hM⟩ := (finite_range fun i => |x i|).bddAbove
    exact ⟨max M 0 + 1, by positivity, fun i =>
      ((hM ⟨i, rfl⟩).trans (le_max_left _ _)).trans_lt (lt_add_one _)⟩
  set χ : ℂ → ℝ := fun z => Real.smoothTransition (‖z‖ ^ 2 / R ^ 2 - 1)
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).div_const _).sub contDiff_const)
  have hχ0 : ∀ z, ‖z‖ ≤ R → χ z = 0 := fun z hz => Real.smoothTransition.zero_of_nonpos (by
    rw [sub_nonpos, div_le_one (by positivity)]
    gcongr)
  have hχ1 : ∀ z, 2 * R ≤ ‖z‖ → χ z = 1 := fun z hz => Real.smoothTransition.one_of_one_le (by
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    nlinarith)
  set η : ℂ → Vec := fun z => χ z • T.radialField x u z
  have hη : ContDiffOn ℝ ∞ η (puncturedHalf x) :=
    hχ.contDiffOn.smul (hu.contDiffOn_radialField hT)
  have hx : ∀ i, ∀ᶠ z : ℂ in 𝓝 (x i : ℂ), η =ᶠ[𝓝 z] 0 := fun i => by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖(x i : ℂ)‖ < R by simpa using hR i)] with z hz
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
    rw [show η w = χ w • _ from rfl, hχ0 w (le_of_lt hw), zero_smul, Pi.zero_apply]
  have htop : ∀ᶠ z : ℂ in cobounded ℂ, η =ᶠ[𝓝 z] T.radialField x u := by
    refine hasBasis_cobounded_norm.eventually_iff.2 ⟨2 * R + 1, trivial, fun z hz => ?_⟩
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
      ((lt_add_one (2 * R)).trans_le hz)] with w hw
    rw [show η w = χ w • _ from rfl, hχ1 w (le_of_lt hw), one_smul]
  have hηr : IsExpDecaying 1 fun w => η (Complex.exp w) - r := by
    obtain ⟨N, hN⟩ := exists_forall_exp_top htop
    exact hr.congr fun w _ hw => by rw [(hN w hw).eq_of_nhds]
  refine ⟨hr0, η, ⟨fun z hz => ?_, hη, fun s hs => ?_, fun i => ?_, 1, ?_⟩,
    mem_discTargets_of_eq_zero (fun z hz => if_neg hz) (contDiffOn_dbarOperator
      (hT.contDiffOn_potential hu.contDiffOn hu.fibre_ne_zero) hη) (fun i => ?_) ?_, hηr⟩
  · exact (congrArg (χ z • ·) (if_neg hz)).trans (smul_zero _)
  · obtain ⟨e, he⟩ := hb s hs
    refine ⟨χ s • e, ?_⟩
    have hs' : (s : ℂ) ∈ puncturedHalf x := ⟨by simp, fun i h => hs i (Complex.ofReal_injective h)⟩
    rw [map_smul]
    refine congrArg (χ s • ·) (Eq.trans ?_ (if_pos hs').symm)
    exact congrArg (T.frame (u s)).inverse he
  · obtain ⟨N, hN⟩ := exists_forall_exp (hx i)
    exact (isExpDecaying_zero _).congr fun w _ hw => (hN w hw).eq_of_nhds
  · simp only [one_smul]
    exact hηr
  · filter_upwards [hx i] with z hz _
    exact (dbarOperator_congr hz).trans (by simp [dbarOperator])
  · filter_upwards [htop, h] with z hz hz' hzx
    exact (dbarOperator_congr hz).trans (hu.dbarOperator_radialField hT hzx (hz' hzx))

end IsDisc

end Disc

end KnotContact

end
