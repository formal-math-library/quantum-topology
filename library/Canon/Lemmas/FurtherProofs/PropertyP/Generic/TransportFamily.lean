/-
Transport along families of paths: smoothness and bounds of the derivatives in the parameters.
-/
import Canon.Lemmas.InstantonFloer.Closed.HolonomyShifted
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.Transport

/-!
# Transport along families of paths

For a smooth family `b (s, y)` of imaginary quaternions the transport over the unit interval of
`s` and its first variation are smooth in the parameter `y`.  Their derivatives of order `m` are
bounded by integrals over the path of the derivatives of the family: if those of order `i` are at
most `R ^ i`, the derivatives of the transport are at most a constant times `R ^ m`.

## Main results

* `FurtherProofs.PropertyP.IsImaginaryFamily.contDiff_transport`,
  `FurtherProofs.PropertyP.IsImaginaryFamily.contDiff_transportDeriv`: smoothness.
* `FurtherProofs.PropertyP.exists_norm_iteratedFDeriv_transport_le`,
  `FurtherProofs.PropertyP.exists_norm_iteratedFDeriv_transportDeriv_le`: the estimates.
-/

open scoped ContDiff Quaternion Topology
open Set MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-! ### The first variation as a derivative -/

namespace IsImaginaryPath

variable {a b c : ℝ → ℍ[ℝ]}

theorem smul (ha : IsImaginaryPath a) (r : ℝ) : IsImaginaryPath (r • a) :=
  ⟨ha.continuous.const_smul r, fun s => by simp [ha.re]⟩

theorem transportDeriv_add (hb : IsImaginaryPath b) (ha : IsImaginaryPath a)
    (hc : IsImaginaryPath c) :
    transportDeriv b (a + c) = transportDeriv b a + transportDeriv b c := by
  have h : dressed b (a + c) = fun s => dressed b a s + dressed b c s := funext fun s => by
    simp only [dressed, Pi.add_apply, mul_add, add_mul]
  rw [transportDeriv, h, intervalIntegral.integral_add
    ((hb.dress ha).continuous.intervalIntegrable _ _)
    ((hb.dress hc).continuous.intervalIntegrable _ _), mul_add, neg_add]
  rfl

end IsImaginaryPath

theorem transportDeriv_smul (b a : ℝ → ℍ[ℝ]) (r : ℝ) :
    transportDeriv b (r • a) = r • transportDeriv b a := by
  have h : dressed b (r • a) = fun s => r • dressed b a s := funext fun s => by
    simp only [dressed, Pi.smul_apply, mul_smul_comm, smul_mul_assoc]
  rw [transportDeriv, h, intervalIntegral.integral_smul, mul_smul_comm, ← smul_neg]
  rfl

/-- **The first variation is the derivative of the transport.** -/
theorem IsImaginaryPath.hasDerivAt_transport_add_smul {a b : ℝ → ℍ[ℝ]} (hb : IsImaginaryPath b)
    (ha : IsImaginaryPath a) :
    HasDerivAt (fun r : ℝ => transport (b + r • a) 1) (transportDeriv b a) 0 := by
  refine HasDerivAt.of_isLittleO ((Asymptotics.IsBigO.of_bound (pathSize a ^ 2)
    (Eventually.of_forall fun r => ?_)).trans_isLittleO (Asymptotics.isLittleO_pow_id one_lt_two
      |>.congr_right fun r => (sub_zero r).symm))
  have h := hb.norm_transport_add_sub_le (ha.smul r)
  have h1 : pathSize (r • a) = |r| * pathSize a := by
    rw [pathSize, pathSize, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ => by
      simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
  rw [transportDeriv_smul, h1, mul_pow, mul_comm] at h
  simpa using h

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A smooth family of functions on the line with values in the imaginary quaternions. -/
structure IsImaginaryFamily (b : ℝ × Y → ℍ[ℝ]) : Prop where
  contDiff : ContDiff ℝ ∞ b
  re (z : ℝ × Y) : (b z).re = 0

/-- The integral over the unit interval of the norms of the derivatives of order `i`. -/
def familySize (i : ℕ) (b : ℝ × Y → ℍ[ℝ]) (y : Y) : ℝ :=
  ∫ s in (0 : ℝ)..1, ‖iteratedFDeriv ℝ i b (s, y)‖

theorem familySize_nonneg (i : ℕ) (b : ℝ × Y → ℍ[ℝ]) (y : Y) : 0 ≤ familySize i b y :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _

variable {a b : ℝ × Y → ℍ[ℝ]}

/-- The family read from the time `-1/2` on. -/
def shifted (b : ℝ × Y → ℍ[ℝ]) (z : ℝ × Y) : ℍ[ℝ] := b (z.1 + 1 / 2, z.2)

theorem loopIntegral_shifted (i : ℕ) (b : ℝ × Y → ℍ[ℝ]) (y : Y) :
    LinearTransport.loopIntegral (1 / 2) i (shifted b) y = familySize i b y := by
  have h : ∀ s, iteratedFDeriv ℝ i (shifted b) (s, y) = iteratedFDeriv ℝ i b (s + 1 / 2, y) :=
    fun s => by
      have h1 : shifted b = fun z => b (z + (1 / 2, 0)) := funext fun z => by
        simp [shifted, Prod.add_def]
      rw [h1, iteratedFDeriv_comp_add_right]
      simp
  simp only [LinearTransport.loopIntegral, familySize, h]
  rw [intervalIntegral.integral_comp_add_right (fun s => ‖iteratedFDeriv ℝ i b (s, y)‖)]
  norm_num

namespace IsImaginaryFamily

theorem path (hb : IsImaginaryFamily b) (y : Y) : IsImaginaryPath fun s => b (s, y) :=
  ⟨hb.contDiff.continuous.comp (by fun_prop), fun _ => hb.re _⟩

theorem shift (hb : IsImaginaryFamily b) : IsImaginaryFamily (shifted b) :=
  ⟨hb.contDiff.comp (by fun_prop), fun _ => hb.re _⟩

theorem add_smul (hb : IsImaginaryFamily b) (ha : IsImaginaryFamily a) (r : ℝ) :
    IsImaginaryFamily (b + r • a) :=
  ⟨hb.contDiff.add (contDiff_const.smul ha.contDiff), fun z => by simp [hb.re, ha.re]⟩

variable [FiniteDimensional ℝ Y]

/-- The transport as the solution with parameters. -/
theorem fromBase_eq (hb : IsImaginaryFamily b) (y : Y) :
    LinearTransport.fromBase (1 / 2) (shifted b) (1 / 2, y) =
      transport (fun s => b (s, y)) 1 := by
  have h := (hb.path y).eq_transport_mul (u := fun s => LinearTransport.fromBase (1 / 2)
    (shifted b) (s - 1 / 2, y)) (fun s => by
      have h1 := (LinearTransport.hasDerivAt_fromBase (1 / 2) hb.shift.contDiff (s - 1 / 2) y
        ).comp_sub_const s (1 / 2)
      simpa [shifted] using h1) 1
  have h0 : LinearTransport.fromBase (1 / 2) (shifted b) (0 - 1 / 2, y) = 1 := by
    rw [zero_sub]
    exact LinearTransport.fromBase_base (1 / 2) hb.shift.contDiff y
  rw [h0, mul_one] at h
  rw [← h]
  norm_num

/-- **The transport is smooth in the parameters.** -/
theorem contDiff_transport (hb : IsImaginaryFamily b) :
    ContDiff ℝ ∞ fun y => transport (fun s => b (s, y)) 1 := by
  simp only [← hb.fromBase_eq]
  exact (LinearTransport.contDiff_fromBase (1 / 2) hb.shift.contDiff).comp (by fun_prop)

/-- **The first variation is smooth in the parameters.** -/
theorem contDiff_transportDeriv (hb : IsImaginaryFamily b) (ha : IsImaginaryFamily a) :
    ContDiff ℝ ∞ fun y => transportDeriv (fun s => b (s, y)) fun s => a (s, y) := by
  have h : IsImaginaryFamily fun z : ℝ × ℝ × Y => b (z.1, z.2.2) + z.2.1 • a (z.1, z.2.2) :=
    ⟨(hb.contDiff.comp (by fun_prop)).add
      ((contDiff_snd.fst).smul (ha.contDiff.comp (by fun_prop))), fun z => by simp [hb.re, ha.re]⟩
  have h1 := LineJets.contDiff_deriv_slice h.contDiff_transport
  have h2 : ∀ y, deriv (fun r : ℝ => transport (fun s => b (s, y) + r • a (s, y)) 1) 0 =
      transportDeriv (fun s => b (s, y)) fun s => a (s, y) := fun y =>
    ((hb.path y).hasDerivAt_transport_add_smul (ha.path y)).deriv
  simp only [← h2]
  exact h1.comp (f := fun y : Y => ((0 : ℝ), y)) (by fun_prop)

end IsImaginaryFamily

/-! ### The estimates -/

variable [FiniteDimensional ℝ Y]

omit [FiniteDimensional ℝ Y] in
/-- Restriction to the parameters does not increase derivatives. -/
theorem norm_iteratedFDeriv_comp_prodMk_le {f : ℝ × Y → ℍ[ℝ]} (hf : ContDiff ℝ ∞ f) (τ : ℝ) (y : Y)
    (i : ℕ) : ‖iteratedFDeriv ℝ i (fun z => f (τ, z)) y‖ ≤ ‖iteratedFDeriv ℝ i f (τ, y)‖ := by
  have h1 : (fun z => f (τ, z)) = (fun z => f (z + (τ, 0))) ∘ ContinuousLinearMap.inr ℝ ℝ Y :=
    funext fun z => by simp
  have h3 : ContDiff ℝ i fun z : ℝ × Y => f (z + (τ, 0)) :=
    (hf.comp (contDiff_id.add contDiff_const)).of_le (mod_cast le_top)
  rw [h1, (ContinuousLinearMap.inr ℝ ℝ Y).iteratedFDeriv_comp_right h3 y le_rfl,
    iteratedFDeriv_comp_add_right]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h2 : ContinuousLinearMap.inr ℝ ℝ Y y + (τ, 0) = (τ, y) := by simp
  rw [h2]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ =>
      ContinuousLinearMap.norm_inr_le_one ℝ ℝ Y)

omit [FiniteDimensional ℝ Y] in
/-- A bound of the derivatives in scaled variables. -/
theorem norm_iteratedFDeriv_le_of_scaled {f : ℝ × Y → ℍ[ℝ]} (hf : ContDiff ℝ ∞ f) {τ : ℝ} {y : Y}
    {C R : ℝ} (hR : 0 < R) {m : ℕ}
    (h : ‖iteratedFDeriv ℝ m (fun z => f ((τ, y) + R⁻¹ • z)) 0‖ ≤ C) :
    ‖iteratedFDeriv ℝ m (fun z => f (τ, z)) y‖ ≤ C * R ^ m := by
  refine (norm_iteratedFDeriv_comp_prodMk_le hf τ y m).trans ?_
  rw [LineJets.iteratedFDeriv_comp_homothety hf, norm_smul, norm_pow, norm_inv,
    Real.norm_of_nonneg hR.le, inv_pow, inv_mul_le_iff₀ (pow_pos hR m)] at h
  exact h.trans_eq (mul_comm _ _)

/-- **The derivatives of the transport.** -/
theorem exists_norm_iteratedFDeriv_transport_le (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ (b : ℝ × Y → ℍ[ℝ]) (y : Y) (R : ℝ), IsImaginaryFamily b → 0 < R →
      (∀ i, 1 ≤ i → i ≤ m → familySize i b y + familySize (i - 1) b y ≤ R ^ i) →
        ‖iteratedFDeriv ℝ m (fun z => transport (fun s => b (s, z)) 1) y‖ ≤ C * R ^ m := by
  obtain ⟨C, hC0, hC⟩ :=
    LinearTransport.exists_norm_iteratedFDeriv_fromBase_le (Y := Y) (1 / 2) m 0 0
  refine ⟨C, hC0, fun b y R hb hR hbR => ?_⟩
  have h := hC (shifted b) 0 (1 / 2, y) R⁻¹ hb.shift.contDiff hb.shift.re contDiff_const
    (by norm_num) (by norm_num) (fun i h1 hi => ?_) (fun i hi => ?_) m le_rfl
  · simp only [iteratedDeriv_zero, zero_smul, add_zero] at h
    have h1 := norm_iteratedFDeriv_le_of_scaled
      (LinearTransport.contDiff_fromBase (1 / 2) hb.shift.contDiff) hR h
    simpa only [hb.fromBase_eq] using h1
  · rw [loopIntegral_shifted, loopIntegral_shifted, abs_of_pos (inv_pos.2 hR), inv_pow,
      inv_mul_le_iff₀ (pow_pos hR i), mul_one]
    exact hbR i h1 hi
  · simp [LinearTransport.loopIntegral]

/-- **The derivatives of the first variation.** -/
theorem exists_norm_iteratedFDeriv_transportDeriv_le (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ (b a : ℝ × Y → ℍ[ℝ]) (y : Y) (R B : ℝ), IsImaginaryFamily b →
      IsImaginaryFamily a → 0 < R → 0 < B →
      (∀ i, 1 ≤ i → i ≤ m → familySize i b y + familySize (i - 1) b y ≤ R ^ i) →
      (∀ i ≤ m, familySize i a y + familySize (i - 1) a y ≤ B * R ^ i) →
        ‖iteratedFDeriv ℝ m
          (fun z => transportDeriv (fun s => b (s, z)) fun s => a (s, z)) y‖ ≤ C * B * R ^ m := by
  obtain ⟨C, hC0, hC⟩ :=
    LinearTransport.exists_norm_iteratedFDeriv_fromBase_le (Y := Y) (1 / 2) m 1 1
  refine ⟨C, hC0, fun b a y R B hb ha hR hB hbR haR => ?_⟩
  have ha' : IsImaginaryFamily (B⁻¹ • a) :=
    ⟨contDiff_const.smul ha.contDiff, fun z => by simp [ha.re]⟩
  have hsize : ∀ i, familySize i (B⁻¹ • a) y = B⁻¹ * familySize i a y := fun i => by
    rw [familySize, familySize, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [iteratedFDeriv_const_smul_apply (ha.contDiff.contDiffAt.of_le (mod_cast le_top)), norm_smul,
      Real.norm_of_nonneg (inv_pos.2 hB).le]
  have h := hC (shifted b) (shifted (B⁻¹ • a)) (1 / 2, y) R⁻¹ hb.shift.contDiff hb.shift.re
    ha'.shift.contDiff (by norm_num) (by norm_num) (fun i h1 hi => ?_) (fun i hi => ?_) m le_rfl
  · set D : ℝ × Y → ℍ[ℝ] := fun x => iteratedDeriv 1 (fun r : ℝ =>
      LinearTransport.fromBase (1 / 2) (shifted b + r • shifted (B⁻¹ • a)) x) 0 with hD
    have hU : ContDiff ℝ ∞ fun p : (ℝ × Y) × ℝ => LinearTransport.fromBase (1 / 2) (shifted b)
        (LinearTransport.timeMap (1 / 2) p.1 p.2) :=
      (LinearTransport.contDiff_fromBase (1 / 2) hb.shift.contDiff).comp
        (LinearTransport.contDiff_timeMap (1 / 2))
    have hDc : ContDiff ℝ ∞ D := by
      have h1 : ContDiff ℝ ∞ (LinearTransport.lineCoefficient (1 / 2) (shifted b)
          (shifted (B⁻¹ • a))) :=
        ((conjugation.contDiff.comp hU).mul
          (LinearTransport.contDiff_coefficient (1 / 2) ha'.shift.contDiff)).mul hU
      have h2 : ContDiff ℝ ∞ fun x : ℝ × Y => LinearTransport.term
          (LinearTransport.lineCoefficient (1 / 2) (shifted b) (shifted (B⁻¹ • a))) 1 (x, 1) :=
        (LinearTransport.contDiff_term h1 1).comp (contDiff_id.prodMk contDiff_const)
      simp only [hD, LinearTransport.iteratedDeriv_fromBase_add_smul (1 / 2) hb.shift.contDiff
        hb.shift.re ha'.shift.contDiff, Nat.factorial_one, Nat.cast_one, one_smul]
      exact (LinearTransport.contDiff_fromBase (1 / 2) hb.shift.contDiff).mul h2
    have hDe : ∀ z, D (1 / 2, z) =
        B⁻¹ • transportDeriv (fun s => b (s, z)) fun s => a (s, z) := fun z => by
      have h1 : ∀ r : ℝ, LinearTransport.fromBase (1 / 2) (shifted b + r • shifted (B⁻¹ • a))
          (1 / 2, z) = transport ((fun s => b (s, z)) + r • fun s => (B⁻¹ • a) (s, z)) 1 :=
        fun r => (hb.add_smul ha' r).fromBase_eq z
      simp only [hD, iteratedDeriv_one, h1]
      rw [((hb.path z).hasDerivAt_transport_add_smul (ha'.path z)).deriv, ← transportDeriv_smul]
      rfl
    have h2 := norm_iteratedFDeriv_le_of_scaled hDc hR h
    simp only [hDe] at h2
    rw [iteratedFDeriv_const_smul_apply' ((hb.contDiff_transportDeriv ha).contDiffAt.of_le
      (mod_cast le_top)), norm_smul, Real.norm_of_nonneg (inv_pos.2 hB).le, inv_mul_le_iff₀ hB]
      at h2
    exact h2.trans_eq (by ring)
  · rw [loopIntegral_shifted, loopIntegral_shifted, abs_of_pos (inv_pos.2 hR), inv_pow,
      inv_mul_le_iff₀ (pow_pos hR i), mul_one]
    exact hbR i h1 hi
  · rw [loopIntegral_shifted, loopIntegral_shifted, hsize, hsize, abs_of_pos (inv_pos.2 hR),
      inv_pow, inv_mul_le_iff₀ (pow_pos hR i), mul_one, ← mul_add, inv_mul_le_iff₀ hB]
    exact haR i hi

end FurtherProofs.PropertyP
