/-
Admitted right-hand sides in affine coordinates of the half plane.
-/
import Canon.Lemmas.KnotContact.LongAxisRegular
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.EndBounds
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FrameSections

/-!
# Right-hand sides in affine coordinates

An affine change of the coordinate of the half plane is, in the strip coordinate at infinity, a
translation up to a function that decays.  So the maps that decay at infinity, and the admitted
right-hand sides for the half plane without punctures, are the same in all affine coordinates.

## Main results

* `KnotContact.IsEndBounded.comp_coordinate`: functions in another coordinate of the strip.
* `KnotContact.IsExpDecaying.comp_affine`: maps that decay at infinity.
* `KnotContact.affine_mem_discTargets`: right-hand sides in affine coordinates.
-/

open Set
open scoped ContDiff ComplexConjugate

noncomputable section

namespace KnotContact

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : ℂ → F} {φ φ' : ℂ → ℂ} {c R : ℝ}

/-- A function that is bounded with all derivatives far out is so in every coordinate of the strip
whose derivative is. -/
theorem IsEndBounded.comp_coordinate (hu : IsEndBounded 1 u) (hφ' : IsEndBounded 1 φ')
    (hs : ContDiffOn ℝ ∞ φ (stripTail 1 R))
    (hφ : ∀ w ∈ stripTail 1 R, HasDerivAt φ (φ' w) w ∧ φ w ∈ endStrip ∧ w.re - c ≤ (φ w).re) :
    IsEndBounded 1 fun w => u (φ w) := by
  obtain ⟨R₁, h₁⟩ := hu
  obtain ⟨R₂, h₂⟩ := hφ'
  obtain ⟨R₃, hR, hR₁, hR₂⟩ : ∃ R₃, R ≤ R₃ ∧ R₁ + c ≤ R₃ ∧ R₂ ≤ R₃ :=
    ⟨max R (max (R₁ + c) R₂), by simp, by simp, by simp⟩
  have hsub : stripTail 1 R₃ ⊆ stripTail 1 R := stripTail_subset hR
  have hu' := uniqueDiffOn_stripTail 1 R₃
  have hmaps : MapsTo φ (stripTail 1 R₃) (stripTail 1 R₁) := fun w hw => by
    refine ⟨(hφ w (hsub hw)).2.1, ?_⟩
    have h3 : R₃ < 1 * w.re := hw.2
    show R₁ < 1 * (φ w).re
    linarith [(hφ w (hsub hw)).2.2]
  refine ⟨R₃, fun _ => (h₁.1 ()).comp (hs.mono hsub) hmaps, fun n _ => ?_⟩
  obtain ⟨C, -, hC⟩ := h₁.exists_forall_le n le_top
  obtain ⟨D, hD1, hD⟩ := ((h₂.mono (stripTail_subset hR₂) hu' (uniqueDiffOn_stripTail _ _)).clm_comp
    (ContinuousLinearMap.mul ℝ ℂ) hu').exists_forall_le n le_top
  refine ⟨n.factorial * C * D ^ n, fun _ w hw => norm_iteratedFDerivWithin_comp_le (h₁.1 ())
    (hs.mono hsub) (by exact_mod_cast le_top) (uniqueDiffOn_stripTail _ _) hu' hmaps hw
    (fun i hi => hC i hi () _ (hmaps hw)) fun i hi hi' => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have he : EqOn (fderivWithin ℝ φ (stripTail 1 R₃))
      (fun w => ContinuousLinearMap.mul ℝ ℂ (φ' w)) (stripTail 1 R₃) := fun v hv => by
    rw [(hφ v (hsub hv)).1.complexToReal_fderiv.hasFDerivWithinAt.fderivWithin (hu' v hv)]
    ext z
    simp
  rw [← norm_iteratedFDerivWithin_fderivWithin hu' hw, iteratedFDerivWithin_congr he hw]
  exact (hD j (by omega) () w hw).trans (le_self_pow₀ hD1 (by omega))

private theorem exp_halfLog {z : ℂ} (hz : z ∈ upperHalf) (h0 : z ≠ 0) :
    Complex.exp (halfLog z) = z ∧ halfLog z ∈ endStrip := by
  have h1 : Complex.log z ∈ endStrip := by
    constructor <;> rw [Complex.log_im]
    exacts [Complex.arg_nonneg_iff.2 hz, Complex.arg_le_pi z]
  have h2 := halfLog_exp h1.1 h1.2
  rw [Complex.exp_log h0] at h2
  exact ⟨by rw [h2, Complex.exp_log h0], h2 ▸ h1⟩

/-- The functions `(a + b exp (-w))⁻¹` are bounded with all derivatives far out. -/
private theorem isEndBounded_inv {a b : ℝ} (ha : a ≠ 0)
    (hR : ∀ w ∈ stripTail 1 R, (a + b * Complex.exp (-w) : ℂ) ≠ 0) :
    IsEndBounded 1 fun w => (a + b * Complex.exp (-w) : ℂ)⁻¹ := by
  have h1 : IsExpDecaying 1 fun w => Complex.exp (-w) := by
    have h := (isExpBelow_zero_iff.1 (isExpBelow_of_bound (isExpBound_exp (-1)) neg_one_lt_zero)).2
    simpa using h
  have hΩ : IsOpen {p : ℝ × ℂ | (a + b * p.2 : ℂ) ≠ 0} :=
    isOpen_ne_fun (by fun_prop) continuous_const
  have hG : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => (a + b * p.2 : ℂ)⁻¹) {p | (a + b * p.2 : ℂ) ≠ 0} := by
    refine ContDiffOn.inv ?_ fun p hp => hp
    fun_prop
  have hs : ContDiffOn ℝ ∞ (fun w => Complex.exp (-w)) {w ∈ endStrip | 0 ≤ 1 * w.re} := by fun_prop
  have h2 := h1.comp_sub (.inl rfl) hs hΩ hG fun θ _ => by simpa using ha
  refine h2.isEndBounded_of_sub (T := fun _ => (a + b * 0)⁻¹) (.inl rfl) contDiffOn_const (R := R)
    (ContDiffOn.inv ?_ hR)
  fun_prop

private theorem affine_mem {z : ℂ} {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (b + a * z : ℂ) ∈ upperHalf ↔ z ∈ upperHalf := by
  simp [upperHalf, ha]

private theorem affine_exp (a b : ℝ) (w : ℂ) :
    (b + a * Complex.exp w : ℂ) = Complex.exp w * (a + b * Complex.exp (-w)) := by
  rw [mul_add, mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  ring

/-- Far out the points of an affine coordinate are large. -/
private theorem exists_le_norm {a : ℝ} (ha : 0 < a) (b : ℝ) : ∃ R : ℝ, ∀ w : ℂ, R < 1 * w.re →
    a / 2 ≤ ‖(a + b * Complex.exp (-w) : ℂ)‖ := by
  refine ⟨|b| * (2 / a), fun w hw => ?_⟩
  have h1 := norm_sub_le (a + b * Complex.exp (-w) : ℂ) (b * Complex.exp (-w))
  rw [add_sub_cancel_right, Complex.norm_real, Real.norm_of_nonneg ha.le, norm_mul,
    Complex.norm_real, Complex.norm_exp, Complex.neg_re, Real.norm_eq_abs, Real.exp_neg] at h1
  have h2 : |b| * (2 / a) < Real.exp w.re := by linarith [Real.add_one_le_exp w.re]
  have h3 : |b| * (Real.exp w.re)⁻¹ ≤ a / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have : a / 2 * (|b| * (2 / a)) = |b| := by field_simp
    nlinarith
  linarith

/-- **Affine coordinates.**  A map that decays at infinity does so in all affine coordinates. -/
theorem IsExpDecaying.comp_affine {f : ℂ → F} (h : IsExpDecaying 1 fun w => f (Complex.exp w))
    (hf : ContDiffOn ℝ ∞ f {z ∈ upperHalf | R ≤ ‖z‖}) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IsExpDecaying 1 fun w => f (b + a * Complex.exp w) := by
  obtain ⟨S, hS⟩ := exists_le_norm ha b
  have hne {w : ℂ} (hw : w ∈ stripTail 1 S) : (a + b * Complex.exp (-w) : ℂ) ≠ 0 :=
    norm_pos_iff.1 ((half_pos ha).trans_le (hS w hw.2))
  have hmem {w : ℂ} (hw : w ∈ stripTail 1 S) :
      (b + a * Complex.exp w : ℂ) ∈ upperHalf ∧ (b + a * Complex.exp w : ℂ) ≠ 0 :=
    ⟨(affine_mem ha b).2 (mapsTo_exp_upperHalf hw.1),
      affine_exp a b w ▸ mul_ne_zero (Complex.exp_ne_zero _) (hne hw)⟩
  set φ : ℂ → ℂ := fun w => halfLog (b + a * Complex.exp w)
  have hre {w : ℂ} (hw : w ∈ stripTail 1 S) : w.re - -Real.log (a / 2) ≤ (φ w).re := by
    rw [sub_neg_eq_add, ← Real.exp_le_exp, Real.exp_add, Real.exp_log (half_pos ha),
      ← Complex.norm_exp (φ w), (exp_halfLog (hmem hw).1 (hmem hw).2).1, affine_exp, norm_mul,
      Complex.norm_exp]
    exact mul_le_mul_of_nonneg_left (hS w hw.2) (Real.exp_pos _).le
  have hs : ContDiffOn ℝ ∞ (fun w => f (Complex.exp w)) (stripTail 1 R) :=
    hf.comp (by fun_prop) fun w hw => ⟨mapsTo_exp_upperHalf hw.1, by
      have h1 : R < 1 * w.re := hw.2
      rw [Complex.norm_exp]
      linarith [Real.add_one_le_exp w.re]⟩
  have h1 := (h.isEndBounded (.inl rfl) hs).comp_coordinate (R := S) (φ := φ)
    ((isEndBounded_inv ha.ne' fun w hw => hne hw).clm_comp (a • ContinuousLinearMap.id ℝ ℂ))
    (fun w hw => ContDiffAt.comp_contDiffWithinAt w (f := fun w => b + a * Complex.exp w)
      (LongAxisCapping.contDiffAt_halfLog (hmem hw).1 (hmem hw).2) (by fun_prop)) fun w hw =>
    ⟨by
      refine ((hasDerivAt_halfLog (hmem hw).1 (hmem hw).2).comp w
        (((Complex.hasDerivAt_exp w).const_mul (a : ℂ)).const_add (b : ℂ))).congr_deriv ?_
      rw [affine_exp, mul_inv]
      simp only [smul_apply, ContinuousLinearMap.id_apply, Complex.real_smul]
      field_simp [Complex.exp_ne_zero], (exp_halfLog (hmem hw).1 (hmem hw).2).2, hre hw⟩
  obtain ⟨δ, hδ, C, N, hC⟩ := h 0
  refine (h1.isExpDecaying (.inl rfl) (δ := δ) (M := C * Real.exp (-δ * Real.log (a / 2)))
    (N := max (S + 1) (N - Real.log (a / 2))) hδ fun w hw hN => ?_).congr (R := S) fun w hw hN => by
      rw [(exp_halfLog (hmem ⟨hw, hN⟩).1 (hmem ⟨hw, hN⟩).2).1]
  have hw' : w ∈ stripTail 1 S := ⟨hw, by
    show S < 1 * w.re
    linarith [le_of_max_le_left hN]⟩
  have h4 := hre hw'
  have h5 := hC (φ w) (exp_halfLog (hmem hw').1 (hmem hw').2).2 (by
    linarith [le_of_max_le_right hN])
  rw [norm_iteratedFDerivWithin_zero] at h5
  have h6 : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h5) (Real.exp_pos _)
  refine h5.trans ?_
  rw [mul_assoc, ← Real.exp_add]
  gcongr
  nlinarith

/-- The admitted right-hand sides for the half plane without punctures in affine coordinates. -/
theorem affine_mem_discTargets {f : ℂ → Vec} (hf : f ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) {a : ℝ}
    (ha : 0 < a) (b : ℝ) : (fun z => f (b + a * z)) ∈ discTargets (Fin.elim0 : Fin 0 → ℝ) := by
  obtain ⟨h0, hs, -, hd⟩ := hf
  rw [puncturedHalf_elim0] at h0 hs
  refine ⟨fun z hz => h0 _ fun h => hz ?_, ?_, fun i => i.elim0, ?_⟩
  · rw [puncturedHalf_elim0]
    exact (affine_mem ha b).1 h
  · rw [puncturedHalf_elim0]
    exact hs.comp (by fun_prop) fun z hz => (affine_mem ha b).2 hz
  obtain ⟨R, hR⟩ := exists_le_norm ha b
  have hne {w : ℂ} (hw : w ∈ stripTail 1 R) : (a + b * Complex.exp (-w) : ℂ) ≠ 0 :=
    norm_pos_iff.1 ((half_pos ha).trans_le (hR w hw.2))
  have hu : ContDiffOn ℝ ∞ (fun z => conj z • f z) upperHalf :=
    Complex.conjCLE.contDiff.contDiffOn.smul hs
  have h1 := IsExpDecaying.comp_affine (f := fun z => conj z • f z) hd (R := 0)
    (hu.mono fun z hz => hz.1) ha b
  refine (((isEndBounded_inv ha.ne' fun w hw => hne hw).clm_comp
    ((ContinuousLinearMap.lsmul ℝ ℂ).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ))).clm_apply (.inl rfl) h1
      (R := R) (hu.comp (by fun_prop) fun w hw =>
        (affine_mem ha b).2 (mapsTo_exp_upperHalf hw.1))).congr (R := R) fun w hw hN => ?_
  have h5 : (a + b * Complex.exp (-w) : ℂ)⁻¹ * (b + a * Complex.exp w) = Complex.exp w := by
    rw [affine_exp a b w, mul_comm, mul_assoc, mul_inv_cancel₀ (hne ⟨hw, hN⟩), mul_one]
  show conj (Complex.exp w) • f (b + a * Complex.exp w) = conj (a + b * Complex.exp (-w) : ℂ)⁻¹ •
    conj (b + a * Complex.exp w : ℂ) • f (b + a * Complex.exp w)
  rw [smul_smul, ← map_mul, h5]

end KnotContact

end
