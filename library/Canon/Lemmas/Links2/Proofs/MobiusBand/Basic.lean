import Canon.Other.Proofs.Lemmas.Manifold.MobiusBand
import Canon.Published2.OpenMobiusBand
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# The two open Möbius bands

The band as the image of the plane in `ℂ × ℂ` is homeomorphic to the strip `[0, 1] × ℝ` with its
edges glued by a half turn, and the covering of the first restricts to the quotient map of the
second.  The deck transformations of the plane are the powers of the glide reflection.
-/

noncomputable section

open Complex Topology
open Canon.MobiusBand (Space wrap deck)
open Published2 (OpenMobiusBand)
open scoped Real

namespace Published2.Links.MobiusBand

/-- The strip `[0, 1] × ℝ`, wrapped once around the band in `ℂ × ℂ`. -/
def strip (p : unitInterval × ℝ) : Space :=
  wrap !₂[(p.1 : ℝ), p.2]

theorem strip_fst (p : unitInterval × ℝ) :
    (strip p).val.1 = exp ((2 * π * p.1 : ℝ) * I) := rfl

theorem strip_snd (p : unitInterval × ℝ) :
    (strip p).val.2 = (p.2 : ℂ) * exp ((π * p.1 : ℝ) * I) := rfl

/-- The two points `(0, t)` and `(1, -t)` of the edges of the strip go to one point of the band. -/
theorem strip_glue (t : ℝ) : strip (1, -t) = strip (0, t) := by
  have h := Canon.MobiusBand.wrap_deck !₂[(0 : ℝ), t]
  simpa [strip] using h

/-- Nothing else is glued. -/
theorem eq_or_of_strip_eq {p q : unitInterval × ℝ} (h : strip p = strip q) :
    p = q ∨ (p.1 = 0 ∧ q = (1, -p.2)) ∨ (q.1 = 0 ∧ p = (1, -q.2)) := by
  obtain ⟨k, hk⟩ := Canon.MobiusBand.exists_eq_deck h
  have h₀ : (p.1 : ℝ) = q.1 + k := by simpa [deck] using congrArg (fun v => v 0) hk
  have h₁ : p.2 = (-1) ^ k * q.2 := by simpa [deck] using congrArg (fun v => v 1) hk
  have hp := p.1.2
  have hq := q.1.2
  have hk₁ : (k : ℝ) ≤ 1 := by linarith [hp.2, hq.1]
  have hk₂ : (-1 : ℝ) ≤ k := by linarith [hp.1, hq.2]
  have hk₁' : k ≤ 1 := by exact_mod_cast hk₁
  have hk₂' : -1 ≤ k := by exact_mod_cast hk₂
  interval_cases k
  · refine .inr (.inl ⟨Subtype.ext ?_, Prod.ext (Subtype.ext ?_) ?_⟩)
    · push_cast at h₀
      change (p.1 : ℝ) = 0
      linarith [hp.1, hq.2]
    · push_cast at h₀
      change (q.1 : ℝ) = 1
      linarith [hp.1, hq.2]
    · simp [h₁]
  · exact .inl (Prod.ext (Subtype.ext (by simpa using h₀)) (by simpa using h₁))
  · refine .inr (.inr ⟨Subtype.ext ?_, Prod.ext (Subtype.ext ?_) ?_⟩)
    · push_cast at h₀
      change (q.1 : ℝ) = 0
      linarith [hp.2, hq.1]
    · push_cast at h₀
      change (p.1 : ℝ) = 1
      linarith [hp.2, hq.1]
    · simp [h₁]

theorem surjective_strip : Function.Surjective strip := by
  intro x
  obtain ⟨v, rfl⟩ := Canon.MobiusBand.surjective_wrap x
  refine ⟨(⟨Int.fract (v 0), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    (-1) ^ (-⌊v 0⌋) * v 1), ?_⟩
  rw [← Canon.MobiusBand.wrap_deck_zpow (-⌊v 0⌋) v]
  refine congrArg wrap (PiLp.ext fun i => ?_)
  fin_cases i
  · simp [deck, Int.fract, sub_eq_add_neg]
  · simp [deck]

theorem continuous_strip : Continuous strip :=
  Canon.MobiusBand.continuous_wrap.comp <| (PiLp.continuous_toLp 2 _).comp <|
    continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop

theorem isQuotientMap_strip : IsQuotientMap strip := by
  have hc : Continuous fun p => (strip p).val := continuous_subtype_val.comp continuous_strip
  have hproper : IsProperMap fun p => (strip p).val := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hc, fun K hK => ?_⟩
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := Prod.snd) continuous_snd.continuousOn
    refine (isCompact_univ.prod (isCompact_Icc (a := -C) (b := C))).of_isClosed_subset
      (hK.isClosed.preimage hc) fun p hp => ⟨Set.mem_univ _, ?_⟩
    have h := hC _ hp
    rw [strip_snd, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs] at h
    exact abs_le.1 h
  have hclosed : IsClosedMap strip := fun S hS => by
    rw [show strip '' S = Subtype.val ⁻¹' ((fun p => (strip p).val) '' S) by
      rw [← Set.preimage_image_eq (strip '' S) Subtype.val_injective, Set.image_image]]
    exact (hproper.isClosedMap S hS).preimage continuous_subtype_val
  exact hclosed.isQuotientMap continuous_strip surjective_strip

/-- The strip with its edges glued by a half turn, mapped to the band in `ℂ × ℂ`. -/
def ofQuotient : OpenMobiusBand → Space :=
  Quot.lift strip fun p q ⟨h, hq⟩ => by
    obtain ⟨s, t⟩ := p
    obtain rfl : s = 0 := h
    rw [hq]
    exact (strip_glue t).symm

theorem isHomeomorph_ofQuotient : IsHomeomorph ofQuotient := by
  refine isHomeomorph_iff_isQuotientMap_injective.2 ⟨?_, ?_⟩
  · exact IsQuotientMap.of_comp_isQuotientMap (f := Quot.mk _) isQuotientMap_quot_mk
      isQuotientMap_strip
  · rintro ⟨p⟩ ⟨q⟩ h
    rcases eq_or_of_strip_eq h with rfl | h | h
    · rfl
    · exact Quot.sound h
    · exact (Quot.sound h : OpenMobiusBand.mk q = OpenMobiusBand.mk p).symm

/-- **The two open Möbius bands agree**: the strip `[0, 1] × ℝ` with its edges glued by a half turn
is homeomorphic to the image of the plane in `ℂ × ℂ`. -/
def bandHomeomorph : OpenMobiusBand ≃ₜ Space :=
  isHomeomorph_ofQuotient.homeomorph ofQuotient

/-- The homeomorphism carries the quotient map of the strip to the restriction of the covering by
the plane. -/
theorem bandHomeomorph_mk (s : unitInterval) (t : ℝ) :
    bandHomeomorph (OpenMobiusBand.mk (s, t)) = wrap !₂[(s : ℝ), t] := rfl

/-- **The deck transformations are the powers of the glide reflection**: in the two coordinates of
the plane, the `k`-th deck transformation is the `k`-th power of `(x, y) ↦ (x + 1, -y)`, for every
integer `k`. -/
theorem deck_eq_glide_zpow (k : ℤ) (v : EuclideanSpace ℝ (Fin 2)) :
    (deck k v 0, deck k v 1) = (OpenMobiusBand.glide ^ k) (v 0, v 1) := by
  have h (k : ℤ) (p : ℝ × ℝ) :
      (OpenMobiusBand.glide ^ k) p = (p.1 + k, (-1 : ℝ) ^ k * p.2) := by
    induction k using Int.induction_on generalizing p with
    | zero => simp
    | succ n ih =>
      rw [zpow_add_one, Homeomorph.mul_apply, ih, zpow_add_one₀ (by norm_num)]
      refine Prod.ext ?_ ?_
      · change p.1 + 1 + _ = _
        push_cast
        ring
      · change _ * -p.2 = _
        ring
    | pred n ih =>
      rw [zpow_sub_one, Homeomorph.mul_apply, ih, zpow_sub_one₀ (by norm_num)]
      refine Prod.ext ?_ ?_
      · change p.1 + -1 + _ = _
        push_cast
        ring
      · change _ * -p.2 = _
        norm_num
  rw [h]
  simp [deck]

end Published2.Links.MobiusBand
