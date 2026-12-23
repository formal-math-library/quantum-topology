/-
Multiples of spherical surfaces over every ring with a square root of minus one.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.FaithfulRing
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.SameComponents
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.SphericalColours

/-!
# Multiples of spherical surfaces

Closed by discs with dots a spherical surface between circles is spheres with dots.  Over a ring
with `ω ^ 2 = -1` these are zero or a power of `ω` times the empty surface, and not zero if each has
one dot.  So no multiple of a spherical surface vanishes.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.IsSpherical.eq_zero_of_smul`.
-/

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker

open CategoryTheory Sum DisorientedSurface DottedDiscs PairCancel DisCob Twist

/-- Spheres with dots are zero or a power of `i` times the empty surface, at `ω = i`. -/
theorem DisCob.ofSurface_spheres
    {Z : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty}
    (hZ : ∀ k, fiberSum Z.euler Z.compOf k = 2) :
    (ofSurface Z : (of _ : DisCob GaussianInt gaussianI) ⟶ of _) = 0 ∨ ∃ n : ℕ,
      (ofSurface Z : (of _ : DisCob GaussianInt gaussianI) ⟶ of _) =
        (gaussianI : GaussianInt) ^ n • 𝟙 _ := by
  obtain ⟨z, hz⟩ := exists_eq_smul_id (R := GaussianInt) (ω := gaussianI) (ofSurface Z)
  let _ : Fintype Z.Component := Fintype.ofFinite _
  have hv := gradedTwist_eq_of_eq_smul_id Z hz
  by_cases h₀ : GaussianInt.toComplex z = 0
  · exact .inl (by rw [hz, GaussianInt.toComplex_eq_zero.1 h₀, zero_smul])
  have hdeg : Z.degree = 0 := by
    by_contra h
    exact h₀ (hv.symm.trans (if_neg h))
  obtain ⟨col⟩ : Nonempty Z.Colouring := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact h₀ (hv.symm.trans (gradedTwist_of_isEmpty rootHalf imaginaryUnit Z))
  rw [gradedTwist, if_pos hdeg, Z.twistSum_eq_mul_prod imaginaryUnit_mul_self col] at hv
  have hone : ∀ k, (Z.reverseUnit imaginaryUnit k : ℂ) = 1 := fun k => by
    have h₁ : Z.reverseUnit imaginaryUnit k = -(-1) ^ Z.dotsOn k := by
      rw [reverseUnit, hZ, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, pow_two,
        imaginaryUnit_mul_self, neg_one_mul]
    rcases Nat.even_or_odd (Z.dotsOn k) with hk | hk
    · refine absurd (hv.symm.trans (mul_eq_zero_of_right _
        (Finset.prod_eq_zero (Finset.mem_univ k) ?_))) h₀
      simp [h₁, hk.neg_one_pow]
    · simp [h₁, hk.neg_one_pow]
  have hχ : ∑ᶠ r, Z.euler r = 2 * Fintype.card Z.Component := by
    rw [← finsum_fiberSum Z.euler Z.compOf, finsum_eq_sum_of_fintype, Finset.sum_congr rfl
      fun k _ => hZ k]
    simp [mul_comm]
  have hr : (rootHalf : ℂ) ^ 4 * 4 = 1 := by
    linear_combination (2 * ((rootHalf : ℂ) * rootHalf) + 1) * two_mul_rootHalf_sq
  have h₄ := congrArg Units.val (colourUnit_pow_four (μ := rootHalf) imaginaryUnit_mul_self Z col.1)
  rw [hχ, zpow_mul, zpow_natCast, zpow_ofNat] at h₄
  simp only [Units.val_pow_eq_pow_val] at h₄
  have hz₄ : GaussianInt.toComplex z ^ 4 = 1 := by
    rw [← hv, mul_pow, h₄]
    simp only [hone, Finset.prod_const, Finset.card_univ]
    rw [← pow_mul _ _ 4, mul_comm _ 4, pow_mul _ 4, ← mul_pow,
      show ((rootHalf : ℂ) ^ 4) ^ 2 * (1 + 1) ^ 4 = 1 by
        linear_combination ((rootHalf : ℂ) ^ 4 * 4 + 1) * hr, one_pow]
  obtain ⟨n, hn⟩ := exists_toComplex_pow_eq (u := Units.mk0 _ h₀) (Units.ext hz₄)
  exact .inr ⟨n, by rw [hz, ← GaussianInt.toComplex_inj.1 hn]⟩

variable {R : Type} [CommRing R] {ω : Rˣ} (hω : (ω : R) ^ 2 = -1)

include hω

/-- A power of `i` times the empty surface at `ω = i` is that power of `ω` times it here. -/
theorem DisCob.ofSurface_eq_pow_smul_id
    {Z : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty} {n : ℕ}
    (h : (ofSurface Z : (of _ : DisCob GaussianInt gaussianI) ⟶ of _) =
      (gaussianI : GaussianInt) ^ n • 𝟙 _) :
    (ofSurface Z : (of _ : DisCob R ω) ⟶ of _) = (ω : R) ^ n • 𝟙 _ := by
  obtain ⟨f, hf⟩ := Export.exists_ringHom_gaussianI ω hω
  refine (Export.disCobBaseChange_ofSurface hf Z).symm.trans
    ((congrArg _ h).trans ((Export.disCobBaseChange_smul hf _ _).trans ?_))
  rw [map_pow, hf]
  exact congrArg (_ • ·) ((Export.disCobBaseChange hf).map_id _)

namespace DisorientedSurface.IsSpherical

section circles

variable {S T : DisorientedSmoothing} [IsEmpty S.Source] [IsEmpty S.Sink] [IsEmpty T.Source]
  [IsEmpty T.Sink] {Y : DisorientedSurface S T} (hY : Y.IsSpherical)

include hY

/-- With one dot on each component it is a power of `ω`. -/
theorem exists_closeUp_eq : ∃ d e, ∃ n : ℕ,
    (ofSurface (Y.closeUp d e) : (of _ : DisCob R ω) ⟶ of _) = (ω : R) ^ n • 𝟙 _ := by
  obtain ⟨d, e, hdot, hdeg⟩ := hY.exists_isDotted
  obtain h | ⟨n, h⟩ := ofSurface_spheres (hY.euler_closeUp d e)
  · exact absurd (eq_zero_of_smul_closed (hdot.closedWeight_eq_one hdeg) (c := 1)
      ((one_smul _ _).trans h)) one_ne_zero
  · exact ⟨d, e, n, ofSurface_eq_pow_smul_id hω h⟩

omit hω hY in
/-- Closing by discs keeps equations between multiples. -/
theorem smul_closeUp {Y' : DisorientedSurface S T} {c c' : R}
    (h : c • (ofSurface Y : (of S : DisCob R ω) ⟶ of T) = c' • ofSurface Y') (d e) :
    c • (ofSurface (Y.closeUp d e) : (of _ : DisCob R ω) ⟶ of _) =
      c' • ofSurface (Y'.closeUp d e) := by
  rw [← SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' (Y.closeUp d e)),
    ← SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _),
    ← SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' (Y'.closeUp d e)),
    ← SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' (_ : DisorientedSurface _ T)),
    ← Linear.smul_comp, ← Linear.comp_smul, h, Linear.comp_smul, Linear.smul_comp]

/-- No multiple of a spherical surface between circles vanishes. -/
theorem eq_zero_of_smul_circles {c : R}
    (h : c • (ofSurface Y : (of S : DisCob R ω) ⟶ of T) = 0) : c = 0 := by
  obtain ⟨d, e, n, hn⟩ := hY.exists_closeUp_eq hω
  have h' := smul_closeUp (h.trans (zero_smul R (ofSurface Y)).symm) d e
  rw [hn, zero_smul, smul_smul, smul_id_empty_eq_zero_iff_of_sq hω] at h'
  exact (ω.isUnit.pow n).mul_left_eq_zero.1 h'

end circles

variable {S T : DisorientedSmoothing} {Y : DisorientedSurface S T}

/-- **No multiple of a spherical surface between smoothings with potentials vanishes** over a ring
with `ω ^ 2 = -1`. -/
theorem eq_zero_of_smul (hS : HasPotential S) (hT : HasPotential T) (hY : Y.IsSpherical) {c : R}
    (h : c • (ofSurface Y : (of S : DisCob R ω) ⟶ of T) = 0) : c = 0 := by
  refine induction_marks (P := fun {S T} Y => Y.IsSpherical →
      c • (ofSurface Y : (of S : DisCob R ω) ⟶ of T) = 0 → c = 0)
    (fun Y hY => hY.eq_zero_of_smul_circles hω) (fun Y x hx ih hY h => ?_)
    (fun Y x hx ih hY h => ?_) hS hT Y hY h
  · refine ih (hY.comp (connects_cap x hx) (eulerChar_cap x hx) fun _ => rfl) ?_
    rw [← SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _), ← Linear.smul_comp, h,
      Limits.zero_comp]
  · refine ih (hY.comp_left (connects_cup x hx) (eulerChar_cup x hx) fun _ => rfl) ?_
    rw [← SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _), ← Linear.comp_smul, h,
      Limits.comp_zero]

end DisorientedSurface.IsSpherical

end ClarkMorrisonWalker
