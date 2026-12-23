/-
The equations of the Reeb chords of a knot in the parameters of their ends.
-/
import Canon.Lemmas.KnotContact.MorseChords
import Canon.Lemmas.KnotContact.OvalChords
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# The equations of the Reeb chords

A Reeb chord of the conormal torus of a knot is a pair of different points of the knot, at whose
parameters the differential of the squared distance vanishes.  The derivative of this differential
is the Hessian of the chord.

## Main definitions

* `KnotContact.chordEquations γ`: the differential of half the squared distance of two points.
* `KnotContact.chordDet γ`: the determinant of its derivative.

## Main results

* `KnotContact.surjective_fderiv_chordEquations`: the determinant is that of the derivative.
* `KnotContact.ReebChord.exists_parameters`: the parameters of the ends of a chord.
* `KnotContact.hasMorseChords_iff`: nondegeneracy in the parameters.
-/

open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

/-- The differential of half the squared distance of two points of a curve. -/
def chordEquations (γ : ℝ → Space) (p : ℝ × ℝ) : ℝ × ℝ :=
  (⟪γ p.1 - γ p.2, deriv γ p.1⟫, -⟪γ p.1 - γ p.2, deriv γ p.2⟫)

/-- The determinant of the second derivative of half the squared distance of two points. -/
def chordDet (γ : ℝ → Space) (s t : ℝ) : ℝ :=
  (⟪deriv γ s, deriv γ s⟫ + ⟪γ s - γ t, deriv (deriv γ) s⟫) *
    (⟪deriv γ t, deriv γ t⟫ - ⟪γ s - γ t, deriv (deriv γ) t⟫) - ⟪deriv γ s, deriv γ t⟫ ^ 2

theorem hasFDerivAt_chordEquations {γ : ℝ → Space} (hγ : ContDiff ℝ 2 γ) (p : ℝ × ℝ) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt (chordEquations γ) L p ∧ ∀ v, L v =
      ((⟪deriv γ p.1, deriv γ p.1⟫ + ⟪γ p.1 - γ p.2, deriv (deriv γ) p.1⟫) * v.1 -
        ⟪deriv γ p.1, deriv γ p.2⟫ * v.2,
      -⟪deriv γ p.1, deriv γ p.2⟫ * v.1 +
        (⟪deriv γ p.2, deriv γ p.2⟫ - ⟪γ p.1 - γ p.2, deriv (deriv γ) p.2⟫) * v.2) := by
  have h1 (x : ℝ) : HasFDerivAt γ _ x := (hγ.differentiable two_ne_zero x).hasDerivAt.hasFDerivAt
  have h2 (x : ℝ) : HasFDerivAt (deriv γ) _ x :=
    (hγ.differentiable_deriv_two x).hasDerivAt.hasFDerivAt
  have h3 := ((h1 p.1).comp p hasFDerivAt_fst).sub ((h1 p.2).comp p hasFDerivAt_snd)
  refine ⟨_, (h3.inner ℝ ((h2 p.1).comp p hasFDerivAt_fst)).prodMk
    (h3.inner ℝ ((h2 p.2).comp p hasFDerivAt_snd)).neg, fun v => ?_⟩
  simp [inner_sub_left, inner_smul_left, inner_smul_right, real_inner_comm]
  constructor <;> ring

/-- The derivative of the equations is onto exactly if the determinant does not vanish. -/
theorem surjective_fderiv_chordEquations {γ : ℝ → Space} (hγ : ContDiff ℝ 2 γ) {s t : ℝ} :
    Function.Surjective (fderiv ℝ (chordEquations γ) (s, t)) ↔ chordDet γ s t ≠ 0 := by
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_chordEquations hγ (s, t)
  rw [hL.fderiv, chordDet]
  dsimp only at hLv
  generalize ⟪deriv γ s, deriv γ s⟫ + ⟪γ s - γ t, deriv (deriv γ) s⟫ = a at hLv ⊢
  generalize ⟪deriv γ t, deriv γ t⟫ - ⟪γ s - γ t, deriv (deriv γ) t⟫ = d at hLv ⊢
  generalize ⟪deriv γ s, deriv γ t⟫ = b at hLv ⊢
  refine ⟨fun h h0 => ?_, fun h x => ⟨((a * d - b ^ 2)⁻¹ * (d * x.1 + b * x.2),
    (a * d - b ^ 2)⁻¹ * (b * x.1 + a * x.2)), (hLv _).trans (Prod.ext ?_ ?_)⟩⟩
  · obtain ⟨v, hv⟩ := h (1, 0)
    obtain ⟨w, hw⟩ := h (0, 1)
    simp only [hLv, Prod.mk.injEq] at hv hw
    have h1 : (a * d - b ^ 2) * (v.1 * w.2 - v.2 * w.1) = 1 := by
      linear_combination (-b * w.1 + d * w.2) * hv.1 + hw.2 - (-b * v.1 + d * v.2) * hw.1
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  · linear_combination x.1 * inv_mul_cancel₀ h
  · linear_combination x.2 * inv_mul_cancel₀ h

theorem injective_fderiv_chordEquations {γ : ℝ → Space} (hγ : ContDiff ℝ 2 γ) {s t : ℝ}
    (h : chordDet γ s t ≠ 0) : Function.Injective (fderiv ℝ (chordEquations γ) (s, t)) :=
  LinearMap.injective_iff_surjective.2 ((surjective_fderiv_chordEquations hγ).2 h)

variable {K : SpaceKnot}

theorem ReebChord.det_hessian (c : ReebChord K) {s t : ℝ} (hs : K 0 s = c.start.1)
    (ht : K 0 t = c.finish.1) : c.hessian.det = chordDet (K 0) s t := by
  rw [hessian, ← hs, ← ht]
  simp only [deriv_parameter, Matrix.det_fin_two_of, chordDet]
  ring

/-- The ends of a chord solve the equations. -/
theorem ReebChord.exists_parameters (c : ReebChord K) :
    ∃ s t, K 0 s = c.start.1 ∧ K 0 t = c.finish.1 ∧ K 0 s ≠ K 0 t ∧
      chordEquations (K 0) (s, t) = 0 := by
  obtain ⟨s, hs, hn, hps⟩ := c.start_mem
  obtain ⟨t, ht, -, hpt⟩ := c.finish_mem
  have hd : K 0 s - K 0 t = -(c.length • c.start.2) := by
    rw [hs, ht]
    simp [reebFlow]
  refine ⟨s, t, hs, ht, fun h => ?_, ?_⟩
  · rw [h, sub_self, zero_eq_neg, smul_eq_zero] at hd
    refine hd.elim c.length_pos.ne' fun h0 => ?_
    simp [h0] at hn
  · change ⟪c.start.2, _⟫ = 0 at hpt
    simp [chordEquations, hd, inner_smul_left, hps, hpt]

/-- Two points of the knot that solve the equations are the ends of a chord. -/
theorem exists_reebChord {s t : ℝ} (hst : K 0 s ≠ K 0 t) (h : chordEquations (K 0) (s, t) = 0) :
    ∃ c : ReebChord K, c.start.1 = K 0 s ∧ c.finish.1 = K 0 t := by
  have h0 : ‖K 0 t - K 0 s‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hst.symm)
  simp only [chordEquations, Prod.mk_eq_zero, neg_eq_zero] at h
  have h1 (r : ℝ) (hr : ⟪K 0 s - K 0 t, deriv (K 0) r⟫ = 0) :
      ⟪‖K 0 t - K 0 s‖⁻¹ • (K 0 t - K 0 s), deriv (K 0) r⟫ = 0 := by
    rw [← neg_sub (K 0 s), real_inner_smul_left, inner_neg_left, hr, neg_zero, mul_zero]
  have h2 : K 0 s + ‖K 0 t - K 0 s‖ • ‖K 0 t - K 0 s‖⁻¹ • (K 0 t - K 0 s) = K 0 t := by
    rw [smul_inv_smul₀ h0, add_sub_cancel]
  have h3 : ‖‖K 0 t - K 0 s‖⁻¹ • (K 0 t - K 0 s)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
  exact ⟨⟨(K 0 s, ‖K 0 t - K 0 s‖⁻¹ • (K 0 t - K 0 s)), ‖K 0 t - K 0 s‖, by positivity,
    ⟨s, rfl, h3, h1 s h.1⟩, ⟨t, h2.symm, h3, h1 t h.2⟩⟩, rfl, h2⟩

/-- **Nondegeneracy of the chords** in terms of the parameters of their ends. -/
theorem hasMorseChords_iff : HasMorseChords K ↔
    ∀ s t, K 0 s ≠ K 0 t → chordEquations (K 0) (s, t) = 0 → chordDet (K 0) s t ≠ 0 := by
  refine ⟨fun h s t hst h0 => ?_, fun h c => ?_⟩
  · obtain ⟨c, hs, ht⟩ := exists_reebChord hst h0
    exact c.det_hessian hs.symm ht.symm ▸ h c
  · obtain ⟨s, t, hs, ht, hst, h0⟩ := c.exists_parameters
    exact c.det_hessian hs ht ▸ h s t hst h0

end KnotContact
