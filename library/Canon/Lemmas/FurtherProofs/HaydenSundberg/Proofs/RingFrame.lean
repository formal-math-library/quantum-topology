/-
The frames of the tubes about a knot with round rings.
-/
import Canon.Lemmas.Knot.PositiveTube
import Canon.Lemmas.FurtherProofs.HaydenSundberg.FlatSite
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.RingTube
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.TwistTubes

/-!
# The frames of the tubes about a knot with flat rings

The tubes about the circles of flat sites in space have left-handed frames, and a knot that avoids
the circles has a tube with a left-handed frame that is disjoint from thin ones about the circles.

## Main results

* `FurtherProofs.HaydenSundberg.IsTwistTubes.coreFrameDet_ringTube_neg`
* `FurtherProofs.HaydenSundberg.exists_isTwistTubes_coreFrameDet_neg`
-/

noncomputable section

open Set Knot Function
open scoped Manifold ContDiff

namespace FurtherProofs.HaydenSundberg

/-- A directional derivative in space, by coordinates. -/
theorem fderiv_apply_coord {f : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {v : ℝ × ℂ}
    (hf : DifferentiableAt ℝ f (0, 0)) (j : Fin 3) {d : ℝ}
    (h : HasDerivAt (fun t : ℝ => f (t • v) j) d 0) : fderiv ℝ f (0, 0) v j = d := by
  have h1 : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have h2 : HasFDerivAt f (fderiv ℝ f (0, 0)) ((0 : ℝ) • v) := by
    rw [zero_smul]
    exact hf.hasFDerivAt
  exact ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (h2.comp_hasDerivAt 0 h1)).unique h

/-- The derivative of the radial shrinking on a line. -/
theorem hasDerivAt_shrink (s : ℝ) : HasDerivAt (fun t : ℝ => (√(1 + s * t ^ 2))⁻¹ * t) 1 0 := by
  have h1 : HasDerivAt (fun t : ℝ => 1 + s * t ^ 2) 0 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul s).const_add 1
  have h2 := ((h1.sqrt (by simp)).inv (by simp)).mul (hasDerivAt_id (0 : ℝ))
  simp only [zero_pow two_ne_zero, mul_zero, add_zero, Real.sqrt_one] at h2
  exact h2.congr_deriv (by simp)

/-- The tube about the circle of a flat site has a left-handed frame. -/
theorem det3_flatSite_rimTube_neg {c a : Fin 3 → ℝ} (ha : ∀ j, 0 < a j) {s : ℝ}
    {f : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (hf : DifferentiableAt ℝ f (0, 0))
    (h : ∀ p, f p = flatSite c a (rimTube s (Circle.exp p.1, p.2))) :
    GaussLinking.det3 (coords3 (fderiv ℝ f (0, 0) (1, 0))) (coords3 (fderiv ℝ f (0, 0) (0, 1)))
      (coords3 (fderiv ℝ f (0, 0) (0, Complex.I))) < 0 := by
  have hρ := hasDerivAt_shrink s
  have h0 := ha 0; have h1 := ha 1; have h2 := ha 2
  have e1 : ∀ t : ℝ, f (t • (1, 0)) = !₂[c 0 + a 0 * Real.cos t, c 1 + a 1 * Real.sin t, c 2] :=
    fun t => by
      rw [h]
      simp [flatSite, rimTube, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have e2 : ∀ t : ℝ, f (t • (0, 1)) =
      !₂[c 0 + a 0 * Real.exp ((√(1 + s * t ^ 2))⁻¹ * t), c 1, c 2] := fun t => by
    rw [h]
    simp [flatSite, rimTube, radialShrink, Complex.normSq_apply, pow_two, -Complex.ofReal_exp]
  have e3 : ∀ t : ℝ, f (t • (0, Complex.I)) =
      !₂[c 0 + a 0, c 1, c 2 + a 2 * ((√(1 + s * t ^ 2))⁻¹ * t)] := fun t => by
    rw [h]
    simp [flatSite, rimTube, radialShrink, Complex.normSq_apply, pow_two]
  have d := fun v j d => fderiv_apply_coord (v := v) hf j (d := d)
  have d10 := d (1, 0) 0 (a 0 * -Real.sin 0) (by
    simp only [e1]; exact ((Real.hasDerivAt_cos 0).const_mul _).const_add _)
  have d11 := d (1, 0) 1 (a 1 * Real.cos 0) (by
    simp only [e1]; exact ((Real.hasDerivAt_sin 0).const_mul _).const_add _)
  have d12 := d (1, 0) 2 0 (by simp only [e1]; exact hasDerivAt_const _ _)
  have d20 := d (0, 1) 0 (a 0 * (Real.exp ((√(1 + s * 0 ^ 2))⁻¹ * 0) * 1)) (by
    simp only [e2]; exact (hρ.exp.const_mul _).const_add _)
  have d21 := d (0, 1) 1 0 (by simp only [e2]; exact hasDerivAt_const _ _)
  have d22 := d (0, 1) 2 0 (by simp only [e2]; exact hasDerivAt_const _ _)
  have d30 := d (0, Complex.I) 0 0 (by simp only [e3]; exact hasDerivAt_const _ _)
  have d31 := d (0, Complex.I) 1 0 (by simp only [e3]; exact hasDerivAt_const _ _)
  have d32 := d (0, Complex.I) 2 (a 2 * 1) (by
    simp only [e3]; exact (hρ.const_mul _).const_add _)
  simpa [coords3_apply, GaussLinking.det3, d10, d11, d12, d20, d21, d22, d30, d31, d32] using
    mul_pos h1 (mul_pos h0 h2)

variable {r : ℕ} {κ : Fin r → ℂ × ℝ → EuclideanSpace ℝ (Fin 3)}
  {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {T : Tube K} {s : ℝ}

namespace IsTwistTubes

variable (h : IsTwistTubes κ (T.circleTube 0) s)
include h

/-- The tubes about the circles of flat sites have left-handed frames. -/
theorem coreFrameDet_ringTube_neg (hK : Disjoint K.carrier (twistCircles κ))
    {c a : Fin r → Fin 3 → ℝ} (ha : ∀ i j, 0 < a i j) (hκ : ∀ i, κ i = flatSite (c i) (a i))
    (hT : T.coreFrameDet 0 < 0) : ∀ i, (h.ringTube hK).coreFrameDet i < 0 :=
  Fin.cases (by
    rw [Tube.coreFrameDet, show h.ringTube hK 0 = T 0 from twistTubes_zero_exp (κ := κ) (s := s)]
    exact hT) fun i => det3_flatSite_rimTube_neg (ha i)
      (((h.ringTube hK).contDiff_apply i.succ).differentiable (by simp) _) fun p => by
        rw [← hκ]
        rfl

/-- The conjugate tube of the knot is disjoint from the tubes about the circles as well. -/
theorem conj : IsTwistTubes κ (T.conj.circleTube 0) s := by
  have e : ∀ q, T.conj.circleTube 0 q = T.circleTube 0 (q.1, starRingEnd ℂ q.2) := fun ⟨a, w⟩ => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective a
    exact (T.conj.circleTube_exp 0 t w).trans (T.circleTube_exp 0 t _).symm
  let g : Fin (r + 1) → Circle × ℂ → Circle × ℂ :=
    Fin.cases (fun q => (q.1, starRingEnd ℂ q.2)) fun _ => id
  have hg : ∀ i, Injective (g i) :=
    Fin.cases (injective_id.prodMap (starRingEnd ℂ).injective) fun _ => injective_id
  have hp : ∀ p, twistTubes κ (T.conj.circleTube 0) s p =
      twistTubes κ (T.circleTube 0) s (p.1, g p.1 p.2) := fun ⟨i, q⟩ =>
    Fin.cases (e q) (fun _ => rfl) i
  refine ⟨h.isTwistSites, h.nonneg, ?_, fun p q hpq => ?_, h.notMem⟩
  · rw [funext e]
    exact h.continuous.comp (by fun_prop)
  · obtain ⟨i, p⟩ := p
    obtain ⟨j, q⟩ := q
    rw [hp, hp] at hpq
    obtain ⟨h1, h2⟩ := Prod.mk.inj (h.injective hpq)
    obtain rfl : i = j := h1
    exact congrArg _ (hg i h2)

end IsTwistTubes

/-- A knot that avoids the circles has a tube with a left-handed frame that is disjoint from thin
tubes about the circles. -/
theorem exists_isTwistTubes_coreFrameDet_neg (hκ : IsTwistSites (𝓡 3) κ)
    (hK : Disjoint K.carrier (twistCircles κ)) :
    ∃ (T : Tube K) (s : ℝ), IsTwistTubes κ (T.circleTube 0) s ∧ T.coreFrameDet 0 < 0 := by
  obtain ⟨T, -⟩ := Tube.exists_closedTube_subset K isOpen_univ (subset_univ _)
  obtain ⟨S, hS, s, h⟩ := exists_isTwistTubes_squeeze hκ T hK
  rcases lt_or_gt_of_ne ((T.squeeze (fun _ => S) fun _ => hS).coreFrameDet_ne_zero 0) with h0 | h0
  · exact ⟨_, s, h, h0⟩
  · exact ⟨_, s, h.conj, by rw [Tube.coreFrameDet_conj]; linarith⟩

end FurtherProofs.HaydenSundberg

end
