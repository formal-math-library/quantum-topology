/-
The functions of two sheets of holes in the ring around their crossing.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingRoot
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SheetPair

/-!
# Two sheets in a ring

In the ring around the crossing of two sheets of holes the functions of the sheets are multiples of
the functions of the ring.

## Main results

* `FurtherProofs.PropertyP.sheets_eq_ring`: the functions of two sheets in the ring.
* `FurtherProofs.PropertyP.HoledCylinder.isRing_withHole`: the holes of a function in a ring.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section Ring

variable {p : ℝ} {z w : ℂ} {q : ℂ × ℂ} {η : ℝ}

private theorem one_sub_mul_I_ne_zero (p : ℝ) : (1 - p * Complex.I : ℂ) ≠ 0 := fun h => by
  simpa using congrArg Complex.re h

/-- A number of norm one in terms of the tangent `p` of half its angle. -/
theorem fibreHole_of_tangent (hz : z = (1 + p * Complex.I) / (1 - p * Complex.I)) :
    tanSq z = p ^ 2 ∧ (|p| < 1 → 0 < z.re) ∧ 1 + z ≠ 0 ∧ 1 + conj z ≠ 0 ∧
      (∀ s, fibreHole s z = -(1 + z) * (s + p * Complex.I)) ∧
      ∀ s, fibreHole s (conj z) = -(1 + conj z) * (s - p * Complex.I) := by
  have h0 := one_sub_mul_I_ne_zero p
  have h0' : (1 + p * Complex.I : ℂ) ≠ 0 := by simpa using one_sub_mul_I_ne_zero (-p)
  have h1 : 0 < 1 + p ^ 2 := by positivity
  have h3 : z.re = (1 - p ^ 2) / (1 + p ^ 2) := by
    have h2 : z = ⟨(1 - p ^ 2) / (1 + p ^ 2), 2 * p / (1 + p ^ 2)⟩ := by
      rw [hz, div_eq_iff h0]
      apply Complex.ext <;> simp <;> field_simp <;> ring
    rw [h2]
  have h4 : 1 + z = 2 / (1 - p * Complex.I) := by
    rw [hz]
    field_simp
    ring
  have h5 : 1 + conj z = 2 / (1 + p * Complex.I) := by
    have h6 := congrArg conj h4
    simpa [map_ofNat] using h6
  refine ⟨?_, fun hp => ?_, ?_, ?_, fun s => ?_, fun s => ?_⟩
  · rw [tanSq, h3]
    field_simp
    ring
  · rw [h3]
    have := (sq_lt_one_iff_abs_lt_one p).2 hp
    exact div_pos (by linarith) h1
  · rw [h4]
    exact div_ne_zero two_ne_zero h0
  · rw [h5]
    exact div_ne_zero two_ne_zero h0'
  · rw [h4, fibreHole, hz]
    field_simp
    ring
  · rw [h5, fibreHole, eq_sub_of_add_eq' h5]
    field_simp
    ring

private theorem sq_norm_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]

private theorem abs_lt_of_mem_ring (hη : η = 1 ∨ η = -1) (hq : q ∈ ring 3) :
    |(q.2.im + η * Real.log ‖q.1‖) / 10| < 1 := by
  have h1 : Real.log ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 < 3 ^ 2 := hq.2
  have h2 := sq_norm_eq q.2
  have h3 : η ^ 2 = 1 := by rcases hη with rfl | rfl <;> norm_num
  rw [← sq_lt_one_iff_abs_lt_one]
  nlinarith [sq_nonneg (q.2.im - η * Real.log ‖q.1‖), sq_nonneg q.2.re]

/-- **The functions of two sheets in the ring** around their crossing. -/
theorem sheets_eq_ring (hη : η = 1 ∨ η = -1) (hq : q ∈ ring 3)
    (hz : z = (1 + (q.2.im + η * Real.log ‖q.1‖) / 10 * Complex.I) /
      (1 - (q.2.im + η * Real.log ‖q.1‖) / 10 * Complex.I))
    (hw : w = (1 + (q.2.im - η * Real.log ‖q.1‖) / 10 * Complex.I) /
      (1 - (q.2.im - η * Real.log ‖q.1‖) / 10 * Complex.I)) :
    joinHole 0 (q.2.re / 10) z w = (1 + z) * (1 + w) / 100 * smoothHole q ∧
    joinHole 0 (q.2.re / 10) (conj z) w =
      (1 + conj z) * (1 + w) / 100 * (if η = 1 then foldHole q else conj (foldHole q)) ∧
    passHole η 0 (q.2.re / 10) z w = (1 + z) * (1 + w) / 100 * crossingHole q ∧
    1 + z ≠ 0 ∧ 1 + conj z ≠ 0 ∧ 1 + w ≠ 0 := by
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := fibreHole_of_tangent
    (p := (q.2.im + η * Real.log ‖q.1‖) / 10) (z := z) (by rw [hz]; push_cast; rfl)
  obtain ⟨w1, w2, w3, -, w5, -⟩ := fibreHole_of_tangent
    (p := (q.2.im - η * Real.log ‖q.1‖) / 10) (z := w) (by rw [hw]; push_cast; rfl)
  have h1 := abs_lt_of_mem_ring hη hq
  have h2 := abs_lt_of_mem_ring (η := -η) (by rcases hη with rfl | rfl <;> simp) hq
  rw [neg_mul, ← sub_eq_add_neg] at h2
  have h0 : pairBump (q.2.re / 10) z w = ringBump q := by
    have h4 : η ^ 2 = 1 := by rcases hη with rfl | rfl <;> norm_num
    rw [pairBump, if_pos ⟨z2 h1, w2 h2⟩, ringBump, z1, w1, sq_norm_eq]
    congr 1
    linear_combination -Real.log ‖q.1‖ ^ 2 * h4
  have hc : pairBump (q.2.re / 10) (conj z) w = ringBump q := by
    simpa only [pairBump, tanSq, Complex.conj_re] using h0
  have h3 : (‖q.2‖ : ℂ) ^ 2 = q.2.re ^ 2 + q.2.im ^ 2 := by exact_mod_cast sq_norm_eq q.2
  have h4 : (η : ℂ) ^ 2 = 1 := by rcases hη with rfl | rfl <;> norm_num
  have h5 : q.2 = q.2.re + q.2.im * Complex.I := (Complex.re_add_im q.2).symm
  have h6 : Complex.I ^ 2 = -1 := Complex.I_sq
  refine ⟨?_, ?_, ?_, z3, z4, w3⟩
  · rw [joinHole, h0, z5, w5, smoothHole]
    conv_rhs => rw [h5]
    push_cast
    linear_combination -(1 + z) * (1 + w) / 100 * Real.log ‖q.1‖ ^ 2 * (Complex.I ^ 2 * h4 + h6)
  · have h7 : joinHole 0 (q.2.re / 10) (conj z) w = (1 + conj z) * (1 + w) / 100 *
        (‖q.2‖ ^ 2 - Real.log ‖q.1‖ ^ 2 - 2 * (η * Real.log ‖q.1‖) * q.2.re * Complex.I +
          ringBump q / 2) := by
      rw [joinHole, hc, z6, w5, h3]
      push_cast
      linear_combination (1 + conj z) * (1 + w) / 100 * (Real.log ‖q.1‖ ^ 2 *
        (Complex.I ^ 2 * h4 + h6) - q.2.im ^ 2 * h6)
    rw [h7]
    rcases hη with rfl | rfl
    · rw [if_pos rfl, foldHole]
      push_cast
      ring
    · rw [if_neg (by norm_num), foldHole]
      simp only [map_add, map_sub, map_mul, map_pow, map_div₀, Complex.conj_ofReal, Complex.conj_I,
        map_ofNat]
      push_cast
      ring
  · rw [passHole, h0, z5, w5, crossingHole]
    conv_rhs => rw [h5]
    push_cast
    linear_combination -(1 + z) * (1 + w) / 100 * ((2 * ringBump q * Real.log ‖q.1‖ * Complex.I +
      ringBump q ^ 2 + Real.log ‖q.1‖ ^ 2 * Complex.I ^ 2) * h4 +
        (ringBump q ^ 2 + Real.log ‖q.1‖ ^ 2) * h6)

theorem continuousOn_foldHole : ContinuousOn foldHole (ring 3) := by
  have h1 : ContinuousOn (fun q : ℂ × ℂ => Real.log ‖q.1‖) (ring 3) :=
    (continuous_norm.comp continuous_fst).continuousOn.log fun q hq => norm_ne_zero_iff.2 hq.1
  have h2 : ContinuousOn ringBump (ring 3) := Real.smoothTransition.continuous.comp_continuousOn
    ((continuousOn_const.sub (h1.pow 2)).sub (continuous_snd.norm.continuousOn.pow 2))
  have h3 := Complex.continuous_ofReal.comp_continuousOn h2
  have h4 := Complex.continuous_ofReal.comp_continuousOn h1
  simp only [Function.comp_def] at h3 h4
  unfold foldHole
  fun_prop

end Ring

/-- **The holes of a function in a ring**: it is a multiple of `F`, and of a square. -/
theorem HoledCylinder.isRing_withHole {C : HoledCylinder} {κ : ℂ × ℂ → ℝ × C}
    (k1 : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ).prod (𝓡 3)) ∞ κ (ring 3)) (k2 : InjOn κ (ring 3))
    (k3 : MapsTo κ (ring 3) C.region)
    (k4 : ∀ q ∈ ring 3, ∃ A : Matrix (Fin 4) (Fin 4) ℝ, 0 < A.det ∧ ∀ i,
      mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ).prod (𝓡 3)) κ q
        ((![(1, 0), (Complex.I, 0), (0, 1), (0, Complex.I)] : Fin 4 → ℂ × ℂ) i) =
          ∑ k, A i k • InstantonFloer.cylinderFrame C.frame k (κ q))
    (k5 : ∃ r : ℂ × ℂ → ℂ, ContinuousOn r (ring 3) ∧ ∀ q ∈ ring 3, C.right (κ q).2 = r q ^ 2 * q.1)
    {H : ℝ × C → ℂ} (hH : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ H C.region) {F U V : ℂ × ℂ → ℂ}
    (hU : ContinuousOn U (ring 3)) (hU0 : ∀ q ∈ ring 3, U q ≠ 0)
    (hV : ContinuousOn V (ring 3 ∩ {q | F q ≠ 0}))
    (hHF : ∀ q ∈ ring 3, F q ≠ 0 → H (κ q) = U q * (V q ^ 2 * F q))
    (hH0 : ∀ q ∈ ring 3, H (κ q) = 0 ↔ F q = 0) : (C.withHole H hH).IsRing κ F where
  contMDiffOn := k1
  injOn := k2
  mapsTo := k3
  exists_matrix hq := k4 _ hq
  exists_right := k5
  exists_left := by
    obtain ⟨r, m, hr, h⟩ := exists_ring_root (f := fun q => C.left (κ q).2 * U q)
      ((C.contMDiff_left.continuous.comp_continuousOn
        (continuous_snd.comp_continuousOn k1.continuousOn)).mul hU) fun q hq =>
          mul_ne_zero (C.left_ne_zero _) (hU0 q hq)
    refine ⟨fun q => r q * V q, m, (hr.mono inter_subset_left).mul hV, fun q hq h0 => ?_⟩
    show C.left (κ q).2 * H (κ q) = _
    rw [hHF q hq h0]
    linear_combination V q ^ 2 * F q * h q hq
  hole_eq_zero hq := hH0 _ hq

end FurtherProofs.PropertyP
