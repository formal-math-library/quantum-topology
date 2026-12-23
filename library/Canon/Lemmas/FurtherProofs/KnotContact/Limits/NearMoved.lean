/-
Discs that converge to a building of two levels are near it in all coordinates.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Near
import Mathlib.Algebra.Order.Field.Pi

/-!
# Near a building in other coordinates

Discs that converge to a building of two levels are near every building whose discs agree with
those of the limit up to affine maps of the half plane and scalings of the covectors.

## Main results

* `KnotContact.exists_isNearMap_move`: nearness passes through a symmetry.
* `KnotContact.Compactness.StarLimit.eventually_isNearMap_move`.
-/

open Filter Topology UpperHalfPlane
open scoped MatrixGroups OnePoint

noncomputable section

namespace KnotContact

/-- Symmetries compose. -/
theorem HalfMap.move_move (g k : SL(2, ℝ)) (c d : ℝ) (u : HalfMap) :
    HalfMap.move g c (HalfMap.move k d u) = HalfMap.move (k * g) (c * d) u := by
  ext1 z
  change ((u (k • g • z)).1, c • d • (u (k • g • z)).2) = ((u ((k * g) • z)).1, (c * d) • _)
  rw [smul_smul, smul_smul]

/-- The trivial symmetry moves nothing. -/
theorem HalfMap.move_one (u : HalfMap) : HalfMap.move 1 1 u = u := by
  ext z <;> simp [HalfMap.move]

/-- **Nearness passes through a symmetry**, also if the scaling changes a little. -/
theorem exists_isNearMap_move (D : HalfMap) (g : SL(2, ℝ)) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (v : HalfMap) (t : ℝ), IsNearMap δ v D → |t - r| < δ →
      IsNearMap ε (HalfMap.move g t v) (HalfMap.move g r D) := by
  obtain ⟨C, hC⟩ := ((isCompact_setOf_norm_le_inv hε).image
    (f := fun z : ℍ => max (max ‖((g • z : ℍ) : ℂ)‖ (g • z : ℍ).im⁻¹) ‖D (g • z)‖)
    (((continuous_coe.comp (continuous_const_smul g)).norm.max
      ((continuous_im.comp (continuous_const_smul g)).inv₀ fun z => (g • z : ℍ).im_pos.ne')).max
        (D.continuous.comp (continuous_const_smul g)).norm)).bddAbove
  have hC0 : 0 < |C| + 1 := by positivity
  refine ⟨min (min 1 (|C| + 1)⁻¹) (ε / (|r| + 1 + (|C| + 1))), by positivity,
    fun v t hv ht z hz hz' => ?_⟩
  set δ := min (min 1 (|C| + 1)⁻¹) (ε / (|r| + 1 + (|C| + 1)))
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ (|C| + 1)⁻¹ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ * (|r| + 1 + (|C| + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have h1 := (hC ⟨z, ⟨hz, hz'⟩, rfl⟩).trans
    ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨h2, h3⟩ := max_le_iff.1 h1
  obtain ⟨h4, h5⟩ := max_le_iff.1 h2
  have h6 := hv (g • z) (h4.trans ((le_inv_comm₀ hδ0 hC0).1 hδ2))
    (hδ2.trans ((inv_le_comm₀ hC0 (g • z : ℍ).im_pos).2 h5))
  obtain ⟨h7, h8⟩ := max_lt_iff.1 (show max ‖(v (g • z)).1 - (D (g • z)).1‖
    ‖(v (g • z)).2 - (D (g • z)).2‖ < δ from h6)
  have h9 : ‖(D (g • z)).2‖ ≤ |C| + 1 := (norm_snd_le _).trans h3
  have h10 : |t| ≤ |r| + 1 := by
    have := abs_sub_abs_le_abs_sub t r
    linarith [ht.le.trans hδ1]
  have h11 : ‖t • (v (g • z)).2 - r • (D (g • z)).2‖ < ε := by
    have h12 : t • (v (g • z)).2 - r • (D (g • z)).2 =
        t • ((v (g • z)).2 - (D (g • z)).2) + (t - r) • (D (g • z)).2 := by module
    rw [h12]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [norm_nonneg (D (g • z)).2, abs_nonneg t, abs_nonneg r, abs_nonneg C,
      norm_nonneg ((v (g • z)).2 - (D (g • z)).2), abs_nonneg (t - r)]
  refine max_lt (?_ : ‖(v (g • z)).1 - (D (g • z)).1‖ < ε) h11
  nlinarith [abs_nonneg r, abs_nonneg C]

/-- A symmetry that fixes infinity is affine, with its entries as coefficients. -/
theorem coe_smul_eq_entries {g : SL(2, ℝ)} (hg : g 1 0 = 0) (z : ℍ) :
    ((g • z : ℍ) : ℂ) = (g 0 0 * g 0 1 : ℝ) + (g 0 0 ^ 2 : ℝ) * (z : ℂ) := by
  have hdet : g 0 0 * g 1 1 = 1 := by
    have := g.2
    rwa [Matrix.det_fin_two, hg, mul_zero, sub_zero] at this
  have hd : (g 0 0 : ℂ) * g 1 1 = 1 := by exact_mod_cast hdet
  rw [coe_specialLinearGroup_apply, hg]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, Complex.ofReal_zero, zero_mul, zero_add]
  rw [div_eq_iff (right_ne_zero_of_mul_eq_one hd)]
  push_cast
  linear_combination -((g 0 0 : ℂ) * z + g 0 1) * hd

/-- It multiplies the heights of points by a number. -/
theorem im_smul_eq_entries {g : SL(2, ℝ)} (hg : g 1 0 = 0) (z : ℍ) :
    (g • z : ℍ).im = g 0 0 ^ 2 * z.im := by
  have h := congrArg Complex.im (coe_smul_eq_entries hg z)
  rwa [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul] at h

/-- Where an affine map carries a point near a real point, its inverse carries it near infinity. -/
theorem IsNearBoundary.inv {h : SL(2, ℝ)} (hh : h 1 0 = 0) {x ε : ℝ}
    (hx : IsNearBoundary ε (h • I) (x : ℝ)) : IsNearBoundary ε (h⁻¹ • I) ∞ := by
  have h1 : (h • I : ℍ).im < ε := by
    refine lt_of_le_of_lt ?_ (show ‖((h • I : ℍ) : ℂ) - x‖ < ε from hx)
    simpa [abs_of_pos (h • I : ℍ).im_pos] using Complex.abs_im_le_norm (((h • I : ℍ) : ℂ) - x)
  have h2 := im_smul_eq_entries hh (h⁻¹ • I)
  have h3 := (h • I : ℍ).im_pos
  rw [smul_inv_smul, I_im] at h2
  rw [im_smul_eq_entries hh, I_im, mul_one] at h1 h3
  refine lt_of_lt_of_le ?_ ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  change ε⁻¹ < (h⁻¹ • I : ℍ).im
  rw [eq_inv_of_mul_eq_one_right h2.symm]
  exact inv_strictAnti₀ h3 h1

/-- **Nearness to a point of the boundary passes through affine maps.** -/
theorem exists_isNearBoundary_smul {g : SL(2, ℝ)} (hg : g 1 0 = 0) (w : ℍ) (x : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ h : SL(2, ℝ), h 1 0 = 0 → IsNearBoundary δ (h • I) (x : ℝ) →
      IsNearBoundary ε (g⁻¹ • h • w) (((x - g 0 0 * g 0 1) / g 0 0 ^ 2 : ℝ) : OnePoint ℝ) := by
  have hg0 : 0 < g 0 0 ^ 2 := by
    have h := (g • I : ℍ).im_pos
    rwa [im_smul_eq_entries hg, I_im, mul_one] at h
  refine ⟨ε * g 0 0 ^ 2 / (2 + ‖(w : ℂ)‖), by positivity, fun h hh hx => ?_⟩
  have h1 := coe_smul_eq_entries hg (g⁻¹ • h • w)
  rw [smul_inv_smul, coe_smul_eq_entries hh] at h1
  have h2 : ‖((h • I : ℍ) : ℂ) - x‖ < ε * g 0 0 ^ 2 / (2 + ‖(w : ℂ)‖) := hx
  have h3 : h 0 0 ^ 2 < ε * g 0 0 ^ 2 / (2 + ‖(w : ℂ)‖) := by
    refine lt_of_le_of_lt ?_ h2
    have h4 := Complex.abs_im_le_norm (((h • I : ℍ) : ℂ) - x)
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero, coe_im, im_smul_eq_entries hh, I_im,
      mul_one, abs_of_nonneg (sq_nonneg _)] at h4
    exact h4
  rw [coe_smul_eq_entries hh] at h2
  change ‖((g⁻¹ • h • w : ℍ) : ℂ) - ((x - g 0 0 * g 0 1) / g 0 0 ^ 2 : ℝ)‖ < ε
  have h5 : ((g 0 0 ^ 2 : ℝ) : ℂ) * (((g⁻¹ • h • w : ℍ) : ℂ) -
      ((x - g 0 0 * g 0 1) / g 0 0 ^ 2 : ℝ)) = (((h 0 0 * h 0 1 : ℝ) : ℂ) +
        (h 0 0 ^ 2 : ℝ) * ((I : ℍ) : ℂ) - x) + (h 0 0 ^ 2 : ℝ) * ((w : ℂ) - (I : ℍ)) := by
    have h6 : ((g 0 0 ^ 2 : ℝ) : ℂ) * ((x - g 0 0 * g 0 1) / g 0 0 ^ 2 : ℝ) =
        x - (g 0 0 * g 0 1 : ℝ) := by
      rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hg0.ne', Complex.ofReal_sub]
    linear_combination -h1 - h6
  have h6 := congrArg norm h5
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hg0.le] at h6
  have h7 : ‖(w : ℂ) - (I : ℍ)‖ ≤ ‖(w : ℂ)‖ + 1 := by simpa using norm_sub_le (w : ℂ) (I : ℍ)
  have h8 := norm_add_le (((h 0 0 * h 0 1 : ℝ) : ℂ) + (h 0 0 ^ 2 : ℝ) * ((I : ℍ) : ℂ) - x)
    ((h 0 0 ^ 2 : ℝ) * ((w : ℂ) - (I : ℍ)))
  rw [← h6, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h8
  have h9 : ε * g 0 0 ^ 2 / (2 + ‖(w : ℂ)‖) * (2 + ‖(w : ℂ)‖) = ε * g 0 0 ^ 2 :=
    div_mul_cancel₀ _ (by positivity)
  refine lt_of_mul_lt_mul_left ?_ hg0.le
  nlinarith [norm_nonneg (w : ℂ), mul_le_mul_of_nonneg_left h7 (sq_nonneg (h 0 0))]

namespace Compactness

variable {ι : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {k : ℕ}
  {T : ℕ → Target} {a : ℕ → Fin k → ℝ} {u : ℕ → ℂ → Phase} {c : ι} {e : Fin k → ι}

/-- **Discs that converge to a building of two levels are near it in all coordinates**: the discs
of the building may be changed by affine maps and scalings, and the scalings of the sequence by
others with the right limits. -/
theorem StarLimit.eventually_isNearMap_move (s : StarLimit 𝒯 L R V T a u c e) {U : ℕ → HalfMap}
    (hU : ∀ n (z : ℍ), U n z = u n z) {D : HalfMap} {g : SL(2, ℝ)} (hg : g 1 0 = 0) {r : ℝ}
    (hr : r ≠ 0) (hD : ∀ z : ℍ, D z = scaleFibre r (s.map (g • z : ℍ))) {f : ℕ → ℝ}
    (hf : Tendsto (fun n => f n / s.factor n) atTop (𝓝 r)) {E : Fin s.arity → HalfMap}
    {h : Fin s.arity → SL(2, ℝ)} {r' : Fin s.arity → ℝ} (hE : ∀ i ∈ s.broken, h i 1 0 = 0 ∧
      r' i ≠ 0 ∧ ∀ z : ℍ, E i z = scaleFibre (r' i) (s.lower i (h i • z : ℍ)))
    {f' : ℕ → Fin s.arity → ℝ} (hf' : ∀ i ∈ s.broken,
      Tendsto (fun n => f' n i / (s.factor n * s.lowerFactor n i)) atTop (𝓝 (r' i)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ k : SL(2, ℝ), k 1 0 = 0 ∧
      IsNearMap ε (HalfMap.move k (f n) (U (s.index n))) D ∧
        ∀ i ∈ s.broken, ∃ l : SL(2, ℝ), l 1 0 = 0 ∧
          IsNearBoundary ε (l • I) (((s.point i - g 0 0 * g 0 1) / g 0 0 ^ 2 : ℝ) : OnePoint ℝ) ∧
            IsNearBoundary ε (l⁻¹ • I) ∞ ∧
              IsNearMap ε (HalfMap.move (k * l) (f' n i) (U (s.index n))) (E i) := by
  have hinv {F : HalfMap} {w : ℂ → Phase} {g : SL(2, ℝ)} {r : ℝ} (hr : r ≠ 0)
      (hF : ∀ z : ℍ, F z = scaleFibre r (w (g • z : ℍ))) (z : ℍ) :
      HalfMap.move g⁻¹ r⁻¹ F z = w z := by
    change scaleFibre r⁻¹ (F (g⁻¹ • z)) = w z
    rw [hF, smul_inv_smul, scaleFibre_inv_scaleFibre hr]
  obtain ⟨δ, hδ, hδD⟩ := exists_isNearMap_move (HalfMap.move g⁻¹ r⁻¹ D) g r hε
  choose δ₁ hδ₁ hδE using fun i => exists_isNearMap_move (HalfMap.move (h i)⁻¹ (r' i)⁻¹ (E i))
    (h i) (r' i) hε
  choose δ₂ hδ₂ hδx using fun i => exists_isNearBoundary_smul hg (h i • I) (s.point i) hε
  obtain ⟨η, hη, hη'⟩ := Pi.exists_forall_pos_add_lt (x := 0)
    (y := fun i => min (δ₁ i) (δ₂ i)) fun i => lt_min (hδ₁ i) (hδ₂ i)
  have h0 : 0 < min δ η := lt_min hδ hη
  have h1 := s.eventually_isNearMap hU (hinv hr hD)
    (E := fun i => HalfMap.move (h i)⁻¹ (r' i)⁻¹ (E i))
    (fun i hi => hinv (hE i hi).2.1 (hE i hi).2.2) h0
  have h2 : ∀ᶠ n in atTop, ∀ i, i ∈ s.broken →
      |f' n i / (s.factor n * s.lowerFactor n i) - r' i| < δ₁ i := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : i ∈ s.broken
    · filter_upwards [(hf' i hi).eventually (Metric.ball_mem_nhds _ (hδ₁ i))] with n hn _ using hn
    · exact .of_forall fun n hi' => absurd hi' hi
  have h10 {g k : SL(2, ℝ)} (hg : g 1 0 = 0) (hk : k 1 0 = 0) : (g * k) 1 0 = 0 := by
    simp [Matrix.mul_apply, hg, hk]
  filter_upwards [h1, hf.eventually (Metric.ball_mem_nhds _ hδ), h2] with n ⟨k, hk, hkD, hkE⟩ hn hn'
  refine ⟨k * g, h10 hk hg, ?_, fun i hi => ?_⟩
  · have h3 := hδD _ _ (hkD.mono h0 (min_le_left _ _)) hn
    rwa [HalfMap.move_move, HalfMap.move_move, div_mul_cancel₀ _ (s.pos n).2.ne', inv_mul_cancel,
      mul_inv_cancel₀ hr, HalfMap.move_one] at h3
  · obtain ⟨l, hl, hl1, -, hl2⟩ := hkE i hi
    obtain ⟨h3, h4⟩ := lt_min_iff.1 (hη' i)
    have h5 : min δ η ≤ η := min_le_right _ _
    have h6 : g⁻¹ 1 0 = 0 := by
      simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, hg]
    have h7 : (g⁻¹ * l * h i) 1 0 = 0 := h10 (h10 h6 hl) (hE i hi).1
    have h8 := hδx i l hl (hl1.mono h0 (h5.trans (by simpa using h4.le)))
    rw [smul_smul, smul_smul] at h8
    refine ⟨g⁻¹ * l * h i, h7, h8, h8.inv h7, ?_⟩
    have h9 := hδE i _ _ (hl2.mono h0 (h5.trans (by simpa using h3.le))) (hn' i hi)
    have h11 := (mul_pos (s.pos n).2 (s.tendstoStar.pos n i hi).2.1).ne'
    rwa [HalfMap.move_move, HalfMap.move_move, div_mul_cancel₀ _ h11, inv_mul_cancel,
      mul_inv_cancel₀ (hE i hi).2.1, HalfMap.move_one,
      show k * l * h i = k * g * (g⁻¹ * l * h i) by group] at h9

end Compactness

end KnotContact
