/-
Capped representatives of knots, with the cap conditions written out.
-/
import Canon.Lemmas.Knot.Rotation
import Canon.Lemmas.Knot.StandardCap
import Canon.Lemmas.Knot.SumGluing

/-!
# Capped representatives of knots

Every knot in `ℝ³` is isotopic to a knot that runs along the unit circle of the plane `z = 0`
where `cos t > c`, for some `c < 0`, and lies in `x < 0` where `cos t < 0`; and also to a knot
that runs along the circle where `cos t < c`, for some `c > 0`, and lies in `x > 0` where
`cos t > 0`.  Two knots of these two kinds glue to a knot.

The conditions are written out here, with no reference to the definitions of the connected sum,
so that the results can be used where those definitions are not available.

## Main results

* `Knot.exists_rightCap_of_forall_abs_lt`: the conditions on a parameter interval give the
  conditions in terms of `cos t`.
* `Knot.exists_isotopic_rightCap`, `Knot.exists_isotopic_leftCap`: capped representatives.
* `Knot.exists_glued`: the knot glued from two capped knots.
-/

open scoped Manifold ContDiff

namespace Knot

/-- A periodic curve that agrees with the plane circle on a parameter interval
`(-π/2 - ε, π/2 + ε)` and has negative first coordinate on `(π/2, 3π/2)` runs along the circle
where `cos t > c`, for some `c < 0`, and has negative first coordinate where `cos t < 0`. -/
theorem exists_rightCap_of_forall_abs_lt {k : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hper : Function.Periodic k (2 * Real.pi)) {ε : ℝ} (hε : 0 < ε)
    (hcap : ∀ t, |t| < Real.pi / 2 + ε → k t = unknotCurve t)
    (hrest : ∀ t, Real.pi / 2 < t → t < 3 * Real.pi / 2 → (k t) 0 < 0) :
    ∃ c < 0, (∀ t, c < Real.cos t → k t = unknotCurve t) ∧ ∀ t, Real.cos t < 0 → (k t) 0 < 0 := by
  have hpi := Real.pi_pos
  have hε' : 0 < min ε 1 := lt_min hε one_pos
  have hε1 : min ε 1 ≤ 1 := min_le_right ε 1
  have hεε : min ε 1 ≤ ε := min_le_left ε 1
  refine ⟨Real.cos (Real.pi / 2 + min ε 1), ?_, ?_, ?_⟩
  · rw [add_comm, Real.cos_add_pi_div_two]
    have : 0 < Real.sin (min ε 1) :=
      Real.sin_pos_of_pos_of_lt_pi hε' (by linarith [Real.two_le_pi])
    linarith
  · intro t ht
    obtain ⟨j, hj⟩ := Link.exists_int_abs_sub_lt_of_cos_lt (by positivity) ht
    have h1 := hcap (t - j * (2 * Real.pi)) (by linarith)
    rw [hper.sub_int_mul_eq j, periodic_unknotCurve.sub_int_mul_eq j] at h1
    exact h1
  · intro t ht
    obtain ⟨j, hj⟩ := Link.exists_int_sub_mem_Icc_of_cos_le (t := t) (w := Real.pi / 2)
      (by linarith) (by rw [Real.cos_pi_div_two]; exact ht.le)
    have hcos : Real.cos (t - j * (2 * Real.pi)) = Real.cos t := Real.cos_sub_int_mul_two_pi t j
    have h1 : Real.pi / 2 < t - j * (2 * Real.pi) := by
      rcases lt_or_eq_of_le hj.1 with h | h
      · exact h
      · exfalso
        rw [← h, Real.cos_pi_div_two] at hcos
        linarith
    have h2 : t - j * (2 * Real.pi) < 3 * Real.pi / 2 := by
      rcases lt_or_eq_of_le hj.2 with h | h
      · linarith
      · exfalso
        have h3 : Real.cos (2 * Real.pi - Real.pi / 2) = 0 := by
          rw [Real.cos_two_pi_sub, Real.cos_pi_div_two]
        rw [h, h3] at hcos
        linarith
    have h3 := hrest _ h1 h2
    rwa [hper.sub_int_mul_eq j] at h3

/-- Every knot in `ℝ³` is isotopic to a knot that runs along the unit circle of the plane `z = 0`
where `cos t > c`, for some `c < 0`, and lies in the half-space `x < 0` where `cos t < 0`. -/
theorem exists_isotopic_rightCap
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      k.IsotopicB K ∧ ∃ c < 0, (∀ t, c < Real.cos t → k 0 t = unknotCurve t) ∧
        ∀ t, Real.cos t < 0 → (k 0 t) 0 < 0 := by
  obtain ⟨k, ε, hε, hk, hcap, hrest⟩ := exists_isotopic_standardCap K
  exact ⟨k, hk, exists_rightCap_of_forall_abs_lt (k.periodic 0) hε hcap hrest⟩

/-- Every knot in `ℝ³` is isotopic to a knot that runs along the unit circle of the plane `z = 0`
where `cos t < c`, for some `c > 0`, and lies in the half-space `x > 0` where `cos t > 0`: turn a
knot of `Knot.exists_isotopic_rightCap` by half a turn about the third axis and shift its
parameter by half a period. -/
theorem exists_isotopic_leftCap
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      k.IsotopicB K ∧ ∃ c > 0, (∀ t, Real.cos t < c → k 0 t = unknotCurve t) ∧
        ∀ t, 0 < Real.cos t → 0 < (k 0 t) 0 := by
  obtain ⟨k, hk, c, hc, hcap, hrest⟩ := exists_isotopic_rightCap K
  refine ⟨k.swapSides, k.isotopic_swapSides.trans hk, -c, by linarith, fun t ht => ?_,
    fun t ht => ?_⟩
  · rw [Link.swapSides_apply, hcap (t + Real.pi) (by rw [Real.cos_add_pi]; linarith), rotZ_pi]
    simp [unknotCurve, Real.cos_add_pi, Real.sin_add_pi]
  · have h := hrest (t + Real.pi) (by rw [Real.cos_add_pi]; linarith)
    rw [Link.swapSides_apply, rotZ_pi]
    simpa using h

/-- Two knots, one running along the unit circle where `cos t > c₁` and lying in `x < 0` where
`cos t < 0`, the other running along the circle where `cos t < c₂` and lying in `x > 0` where
`cos t > 0`, with `c₁ < 0 < c₂`, glue to a knot that follows the first where `cos t ≤ 0` and the
second where `cos t > 0`. -/
theorem exists_glued
    (k₁ k₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) {c₁ c₂ : ℝ}
    (hc₁ : c₁ < 0) (hc₂ : 0 < c₂) (hcap₁ : ∀ t, c₁ < Real.cos t → k₁ 0 t = unknotCurve t)
    (hside₁ : ∀ t, Real.cos t < 0 → (k₁ 0 t) 0 < 0)
    (hcap₂ : ∀ t, Real.cos t < c₂ → k₂ 0 t = unknotCurve t)
    (hside₂ : ∀ t, 0 < Real.cos t → 0 < (k₂ 0 t) 0) :
    ∃ k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      ∀ t, k 0 t = if Real.cos t ≤ 0 then k₁ 0 t else k₂ 0 t := by
  obtain ⟨k, -, hk, -, -⟩ := exists_isotopic_of_capped_families (fun _ => k₁ 0) (fun _ => k₂ 0)
    hc₁ hc₂ ((k₁.contDiff 0).comp contDiff_snd) ((k₂.contDiff 0).comp contDiff_snd)
    (fun _ _ => k₁.periodic 0) (fun _ _ => k₂.periodic 0) (fun _ _ => hcap₁) (fun _ _ => hcap₂)
    (fun _ _ => hside₁) (fun _ _ => hside₂) (fun _ _ t _ => k₁.deriv_ne_zero 0 t)
    (fun _ _ t _ => k₂.deriv_ne_zero 0 t) (fun _ _ s t _ _ h => (k₁.injective h).2)
    (fun _ _ s t _ _ h => (k₂.injective h).2)
  exact ⟨k, hk⟩

end Knot
