/-
The standard rectangles of a matching lie flat after a small horizontal push.
-/
import Canon.Lemmas.Links2.Proofs.StandardTangle.PushMap
import Canon.Lemmas.Manifold.ImmersionInjOn
import Canon.Lemmas.Skein.RelKauffman.CanonBandField

/-!
# The standard rectangles lie flat after a push

The middle part of each standard rectangle of a matching stands upright on the axis of the cylinder.
After a small push along its chord the rectangle can be seen from above without a fold along its
core, if it makes the right number of full turns.

## Main result

* `Published2.Links.StandardTangle.eventually_exists_injOn`: seen from above, the pushed rectangle
  is injective near each point of its core.
-/

open Set Skein Skein.RelKauffmanCylinder
open scoped Manifold ContDiff Topology

namespace Published2.Links.StandardTangle

/-- A map to space whose two partial derivatives at a point have linearly independent horizontal
parts is injective near this point, seen from above. -/
theorem exists_injOn_of_det {F : ℝ × ℝ → E3} (hF : ContDiff ℝ ∞ F) {q : ℝ × ℝ}
    (h : fderiv ℝ F q (1, 0) 0 * fderiv ℝ F q (0, 1) 1 ≠
      fderiv ℝ F q (1, 0) 1 * fderiv ℝ F q (0, 1) 0) :
    ∃ u ∈ 𝓝 q, InjOn (fun p => (F p 0, F p 1)) u := by
  have hd := (hF.differentiable (by simp) q).hasFDerivAt
  have hG : HasFDerivAt (fun p => (F p 0, F p 1))
      (((EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).comp (fderiv ℝ F q)).prod
        ((EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).comp (fderiv ℝ F q))) q :=
    ((EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).hasFDerivAt.comp q hd).prodMk
      ((EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).hasFDerivAt.comp q hd)
  have hsm : ContDiff ℝ 1 fun p => (F p 0, F p 1) :=
    (((EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).contDiff.comp hF).prodMk
      ((EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).contDiff.comp hF)).of_le (by simp)
  have := Manifold.exists_mem_nhdsWithin_injOn_of_injective_fderivWithin convex_univ
    uniqueDiffOn_univ (mem_univ q) hsm.contDiffAt.contDiffWithinAt (by
      rw [fderivWithin_univ, hG.fderiv]
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have hv' : fderiv ℝ F q v = v.1 • fderiv ℝ F q (1, 0) + v.2 • fderiv ℝ F q (0, 1) := by
        rw [← map_smul, ← map_smul, ← map_add]
        simp
      have h0 : fderiv ℝ F q v 0 = 0 := congrArg Prod.fst hv
      have h1 : fderiv ℝ F q v 1 = 0 := congrArg Prod.snd hv
      simp only [hv', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
      have h' := sub_ne_zero.2 h
      refine Prod.ext ((mul_eq_zero.1 ?_).resolve_right h')
        ((mul_eq_zero.1 ?_).resolve_right h')
      · linear_combination fderiv ℝ F q (0, 1) 1 * h0 - fderiv ℝ F q (0, 1) 0 * h1
      · linear_combination fderiv ℝ F q (1, 0) 0 * h1 - fderiv ℝ F q (1, 0) 1 * h0)
  rwa [nhdsWithin_univ] at this

variable {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ} (m : Matching n)

/-- The velocity that the push adds to the core of a rectangle. -/
noncomputable def pushSpeed (θ : Fin (2 * n) → ℝ) (g : Fin (2 * n)) (τ : ℝ) : E3 :=
  deriv (fun τ => push θ m (canonHeight n g τ)) τ

/-- The push of the points of a rectangle depends smoothly on the position along the core. -/
theorem contDiff_push_canonHeight (g : Fin (2 * n)) :
    ContDiff ℝ ∞ fun τ => push θ m (canonHeight n g τ) :=
  (contDiff_push θ m).comp (contDiff_canonHeight n g)

/-- The differential of a pushed rectangle. -/
theorem fderiv_pushMap_canonBand {g : Fin (2 * n)} {γ : ℝ → ℝ} (hγ : ContDiff ℝ ∞ γ) (ε τ : ℝ)
    (v : ℝ × ℝ) :
    fderiv ℝ (fun q => pushMap θ m ε (canonBand (θ g) (θ (m.1 g)) w n g γ q)) (τ, 0) v =
      fderiv ℝ (canonBand (θ g) (θ (m.1 g)) w n g γ) (τ, 0) v + v.1 • ε • pushSpeed m θ g τ := by
  have h1 := ((contDiff_canonBand (θ g) (θ (m.1 g)) w n g hγ).differentiable (by simp)
    (τ, 0)).hasFDerivAt
  have h2 := ((contDiff_push_canonHeight (θ := θ) m g).differentiable (by simp) τ).hasDerivAt
  have h3 := h1.add ((h2.hasFDerivAt.comp (τ, (0 : ℝ)) hasFDerivAt_fst).const_smul ε)
  have h4 : (fun q => pushMap θ m ε (canonBand (θ g) (θ (m.1 g)) w n g γ q)) =
      canonBand (θ g) (θ (m.1 g)) w n g γ +
        ε • ((fun τ => push θ m (canonHeight n g τ)) ∘ Prod.fst) := funext fun q => by
    simp [pushMap, canonBand_apply_two]
  rw [h4, h3.fderiv]
  simp [pushSpeed, smul_comm ε]

/-- Over the middle part of a rectangle the push adds its chord to the velocity of the core. -/
theorem pushSpeed_of_mem (g : Fin (2 * n)) {τ : ℝ} (h : τ ∈ Icc (1 / 8 : ℝ) (7 / 8)) :
    pushSpeed m θ g τ = chord θ m g := by
  have h1 : HasDerivAt (fun τ : ℝ => (τ - 1 / 2) • chord θ m g) (chord θ m g) τ := by
    have := ((hasDerivAt_id' τ).sub_const (1 / 2)).smul_const (chord θ m g)
    rwa [one_smul] at this
  rw [← h1.deriv]
  refine deriv_eq_of_eqOn_Icc (by norm_num)
    ((contDiff_push_canonHeight m g).differentiable (by simp)) (by fun_prop) (fun τ hτ => ?_) h
  beta_reduce
  rw [push_of_mem θ m g (by linarith [hτ.1]) (by linarith [hτ.2]), wave_of_mem hτ.1 hτ.2]

/-- The velocity that the push adds is bounded along the core. -/
theorem exists_abs_pushSpeed_le (g : Fin (2 * n)) :
    ∃ B, ∀ τ ∈ Icc (-(3 / 8) : ℝ) (11 / 8), ∀ i, |pushSpeed m θ g τ i| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((contDiff_push_canonHeight (θ := θ) m g).continuous_deriv (by simp)).continuousOn
  exact ⟨B, fun τ hτ i => (PiLp.norm_apply_le (pushSpeed m θ g τ) i).trans (hB τ hτ)⟩

/-- The radius near the smaller framed point has the slope `-1` up to `1 / 4`. -/
theorem deriv_radLow_of_lt {τ : ℝ} (h : τ < 1 / 4) : deriv radLow τ = -1 := by
  have he : radLow =ᶠ[𝓝 τ] fun τ => 5 / 8 - τ := by
    filter_upwards [Iio_mem_nhds h] with x hx
    exact radLow_of_le (le_of_lt hx)
  rw [he.deriv_eq]
  exact ((hasDerivAt_id' τ).const_sub (5 / 8)).deriv

/-- The slope of the radius near the smaller framed point is not positive. -/
theorem deriv_radLow_nonpos (τ : ℝ) : deriv radLow τ ≤ 0 :=
  (contDiff_radLow.differentiable (by simp) τ).hasDerivAt.nonpos_of_antitone antitone_radLow

/-- The flat twist angle turns the cross-sections from the normal of the first ray to that of the
second one on the side of the normal of the chord. -/
theorem cos_sub_cos_pos {φ S : ℝ} (h0 : 0 < φ) (h1 : φ < 2 * Real.pi) (hS0 : 0 ≤ S) (hS1 : S ≤ 1) :
    0 < Real.cos ((φ - Real.pi) * S) - Real.cos ((φ - Real.pi) * S - φ) := by
  have h2 : 0 < Real.sin (φ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h3 : 0 < Real.sin (φ / 2 - (φ - Real.pi) * S) := by
    have e : φ / 2 - (φ - Real.pi) * S = (1 - S) • (φ / 2) + S • (Real.pi - φ / 2) := by
      simp only [smul_eq_mul]
      ring
    rw [e]
    exact Real.sin_pos_of_mem_Ioo (convex_Ioo 0 Real.pi ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (sub_nonneg.2 hS1) hS0 (sub_add_cancel 1 S))
  have e : Real.cos ((φ - Real.pi) * S) - Real.cos ((φ - Real.pi) * S - φ) =
      2 * (Real.sin (φ / 2 - (φ - Real.pi) * S) * Real.sin (φ / 2)) := by
    rw [Real.cos_sub_cos, show ((φ - Real.pi) * S + ((φ - Real.pi) * S - φ)) / 2 =
      -(φ / 2 - (φ - Real.pi) * S) by ring, Real.sin_neg,
      show ((φ - Real.pi) * S - ((φ - Real.pi) * S - φ)) / 2 = φ / 2 by ring]
    ring
  rw [e]
  positivity

/-- After a small push the core of a standard rectangle with the flat twist angle moves to the right
of the cross-sections. -/
theorem eventually_det_pos (hθ : IsStdAngles θ w) {g : Fin (2 * n)} (hg : g < m.1 g) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ τ ∈ Icc (-(3 / 8) : ℝ) (11 / 8),
      0 < -deriv radLow τ * Real.cos (canonTwist (θ g) (θ (m.1 g)) (-1) τ) +
        deriv radLow (1 - τ) *
          Real.cos (canonTwist (θ g) (θ (m.1 g)) (-1) τ - (θ (m.1 g) - θ g)) -
        ε * (pushSpeed m θ g τ 0 * Real.cos (θ g + canonTwist (θ g) (θ (m.1 g)) (-1) τ) +
          pushSpeed m θ g τ 1 * Real.sin (θ g + canonTwist (θ g) (θ (m.1 g)) (-1) τ)) := by
  set φ := θ (m.1 g) - θ g with hφ
  have hφ0 : 0 < φ := by linarith [hθ.gap _ _ hg, hθ.pos]
  have hφ1 : φ < 2 * Real.pi := by linarith [hθ.wrap g (m.1 g), hθ.pos]
  have hγ (τ : ℝ) : canonTwist (θ g) (θ (m.1 g)) (-1) τ =
      (φ - Real.pi) * Real.smoothTransition (4 * τ - 3 / 2) := by
    rw [canonTwist, hφ]
    push_cast
    ring
  obtain ⟨B, hB⟩ := exists_abs_pushSpeed_le (θ := θ) m g
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * (2 * B) < 1 :=
    (((continuous_id.mul continuous_const).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds).eventually_lt_const one_pos
  filter_upwards [hev, self_mem_nhdsWithin] with ε hε hε0 τ hτ
  have hε0 : 0 < ε := hε0
  have hQ (α : ℝ) : ε * (pushSpeed m θ g τ 0 * Real.cos α + pushSpeed m θ g τ 1 * Real.sin α) <
      1 := by
    have h (i : Fin 3) {x : ℝ} (hx : |x| ≤ 1) : pushSpeed m θ g τ i * x ≤ B := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans (hB τ hτ i)
    have h0 := h 0 (Real.abs_cos_le_one α)
    have h1 := h 1 (Real.abs_sin_le_one α)
    exact (mul_le_mul_of_nonneg_left (by linarith) hε0.le).trans_lt hε
  rcases lt_or_ge τ (1 / 8) with h | h
  · have hγ0 : canonTwist (θ g) (θ (m.1 g)) (-1) τ = 0 := by
      rw [hγ, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
    rw [hγ0, deriv_radLow_of_lt (by linarith), deriv_radLow_of_gt (τ := 1 - τ) (by linarith),
      Real.cos_zero]
    linarith [hQ (θ g + 0)]
  rcases lt_or_ge (7 / 8) τ with h' | h'
  · have hγ0 : canonTwist (θ g) (θ (m.1 g)) (-1) τ = φ - Real.pi := by
      rw [hγ, Real.smoothTransition.one_of_one_le (by linarith), mul_one]
    rw [hγ0, deriv_radLow_of_gt (by linarith), deriv_radLow_of_lt (τ := 1 - τ) (by linarith),
      show φ - Real.pi - φ = -Real.pi by ring, Real.cos_neg, Real.cos_pi]
    linarith [hQ (θ g + (φ - Real.pi))]
  set γ := canonTwist (θ g) (θ (m.1 g)) (-1) τ with hγτ
  have h1 : 0 < Real.cos γ - Real.cos (γ - φ) := by
    rw [hγτ, hγ]
    exact cos_sub_cos_pos hφ0 hφ1 (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
  have h2 : pushSpeed m θ g τ 0 * Real.cos (θ g + γ) + pushSpeed m θ g τ 1 * Real.sin (θ g + γ) =
      Real.cos (γ - φ) - Real.cos γ := by
    have e : Real.cos γ = Real.cos (θ g + γ - θ g) := by rw [add_sub_cancel_left]
    rw [pushSpeed_of_mem m g ⟨h, h'⟩, show γ - φ = θ g + γ - θ (m.1 g) by rw [hφ]; ring,
      Real.cos_sub (θ g + γ), e, Real.cos_sub (θ g + γ) (θ g)]
    simp only [chord, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h3 : 0 ≤ -deriv radLow τ * Real.cos γ + deriv radLow (1 - τ) * Real.cos (γ - φ) := by
    rcases le_or_gt τ (3 / 8) with h4 | h4
    · have hγ0 : γ = 0 := by
        rw [hγτ, hγ, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
      rw [deriv_radLow_of_gt (τ := 1 - τ) (by linarith), hγ0, Real.cos_zero]
      linarith [deriv_radLow_nonpos τ]
    rw [deriv_radLow_of_gt h4]
    rcases lt_or_ge τ (5 / 8) with h5 | h5
    · rw [deriv_radLow_of_gt (τ := 1 - τ) (by linarith)]
      simp
    · have hγ0 : γ - φ = -Real.pi := by
        rw [hγτ, hγ, Real.smoothTransition.one_of_one_le (by linarith)]
        ring
      rw [hγ0, Real.cos_neg, Real.cos_pi]
      linarith [deriv_radLow_nonpos (1 - τ)]
  rw [h2]
  nlinarith [mul_pos hε0 h1]

/-- Seen from above, a standard rectangle with the flat twist angle is injective near each point of
its core after a small push. -/
theorem eventually_exists_injOn (hθ : IsStdAngles θ w) {g : Fin (2 * n)} (hg : g < m.1 g) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ τ ∈ Icc (-(3 / 8) : ℝ) (11 / 8), ∃ u ∈ 𝓝 (τ, (0 : ℝ)),
      InjOn (fun q =>
        (pushMap θ m ε (canonBand (θ g) (θ (m.1 g)) w n g (canonTwist (θ g) (θ (m.1 g)) (-1)) q) 0,
        pushMap θ m ε (canonBand (θ g) (θ (m.1 g)) w n g (canonTwist (θ g) (θ (m.1 g)) (-1)) q) 1))
        u := by
  have hγ := isTwistAngle_canonTwist (θ g) (θ (m.1 g)) (-1)
  filter_upwards [eventually_det_pos m hθ hg] with ε hε τ hτ
  refine exists_injOn_of_det ((contDiff_pushMap_right θ m ε).comp
    (contDiff_canonBand (θ g) (θ (m.1 g)) w n g hγ.1)) (sub_ne_zero.1 ?_)
  have h := mul_pos (canonSpeed_pos hθ.pos τ) (hε τ hτ)
  simp only [Function.comp_def, fderiv_pushMap_canonBand m hγ.1, fderiv_canonBand_one_zero hγ.1,
    fderiv_canonBand_zero_one hγ]
  refine ne_of_gt (h.trans_eq ?_)
  set γ := canonTwist (θ g) (θ (m.1 g)) (-1) τ
  have e1 : Real.cos γ = Real.cos (θ g + γ - θ g) := by rw [add_sub_cancel_left]
  have e2 : Real.cos (γ - (θ (m.1 g) - θ g)) = Real.cos (θ g + γ - θ (m.1 g)) := by
    congr 1
    ring
  rw [e1, e2, Real.cos_sub, Real.cos_sub]
  simp [canonDir]
  ring

end Published2.Links.StandardTangle
