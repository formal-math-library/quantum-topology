/-
The second derivative of the transport along a path of an imaginary quaternion-valued function.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.Transport

/-!
# The second derivative of the transport

The derivative of the transport at the time one is differentiable in the function, with a
derivative that is Lipschitz; all errors are bounded by integrals over the unit interval.

## Main definition

* `FurtherProofs.PropertyP.transportDeriv₂ b c a`: the second derivative.

## Main results

* `FurtherProofs.PropertyP.IsImaginaryPath.norm_transportDeriv_add_sub_sub_le`,
  `FurtherProofs.PropertyP.IsImaginaryPath.norm_transportDeriv₂_add_sub_le`,
  `FurtherProofs.PropertyP.IsImaginaryPath.norm_transportDeriv_secondDifference_le`: the
  estimates.
-/

open scoped Quaternion
open Set MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {a b c d : ℝ → ℍ[ℝ]}

/-- The second derivative of the transport at zero, on continuous functions. -/
def pathPairing (c a : ℝ → ℍ[ℝ]) : ℍ[ℝ] :=
  (∫ s in (0 : ℝ)..1, c s) * (∫ s in (0 : ℝ)..1, a s) -
    ∫ s in (0 : ℝ)..1, ((∫ r in (0 : ℝ)..s, c r) * a s - a s * ∫ r in (0 : ℝ)..s, c r)

/-- The second derivative at `b`, in the directions `c` and `a`, of the transport at the time
one. -/
def transportDeriv₂ (b c a : ℝ → ℍ[ℝ]) : ℍ[ℝ] :=
  transport b 1 * pathPairing (dressed b c) (dressed b a)

theorem continuous_primitive (hc : Continuous c) : Continuous fun s => ∫ r in (0 : ℝ)..s, c r :=
  intervalIntegral.continuous_primitive (fun _ _ => hc.intervalIntegrable _ _) 0

theorem norm_primitive_le (hc : Continuous c) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖∫ r in (0 : ℝ)..s, c r‖ ≤ pathSize c :=
  (intervalIntegral.norm_integral_le_integral_norm hs.1).trans (norm_integral_le_pathSize hc hs)

theorem continuous_bracket (hc : Continuous c) (ha : Continuous a) : Continuous fun s =>
    (∫ r in (0 : ℝ)..s, c r) * a s - a s * ∫ r in (0 : ℝ)..s, c r :=
  ((continuous_primitive hc).mul ha).sub (ha.mul (continuous_primitive hc))

theorem norm_pathPairing_le (hc : Continuous c) (ha : Continuous a) :
    ‖pathPairing c a‖ ≤ 3 * pathSize c * pathSize a := by
  have h1 : ‖∫ s in (0 : ℝ)..1, ((∫ r in (0 : ℝ)..s, c r) * a s - a s * ∫ r in (0 : ℝ)..s, c r)‖ ≤
      2 * pathSize c * pathSize a :=
    norm_integral_le_of_norm_le (continuous_bracket hc ha) ha fun s hs => by
      have h := mul_le_mul_of_nonneg_right (norm_primitive_le hc hs) (norm_nonneg (a s))
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      nlinarith
  have h2 := mul_le_mul (norm_primitive_le hc (s := 1) ⟨zero_le_one, le_rfl⟩)
    (norm_primitive_le ha (s := 1) ⟨zero_le_one, le_rfl⟩) (norm_nonneg _) (pathSize_nonneg c)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  linarith

theorem pathPairing_add_left (hc : Continuous c) (hd : Continuous d) (ha : Continuous a) :
    pathPairing (c + d) a = pathPairing c a + pathPairing d a := by
  have h : ∀ s, ∫ r in (0 : ℝ)..s, (c + d) r = (∫ r in (0 : ℝ)..s, c r) + ∫ r in (0 : ℝ)..s, d r :=
    fun s => intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hd.intervalIntegrable _ _)
  have h1 := intervalIntegral.integral_add (μ := volume)
    ((continuous_bracket hc ha).intervalIntegrable 0 1)
    ((continuous_bracket hd ha).intervalIntegrable 0 1)
  have h2 : ∫ s in (0 : ℝ)..1, ((∫ r in (0 : ℝ)..s, (c + d) r) * a s -
      a s * ∫ r in (0 : ℝ)..s, (c + d) r) = _ :=
    (intervalIntegral.integral_congr fun s _ => by
      simp only [h]
      noncomm_ring).trans h1
  rw [pathPairing, pathPairing, pathPairing, h2, h]
  noncomm_ring

theorem pathPairing_add_right (hc : Continuous c) (ha : Continuous a) (hb : Continuous b) :
    pathPairing c (a + b) = pathPairing c a + pathPairing c b := by
  have h1 := intervalIntegral.integral_add (μ := volume)
    ((continuous_bracket hc ha).intervalIntegrable 0 1)
    ((continuous_bracket hc hb).intervalIntegrable 0 1)
  have h2 : ∫ s in (0 : ℝ)..1, ((∫ r in (0 : ℝ)..s, c r) * (a + b) s -
      (a + b) s * ∫ r in (0 : ℝ)..s, c r) = _ :=
    (intervalIntegral.integral_congr fun s _ => by
      simp only [Pi.add_apply]
      noncomm_ring).trans h1
  have h : ∫ s in (0 : ℝ)..1, (a + b) s = (∫ s in (0 : ℝ)..1, a s) + ∫ s in (0 : ℝ)..1, b s :=
    intervalIntegral.integral_add (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _)
  rw [pathPairing, pathPairing, pathPairing, h2, h]
  noncomm_ring

namespace IsImaginaryPath

theorem star_primitive (hb : IsImaginaryPath b) (s : ℝ) :
    star (∫ r in (0 : ℝ)..s, b r) = -∫ r in (0 : ℝ)..s, b r := by
  have h := conjugation.intervalIntegral_comp_comm (hb.continuous.intervalIntegrable 0 s)
    (μ := volume)
  refine h.symm.trans ?_
  rw [← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun r _ => Quaternion.star_eq_neg.2 (hb.re r)

/-- A dressed function to first order. -/
theorem norm_dressed_sub_sub_le (hb : IsImaginaryPath b) (a : ℝ → ℍ[ℝ]) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖dressed b a s - a s - ((∫ r in (0 : ℝ)..s, b r) * a s - a s * ∫ r in (0 : ℝ)..s, b r)‖ ≤
      3 * pathSize b ^ 2 * ‖a s‖ := by
  have h1 := hb.norm_transport_sub_one_le hs
  have h2 : ‖star (transport b s) - 1‖ ≤ pathSize b := by
    rw [← star_one, ← star_sub, Quaternion.norm_star]
    exact h1
  have h3 := hb.norm_transport_sub_one_add_le hs
  have h4 : ‖star (transport b s) - 1 - ∫ r in (0 : ℝ)..s, b r‖ ≤ pathSize b ^ 2 := by
    have h : star (transport b s) - 1 - ∫ r in (0 : ℝ)..s, b r =
        star (transport b s - 1 + ∫ r in (0 : ℝ)..s, b r) := by
      rw [star_add, star_sub, star_one, hb.star_primitive, sub_eq_add_neg]
    rw [h, Quaternion.norm_star]
    exact h3
  have h5 : dressed b a s - a s -
      ((∫ r in (0 : ℝ)..s, b r) * a s - a s * ∫ r in (0 : ℝ)..s, b r) =
      (star (transport b s) - 1 - ∫ r in (0 : ℝ)..s, b r) * a s +
        a s * (transport b s - 1 + ∫ r in (0 : ℝ)..s, b r) +
        (star (transport b s) - 1) * a s * (transport b s - 1) := by
    rw [dressed]
    noncomm_ring
  rw [h5]
  refine (norm_add₃_le).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul]
  have h6 := mul_le_mul_of_nonneg_right h4 (norm_nonneg (a s))
  have h7 := mul_le_mul_of_nonneg_right h3 (norm_nonneg (a s))
  have h8 := mul_le_mul_of_nonneg_right (mul_le_mul h2 h1 (norm_nonneg _) (pathSize_nonneg b))
    (norm_nonneg (a s))
  nlinarith

/-- **The derivative of the transport is differentiable.** -/
theorem norm_transportDeriv_add_sub_sub_le (hb : IsImaginaryPath b) (hc : IsImaginaryPath c)
    (ha : IsImaginaryPath a) :
    ‖transportDeriv (b + c) a - transportDeriv b a - transportDeriv₂ b c a‖ ≤
      6 * pathSize c ^ 2 * pathSize a := by
  have hcd := hb.dress hc
  have had := hb.dress ha
  have hcad := hcd.dress had
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hbr := continuous_bracket hcd.continuous had.continuous
  have hsub : Continuous fun s => dressed (dressed b c) (dressed b a) s - dressed b a s :=
    hcad.continuous.sub had.continuous
  have h1 : ‖∫ s in (0 : ℝ)..1, (dressed (dressed b c) (dressed b a) s - dressed b a s)‖ ≤
      2 * pathSize c * pathSize a := by
    rw [← hb.pathSize_dressed a, ← hb.pathSize_dressed c]
    exact norm_integral_le_of_norm_le hsub had.continuous fun s hs => hcd.norm_dressed_sub_le _ hs
  have h2 : ‖∫ s in (0 : ℝ)..1, (dressed (dressed b c) (dressed b a) s - dressed b a s -
      ((∫ r in (0 : ℝ)..s, dressed b c r) * dressed b a s -
        dressed b a s * ∫ r in (0 : ℝ)..s, dressed b c r))‖ ≤ 3 * pathSize c ^ 2 * pathSize a := by
    rw [← hb.pathSize_dressed a, ← hb.pathSize_dressed c]
    exact norm_integral_le_of_norm_le (hsub.sub hbr) had.continuous
      fun s hs => hcd.norm_dressed_sub_sub_le _ hs
  rw [intervalIntegral.integral_sub (hsub.intervalIntegrable _ _)
    (hbr.intervalIntegrable _ _)] at h2
  rw [intervalIntegral.integral_sub (hcad.continuous.intervalIntegrable _ _)
    (had.continuous.intervalIntegrable _ _)] at h1 h2
  have h3 := hcd.norm_transport_sub_one_le h01
  have h4 := hcd.norm_transport_sub_one_add_le h01
  rw [hb.pathSize_dressed] at h3 h4
  have h5 := hb.norm_integral_dressed_le ha h01
  have h6 : transportDeriv (b + c) a - transportDeriv b a - transportDeriv₂ b c a =
      -(transport b 1 *
      ((transport (dressed b c) 1 - 1 + ∫ s in (0 : ℝ)..1, dressed b c s) *
          (∫ s in (0 : ℝ)..1, dressed b a s) +
        (transport (dressed b c) 1 - 1) *
          ((∫ s in (0 : ℝ)..1, dressed (dressed b c) (dressed b a) s) -
            ∫ s in (0 : ℝ)..1, dressed b a s) +
        ((∫ s in (0 : ℝ)..1, dressed (dressed b c) (dressed b a) s) -
            (∫ s in (0 : ℝ)..1, dressed b a s) -
          ∫ s in (0 : ℝ)..1, ((∫ r in (0 : ℝ)..s, dressed b c r) * dressed b a s -
            dressed b a s * ∫ r in (0 : ℝ)..s, dressed b c r)))) := by
    simp only [transportDeriv, transportDeriv₂, pathPairing, hb.transport_add hc,
      hb.dressed_add_left hc]
    noncomm_ring
  rw [h6, norm_neg, norm_mul, hb.norm_transport, one_mul]
  refine (norm_add₃_le).trans ?_
  rw [norm_mul, norm_mul]
  have h7 := mul_le_mul h4 h5 (norm_nonneg _) (sq_nonneg _)
  have h8 := mul_le_mul h3 h1 (norm_nonneg _) (pathSize_nonneg c)
  nlinarith

/-- **The second derivative is Lipschitz.** -/
theorem norm_transportDeriv₂_add_sub_le (hb : IsImaginaryPath b) (hd : IsImaginaryPath d)
    (hc : IsImaginaryPath c) (ha : IsImaginaryPath a) :
    ‖transportDeriv₂ (b + d) c a - transportDeriv₂ b c a‖ ≤
      15 * pathSize d * pathSize c * pathSize a := by
  have hdd := hb.dress hd
  have hcd := hb.dress hc
  have had := hb.dress ha
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have key : ∀ {f : ℝ → ℍ[ℝ]}, IsImaginaryPath f →
      pathSize (dressed (dressed b d) f - f) ≤ 2 * pathSize d * pathSize f := fun {f} hf => by
    rw [← hb.pathSize_dressed d]
    exact pathSize_le_of_norm_le ((hdd.dress hf).continuous.sub hf.continuous) hf.continuous
      fun s hs => hdd.norm_dressed_sub_le _ hs
  have e : ∀ f : ℝ → ℍ[ℝ], dressed (dressed b d) f = f + (dressed (dressed b d) f - f) :=
    fun f => by abel
  have hsub : ∀ {f : ℝ → ℍ[ℝ]}, IsImaginaryPath f → Continuous (dressed (dressed b d) f - f) :=
    fun hf => (hdd.dress hf).continuous.sub hf.continuous
  have h1 : transportDeriv₂ (b + d) c a - transportDeriv₂ b c a = transport b 1 *
      ((transport (dressed b d) 1 - 1) * pathPairing (dressed b c) (dressed b a) +
        transport (dressed b d) 1 *
          (pathPairing (dressed (dressed b d) (dressed b c) - dressed b c) (dressed b a) +
            pathPairing (dressed (dressed b d) (dressed b c))
              (dressed (dressed b d) (dressed b a) - dressed b a))) := by
    have h2 : pathPairing (dressed (dressed b d) (dressed b c))
        (dressed (dressed b d) (dressed b a)) = pathPairing (dressed b c) (dressed b a) +
          pathPairing (dressed (dressed b d) (dressed b c) - dressed b c) (dressed b a) +
            pathPairing (dressed (dressed b d) (dressed b c))
              (dressed (dressed b d) (dressed b a) - dressed b a) := by
      rw [← pathPairing_add_left hcd.continuous (hsub hcd) had.continuous, ← e,
        ← pathPairing_add_right (hdd.dress hcd).continuous had.continuous (hsub had), ← e]
    have h3 : ∀ f, dressed (b + d) f = dressed (dressed b d) (dressed b f) := fun f =>
      funext fun s => hb.dressed_add_left hd f s
    simp only [transportDeriv₂, hb.transport_add hd, h3, h2]
    noncomm_ring
  rw [h1, norm_mul, hb.norm_transport, one_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, hdd.norm_transport, one_mul]
  have h4 := hdd.norm_transport_sub_one_le h01
  have h5 := norm_pathPairing_le hcd.continuous had.continuous
  have h6 := norm_pathPairing_le (hsub hcd) had.continuous
  have h7 := norm_pathPairing_le (hdd.dress hcd).continuous (hsub had)
  have h8 := key hcd
  have h9 := key had
  rw [hdd.pathSize_dressed] at h7
  rw [hb.pathSize_dressed] at h4 h5 h6 h7 h8 h9
  rw [hb.pathSize_dressed] at h5
  have hd0 := pathSize_nonneg d
  have hc0 := pathSize_nonneg c
  have ha0 := pathSize_nonneg a
  have h10 := norm_add_le
    (pathPairing (dressed (dressed b d) (dressed b c) - dressed b c) (dressed b a))
    (pathPairing (dressed (dressed b d) (dressed b c))
      (dressed (dressed b d) (dressed b a) - dressed b a))
  have h11 := mul_le_mul h4 h5 (norm_nonneg _) hd0
  have h12 := mul_le_mul_of_nonneg_right h8 ha0
  have h13 := mul_le_mul_of_nonneg_left h9 hc0
  nlinarith

/-- **The second differences of the derivative.** -/
theorem norm_transportDeriv_secondDifference_le (hb : IsImaginaryPath b) (hc : IsImaginaryPath c)
    (hd : IsImaginaryPath d) (ha : IsImaginaryPath a) :
    ‖transportDeriv (b + c + d) a - transportDeriv (b + c) a - transportDeriv (b + d) a +
        transportDeriv b a‖ ≤ 27 * pathSize c * pathSize d * pathSize a := by
  wlog h : pathSize d ≤ pathSize c generalizing c d
  · refine le_trans (le_of_eq (congrArg _ ?_)) ((this hd hc (le_of_not_ge h)).trans_eq (by ring))
    rw [add_right_comm b d c]
    abel
  have h1 := (hb.add hc).norm_transportDeriv_add_sub_sub_le hd ha
  have h2 := hb.norm_transportDeriv_add_sub_sub_le hd ha
  have h3 := hb.norm_transportDeriv₂_add_sub_le hc hd ha
  have h4 : pathSize d ^ 2 * pathSize a ≤ pathSize c * pathSize d * pathSize a := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (pathSize_nonneg d))
      (pathSize_nonneg a)
  have h5 : transportDeriv (b + c + d) a - transportDeriv (b + c) a - transportDeriv (b + d) a +
      transportDeriv b a = transportDeriv (b + c + d) a - transportDeriv (b + c) a -
        transportDeriv₂ (b + c) d a - (transportDeriv (b + d) a - transportDeriv b a -
          transportDeriv₂ b d a) + (transportDeriv₂ (b + c) d a - transportDeriv₂ b d a) := by abel
  rw [h5]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
  linarith

end IsImaginaryPath

end FurtherProofs.PropertyP
