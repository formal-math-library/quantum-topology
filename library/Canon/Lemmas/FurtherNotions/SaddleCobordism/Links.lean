/-
A saddle between one circle and two circles in a small sphere beside the Hopf link of two great
circles of the 3-sphere: the links with an arc at its two ends.
-/
import Canon.InstantonFloer.Meridian
import Canon.Lemmas.InstantonFloer.GreatHopf
import Canon.Lemmas.InstantonFloer.SphereIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A saddle beside the Hopf link

The unit quaternions `x` with `(3 x₁ + 4 x₃) / 5 = 12 / 13` are a small round sphere, which does not
meet the two great circles `z₁ = 0` and `z₂ = 0` nor the arc between them.  On it the equation
`(1 - τ) (13 / 5) x₀ + τ (1 - (13 x₂ / 3)²) = 0` gives one circle for `τ = 0` and two circles for
`τ = 1`, and between them there is one saddle, for `τ = 1 / 2`.

## Main definitions

* `FurtherNotions.SaddleCobordism.saddle`: the surface in `ℝ × S³` that consists of the cylinder over
  the two great circles and of the saddle.
* `FurtherNotions.SaddleCobordism.oneRing`, `FurtherNotions.SaddleCobordism.twoRings`: the links with an arc
  at its two ends, with three and with four components.

## Main results

* `FurtherNotions.SaddleCobordism.preimage_saddle_of_nonpos`,
  `FurtherNotions.SaddleCobordism.preimage_saddle_of_one_le`: these links are the slices of the surface
  on its two ends.
-/

open scoped Manifold ContDiff Quaternion
open Metric SingularInstanton

noncomputable section

namespace FurtherNotions.SaddleCobordism

/-! ### The equations -/

/-- A smooth time that is `0` up to `t = 0` and `1` from `t = 1` on, and `t` on `[1/4, 3/4]`. -/
def clock (t : ℝ) : ℝ :=
  Real.smoothTransition (4 * t) * (1 - Real.smoothTransition (4 * (1 - t)) * (1 - t))

/-- The height of a quaternion over the great sphere `3 x₁ + 4 x₃ = 0`. -/
def height (x : ℍ[ℝ]) : ℝ := (3 * x.imI + 4 * x.imK) / 5

/-- The function on the small sphere whose zeros are the moving circles. -/
def level (τ : ℝ) (x : ℍ[ℝ]) : ℝ :=
  (1 - τ) * (13 / 5 * x.re) + τ * (1 - (13 / 3 * x.imJ) ^ 2)

/-- The surface: the cylinder over the two great circles and the saddle in the small sphere. -/
def saddle : Set (ℝ × ℍ[ℝ]) :=
  {p | ‖p.2‖ = 1 ∧ (hopfFn p.2 = 0 ∨ height p.2 = 12 / 13 ∧ level (clock p.1) p.2 = 0)}

/-- The height is continuous. -/
theorem continuous_height : Continuous height :=
  ((continuous_const.mul Quaternion.continuous_imI).add
    (continuous_const.mul Quaternion.continuous_imK)).div_const 5

/-- Up to the time `0` the clock stands at `0`. -/
theorem clock_of_nonpos {t : ℝ} (ht : t ≤ 0) : clock t = 0 := by
  rw [clock, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

/-- From the time `1` on the clock stands at `1`. -/
theorem clock_of_one_le {t : ℝ} (ht : 1 ≤ t) : clock t = 1 := by
  rw [clock, Real.smoothTransition.zero_of_nonpos (x := 4 * (1 - t)) (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), zero_mul, sub_zero, one_mul]

/-- In the middle the clock shows the time. -/
theorem clock_eq {t : ℝ} (h₁ : 1 / 4 ≤ t) (h₂ : t ≤ 3 / 4) : clock t = t := by
  rw [clock, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The clock is smooth. -/
theorem contDiff_clock : ContDiff ℝ ∞ clock := by
  have h : ContDiff ℝ ∞ fun t : ℝ => 1 - t := contDiff_const.sub contDiff_id
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul
    (contDiff_const.sub ((Real.smoothTransition.contDiff.comp (contDiff_const.mul h)).mul h))

/-- The clock runs from `0` to `1`. -/
theorem clock_mem (t : ℝ) : clock t ∈ Set.Icc (0 : ℝ) 1 := by
  rcases le_total t 0 with h | h
  · rw [clock_of_nonpos h]
    norm_num
  rcases le_total 1 t with h' | h'
  · rw [clock_of_one_le h']
    norm_num
  have h1 := Real.smoothTransition.nonneg (4 * t)
  have h2 := Real.smoothTransition.le_one (4 * t)
  have h3 := Real.smoothTransition.nonneg (4 * (1 - t))
  have h4 := Real.smoothTransition.le_one (4 * (1 - t))
  have h5 : Real.smoothTransition (4 * (1 - t)) * (1 - t) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg h3 (by linarith), mul_le_one₀ h4 (by linarith) (by linarith)⟩
  exact ⟨mul_nonneg h1 (by linarith [h5.2]), mul_le_one₀ h2 (by linarith [h5.2])
    (by linarith [h5.1])⟩

/-- The clock shows `1 / 2` at the time `1 / 2` only. -/
theorem eq_half_of_clock_eq {t : ℝ} (h : clock t = 1 / 2) : t = 1 / 2 := by
  rcases lt_or_ge t (1 / 4) with h1 | h1
  · rcases le_total t 0 with h0 | h0
    · rw [clock_of_nonpos h0] at h
      norm_num at h
    · rw [clock, Real.smoothTransition.one_of_one_le (x := 4 * (1 - t)) (by linarith)] at h
      nlinarith [Real.smoothTransition.nonneg (4 * t), Real.smoothTransition.le_one (4 * t)]
  rcases lt_or_ge (3 / 4) t with h2 | h2
  · rcases le_total 1 t with h0 | h0
    · rw [clock_of_one_le h0] at h
      norm_num at h
    · rw [clock, Real.smoothTransition.one_of_one_le (x := 4 * t) (by linarith)] at h
      nlinarith [Real.smoothTransition.nonneg (4 * (1 - t)),
        Real.smoothTransition.le_one (4 * (1 - t))]
  · rwa [clock_eq h1 h2] at h

/-- The square of the norm of a quaternion. -/
theorem norm_sq_eq (x : ℍ[ℝ]) :
    ‖x‖ ^ 2 = x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']

/-! ### The circles -/

/-- The curve `t ↦ (p cos t, 36/65 + (4/5) ρ sin t, q + r cos t, 48/65 - (3/5) ρ sin t)` in the
space of height `12/13`. -/
def ring (p q r ρ t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[p * Real.cos t, 36 / 65 + 4 / 5 * (ρ * Real.sin t), q + r * Real.cos t,
    48 / 65 - 3 / 5 * (ρ * Real.sin t)]

/-- The curve has the height `12/13`. -/
theorem height_ring (p q r ρ t : ℝ) : height (toQuaternion (ring p q r ρ t)) = 12 / 13 := by
  show (3 * (36 / 65 + 4 / 5 * (ρ * Real.sin t)) + 4 * (48 / 65 - 3 / 5 * (ρ * Real.sin t))) / 5 =
    12 / 13
  ring

/-- The curve is smooth. -/
theorem contDiff_ring (p q r ρ : ℝ) : ContDiff ℝ ∞ (ring p q r ρ) := by
  rw [contDiff_euclidean]
  intro j
  fin_cases j
  · exact contDiff_const.mul Real.contDiff_cos
  · exact contDiff_const.add (contDiff_const.mul (contDiff_const.mul Real.contDiff_sin))
  · exact contDiff_const.add (contDiff_const.mul Real.contDiff_cos)
  · exact contDiff_const.sub (contDiff_const.mul (contDiff_const.mul Real.contDiff_sin))

/-- The curve has the period `2π`. -/
theorem periodic_ring (p q r ρ : ℝ) : Function.Periodic (ring p q r ρ) (2 * Real.pi) := fun t => by
  simp only [ring, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The velocity of the curve. -/
theorem hasDerivAt_ring (p q r ρ t : ℝ) : HasDerivAt (ring p q r ρ)
    (!₂[-(p * Real.sin t), 4 / 5 * (ρ * Real.cos t), -(r * Real.sin t),
      -(3 / 5 * (ρ * Real.cos t))] : EuclideanSpace ℝ (Fin 4)) t := by
  have hc := Real.hasDerivAt_cos t
  have hs := Real.hasDerivAt_sin t
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact (hc.const_mul p).congr_deriv (mul_neg _ _)
  · exact ((hs.const_mul ρ).const_mul (4 / 5)).const_add (36 / 65)
  · exact ((hc.const_mul r).const_add q).congr_deriv (mul_neg _ _)
  · exact ((hs.const_mul ρ).const_mul (3 / 5)).const_sub (48 / 65)

/-- The curve lies on the unit sphere when its parameters fit. -/
theorem ring_mem_sphere {p q r ρ : ℝ} (h₁ : p ^ 2 + r ^ 2 = ρ ^ 2) (h₂ : q * r = 0)
    (h₃ : q ^ 2 + ρ ^ 2 = 25 / 169) (t : ℝ) :
    ring p q r ρ t ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have h : ‖ring p q r ρ t‖ ^ 2 = 1 ^ 2 := by
    rw [Knot.norm_sq_eq_sum_four]
    show (p * Real.cos t) ^ 2 + (36 / 65 + 4 / 5 * (ρ * Real.sin t)) ^ 2 +
      (q + r * Real.cos t) ^ 2 + (48 / 65 - 3 / 5 * (ρ * Real.sin t)) ^ 2 = 1 ^ 2
    linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq t + Real.cos t ^ 2 * h₁ +
      2 * Real.cos t * h₂ + h₃
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h

/-- The velocity of the curve is nowhere zero. -/
theorem deriv_ring_ne_zero {p q r ρ : ℝ} (h₁ : p ^ 2 + r ^ 2 = ρ ^ 2) (hρ : ρ ≠ 0) (t : ℝ) :
    deriv (ring p q r ρ) t ≠ 0 := by
  rw [(hasDerivAt_ring p q r ρ t).deriv]
  intro h
  have h0 : -(p * Real.sin t) = 0 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0) h
  have h1 : 4 / 5 * (ρ * Real.cos t) = 0 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 1) h
  have h2 : -(r * Real.sin t) = 0 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 2) h
  refine hρ (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  linear_combination (-(p * Real.sin t)) * h0 - (r * Real.sin t) * h2 +
    (5 / 4 * ρ * Real.cos t) * h1 - ρ ^ 2 * Real.sin_sq_add_cos_sq t - Real.sin t ^ 2 * h₁

/-- Two parameters of one point of the curve differ by a multiple of `2π`. -/
theorem exists_int_of_ring_eq {p q r ρ : ℝ} (h₁ : p ^ 2 + r ^ 2 = ρ ^ 2) (hρ : ρ ≠ 0) {s t : ℝ}
    (h : ring p q r ρ s = ring p q r ρ t) : ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : p * Real.cos s = p * Real.cos t :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0) h
  have h1 : 36 / 65 + 4 / 5 * (ρ * Real.sin s) = 36 / 65 + 4 / 5 * (ρ * Real.sin t) :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 1) h
  have h2 : q + r * Real.cos s = q + r * Real.cos t :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 2) h
  refine Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (mul_left_cancel₀ (pow_ne_zero 2 hρ) ?_)
    (mul_left_cancel₀ hρ (by linarith))
  linear_combination p * h0 + r * h2 - (Real.cos s - Real.cos t) * h₁

/-- The curve as a knot in the 3-sphere. -/
def ringKnot (p q r ρ : ℝ) (h₁ : p ^ 2 + r ^ 2 = ρ ^ 2) (h₂ : q * r = 0)
    (h₃ : q ^ 2 + ρ ^ 2 = 25 / 169) (hρ : ρ ≠ 0) :
    Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
  Knot.Link.ofSphereCurve (fun _ => ring p q r ρ) (fun _ => contDiff_ring p q r ρ)
    (fun _ => ring_mem_sphere h₁ h₂ h₃) (fun _ => periodic_ring p q r ρ)
    (fun _ => deriv_ring_ne_zero h₁ hρ)
    fun _ _ _ _ h => ⟨Subsingleton.elim _ _, exists_int_of_ring_eq h₁ hρ h⟩

/-! ### The links with an arc -/

/-- A link with an arc together with a knot that meets neither the link nor the arc. -/
def addKnot {n : ℕ} (Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (C : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : ∀ i s t, Γ.link i s ≠ C 0 t) (h' : ∀ s t, Γ.arc s ≠ C 0 t) :
    ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) :=
  { Γ with
    link := Γ.link.snoc C h
    arc_ne_link := fun s hs i t => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Knot.Link.snoc_last]
        exact h' s t
      · rw [Knot.Link.snoc_castSucc]
        exact Γ.arc_ne_link s hs i t
    exists_ends := by
      obtain ⟨i, j, s, t, hij, h0⟩ := Γ.exists_ends
      refine ⟨i.castSucc, j.castSucc, s, t, (Fin.castSucc_injective n).ne hij, ?_⟩
      rwa [Knot.Link.snoc_castSucc, Knot.Link.snoc_castSucc] }

/-- The points of a link with one more knot. -/
theorem exists_eq_addKnot_iff {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {C : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {h : ∀ i s t, Γ.link i s ≠ C 0 t} {h' : ∀ s t, Γ.arc s ≠ C 0 t} {x : ℍ[ℝ]} :
    (∃ i t, x = toQuaternion ((addKnot Γ C h h').link i t)) ↔
      (∃ i t, x = toQuaternion (Γ.link i t)) ∨ ∃ t, x = toQuaternion (C 0 t) := by
  constructor
  · rintro ⟨i, t, rfl⟩
    refine Fin.lastCases ?_ (fun i => ?_) i
    · exact .inr ⟨t, congrArg (fun f : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        toQuaternion (f t)) (Knot.Link.snoc_last Γ.link C h)⟩
    · exact .inl ⟨i, t, congrArg (fun f : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        toQuaternion (f t)) (Knot.Link.snoc_castSucc Γ.link C h i)⟩
  · rintro (⟨i, t, rfl⟩ | ⟨t, rfl⟩)
    · exact ⟨i.castSucc, t, congrArg (fun f : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        toQuaternion (f t)) (Knot.Link.snoc_castSucc Γ.link C h i).symm⟩
    · exact ⟨Fin.last n, t, congrArg (fun f : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        toQuaternion (f t)) (Knot.Link.snoc_last Γ.link C h).symm⟩

/-- The great circles lie below the small sphere. -/
theorem height_lt {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (h : hopfFn x = 0) : height x < 12 / 13 := by
  have hn := norm_sq_eq x
  rw [hx] at hn
  rw [height]
  rcases mul_eq_zero.1 h with h | h
  · have h1 : x.imI = 0 := congrArg Complex.im h
    rw [h1]
    nlinarith [sq_nonneg x.re, sq_nonneg x.imJ, sq_nonneg (x.imK - 1)]
  · have h1 : x.imK = 0 := congrArg Complex.im h
    rw [h1]
    nlinarith [sq_nonneg x.re, sq_nonneg x.imJ, sq_nonneg (x.imI - 1)]

/-- The great circles, as a link, lie below the small sphere. -/
theorem height_greatHopf_lt (i : Fin 2) (s : ℝ) :
    height (toQuaternion (greatHopf.link i s)) < 12 / 13 := by
  have hx : ‖toQuaternion (greatHopf.link i s)‖ = 1 := by
    rw [norm_toQuaternion]
    exact mem_sphere_zero_iff_norm.1 (greatHopf.link i s).2
  exact height_lt hx ((exists_eq_greatHopf_link_iff hx).1 ⟨i, s, rfl⟩)

section Disjoint

variable {p q r ρ : ℝ} (h₁ : p ^ 2 + r ^ 2 = ρ ^ 2) (h₂ : q * r = 0)
  (h₃ : q ^ 2 + ρ ^ 2 = 25 / 169) (hρ : ρ ≠ 0)

/-- The great circles do not meet the circles in the small sphere. -/
theorem greatHopf_link_ne_ringKnot (i : Fin 2) (s t : ℝ) :
    greatHopf.link i s ≠ ringKnot p q r ρ h₁ h₂ h₃ hρ 0 t := fun h => by
  have h1 := height_greatHopf_lt i s
  rw [h] at h1
  exact h1.ne (height_ring p q r ρ t)

/-- The arc between the great circles does not meet the circles in the small sphere. -/
theorem greatHopf_arc_ne_ringKnot (s t : ℝ) :
    greatHopf.arc s ≠ ringKnot p q r ρ h₁ h₂ h₃ hρ 0 t := fun h => by
  have h1 : height (toQuaternion (greatArc s)) = 12 / 13 :=
    (congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => height (toQuaternion x)) h).trans
      (height_ring p q r ρ t)
  have h2 : height (toQuaternion (greatArc s)) = (3 * 0 + 4 * 0) / 5 := rfl
  norm_num [h2] at h1

end Disjoint

/-- The Hopf link with its arc and one circle in the small sphere. -/
def oneRing : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3 :=
  addKnot greatHopf
    (ringKnot 0 0 (5 / 13) (5 / 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (greatHopf_link_ne_ringKnot _ _ _ _) (greatHopf_arc_ne_ringKnot _ _ _ _)

/-- The Hopf link with its arc and the first of the two circles. -/
def firstRing : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3 :=
  addKnot greatHopf
    (ringKnot (4 / 13) (3 / 13) 0 (4 / 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (greatHopf_link_ne_ringKnot _ _ _ _) (greatHopf_arc_ne_ringKnot _ _ _ _)

/-- The points of the link with the first of the two circles. -/
theorem exists_firstRing {x : ℍ[ℝ]} : (∃ i t, x = toQuaternion (firstRing.link i t)) ↔
    (∃ i t, x = toQuaternion (greatHopf.link i t)) ∨
      ∃ t, x = toQuaternion (ring (4 / 13) (3 / 13) 0 (4 / 13) t) :=
  exists_eq_addKnot_iff

/-- The Hopf link with its arc and two circles in the small sphere. -/
def twoRings : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 4 :=
  addKnot firstRing
    (ringKnot (4 / 13) (-3 / 13) 0 (4 / 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (fun i s t h => by
      have h1 : toQuaternion (firstRing.link i s) =
          toQuaternion (ring (4 / 13) (-3 / 13) 0 (4 / 13) t) :=
        congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => toQuaternion x) h
      rcases exists_firstRing.1 ⟨i, s, rfl⟩ with ⟨j, s', h'⟩ | ⟨s', h'⟩
      · exact (height_greatHopf_lt j s').ne (h' ▸ h1 ▸ height_ring _ _ _ _ t)
      · have h2 : 3 / 13 + 0 * Real.cos s' = -3 / 13 + 0 * Real.cos t :=
          congrArg (fun x : ℍ[ℝ] => x.imJ) (h'.symm.trans h1)
        norm_num at h2)
    (greatHopf_arc_ne_ringKnot _ _ _ _)

/-! ### The slices of the surface -/

/-- A point of the small sphere lies on a circle there when its coordinates fit. -/
theorem exists_eq_ring {x : ℍ[ℝ]} (h : height x = 12 / 13) {p q r ρ a b : ℝ}
    (hab : a ^ 2 + b ^ 2 = 1) (h₀ : x.re = p * a) (h₁ : (4 * x.imI - 3 * x.imK) / 5 = ρ * b)
    (h₂ : x.imJ = q + r * a) : ∃ t, x = toQuaternion (ring p q r ρ t) := by
  obtain ⟨t, rfl, rfl⟩ := Knot.exists_cos_eq_sin_eq hab
  rw [height] at h
  refine ⟨t, ?_⟩
  ext
  · exact h₀
  · show x.imI = 36 / 65 + 4 / 5 * (ρ * Real.sin t)
    linarith
  · exact h₂
  · show x.imK = 48 / 65 - 3 / 5 * (ρ * Real.sin t)
    linarith

/-- The unit sphere in the space of height `12 / 13` has the radius `5 / 13`. -/
theorem sq_add_sq_eq {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (h : height x = 12 / 13) :
    x.re ^ 2 + ((4 * x.imI - 3 * x.imK) / 5) ^ 2 + x.imJ ^ 2 = 25 / 169 := by
  have hn := norm_sq_eq x
  rw [hx] at hn
  rw [height] at h
  linear_combination -hn - ((3 * x.imI + 4 * x.imK) / 5 + 12 / 13) * h

/-- At the time `0` the surface is the link with one circle. -/
theorem exists_oneRing_iff {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    (∃ i t, x = toQuaternion (oneRing.link i t)) ↔
      hopfFn x = 0 ∨ height x = 12 / 13 ∧ level 0 x = 0 := by
  refine exists_eq_addKnot_iff.trans
    (or_congr (exists_eq_greatHopf_link_iff hx) ⟨?_, fun ⟨h1, h2⟩ => ?_⟩)
  · rintro ⟨t, rfl⟩
    refine ⟨height_ring _ _ _ _ t, ?_⟩
    show (1 - 0) * (13 / 5 * (0 * Real.cos t)) + 0 * _ = 0
    ring
  · rw [level] at h2
    have h3 : x.re = 0 := by linarith
    have h4 := sq_add_sq_eq hx h1
    rw [h3] at h4
    exact exists_eq_ring h1 (a := 13 / 5 * x.imJ) (b := 13 / 5 * ((4 * x.imI - 3 * x.imK) / 5))
      (by linear_combination 169 / 25 * h4) (by rw [h3, zero_mul]) (by ring) (by ring)

/-- At the time `1` the surface is the link with two circles. -/
theorem exists_twoRings_iff {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    (∃ i t, x = toQuaternion (twoRings.link i t)) ↔
      hopfFn x = 0 ∨ height x = 12 / 13 ∧ level 1 x = 0 := by
  refine exists_eq_addKnot_iff.trans ((or_congr_left exists_firstRing).trans ?_)
  rw [or_assoc]
  refine or_congr (exists_eq_greatHopf_link_iff hx) ⟨?_, fun ⟨h1, h2⟩ => ?_⟩
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · refine ⟨height_ring _ _ _ _ t, ?_⟩
      show (1 - 1) * _ + 1 * (1 - (13 / 3 * (3 / 13 + 0 * Real.cos t)) ^ 2) = 0
      ring
    · refine ⟨height_ring _ _ _ _ t, ?_⟩
      show (1 - 1) * _ + 1 * (1 - (13 / 3 * (-3 / 13 + 0 * Real.cos t)) ^ 2) = 0
      ring
  · rw [level] at h2
    have h3 : (13 / 3 * x.imJ) ^ 2 = 1 := by linarith
    have h4 := sq_add_sq_eq hx h1
    have h5 : (13 / 4 * x.re) ^ 2 + (13 / 4 * ((4 * x.imI - 3 * x.imK) / 5)) ^ 2 = 1 := by
      linear_combination 169 / 16 * h4 - 9 / 16 * h3
    rcases sq_eq_one_iff.1 h3 with h6 | h6
    · exact .inl (exists_eq_ring h1 h5 (by ring) (by ring) (by linarith))
    · exact .inr (exists_eq_ring h1 h5 (by ring) (by ring) (by linarith))

/-- The points of a link are unit quaternions. -/
private theorem norm_of_exists {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {x : ℍ[ℝ]} (h : ∃ i t, x = toQuaternion (Γ.link i t)) : ‖x‖ = 1 := by
  obtain ⟨i, t, rfl⟩ := h
  rw [norm_toQuaternion]
  exact mem_sphere_zero_iff_norm.1 (Γ.link i t).2

/-- Up to the time `0` the surface is the cylinder over the link with one circle. -/
theorem preimage_saddle_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    Prod.mk t ⁻¹' saddle = {x | ∃ i θ, x = toQuaternion (oneRing.link i θ)} := by
  ext x
  change ‖x‖ = 1 ∧ (hopfFn x = 0 ∨ height x = 12 / 13 ∧ level (clock t) x = 0) ↔ _
  rw [clock_of_nonpos ht]
  exact ⟨fun h => (exists_oneRing_iff h.1).2 h.2,
    fun h => ⟨norm_of_exists h, (exists_oneRing_iff (norm_of_exists h)).1 h⟩⟩

/-- From the time `1` on the surface is the cylinder over the link with two circles. -/
theorem preimage_saddle_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    Prod.mk t ⁻¹' saddle = {x | ∃ i θ, x = toQuaternion (twoRings.link i θ)} := by
  ext x
  change ‖x‖ = 1 ∧ (hopfFn x = 0 ∨ height x = 12 / 13 ∧ level (clock t) x = 0) ↔ _
  rw [clock_of_one_le ht]
  exact ⟨fun h => (exists_twoRings_iff h.1).2 h.2,
    fun h => ⟨norm_of_exists h, (exists_twoRings_iff (norm_of_exists h)).1 h⟩⟩

/-- The point `(0, 36/65, 5/13, 48/65)` lies on the link with one circle and not on the link with
two circles. -/
theorem exists_mem_oneRing : ∃ x : ℍ[ℝ], ‖x‖ = 1 ∧ (∃ i θ, x = toQuaternion (oneRing.link i θ)) ∧
    ∀ i θ, x ≠ toQuaternion (twoRings.link i θ) := by
  have h1 : ∃ i θ, toQuaternion (ring 0 0 (5 / 13) (5 / 13) 0) = toQuaternion (oneRing.link i θ) :=
    exists_eq_addKnot_iff.2 (.inr ⟨0, rfl⟩)
  have h2 := norm_of_exists h1
  refine ⟨_, h2, h1, fun i θ h => ?_⟩
  rcases (exists_twoRings_iff h2).1 ⟨i, θ, h⟩ with h3 | ⟨-, h3⟩
  · exact (height_lt h2 h3).ne (height_ring _ _ _ _ 0)
  · have h4 : (1 - 1) * _ + 1 * (1 - (13 / 3 * (0 + 5 / 13 * Real.cos 0)) ^ 2) = (0 : ℝ) := h3
    norm_num at h4

end FurtherNotions.SaddleCobordism
