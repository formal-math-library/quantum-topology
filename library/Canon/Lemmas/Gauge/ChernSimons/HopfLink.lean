/-
The Hopf link of two round circles with their radial bands, and a band of reversed direction.
-/
import Canon.Lemmas.Gauge.ChernSimons.TorusLines
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Two linked circles with bands

* `ChernSimons.HopfLink.link`: the unit circle about the origin in the horizontal plane of `ℝ³`
  and the unit circle about `(1, 0, 0)` in the plane `y = 0`, and `annuli`, their radial bands.
* `ChernSimons.HopfLink.pierce`: the second circle meets the flat disc of the first one once.
* `ChernSimons.TorusLines.reversedAnnulus`: the flat band of one line on the three-torus, run
  through backwards.
-/

noncomputable section

namespace ChernSimons.HopfLink

set_option maxSynthPendingDepth 3

open Manifold Set TorusLines
open scoped Manifold ContDiff Real

/-- The point `(x, y, z)` of `ℝ³`. -/
def pt (x y z : ℝ) : E₃ :=
  x • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1 + z • EuclideanSpace.single 2 1

/-- The coordinates of `pt x y z` are `x`, `y` and `z`. -/
theorem pt_apply (x y z : ℝ) : pt x y z 0 = x ∧ pt x y z 1 = y ∧ pt x y z 2 = z := by
  simp [pt]

/-- Points of `ℝ³` with equal coordinates are equal. -/
theorem pt_inj {x y z x' y' z' : ℝ} (h : pt x y z = pt x' y' z') : x = x' ∧ y = y' ∧ z = z' :=
  ⟨by simpa [pt] using congrArg (fun v : E₃ => v 0) h,
    by simpa [pt] using congrArg (fun v : E₃ => v 1) h,
    by simpa [pt] using congrArg (fun v : E₃ => v 2) h⟩

/-- The first circle, run counterclockwise in the plane `z = 0`. -/
def first : SmoothLoop E₃ where
  toFun t := pt (Real.cos (2 * π * t)) (Real.sin (2 * π * t)) 0
  periodic t := by simp [mul_add]
  contMDiff := ContDiff.contMDiff (by unfold pt; fun_prop)

/-- The second circle, in the plane `y = 0`, with centre `(1, 0, 0)`. -/
def second : SmoothLoop E₃ where
  toFun t := pt (1 + Real.cos (2 * π * t)) 0 (Real.sin (2 * π * t))
  periodic t := by simp [mul_add]
  contMDiff := ContDiff.contMDiff (by unfold pt; fun_prop)

/-- Angles in `[0, 1)` with the same cosine and sine are equal. -/
theorem eq_of_cos_sin {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
    (hc : Real.cos (2 * π * s) = Real.cos (2 * π * t))
    (hsn : Real.sin (2 * π * s) = Real.sin (2 * π * t)) : s = t := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (show Circle.exp (2 * π * s) = Circle.exp (2 * π * t) from
    Subtype.ext (Complex.ext
      (by rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_re, hc])
      (by rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
        Complex.exp_ofReal_mul_I_im, hsn])))
  have h : s = t + k := mul_left_cancel₀ Real.two_pi_pos.ne' (by rw [hk]; ring)
  have hk0 : k = 0 := by
    have h1 : ((k : ℤ) : ℝ) < 1 := by linarith [hs.2, ht.1]
    have h2 : (-1 : ℝ) < ((k : ℤ) : ℝ) := by linarith [hs.1, ht.2]
    have h1' : k < 1 := by exact_mod_cast h1
    have h2' : -1 < k := by exact_mod_cast h2
    omega
  simpa [hk0] using h

/-- Neither circle has a point with zero velocity. -/
theorem velocity_ne_zero (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) first.toFun t (1 : ℝ) ≠ 0 ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) second.toFun t (1 : ℝ) ≠ 0 := by
  have hc : HasDerivAt (fun s : ℝ => Real.cos (2 * π * s))
      (-Real.sin (2 * π * t) * (2 * π)) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * π)).cos
  have hs : HasDerivAt (fun s : ℝ => Real.sin (2 * π * s))
      (Real.cos (2 * π * t) * (2 * π)) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * π)).sin
  have hpos := Real.two_pi_pos
  have key : Real.sin (2 * π * t) ≠ 0 ∨ Real.cos (2 * π * t) ≠ 0 := by
    by_contra! h
    simpa [h.1, h.2] using Real.sin_sq_add_cos_sq (2 * π * t)
  constructor
  · have h := ((hc.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
      (hs.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))).add_const
      ((0 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    rw [mfderiv_eq_fderiv]
    intro h0
    have hv : deriv first.toFun t = 0 := h0
    have h' : HasDerivAt first.toFun _ t := h
    rw [h'.deriv] at hv
    have h1 := congrArg (fun v : E₃ => v 0) hv
    have h2 := congrArg (fun v : E₃ => v 1) hv
    simp [hpos.ne'] at h1 h2
    rcases key with hk | hk <;> contradiction
  · have h := ((((hc.const_add 1).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add_const
      ((0 : ℝ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).add
      (hs.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))))
    rw [mfderiv_eq_fderiv]
    intro h0
    have hv : deriv second.toFun t = 0 := h0
    have h' : HasDerivAt second.toFun _ t := h
    rw [h'.deriv] at hv
    have h1 := congrArg (fun v : E₃ => v 0) hv
    have h2 := congrArg (fun v : E₃ => v 2) hv
    simp [hpos.ne'] at h1 h2
    rcases key with hk | hk <;> contradiction

/-- The radius `1 + (u - 1/2) / 4` of the point of parameter `u` of a band. -/
def radius (u : unitInterval) : ℝ := 1 + ((u : ℝ) - 1 / 2) / 4

/-- The radius lies between `7/8` and `9/8`. -/
theorem radius_mem (u : unitInterval) : radius u ∈ Icc (7 / 8 : ℝ) (9 / 8) := by
  constructor <;> simp only [radius] <;> linarith [u.2.1, u.2.2]

/-- The radial solid bands around the two circles. -/
def band : C(Fin 2 × Circle × unitInterval × Canon.Skein.TrackInterval, E₃) :=
  ⟨fun p => if p.1 = 0 then
      pt (radius p.2.2.1 * (p.2.1 : ℂ).re) (radius p.2.2.1 * (p.2.1 : ℂ).im) ((p.2.2.2 : ℝ) / 8)
    else
      pt (1 + radius p.2.2.1 * (p.2.1 : ℂ).re) ((p.2.2.2 : ℝ) / 8)
        (radius p.2.2.1 * (p.2.1 : ℂ).im), by
    refine continuous_prod_of_discrete_left.2 fun i => ?_
    fin_cases i <;> simp only [pt, radius] <;> simp <;> fun_prop⟩

/-- The bands of the two circles do not meet. -/
theorem band_ne {z w : Circle} {u u' : unitInterval} {v v' : Canon.Skein.TrackInterval} :
    band (0, z, u, v) ≠ band (1, w, u', v') := by
  intro h
  obtain ⟨hx, hy, hz⟩ := pt_inj (by simpa [band] using h)
  have a := radius_mem u
  have b := radius_mem u'
  have nz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    rw [sq, sq, ← Complex.normSq_apply, Circle.normSq_coe]
  have nw : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := by
    rw [sq, sq, ← Complex.normSq_apply, Circle.normSq_coe]
  generalize radius u = p, radius u' = q at *
  obtain ⟨v1, v2⟩ := v.2
  obtain ⟨w1, w2⟩ := v'.2
  -- both abscissae lie near `±1`, and they differ by one
  have sx : (3 / 4 : ℝ) ≤ (p * (z : ℂ).re) ^ 2 ∧ (p * (z : ℂ).re) ^ 2 ≤ 81 / 64 := by
    have : (p * (z : ℂ).re) ^ 2 + (p * (z : ℂ).im) ^ 2 = p ^ 2 := by linear_combination p ^ 2 * nz
    constructor <;> nlinarith [a.1, a.2]
  have sy : (3 / 4 : ℝ) ≤ (q * (w : ℂ).re) ^ 2 ∧ (q * (w : ℂ).re) ^ 2 ≤ 81 / 64 := by
    have : (q * (w : ℂ).re) ^ 2 + (q * (w : ℂ).im) ^ 2 = q ^ 2 := by linear_combination q ^ 2 * nw
    constructor <;> nlinarith [b.1, b.2]
  generalize p * (z : ℂ).re = X, q * (w : ℂ).re = Y at *
  subst hx
  rcases le_or_gt 0 Y with hY | hY
  · nlinarith [sx.2, sy.1]
  · have hY' : Y ≤ -4 / 5 := by nlinarith [sy.1]
    have hY'' : -6 / 5 ≤ Y := by nlinarith [sy.2]
    nlinarith [sx.1]

/-- The solid bands are embedded. -/
theorem injective_band : Function.Injective band := by
  rintro ⟨i, z, u, v⟩ ⟨j, z', u', v'⟩ h
  have hij : i = j := by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd h band_ne
    · exact absurd h.symm band_ne
    · rfl
  subst hij
  have key : radius u * (z : ℂ).re = radius u' * (z' : ℂ).re ∧
      radius u * (z : ℂ).im = radius u' * (z' : ℂ).im ∧ (v : ℝ) = v' := by
    fin_cases i
    · obtain ⟨h1, h2, h3⟩ := pt_inj (by simpa [band] using h)
      exact ⟨h1, h2, by linarith⟩
    · obtain ⟨h1, h2, h3⟩ := pt_inj (by simpa [band] using h)
      exact ⟨by linarith, h3, by linarith⟩
  obtain ⟨h1, h2, h3⟩ := key
  have hz : (radius u : ℂ) * z = (radius u' : ℂ) * z' := Complex.ext (by simpa) (by simpa)
  have hr : radius u = radius u' := by
    have := congrArg (‖·‖) hz
    simpa [Circle.norm_coe, abs_of_pos (show (0 : ℝ) < radius u by linarith [(radius_mem u).1]),
      abs_of_pos (show (0 : ℝ) < radius u' by linarith [(radius_mem u').1])] using this
  rw [hr] at hz
  have hne : (radius u' : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (by linarith [(radius_mem u').1])
  have hu : u = u' := Subtype.ext (by simp only [radius] at hr; linarith)
  simp [hu, Subtype.ext (mul_left_cancel₀ hne hz), Subtype.ext h3]

/-- The two circles form a link. -/
def link : Link E₃ 2 where
  component := ![first, second]
  injOn i s hs t ht h := by
    fin_cases i
    · obtain ⟨a, b, -⟩ := pt_inj (by simpa [first] using h)
      exact eq_of_cos_sin hs ht a b
    · obtain ⟨a, -, b⟩ := pt_inj (by simpa [second] using h)
      exact eq_of_cos_sin hs ht (by linarith) b
  mfderiv_ne_zero i t := by
    fin_cases i
    · exact (velocity_ne_zero t).1
    · exact (velocity_ne_zero t).2
  disjoint := by
    have key : Disjoint (range first.toFun) (range second.toFun) := by
      refine Set.disjoint_left.2 ?_
      rintro x ⟨s, rfl⟩ ⟨t, h⟩
      obtain ⟨h1, h2, h3⟩ := pt_inj (by simpa [first, second] using h)
      have hs : Real.cos (2 * π * s) ^ 2 = 1 := by
        have := Real.sin_sq_add_cos_sq (2 * π * s)
        rw [← h2] at this
        linarith
      have ht : Real.cos (2 * π * t) ^ 2 = 1 := by
        have := Real.sin_sq_add_cos_sq (2 * π * t)
        rw [h3] at this
        linarith
      rcases sq_eq_one_iff.1 hs with a | a <;> rcases sq_eq_one_iff.1 ht with b | b <;>
        linarith
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact key
    · exact key.symm
    · exact absurd rfl hij

/-- The second circle meets the closed flat disc spanned by the first once, at its centre. -/
theorem pierce {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    (second.toFun t 2 = 0 ∧ second.toFun t 0 ^ 2 + second.toFun t 1 ^ 2 ≤ 1) ↔ t = 1 / 2 := by
  obtain ⟨e0, e1, e2⟩ := pt_apply (1 + Real.cos (2 * π * t)) 0 (Real.sin (2 * π * t))
  simp only [second, e0, e1, e2]
  constructor
  · rintro ⟨hs, hd⟩
    have hc : Real.cos (2 * π * t) = -1 := by
      nlinarith [Real.sin_sq_add_cos_sq (2 * π * t)]
    have h2 : (2 : ℝ) * π * (1 / 2) = π := by ring
    exact eq_of_cos_sin ht (by norm_num) (by rw [hc, h2, Real.cos_pi])
      (by rw [hs, h2, Real.sin_pi])
  · rintro rfl
    have h2 : (2 : ℝ) * π * (1 / 2) = π := by ring
    rw [h2, Real.sin_pi, Real.cos_pi]
    norm_num

/-- The radial bands. -/
def annuli : Canon.Skein.FramedLink E₃ (∅ : Set E₃) where
  n := 2
  toFun := band.comp (atMid 2)
  isEmbedding := by
    refine ((band.comp (atMid 2)).continuous.isClosedEmbedding ?_).isEmbedding
    intro p q h
    exact congrArg (fun x : Fin 2 × Circle × unitInterval × Canon.Skein.TrackInterval =>
      (x.1, x.2.1, x.2.2.1)) (injective_band (show band (atMid 2 p) = band (atMid 2 q) from h))
  notMem := fun _ => Set.notMem_empty _
  tame := ⟨band, (band.continuous.isClosedEmbedding injective_band).isEmbedding,
    fun x u hu => congrArg (fun v => band (x.1, x.2.1, x.2.2, v)) (Subtype.ext hu : u = mid)⟩

/-- Their cores are the circles. -/
theorem annuli_core (i : Fin 2) (t : ℝ) :
    annuli.toFun (i, Circle.exp (2 * π * t),
      (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)) = (link.component i).toFun t := by
  show band (i, Circle.exp (2 * π * t), _, mid) = (![first, second] i).toFun t
  have e := Circle.coe_exp (2 * π * t)
  have a := Complex.exp_ofReal_mul_I_re (2 * π * t)
  have b := Complex.exp_ofReal_mul_I_im (2 * π * t)
  rw [← e] at a b
  fin_cases i <;> simp [-Circle.coe_exp, band, radius, mid, first, second, a, b]

end ChernSimons.HopfLink

namespace ChernSimons.TorusLines

set_option maxSynthPendingDepth 3

/-- Running through the circle backwards. -/
def backwards :
    C(Fin 1 × Circle × unitInterval × Canon.Skein.TrackInterval,
      Fin 1 × Circle × unitInterval × Canon.Skein.TrackInterval) :=
  ⟨fun p => (p.1, p.2.1⁻¹, p.2.2.1, p.2.2.2), by fun_prop⟩

/-- The flat band of one line, run through backwards: the same subset, the core reversed. -/
def reversedAnnulus : Canon.Skein.FramedLink T₃ (∅ : Set T₃) where
  n := 1
  toFun := ((bandMap flat₁ flat₂ (continuous_flat 1).1 (continuous_flat 1).2).comp backwards).comp
    (atMid 1)
  isEmbedding := by
    refine isEmbedding_atMid ((injective_flat 1).comp ?_)
    rintro ⟨i, z, u, v⟩ ⟨j, z', u', v'⟩ h
    simpa [backwards] using h
  notMem := fun _ => Set.notMem_empty _
  tame := ⟨(bandMap flat₁ flat₂ (continuous_flat 1).1 (continuous_flat 1).2).comp backwards,
    (((bandMap flat₁ flat₂ (continuous_flat 1).1 (continuous_flat 1).2).comp
      backwards).continuous.isClosedEmbedding ((injective_flat 1).comp (by
      rintro ⟨i, z, u, v⟩ ⟨j, z', u', v'⟩ h
      simpa [backwards] using h))).isEmbedding,
    fun x u hu => congrArg (fun v => bandMap flat₁ flat₂ (continuous_flat 1).1
      (continuous_flat 1).2 (backwards (x.1, x.2.1, x.2.2, v))) (Subtype.ext hu : u = mid)⟩

/-- The core of the reversed band is the line backwards. -/
theorem reversedAnnulus_core (t : ℝ) :
    reversedAnnulus.toFun ((0 : Fin 1), Circle.exp (2 * Real.pi * t),
      (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)) = (line 1 0).toFun (-t) := by
  refine Eq.trans ?_ (flatAnnuli_core 1 0 (-t))
  show bandMap flat₁ flat₂ (continuous_flat 1).1 (continuous_flat 1).2
      ((0 : Fin 1), (Circle.exp (2 * Real.pi * t))⁻¹, _, mid) =
    bandMap flat₁ flat₂ (continuous_flat 1).1 (continuous_flat 1).2
      ((0 : Fin 1), Circle.exp (2 * Real.pi * -t), _, mid)
  rw [← Circle.exp_neg, mul_neg]
  rfl

end ChernSimons.TorusLines

end
