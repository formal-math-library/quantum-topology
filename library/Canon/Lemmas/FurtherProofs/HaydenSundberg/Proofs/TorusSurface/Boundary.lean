/-
The ends of the surface of two discs with bands: the empty link and a torus knot.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.TorusSurface.Family
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.TorusSurface.Profile

/-!
# The ends of two discs with bands

At the level `-4` the equation has no zeros, and at the level `4` they form a knot that winds twice
around the axis and `k` times through a closed curve of the half-plane, a torus knot.

## Main definitions

* `FurtherProofs.HaydenSundberg.bandKnot`: the knot at the level `4`.

## Main results

* `FurtherProofs.HaydenSundberg.isLevelLink_bandKnot`.
* `FurtherProofs.HaydenSundberg.isotopicB_bandKnot`.
-/

open scoped ContDiff Manifold
open Set Filter Topology Lasagna.GlTwo
open Braid.ClosedBraid (cyl cyl_apply_zero cyl_apply_one cyl_apply_two trackRadius trackHeight
  trackU_zero trackV_zero)

noncomputable section

namespace FurtherProofs.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {k : ℕ}

theorem hasDerivAt_cyl {f g h : ℝ → ℝ} {f' g' h' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun τ => cyl (f τ, g τ) (h τ))
      !₂[f' * Real.cos (h t) - f t * h' * Real.sin (h t),
        f' * Real.sin (h t) + f t * h' * Real.cos (h t), g'] t := by
  have hp : HasDerivAt (fun τ => ![f τ * Real.cos (h τ), f τ * Real.sin (h τ), g τ])
      ![f' * Real.cos (h t) - f t * h' * Real.sin (h t),
        f' * Real.sin (h t) + f t * h' * Real.cos (h t), g'] t := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact (hf.mul hh.cos).congr_deriv (by simp; ring)
    · exact (hf.mul hh.sin).congr_deriv (by simp; ring)
    · exact hg
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt t hp

/-- The closed curve of the half-plane through which the knot runs. -/
theorem isProfile_band : IsProfile fun ψ => (√(4 + Real.sin ψ), Real.cos ψ) where
  contDiff := ((contDiff_const.add Real.contDiff_sin).sqrt fun ψ => by
    linarith [Real.neg_one_le_sin ψ]).prodMk Real.contDiff_cos
  periodic ψ := by rw [Real.sin_add_two_pi, Real.cos_add_two_pi]
  pos ψ := Real.sqrt_pos.2 (by linarith [Real.neg_one_le_sin ψ])
  ne_add_pi ψ h := by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [Real.sin_add_pi, Real.sqrt_inj (by linarith [Real.sin_le_one ψ])
      (by linarith [Real.neg_one_le_sin ψ])] at h1
    rw [Real.cos_add_pi] at h2
    have := Real.sin_sq_add_cos_sq ψ
    nlinarith

/-- The knot at the level `4`. -/
def bandKnot (hk : Odd k) : Knot.Link 𝓘(ℝ, E3) E3 1 := profileKnot hk isProfile_band

theorem bandKnot_apply (hk : Odd k) (i : Fin 1) (t : ℝ) : bandKnot hk i t =
    cyl (√(4 + Real.sin (k * t)), Real.cos (k * t)) (2 * t) := rfl

theorem mk_sin_neg_cos_sq (α : ℝ) :
    (⟨Real.sin α, -Real.cos α⟩ : ℂ) ^ 2 = -Complex.exp (2 * α * Complex.I) := by
  have e : (2 * α * Complex.I : ℂ) = ((2 * α : ℝ) : ℂ) * Complex.I := by push_cast; rfl
  apply Complex.ext
  · rw [e, Complex.neg_re, Complex.exp_ofReal_mul_I_re, Real.cos_two_mul', pow_two]
    simp
    ring
  · rw [e, Complex.neg_im, Complex.exp_ofReal_mul_I_im, Real.sin_two_mul, pow_two]
    simp
    ring

theorem bandEq_four {r z θ : ℝ} (hr : 0 < r) : bandEq k (4, cyl (r, z) θ) =
    ⟨r ^ 2 - 4, -z⟩ ^ 2 + Complex.exp (k * θ * Complex.I) := by
  rw [bandEq_cyl hr, restTime_of_one_le (by norm_num)]
  push_cast
  ring

/-- The zeros at the level `4` are the points of the knot. -/
theorem mem_carrier_bandKnot (hk : Odd k) (x : E3) :
    x ∈ (bandKnot hk).carrier ↔ bandEq k (4, x) = 0 := by
  constructor
  · intro h
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
    have hpos : 0 < 4 + Real.sin (k * t) := by linarith [Real.neg_one_le_sin (k * t)]
    rw [bandKnot_apply, bandEq_four (Real.sqrt_pos.2 hpos), Real.sq_sqrt hpos.le,
      add_sub_cancel_left, mk_sin_neg_cos_sq]
    push_cast
    rw [show (k * (2 * t) * Complex.I : ℂ) = 2 * (k * t) * Complex.I by ring]
    exact neg_add_cancel _
  · intro h
    obtain ⟨r, θ, -, hr, hx⟩ := exists_cyl_eq x
    have hr : 0 < r := by
      refine hr.lt_of_ne fun h0 => ?_
      have h4 := level_eq_zero_of_axis h (by
        rw [← hx, ← h0]
        simp [cyl_apply_zero, cyl_apply_one, Complex.ext_iff])
      norm_num at h4
    rw [← hx, bandEq_four hr] at h
    have key : ∀ t : ℝ, cyl (r, x 2) (2 * t) = x →
        (⟨r ^ 2 - 4, -x 2⟩ : ℂ) = ⟨Real.sin (k * t), -Real.cos (k * t)⟩ →
          x ∈ (bandKnot hk).carrier := fun t ht e => by
      obtain ⟨h1, h2⟩ := Complex.mk.inj e
      refine mem_iUnion.2 ⟨0, t, ?_⟩
      rw [bandKnot_apply, ← h1, ← neg_inj.1 h2, add_sub_cancel, Real.sqrt_sq hr.le, ht]
    have h2 : (⟨r ^ 2 - 4, -x 2⟩ : ℂ) ^ 2 = ⟨Real.sin (k * (θ / 2)), -Real.cos (k * (θ / 2))⟩ ^ 2 := by
      rw [mk_sin_neg_cos_sq]
      push_cast
      rw [show (2 * (k * (θ / 2)) * Complex.I : ℂ) = k * θ * Complex.I by ring]
      exact eq_neg_of_add_eq_zero_left h
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h2 | h2
    · exact key (θ / 2) (by rw [mul_div_cancel₀ _ two_ne_zero, hx]) h2
    · refine key (θ / 2 + Real.pi) ?_ (h2.trans ?_)
      · rw [show 2 * (θ / 2 + Real.pi) = θ + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
          Braid.ClosedBraid.cyl_add_int_mul_two_pi, hx]
      · obtain ⟨j, rfl⟩ := hk
        rw [show ((2 * j + 1 : ℕ) : ℝ) * (θ / 2 + Real.pi) =
            ((2 * j + 1 : ℕ) : ℝ) * (θ / 2) + Real.pi + j * (2 * Real.pi) by push_cast; ring,
          Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi, Real.sin_add_pi,
          Real.cos_add_pi]
        rfl

/-- The differential of the equation at the level `4` in cylindrical coordinates. -/
theorem fderiv_bandEq_four {r z θ : ℝ} (hr : 0 < r) (a b c : ℝ) :
    fderiv ℝ (bandEq k) (4, cyl (r, z) θ) (0, !₂[a * Real.cos θ - r * c * Real.sin θ,
        a * Real.sin θ + r * c * Real.cos θ, b]) =
      2 * ⟨r ^ 2 - 4, -z⟩ * ⟨2 * r * a, -b⟩ +
        Complex.exp (k * θ * Complex.I) * (k * c * Complex.I) := by
  have hlin : ∀ u v : ℝ, HasDerivAt (fun τ => u + τ * v) v 0 := fun u v => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add u
  have hc := hasDerivAt_cyl (hlin r a) (hlin z b) (hlin θ c)
  simp only [zero_mul, add_zero] at hc
  have hne : (⟨cyl (r, z) θ 0, cyl (r, z) θ 1⟩ : ℂ) ≠ 0 := fun h => by
    obtain ⟨h0, h1⟩ := Complex.mk.inj (h : (⟨_, _⟩ : ℂ) = ⟨0, 0⟩)
    rw [cyl_apply_zero] at h0
    rw [cyl_apply_one] at h1
    have := Real.sin_sq_add_cos_sq θ
    rw [(mul_eq_zero.1 h0).resolve_left hr.ne', (mul_eq_zero.1 h1).resolve_left hr.ne'] at this
    norm_num at this
  have hg : HasFDerivAt (bandEq k) (fderiv ℝ (bandEq k) (4, cyl (r, z) θ))
      (4, cyl (r + 0 * a, z + 0 * b) (θ + 0 * c)) := by
    simpa using ((contDiffAt_bandEq k (p := (4, cyl (r, z) θ)) (.inr hne)).differentiableAt
      (by simp)).hasFDerivAt
  refine (hg.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_const (0 : ℝ) (4 : ℝ)).prodMk hc)).unique ?_
  have h1 : HasDerivAt (fun τ : ℝ => (⟨(r + τ * a) ^ 2 - 4, -(z + τ * b)⟩ : ℂ) ^ 2 +
      Complex.exp (k * (θ + τ * c : ℝ) * Complex.I)) (2 * ⟨r ^ 2 - 4, -z⟩ * ⟨2 * r * a, -b⟩ +
        Complex.exp (k * θ * Complex.I) * (k * c * Complex.I)) 0 := by
    have h := ((hasDerivAt_complex_mk (((hlin r a).pow 2).sub_const 4) (hlin z b).neg).pow 2).add
      ((((hlin θ c).ofReal_comp.const_mul (k : ℂ)).mul_const Complex.I).cexp)
    exact h.congr_deriv (by simp)
  refine h1.congr_of_eventuallyEq ?_
  have hpos : ∀ᶠ τ : ℝ in 𝓝 0, 0 < r + τ * a :=
    (hlin r a).continuousAt.eventually (lt_mem_nhds (by simpa using hr))
  filter_upwards [hpos] with τ hτ using bandEq_four hτ

/-- The determinant of three vectors in cylindrical coordinates. -/
theorem planeDet_cylindrical (r θ a b c a' b' c' a'' b'' c'' : ℝ) :
    planeDet !₂[a * Real.cos θ - r * c * Real.sin θ, a * Real.sin θ + r * c * Real.cos θ, b]
      !₂[a' * Real.cos θ - r * c' * Real.sin θ, a' * Real.sin θ + r * c' * Real.cos θ, b']
      !₂[a'' * Real.cos θ - r * c'' * Real.sin θ, a'' * Real.sin θ + r * c'' * Real.cos θ, b''] =
    r * ((a * c' - c * a') * b'' + (a' * c'' - c' * a'') * b + (a'' * c - c'' * a) * b') := by
  simp only [planeDet, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (r * ((a * c' - c * a') * b'' + (a' * c'' - c' * a'') * b +
    (a'' * c - c'' * a) * b')) * Real.sin_sq_add_cos_sq θ

/-- Every vector in cylindrical coordinates. -/
theorem exists_cylindrical {r : ℝ} (hr : r ≠ 0) (θ : ℝ) (v : E3) : ∃ a b c : ℝ,
    v = !₂[a * Real.cos θ - r * c * Real.sin θ, a * Real.sin θ + r * c * Real.cos θ, b] := by
  refine ⟨v 0 * Real.cos θ + v 1 * Real.sin θ, v 2,
    (v 1 * Real.cos θ - v 0 * Real.sin θ) / r, ?_⟩
  have h := Real.sin_sq_add_cos_sq θ
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, mul_div_cancel₀ _ hr]
    linear_combination -v 0 * h
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, mul_div_cancel₀ _ hr]
    linear_combination -v 1 * h
  · rfl

/-- **The knot is the level link** at the level `4`. -/
theorem isLevelLink_bandKnot (hk : Odd k) (hk0 : k ≠ 0) :
    (bandFamily hk0).IsLevelLink 4 ⟨1, bandKnot hk⟩ := by
  refine ⟨Set.ext (mem_carrier_bandKnot hk), ?_⟩
  rintro _ _ ⟨rfl, rfl⟩ i t - u v hu hv
  have hpos : 0 < 4 + Real.sin (k * t) := by linarith [Real.neg_one_le_sin (k * t)]
  dsimp only at hu hv ⊢
  rw [bandKnot_apply] at hu hv
  set r := √(4 + Real.sin (k * t)) with hrdef
  have hr : 0 < r := Real.sqrt_pos.2 hpos
  have hr2 : r ^ 2 - 4 = Real.sin (k * t) := by rw [Real.sq_sqrt hpos.le, add_sub_cancel_left]
  have hpair : ∀ w, fderiv ℝ (bandPair k) (4, cyl (r, Real.cos (k * t)) (2 * t)) w =
      Complex.equivRealProdCLM (fderiv ℝ (bandEq k) (4, cyl (r, Real.cos (k * t)) (2 * t)) w) :=
    fun w => DFunLike.congr_fun (Complex.equivRealProdCLM.comp_fderiv (f := bandEq k)) w
  have hexp : Complex.exp (k * (2 * t : ℝ) * Complex.I) =
      -⟨Real.sin (k * t), -Real.cos (k * t)⟩ ^ 2 := by
    rw [mk_sin_neg_cos_sq, neg_neg]
    push_cast
    congr 1
    ring
  obtain ⟨a', b', c', rfl⟩ := exists_cylindrical hr.ne' (2 * t) u
  obtain ⟨a'', b'', c'', rfl⟩ := exists_cylindrical hr.ne' (2 * t) v
  rw [hpair, fderiv_bandEq_four hr, hr2, hexp, Complex.equivRealProdCLM_apply] at hu hv
  obtain ⟨hu1, hu2⟩ := Prod.mk.inj hu
  obtain ⟨hv1, hv2⟩ := Prod.mk.inj hv
  have hlin : HasDerivAt (fun t : ℝ => (k : ℝ) * t) k t := by
    simpa using (hasDerivAt_id t).const_mul (k : ℝ)
  have hX := hasDerivAt_cyl ((hlin.sin.const_add 4).sqrt hpos.ne') hlin.cos
    (by simpa using (hasDerivAt_id t).const_mul (2 : ℝ) : HasDerivAt (fun t : ℝ => 2 * t) 2 t)
  rw [show (bandKnot hk i : ℝ → E3) = fun t => cyl (√(4 + Real.sin (k * t)), Real.cos (k * t))
    (2 * t) from rfl, hX.deriv]
  have hsc := Real.sin_sq_add_cos_sq (k * t)
  refine lt_of_lt_of_eq (show (0 : ℝ) < 1 / 4 by norm_num)
    (Eq.trans ?_ (planeDet_cylindrical r (2 * t) _ _ 2 a' b' c' a'' b'' c'').symm)
  rw [← hrdef]
  have ha : r * (Real.cos (k * t) * k / (2 * r)) = Real.cos (k * t) * k / 2 := by
    field_simp
  generalize Real.cos (k * t) * k / (2 * r) = a at ha ⊢
  clear_value r
  clear hX hpair hexp hr2 hrdef hlin hpos
  generalize Real.sin (k * t) = S, Real.cos (k * t) = C at *
  simp [pow_two] at hu1 hu2 hv1 hv2
  have ha' : r * a' = (S + k * c' * C) / 4 := by
    linear_combination (S * hu1 - C * hu2 - (4 * r * a' - k * c' * C) * hsc) / 4
  have hb' : b' = -(C + k * c' * S) / 2 := by
    linear_combination -(C * hu1 + S * hu2 + (2 * b' + k * c' * S) * hsc) / 2
  have ha'' : r * a'' = (-C + k * c'' * C) / 4 := by
    linear_combination (S * hv1 - C * hv2 - (4 * r * a'' - k * c'' * C) * hsc) / 4
  have hb'' : b'' = -(S + k * c'' * S) / 2 := by
    linear_combination -(C * hv1 + S * hv2 + (2 * b'' + k * c'' * S) * hsc) / 2
  calc (1 / 4 : ℝ) = (C * k / 2 * c' - 2 * ((S + k * c' * C) / 4)) * b'' +
      ((S + k * c' * C) / 4 * c'' - c' * ((-C + k * c'' * C) / 4)) * (-S * k) +
        ((-C + k * c'' * C) / 4 * 2 - c'' * (C * k / 2)) * b' := by
        rw [hb', hb'']
        linear_combination -hsc / 4
    _ = _ := by
        rw [← ha, ← ha', ← ha'']
        ring

/-- The knot at the level `4` is a torus knot. -/
theorem isotopicB_bandKnot (hk : Odd k) (h : Int.gcd k 2 = 1) :
    (bandKnot hk).toSphere.IsotopicB (Knot.torusKnot k 2 h) := by
  rw [← toSphere_profileKnot_track hk h]
  refine (isotopicB_profileKnot hk isProfile_band isProfile_track fun a ha ψ he => ?_).toSphere
  have h1 : (1 - a) * √(4 + -Real.sin ψ) + a * (1 / (√2 - -Real.sin ψ)) =
      (1 - a) * √(4 + Real.sin ψ) + a * (1 / (√2 - Real.sin ψ)) := by
    have := congrArg Prod.fst he
    simpa [trackRadius, trackU_zero, Real.sin_add_pi] using this
  have h2 : (1 - a) * -Real.cos ψ + a * (-Real.cos ψ / (√2 - -Real.sin ψ)) =
      (1 - a) * Real.cos ψ + a * (Real.cos ψ / (√2 - Real.sin ψ)) := by
    have := congrArg Prod.snd he
    simpa [trackHeight, trackU_zero, trackV_zero, Real.sin_add_pi, Real.cos_add_pi] using this
  have hs : 1 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hp : 0 < √2 - Real.sin ψ := by linarith [Real.sin_le_one ψ]
  have hn : 0 < √2 - -Real.sin ψ := by linarith [Real.neg_one_le_sin ψ]
  have hpos : ∀ {x y : ℝ}, 0 < x → 0 < y → 0 < (1 - a) * x + a * y := fun {x y} hx hy => by
    rcases ha.1.eq_or_lt with rfl | h0
    · simpa using hx
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [ha.2]) hx.le) (mul_pos h0 hy)
  have hc : Real.cos ψ = 0 := by
    have key : Real.cos ψ * ((1 - a) * 2 + a * (1 / (√2 - -Real.sin ψ) + 1 / (√2 - Real.sin ψ))) =
        0 := by linear_combination -h2
    exact (mul_eq_zero.1 key).resolve_right (hpos two_pos (by positivity)).ne'
  have hsq := Real.sin_sq_add_cos_sq ψ
  rw [hc] at hsq
  have hlt := hpos (sub_pos.2 (Real.sqrt_lt_sqrt (show (0 : ℝ) ≤ 4 + -1 by norm_num)
    (show (4 : ℝ) + -1 < 4 + 1 by norm_num))) (sub_pos.2 (one_div_lt_one_div_of_lt
      (show 0 < √2 - 1 by linarith) (show √2 - 1 < √2 - -1 by linarith)))
  rcases sq_eq_one_iff.1 (show Real.sin ψ ^ 2 = 1 by linarith) with h | h
  · rw [h] at h1
    linarith
  · rw [h, neg_neg] at h1
    linarith

end FurtherProofs.HaydenSundberg

end
