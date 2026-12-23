/-
A round circle of the plane is not turned around by an isotopy of the plane.
-/
import Canon.Lemmas.Khovanov.SpaceCurve
import Canon.Lemmas.Topology.LogChange

/-!
# A round circle is not turned around by an isotopy

Let `h_u`, `0 ≤ u ≤ 1`, be a continuous family of homeomorphisms of space that map vertical lines
to vertical lines, with `h_0` the identity.  If `h_1` carries the round circle of radius `ρ`,
run counterclockwise, onto a round circle about the origin, then the image is run
counterclockwise as well: `h_1 (circle s)` is never the point of parameter `-φ s` of a round
circle, for a continuous `φ` of the line onto itself with `φ 1 = φ 0 + 1`.

The proof counts turns.  The curve `s ↦ h_u (circle s) - h_u (centre)` of the complex plane has
no zero, because `h_u` is injective on vertical lines, so the change of its logarithm does not
depend on `u` (`Complex.logChange_boundary`).  For `u = 0` it is `2πi`.  For `u = 1` the curve is
a clockwise circle about the origin minus a point `c` off that circle, and the change is `-2πi`
when `c` is inside the circle (move `c` to the origin) and `0` when it is outside (the curve
stays in a disc about `-c` that does not hold the origin).

* `Khovanov.SpaceCurve.not_isotopy_circle_reverse`: the statement.
-/

open Set Real

namespace Khovanov.SpaceCurve

/-- The complex number `x + iy` of the point `(x, y)` of the plane. -/
def toComplex (p : ℝ × ℝ) : ℂ := ⟨p.1, p.2⟩

theorem continuous_toComplex : Continuous toComplex := by
  have e : toComplex = fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I :=
    funext fun p => Complex.mk_eq_add_mul_I p.1 p.2
  rw [e]
  fun_prop

theorem toComplex_injective : Function.Injective toComplex := fun _ _ h =>
  Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)

theorem sq_norm_toComplex (p : ℝ × ℝ) : ‖toComplex p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [toComplex]
  ring

/-- The point of parameter `t` of the round circle of radius `ρ` is `ρ e^{2πit}`. -/
theorem toComplex_circle (ρ z t : ℝ) :
    toComplex (circle ρ z t).1 = ρ * Complex.exp ((2 * π * t : ℝ) * Complex.I) := by
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    rfl
  · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    rfl

theorem norm_mul_exp {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = ρ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hρ.le]

/-- The round circle does not pass through its centre. -/
theorem circle_fst_ne_zero {ρ : ℝ} (hρ : 0 < ρ) (z t : ℝ) : (circle ρ z t).1 ≠ (0, 0) := by
  intro e
  have h := norm_mul_exp hρ (2 * π * t)
  rw [← toComplex_circle ρ z t, e] at h
  have hz : toComplex ((0 : ℝ), (0 : ℝ)) = 0 := Complex.ext rfl rfl
  rw [hz, norm_zero] at h
  exact hρ.ne h

/-- Along the curve `ρ e^{iθ(s)}` the logarithm changes by `i (θ(1) - θ(0))`. -/
theorem logChange_mul_exp {ρ : ℝ} (hρ : 0 < ρ) {θ : unitInterval → ℝ} (hθ : Continuous θ) :
    Complex.logChange (fun s => (ρ : ℂ) * Complex.exp ((θ s : ℂ) * Complex.I)) =
      ((θ 1 - θ 0 : ℝ) : ℂ) * Complex.I := by
  rw [Complex.logChange_eq (ℓ := fun s => ((Real.log ρ : ℝ) : ℂ) + (θ s : ℂ) * Complex.I)
    (by fun_prop) fun s => by rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ]]
  push_cast
  ring

section Sweep

variable (h : unitInterval → ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ)) (ρ z : ℝ)

/-- The point of parameter `s` of the round circle minus the centre of the circle, both moved
by the homeomorphism `h u`, as a complex number. -/
noncomputable def sweep (p : unitInterval × unitInterval) : ℂ :=
  toComplex (h p.2 (circle ρ z p.1)).1 - toComplex (h p.2 ((0, 0), z)).1

variable {h}

theorem continuous_sweep
    (hc : Continuous fun p : unitInterval × ((ℝ × ℝ) × ℝ) => h p.1 p.2) :
    Continuous (sweep h ρ z) := by
  have c1 : Continuous fun p : unitInterval × unitInterval => h p.2 (circle ρ z p.1) :=
    hc.comp (continuous_snd.prodMk ((contDiff_circle ρ z).continuous.comp
      (continuous_subtype_val.comp continuous_fst)))
  have c2 : Continuous fun p : unitInterval × unitInterval => h p.2 (((0 : ℝ), (0 : ℝ)), z) :=
    hc.comp (continuous_snd.prodMk continuous_const)
  exact (continuous_toComplex.comp c1.fst).sub (continuous_toComplex.comp c2.fst)

variable {ρ}

theorem sweep_ne_zero (hρ : 0 < ρ) (hfib : ∀ t y y', (h t y).1 = (h t y').1 → y.1 = y'.1)
    (p : unitInterval × unitInterval) : sweep h ρ z p ≠ 0 := fun e =>
  circle_fst_ne_zero hρ z p.1 (hfib p.2 _ _ (toComplex_injective (sub_eq_zero.1 e)))

end Sweep

/-- The clockwise circle `ρ e^{-2πiφ(s)}` minus the point `uc`. -/
noncomputable def shrink (ρ : ℝ) (φ : ℝ → ℝ) (c : ℂ) (p : unitInterval × unitInterval) : ℂ :=
  (ρ : ℂ) * Complex.exp (((2 * π * -φ p.1 : ℝ) : ℂ) * Complex.I) - ((p.2 : ℝ) : ℂ) * c

theorem continuous_shrink (ρ : ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ) (c : ℂ) :
    Continuous (shrink ρ φ c) := by
  unfold shrink
  fun_prop

theorem shrink_ne_zero {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ → ℝ) {c : ℂ} (hc : ‖c‖ < ρ)
    (p : unitInterval × unitInterval) : shrink ρ φ c p ≠ 0 := by
  intro e
  have h1 := congrArg norm (sub_eq_zero.1 e)
  rw [norm_mul_exp hρ, norm_mul, Complex.norm_real, Real.norm_of_nonneg p.2.2.1] at h1
  have h2 : (p.2 : ℝ) * ‖c‖ ≤ 1 * ‖c‖ := mul_le_mul_of_nonneg_right p.2.2.2 (norm_nonneg c)
  linarith

/-- **A round circle is not turned around by an isotopy.**  A continuous family `h` of
homeomorphisms of space that starts at the identity and is injective on vertical lines does not
end at a map that carries the counterclockwise round circle of radius `ρ` to a clockwise round
circle about the origin. -/
theorem not_isotopy_circle_reverse {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ') (z z' : ℝ)
    {h : unitInterval → ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ)}
    (hc : Continuous fun p : unitInterval × ((ℝ × ℝ) × ℝ) => h p.1 p.2)
    (h0 : h 0 = Homeomorph.refl _)
    (hfib : ∀ t y y', (h t y).1 = (h t y').1 → y.1 = y'.1)
    {φ : ℝ → ℝ} (hφc : Continuous φ) (hφ : φ 1 = φ 0 + 1) (hsurj : Function.Surjective φ)
    (hend : ∀ s, (h 1 (circle ρ z s)).1 = (circle ρ' z' (-φ s)).1) : False := by
  have hb := Complex.logChange_boundary (continuous_sweep ρ z hc) (sweep_ne_zero z hρ hfib)
  have hside : (fun u : unitInterval => sweep h ρ z (1, u)) = fun u => sweep h ρ z (0, u) := by
    funext u
    have e : circle ρ z ((1 : unitInterval) : ℝ) = circle ρ z ((0 : unitInterval) : ℝ) := by
      simpa using circle_periodic ρ z 0
    simp only [sweep, e]
  have hstart : (fun s : unitInterval => sweep h ρ z (s, 0)) =
      fun s : unitInterval => (ρ : ℂ) * Complex.exp (((2 * π * (s : ℝ) : ℝ) : ℂ) * Complex.I) := by
    funext s
    have hz : toComplex ((0 : ℝ), (0 : ℝ)) = 0 := Complex.ext rfl rfl
    show toComplex (h 0 (circle ρ z s)).1 - toComplex (h 0 ((0, 0), z)).1 = _
    rw [h0]
    show toComplex (circle ρ z s).1 - toComplex ((0 : ℝ), (0 : ℝ)) = _
    rw [hz, sub_zero, toComplex_circle]
  have hfinal : (fun s : unitInterval => sweep h ρ z (s, 1)) =
      fun s : unitInterval => (ρ' : ℂ) * Complex.exp (((2 * π * -φ s : ℝ) : ℂ) * Complex.I) -
        toComplex (h 1 ((0, 0), z)).1 := by
    funext s
    simp only [sweep, hend, toComplex_circle]
  have e0 : Complex.logChange (fun s : unitInterval => sweep h ρ z (s, 0)) =
      ((2 * π : ℝ) : ℂ) * Complex.I := by
    rw [hstart, logChange_mul_exp hρ (θ := fun s : unitInterval => 2 * π * (s : ℝ))
      (by fun_prop)]
    simp
  have e1 : Complex.logChange (fun s : unitInterval => sweep h ρ z (s, 1)) =
      ((2 * π : ℝ) : ℂ) * Complex.I := by
    rw [hside] at hb
    linear_combination e0 - hb
  have hpi : ((2 * π : ℝ) : ℂ) * Complex.I ≠ 0 := by
    have := Complex.two_pi_I_ne_zero
    push_cast
    exact this
  set c : ℂ := toComplex (h 1 ((0, 0), z)).1 with hcdef
  rcases lt_trichotomy ‖c‖ ρ' with hlt | heq | hgt
  · -- the centre has stayed inside the circle: move it to the origin
    have hb2 := Complex.logChange_boundary (continuous_shrink ρ' hφc c)
      (shrink_ne_zero hρ' φ hlt)
    have key : Complex.exp (((2 * π * -φ 1 : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((2 * π * -φ 0 : ℝ) : ℂ) * Complex.I) := by
      rw [hφ]
      have e : ((2 * π * -(φ 0 + 1) : ℝ) : ℂ) = ((2 * π * -φ 0 : ℝ) : ℂ) - 2 * π := by
        push_cast
        ring
      rw [e]
      exact Complex.exp_mul_I_periodic.sub_eq _
    have hside2 : (fun u : unitInterval => shrink ρ' φ c (1, u)) =
        fun u => shrink ρ' φ c (0, u) := by
      funext u
      simp only [shrink, Set.Icc.coe_one, Set.Icc.coe_zero, key]
    have hs0 : (fun s : unitInterval => shrink ρ' φ c (s, 0)) =
        fun s : unitInterval =>
          (ρ' : ℂ) * Complex.exp (((2 * π * -φ s : ℝ) : ℂ) * Complex.I) := by
      funext s
      simp [shrink]
    have hs1 : (fun s : unitInterval => shrink ρ' φ c (s, 1)) =
        fun s => sweep h ρ z (s, 1) := by
      rw [hfinal]
      funext s
      simp [shrink, hcdef]
    have e2 : Complex.logChange (fun s : unitInterval => shrink ρ' φ c (s, 0)) =
        ((-(2 * π) : ℝ) : ℂ) * Complex.I := by
      rw [hs0, logChange_mul_exp hρ' (θ := fun s : unitInterval => 2 * π * -φ s)
        (by fun_prop)]
      simp only [Set.Icc.coe_one, Set.Icc.coe_zero, hφ]
      push_cast
      ring
    rw [hside2, hs1, e1, e2] at hb2
    refine hpi ?_
    push_cast at hb2 ⊢
    linear_combination (-1 / 2 : ℂ) * hb2
  · -- the centre has not come onto the circle
    have hq : (h 1 ((0, 0), z)).1 ∈ range fun t => (circle ρ' z' t).1 := by
      rw [range_circle_fst hρ' z', Set.mem_ofPred_eq, ← sq_norm_toComplex, ← hcdef, heq]
    obtain ⟨t, ht⟩ := hq
    have ht' : (circle ρ' z' t).1 = (h 1 ((0, 0), z)).1 := ht
    obtain ⟨s, hs⟩ := hsurj (-t)
    have e := hend s
    rw [hs, neg_neg, ht'] at e
    exact circle_fst_ne_zero hρ z s (hfib 1 _ _ e)
  · -- the centre has left the circle: the curve does not turn around the origin
    have hz := Complex.logChange_eq_zero_of_norm_sub_lt (γ := fun s => sweep h ρ z (s, 1))
      (A := -c) ((continuous_sweep ρ z hc).comp (continuous_id.prodMk continuous_const))
      (fun s => by
        show ‖sweep h ρ z (s, 1) - -c‖ < ‖-c‖
        rw [show sweep h ρ z (s, 1) =
            (ρ' : ℂ) * Complex.exp (((2 * π * -φ s : ℝ) : ℂ) * Complex.I) - c from
          congrFun hfinal s, sub_neg_eq_add, sub_add_cancel, norm_mul_exp hρ', norm_neg]
        exact hgt)
      (congrFun hside 1).symm
    exact hpi (e1.symm.trans hz)

end Khovanov.SpaceCurve
