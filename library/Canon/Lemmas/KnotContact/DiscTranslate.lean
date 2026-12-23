/-
Translation of a disc in the symplectisation.
-/
import Canon.KnotContact.LinkDisc
import Canon.Lemmas.KnotContact.HalfPlane.StripBound
import Canon.Lemmas.KnotContact.StripMap

/-!
# Translates of discs

In `T*ℝ³` translation in the symplectisation scales the covectors.  A cylindrical structure
commutes with it and the cone over the link is invariant, so a disc scaled is a disc, with the same
punctures and chords.  Scaling the half plane translates every end along its strip, so a disc
composed with it is a disc too.

## Main definitions

* `KnotContact.translateDisc D hc`: the disc with its covectors multiplied by `c`.
* `KnotContact.rescaleDisc D ha`: the disc composed with `z ↦ a z`.
-/

noncomputable section

namespace KnotContact

open scoped RealInnerProductSpace ContDiff Pointwise

/-- Multiplication of the covector by `c`, as a linear equivalence. -/
def covectorScale {c : ℝ} (hc : c ≠ 0) : Phase ≃L[ℝ] Phase :=
  (ContinuousLinearEquiv.refl ℝ Space).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc))

theorem covectorScale_apply {c : ℝ} (hc : c ≠ 0) (x : Phase) :
    covectorScale hc x = (x.1, c • x.2) :=
  rfl

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}

/-- Convergence to a cylinder is kept, the translate of the cylinder changing. -/
theorem IsAsymptoticToCylinder.scale {u : ℂ → Phase} {x σ : ℝ} {U : ℂ → Phase}
    (hu : IsAsymptoticToCylinder u x σ U) {c : ℝ} (hc : 0 < c) :
    IsAsymptoticToCylinder (fun z => covectorScale hc.ne' (u z)) x σ U := by
  obtain ⟨a, ha, hd⟩ := hu
  refine ⟨c * a, mul_pos hc ha, fun n => ?_⟩
  obtain ⟨δ, hδ, C, R, hC⟩ := hd n
  set L : Phase →L[ℝ] Phase := (covectorScale hc.ne').toContinuousLinearMap
  refine ⟨δ, hδ, ‖L‖ * C, R, fun w hw hr => ?_⟩
  have e : (fun w => ((covectorScale hc.ne' (u (x + Complex.exp w))).1 - (U w).1,
      ‖(U w).2‖⁻¹ • ((covectorScale hc.ne' (u (x + Complex.exp w))).2 - (c * a) • (U w).2))) =
      (covectorScale hc.ne') ∘ fun w => ((u (x + Complex.exp w)).1 - (U w).1,
        ‖(U w).2‖⁻¹ • ((u (x + Complex.exp w)).2 - a • (U w).2)) := by
    funext w
    refine Prod.ext rfl ?_
    simp only [Function.comp_apply, covectorScale_apply]
    rw [mul_smul, ← smul_sub, smul_comm]
  rw [e, ContinuousLinearEquiv.iteratedFDerivWithin_comp_left _ _ uniqueDiffOn_endStrip hw,
    mul_assoc]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_left (hC w hw hr) (norm_nonneg _))

/-- The disc translated by `log c` in the symplectisation. -/
def translateDisc (D : LinkDisc K p J) {c : ℝ} (hc : 0 < c) : LinkDisc K p J where
  arity := D.arity
  puncture := D.puncture
  puncture_strictMono := D.puncture_strictMono
  isPositive := D.isPositive
  toFun z := covectorScale hc.ne' (D.toFun z)
  top := D.top
  chord := D.chord
  shape := D.shape
  contDiffOn := (covectorScale hc.ne').contDiff.comp_contDiffOn D.contDiffOn
  fibre_ne_zero z hz := smul_ne_zero hc.ne' (D.fibre_ne_zero z hz)
  holomorphic z hz := by
    show fderivWithin ℝ ((covectorScale hc.ne') ∘ D.toFun) upperHalf z 1 +
      J (covectorScale hc.ne' (D.toFun z))
        (fderivWithin ℝ ((covectorScale hc.ne') ∘ D.toFun) upperHalf z Complex.I) = 0
    rw [ContinuousLinearEquiv.comp_fderivWithin _
      (show UniqueDiffWithinAt ℝ upperHalf z from uniqueDiffWithinAt_upper hz.1)]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      covectorScale_apply, D.cylindrical.apply_scale _ c (D.fibre_ne_zero z hz) hc]
    exact (map_add (covectorScale hc.ne') _ _).symm.trans
      ((congrArg (covectorScale hc.ne') (D.holomorphic z hz)).trans (map_zero _))
  boundary s hs := by
    rcases D.boundary s hs with ⟨h0, t, ht, hi⟩ | ⟨h1, h0⟩
    · exact Or.inl ⟨smul_ne_zero hc.ne' h0, t, ht, by
        rw [covectorScale_apply, real_inner_smul_left, hi, mul_zero]⟩
    · exact Or.inr ⟨h1, smul_ne_zero hc.ne' h0⟩
  asymptotic_top := D.asymptotic_top.scale hc
  asymptotic i := (D.asymptotic i).scale hc
  cylindrical := D.cylindrical

/-- Over a cylinder the base is periodic in the real direction and the covector multiplies. -/
theorem cylinder_add_real (c : LinkChord K p) (r : Bool) (l : ℝ) (w : ℂ) :
    (c.cylinder r (w + l)).1 = (c.cylinder r w).1 ∧
      (c.cylinder r (w + l)).2 =
        Real.exp ((bif r then -1 else 1) * (c.length / Real.pi * l)) • (c.cylinder r w).2 := by
  cases r <;> simp [LinkChord.cylinder, flowCylinder, smul_smul, ← Real.exp_add] <;> ring_nf

/-- Scaling the domain translates an end along its strip, which keeps the convergence. -/
theorem IsAsymptoticToCylinder.rescale {u : ℂ → Phase} {x σ : ℝ} {c : LinkChord K p} {r : Bool}
    (hu : IsAsymptoticToCylinder u x σ (c.cylinder r)) {a : ℝ} (ha : 0 < a) :
    IsAsymptoticToCylinder (fun z => u (a * z)) (x / a) σ (c.cylinder r) := by
  obtain ⟨c₀, hc₀, hd⟩ := hu
  set l := Real.log a
  set κ := Real.exp ((bif r then -1 else 1) * (c.length / Real.pi * l))
  have hκ : 0 < κ := Real.exp_pos _
  refine ⟨c₀ * κ, mul_pos hc₀ hκ, fun n => ?_⟩
  obtain ⟨δ, hδ, C, R, hC⟩ := hd n
  set L : Phase →L[ℝ] Phase := (covectorScale hκ.ne').toContinuousLinearMap
  refine ⟨δ, hδ, ‖L‖ * (C * Real.exp (-δ * (σ * l))), R - σ * l, fun w hw hr => ?_⟩
  have hexp : ∀ v : ℂ, (a : ℂ) * (((x / a : ℝ) : ℂ) + Complex.exp v) =
      x + Complex.exp (v + l) := fun v => by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log ha]
    push_cast
    have : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    field_simp
  set g : ℂ → Phase := fun v => ((u (x + Complex.exp v)).1 - (c.cylinder r v).1,
    ‖(c.cylinder r v).2‖⁻¹ • ((u (x + Complex.exp v)).2 - c₀ • (c.cylinder r v).2)) with hg
  have e : (fun w => ((u (a * (((x / a : ℝ) : ℂ) + Complex.exp w))).1 - (c.cylinder r w).1,
      ‖(c.cylinder r w).2‖⁻¹ • ((u (a * (((x / a : ℝ) : ℂ) + Complex.exp w))).2 -
        (c₀ * κ) • (c.cylinder r w).2))) =
      (covectorScale hκ.ne') ∘ fun w => g (w + (l : ℂ)) := by
    funext v
    obtain ⟨h1, h2⟩ := cylinder_add_real c r l v
    simp only [hg, Function.comp_apply, covectorScale_apply, hexp, h1, h2]
    rw [norm_smul, Real.norm_of_nonneg hκ.le, smul_smul, smul_smul, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ hκ.ne', one_mul]
  have hs : (l : ℂ) +ᵥ endStrip = endStrip := by
    ext v
    simp [Set.mem_vadd_set_iff_neg_vadd_mem, endStrip]
  show ‖iteratedFDerivWithin ℝ n (fun w =>
    ((u (a * (((x / a : ℝ) : ℂ) + Complex.exp w))).1 - (c.cylinder r w).1,
      ‖(c.cylinder r w).2‖⁻¹ • ((u (a * (((x / a : ℝ) : ℂ) + Complex.exp w))).2 -
        (c₀ * κ) • (c.cylinder r w).2))) endStrip w‖ ≤ _
  rw [e, ContinuousLinearEquiv.iteratedFDerivWithin_comp_left _ _ uniqueDiffOn_endStrip hw,
    iteratedFDerivWithin_comp_add_right (f := g), hs, mul_assoc]
  refine (L.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_left ((hC _ (by simpa [endStrip] using hw) ?_).trans ?_)
      (norm_nonneg _))
  · simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  · simp only [Complex.add_re, Complex.ofReal_re]
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
    exact le_rfl

/-- The disc composed with the scaling `z ↦ a z` of its domain. -/
def rescaleDisc (D : LinkDisc K p J) {a : ℝ} (ha : 0 < a) : LinkDisc K p J :=
  have hne : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hm : Set.MapsTo (fun z : ℂ => (a : ℂ) * z)
      (puncturedHalf fun i => D.puncture i / a) (puncturedHalf D.puncture) := fun z hz =>
    ⟨by simpa using mul_nonneg ha.le hz.1, fun i he => hz.2 i (by
      push_cast
      rw [eq_div_iff hne, mul_comm]
      exact he)⟩
  { arity := D.arity
    puncture := fun i => D.puncture i / a
    puncture_strictMono := fun i j h => div_lt_div_of_pos_right (D.puncture_strictMono h) ha
    isPositive := D.isPositive
    toFun := fun z => D.toFun (a * z)
    top := D.top
    chord := D.chord
    shape := D.shape
    contDiffOn := D.contDiffOn.comp (contDiff_const.mul contDiff_id).contDiffOn hm
    fibre_ne_zero := fun z hz => D.fibre_ne_zero _ (hm hz)
    holomorphic := fun z hz => by
      have hu : UniqueDiffWithinAt ℝ upperHalf z := uniqueDiffWithinAt_upper hz.1
      have hs : a • upperHalf = upperHalf := by
        ext v
        simp [Set.mem_smul_set_iff_inv_smul_mem₀ ha.ne', upperHalf, ha]
      have e : fderivWithin ℝ (fun w : ℂ => D.toFun (a * w)) upperHalf z =
          a • fderivWithin ℝ D.toFun upperHalf (a * z) := by
        simpa only [Complex.real_smul, hs] using fderivWithin_comp_smul (f := D.toFun) a hu
      rw [e]
      simp only [smul_apply, map_smul, ← smul_add,
        D.holomorphic _ (hm hz), smul_zero]
    boundary := fun s hs => by
      rw [← Complex.ofReal_mul]
      exact D.boundary _ fun i he => hs i (by rw [← he, mul_div_cancel_left₀ _ ha.ne'])
    asymptotic_top := by simpa using D.asymptotic_top.rescale ha
    asymptotic := fun i => (D.asymptotic i).rescale ha
    cylindrical := D.cylindrical }

end KnotContact

end
