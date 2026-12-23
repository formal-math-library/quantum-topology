/-
Radial changes of the plane and tubes read on the circle.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Bridge.Proofs.Spin.FillingCopy
import Canon.Lemmas.Knot.TubeComplement
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Port.Manifold.InverseFunction
import Canon.Lemmas.FurtherProofs.RationalSurgery.Knot.CoreGeneralPosition
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.Tactic.Have

/-!
# Radial changes of the plane and tubes read on the circle

A function of the radius with positive values and derivative gives a local diffeomorphism of the
plane off the origin.  One such change shrinks the plane into the disc of radius five and keeps
the disc of radius two.  A tube, read on the plane times the circle, is an open embedding and a
local diffeomorphism.

## Main definitions and results

* `Knot.CassonGordon.scaleRadius`, `Knot.CassonGordon.isLocalDiffeomorphAt_scaleRadius`.
* `Knot.CassonGordon.exists_shrinkRadius`: the shrinking.
* `Knot.CassonGordon.discTube`, `Knot.CassonGordon.isOpenEmbedding_discTube`.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.RationalSurgery.Knot.CassonGordon

open FurtherProofs.RationalSurgery

/-- The point of the same direction whose radius is the value of `h` at the radius. -/
def scaleRadius (h : ℝ → ℝ) (w : ℂ) : ℂ := (h ‖w‖ / ‖w‖) • w

/-- The radius of a scaled point. -/
theorem norm_scaleRadius {h : ℝ → ℝ} {w : ℂ} (hw : w ≠ 0) (hh : 0 ≤ h ‖w‖) :
    ‖scaleRadius h w‖ = h ‖w‖ := by
  rw [scaleRadius, norm_smul, Real.norm_of_nonneg (div_nonneg hh (norm_nonneg w)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw)]

/-- A radius which is kept keeps the point. -/
theorem scaleRadius_of_eq {h : ℝ → ℝ} {w : ℂ} (hh : h ‖w‖ = ‖w‖) : scaleRadius h w = w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [scaleRadius]
  · rw [scaleRadius, hh, div_self (norm_ne_zero_iff.2 hw), one_smul]

/-- The value at a polar point. -/
theorem scaleRadius_mul_coe (h : ℝ → ℝ) {m : ℝ} (hm : 0 < m) (a : Circle) :
    scaleRadius h (m * (a : ℂ)) = h m * (a : ℂ) := by
  have e : ‖(m : ℂ) * (a : ℂ)‖ = m := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hm.le]
  rw [scaleRadius, e, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    div_mul_cancel₀ _ hm.ne']

/-- The scalings compose. -/
theorem scaleRadius_scaleRadius {g h : ℝ → ℝ} {w : ℂ} (hh : 0 < h ‖w‖)
    (hg : g (h ‖w‖) = ‖w‖) : scaleRadius g (scaleRadius h w) = w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [scaleRadius]
  rw [scaleRadius, norm_scaleRadius hw hh.le, hg, scaleRadius, smul_smul,
    div_mul_div_comm, mul_comm, div_self (mul_ne_zero hh.ne' (norm_ne_zero_iff.2 hw)), one_smul]

/-- The scaling is smooth off the origin. -/
theorem contDiffAt_scaleRadius {h : ℝ → ℝ} {w : ℂ} (hw : w ≠ 0) (hh : ContDiffAt ℝ ∞ h ‖w‖) :
    ContDiffAt ℝ ∞ (scaleRadius h) w :=
  ((hh.comp w (contDiffAt_norm ℝ hw)).div (contDiffAt_norm ℝ hw) (norm_ne_zero_iff.2 hw)).smul
    contDiffAt_id

/-- **A radial change** with positive value and derivative is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_scaleRadius {h : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hd : ContDiffOn ℝ ∞ h s) {w : ℂ} (hw : w ≠ 0) (hws : ‖w‖ ∈ s) (hpos : 0 < h ‖w‖)
    (hder : 0 < deriv h ‖w‖) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (scaleRadius h) w := by
  have hat : ContDiffAt ℝ ∞ h ‖w‖ := hd.contDiffAt (hs.mem_nhds hws)
  let d : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hder.ne')
  have hD : HasFDerivAt h (d : ℝ →L[ℝ] ℝ) ‖w‖ :=
    (hat.differentiableAt (by simp)).hasDerivAt.hasFDerivAt_equiv hder.ne'
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hst := hat.hasStrictFDerivAt' hD hn
  let g := hat.localInverse hD hn
  have hgd : ContDiffAt ℝ ∞ g (h ‖w‖) := hat.to_localInverse hD hn
  have hsc := contDiffAt_scaleRadius hw hat
  have hnorm : ‖scaleRadius h w‖ = h ‖w‖ := norm_scaleRadius hw hpos.le
  have hne : scaleRadius h w ≠ 0 := norm_pos_iff.1 (hnorm.symm ▸ hpos)
  have hgd' : ContDiffAt ℝ ∞ (scaleRadius g) (scaleRadius h w) :=
    contDiffAt_scaleRadius hne (hnorm ▸ hgd)
  have hid : scaleRadius g ∘ scaleRadius h =ᶠ[𝓝 w] id := by
    filter_upwards [continuous_norm.continuousAt.eventually hst.eventually_left_inverse,
      continuous_norm.continuousAt.eventually (hat.continuousAt.eventually (lt_mem_nhds hpos))]
      with v hv hvp
    exact scaleRadius_scaleRadius hvp hv
  have hU : IsOpen {v : ℂ | v ≠ 0 ∧ ‖v‖ ∈ s} :=
    (isOpen_ne_fun continuous_id continuous_const).inter (hs.preimage continuous_norm)
  refine Port.isLocalDiffeomorphAt_of_bijective_mfderiv hU (fun v hv =>
    (contDiffAt_scaleRadius hv.1 (hd.contDiffAt (hs.mem_nhds hv.2))).contMDiffAt.contMDiffWithinAt)
    ⟨hw, hws⟩ ?_
  rw [mfderiv_eq_fderiv]
  have hc : fderiv ℝ (scaleRadius g ∘ scaleRadius h) w = ContinuousLinearMap.id ℝ ℂ := by
    rw [hid.fderiv_eq, fderiv_id]
  rw [fderiv_comp w (hgd'.differentiableAt (by simp)) (hsc.differentiableAt (by simp))] at hc
  have hinj : Injective (fderiv ℝ (scaleRadius h) w) := fun a b hab => by
    have := congrArg (fderiv ℝ (scaleRadius g) (scaleRadius h w)) hab
    simpa [← ContinuousLinearMap.comp_apply, hc] using this
  exact ⟨hinj, LinearMap.surjective_of_injective
    (f := (fderiv ℝ (scaleRadius h) w).toLinearMap) hinj⟩

/-- The bound `x / (1 + x exp (-1/x))` of the shift. -/
def boundedShift (x : ℝ) : ℝ := x / (1 + x * expNegInvGlue x)

/-- The denominator is positive. -/
theorem boundedShift_denominator_pos (x : ℝ) : 0 < 1 + x * expNegInvGlue x := by
  rcases le_or_gt x 0 with h | h
  · simp [expNegInvGlue.zero_of_nonpos h]
  · have := expNegInvGlue.nonneg x
    positivity

/-- **The shrinking.**  An increasing function of the radius, the identity up to two and below
five, with positive derivative. -/
theorem exists_shrinkRadius : ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ r, 0 < deriv h r) ∧
    (∀ r ≤ (2 : ℝ), h r = r) ∧ ∀ r, h r < 5 := by
  have hE : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
  have hsm : ContDiff ℝ ∞ boundedShift :=
    contDiff_id.div (contDiff_const.add (contDiff_id.mul hE))
      fun x => (boundedShift_denominator_pos x).ne'
  have hzero : ∀ x ≤ (0 : ℝ), boundedShift x = x := fun x hx => by
    simp [boundedShift, expNegInvGlue.zero_of_nonpos hx]
  have hder : ∀ x, 0 < deriv boundedShift x := fun x => by
    have hd : HasDerivAt boundedShift ((1 * (1 + x * expNegInvGlue x) -
        x * (1 * expNegInvGlue x + x * deriv expNegInvGlue x)) /
        (1 + x * expNegInvGlue x) ^ 2) x :=
      (hasDerivAt_id x).div (((hasDerivAt_id x).mul
        (hE.differentiable (by simp) x).hasDerivAt).const_add 1)
        (boundedShift_denominator_pos x).ne'
    rw [hd.deriv]
    refine div_pos ?_ (pow_pos (boundedShift_denominator_pos x) 2)
    suffices x * x * deriv expNegInvGlue x < 1 by linarith
    rcases le_or_gt x 0 with h | h
    · rcases h.lt_or_eq with h | rfl
      · rw [((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (Filter.eventually_of_mem
          (Iio_mem_nhds h) fun y hy => expNegInvGlue.zero_of_nonpos (le_of_lt hy))).deriv]
        simp
      · simp
    · have he : expNegInvGlue =ᶠ[𝓝 x] fun y => Real.exp (-y⁻¹) := by
        filter_upwards [lt_mem_nhds h] with y hy
        simp [expNegInvGlue, not_le.2 hy]
      rw [he.deriv_eq, show deriv (fun y : ℝ => Real.exp (-y⁻¹)) x = _ from
        ((hasDerivAt_inv h.ne').neg.exp).deriv]
      have h1 : Real.exp (-x⁻¹) < 1 := Real.exp_lt_one_iff.2 (by
        have := inv_pos.2 h
        linarith)
      refine lt_of_eq_of_lt ?_ h1
      simp only [Pi.neg_apply]
      field_simp
  refine ⟨fun r => 2 + boundedShift (r - 2), contDiff_const.add
    (hsm.comp (contDiff_id.sub contDiff_const)), fun r => ?_, fun r hr => ?_, fun r => ?_⟩
  · rw [deriv_const_add, deriv_comp_sub_const]
    exact hder _
  · show 2 + boundedShift (r - 2) = r
    rw [hzero _ (by linarith)]
    ring
  · suffices boundedShift (r - 2) < 3 by linarith
    set x := r - 2
    rcases lt_or_ge x 3 with h | h
    · rcases le_or_gt x 0 with h0 | h0
      · rw [hzero x h0]
        linarith
      · refine lt_of_le_of_lt (div_le_self h0.le ?_) h
        have := mul_nonneg h0.le (expNegInvGlue.nonneg x)
        linarith
    · rw [boundedShift, div_lt_iff₀ (boundedShift_denominator_pos x)]
      have h1 : 2 / 3 ≤ expNegInvGlue x := by
        rw [expNegInvGlue, if_neg (by linarith)]
        have h2 := Real.add_one_le_exp (-x⁻¹)
        have h3 : x⁻¹ ≤ 1 / 3 := by
          rw [one_div]
          exact inv_anti₀ (by norm_num) h
        linarith
      nlinarith

section Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}

/-- A tube read on the plane times the circle. -/
def discTube (T : Knot.Tube L) (i : Fin n) (x : ℂ × Circle) : M := T i (Complex.arg x.2, x.1)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The value at an angle. -/
theorem discTube_exp (T : Knot.Tube L) (i : Fin n) (w : ℂ) (t : ℝ) :
    discTube T i (w, Circle.exp t) = T i (t, w) :=
  T.apply_arg_exp i t w

omit [IsManifold (𝓡 3) ∞ M] in
/-- The tube is injective. -/
theorem discTube_injective (T : Knot.Tube L) (i : Fin n) : Injective (discTube T i) := by
  rintro ⟨w, u⟩ ⟨w', u'⟩ h
  obtain ⟨-, hw, k, hk⟩ := T.injective h
  refine Prod.ext hw ?_
  calc u = Circle.exp (Complex.arg u) := (Circle.exp_arg u).symm
    _ = Circle.exp (Complex.arg u') := Circle.exp_eq_exp.2 ⟨k, by linarith⟩
    _ = u' := Circle.exp_arg u'

/-- The tube is a local diffeomorphism. -/
theorem isLocalDiffeomorph_discTube (T : Knot.Tube L) (i : Fin n) :
    IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3) ∞ (discTube T i) := by
  rintro ⟨w, u⟩
  rw [← Circle.exp_arg u]
  refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
    (j := Prod.map id Circle.exp) (j' := T i ∘ Prod.swap) (w := (w, Complex.arg (u : ℂ)))
    (((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph.prodMap
      Manifold.isLocalDiffeomorph_circleExp) _) ?_
    (Eventually.of_forall fun v => discTube_exp T i v.1 v.2)
  have h : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (T i) := fun p => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact T.isLocalDiffeomorphAt_self i p
  exact ((Diffeomorph.prodComm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ℂ ℝ ∞).isLocalDiffeomorph _).comp _ _ (h _)

/-- The tube is an open embedding. -/
theorem isOpenEmbedding_discTube (T : Knot.Tube L) (i : Fin n) :
    IsOpenEmbedding (discTube T i) :=
  (isLocalDiffeomorph_discTube T i).isLocalHomeomorph.isOpenEmbedding_of_injective
    (discTube_injective T i)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The core and nothing else lies on the link. -/
theorem discTube_mem_complement [T2Space M] (T : Knot.Tube L) (i : Fin n) {w : ℂ} (hw : w ≠ 0)
    (u : Circle) :
    discTube T i (w, u) ∈ L.complement :=
  T.mem_complement i _ hw

end Tube

end FurtherProofs.RationalSurgery.Knot.CassonGordon
