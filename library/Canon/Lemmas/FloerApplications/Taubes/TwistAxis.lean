/-
The dynamics of the twist tube along its axis and the potential of the covers of the axis.
-/
import Canon.Lemmas.FloerApplications.Taubes.ScalarFraming
import Canon.Lemmas.FloerApplications.Taubes.TwistStructure
import Canon.Lemmas.Manifold3.ReebVector
import Canon.Lemmas.Manifold3.SaddleTube
import Mathlib.Analysis.Real.Pi.Irrational

/-!
# The axis of the twist tube

For the twist form of speed one the axis is the only closed orbit.  Its linearised flow in the
frame `∂x` turns by `-t`, so the end operator of the `k`-fold cover is `∂ₛ + i ∂ₜ - k`.

## Main results

* `FarFloer.Taubes.TwistModel.reebOrbits_eq`, `asymptoticPotential_axis`, `endOperator_axis`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold3 EmbeddedContact

noncomputable section

namespace FarFloer.Taubes.TwistModel

open RadialForm (Space3)

/-- The turning flow is a Reeb flow of the twist form. -/
theorem isReebFlow_flow (c : ℝ) : IsReebFlow (TwistTube.twistForm c) (TwistTube.flow c) := by
  refine ⟨TwistTube.contMDiff_flow c, fun q => ?_, fun q =>
    ⟨fun t => (TwistTube.hasMFDerivAt_flow c q t).mdifferentiableAt, fun t => ?_⟩⟩
  · refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp [TwistTube.flow]
  · rw [(TwistTube.hasMFDerivAt_flow c q t).mfderiv]
    have e : ((1 : ℝ →L[ℝ] ℝ).smulRight (TwistTube.reebVector c (TwistTube.flow c t q))) (1 : ℝ) =
        TwistTube.reebVector c (TwistTube.flow c t q) := one_smul ℝ _
    exact e.symm ▸ TwistTube.reebVector_spec c (TwistTube.flow c t q)

theorem flow_axis (c a t : ℝ) :
    TwistTube.flow c t (SaddleTube.axis a) = SaddleTube.axis (a + t) := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp [SaddleTube.axis, TwistTube.flow]

/-- In the frame along the axis the linearised flow turns by `-c t`. -/
theorem framedFlow_axis (c a t : ℝ) :
    framedFlow (TwistTube.twistForm c) (TwistStructure.structureMap c) (TwistStructure.field c)
      (TwistTube.flow c) (SaddleTube.axis a) t =
      Complex.exp ((-(c * t) : ℝ) * Complex.I) • ContinuousLinearMap.id ℝ ℂ := by
  ext z
  let y : SolidTube := TwistTube.flow c t (SaddleTube.axis a)
  have hy : y.1 = ((0 : ℝ), (0 : ℝ)) := congrArg Prod.fst (flow_axis c a t)
  have hψ : ∀ q : SolidTube, q.1 = ((0 : ℝ), (0 : ℝ)) →
      (show Space3 from TwistStructure.field c q) = !₂[1, 0, 0] ∧
        (show Space3 from TwistStructure.structureMap c q (TwistStructure.field c q)) =
          !₂[0, 1, 0] := fun q hq => by
    have h1 : (show Space3 from TwistStructure.field c q) = !₂[1, 0, 0] := by
      simp [TwistStructure.field, TwistStructure.fieldUpstairs, hq]
    refine ⟨h1, (TwistStructure.structureMap_apply c q _).trans ?_⟩
    rw [show TwistStructure.field c q = (!₂[1, 0, 0] : Space3) from h1]
    simp [hq]
    rfl
  let D : Space3 [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) (TwistTube.twistForm c) y
  let u : Space3 := TwistStructure.field c y
  let v : Space3 := TwistStructure.structureMap c y (TwistStructure.field c y)
  let w : Space3 := Manifold3.flowDifferential (TwistTube.flow c) t (SaddleTube.axis a)
    (z.re • (show Space3 from TwistStructure.field c (SaddleTube.axis a)) +
      z.im • (show Space3 from TwistStructure.structureMap c (SaddleTube.axis a)
        (TwistStructure.field c (SaddleTube.axis a))))
  have e1 : D.toContinuousLinearMap ![v, 0] 1 w = D ![v, w] :=
    congrArg D (by funext i; fin_cases i <;> rfl)
  have e2 : D.toContinuousLinearMap ![u, 0] 1 w = D ![u, w] :=
    congrArg D (by funext i; fin_cases i <;> rfl)
  have h : framedFlow (TwistTube.twistForm c) (TwistStructure.structureMap c)
      (TwistStructure.field c) (TwistTube.flow c) (SaddleTube.axis a) t z =
      (-(D ![u, v])⁻¹ * D.toContinuousLinearMap ![v, 0] 1 w) • (1 : ℂ) +
        ((D ![u, v])⁻¹ * D.toContinuousLinearMap ![u, 0] 1 w) • Complex.I := rfl
  obtain ⟨hax, hbx⟩ := hψ (SaddleTube.axis a) rfl
  have hw : w = !₂[Real.cos (c * t) * z.re + Real.sin (c * t) * z.im,
      -Real.sin (c * t) * z.re + Real.cos (c * t) * z.im, 0] := by
    refine (TwistTube.mfderiv_flow c t _ _).trans ?_
    rw [hax, hbx]
    simp
  rw [h, e1, e2, hw, show u = !₂[1, 0, 0] from (hψ y hy).1,
    show v = !₂[0, 1, 0] from (hψ y hy).2]
  simp only [D]
  erw [TwistTube.extDeriv_twistForm, TwistTube.extDeriv_twistForm, TwistTube.extDeriv_twistForm]
  simp only [hy]
  apply Complex.ext <;>
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, -Complex.ofReal_mul,
      -Complex.ofReal_neg, -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
    ring

/-- The potential along the axis over the time `τ` is the scalar `-τ c`. -/
theorem asymptoticPotential_axis (c a τ t : ℝ) :
    asymptoticPotential (TwistTube.twistForm c) (TwistStructure.structureMap c)
      (TwistStructure.field c) (TwistTube.flow c) (SaddleTube.axis a) τ t =
      ((-(τ * c) : ℝ) : ℂ) • ContinuousLinearMap.id ℝ ℂ := by
  have hd : HasDerivAt
      (fun t' : ℝ => Complex.exp ((-(c * (τ * t')) : ℝ) * Complex.I) •
        ContinuousLinearMap.id ℝ ℂ)
      ((Complex.exp ((-(c * (τ * t)) : ℝ) * Complex.I) * ((-(c * τ) : ℝ) * Complex.I)) •
        ContinuousLinearMap.id ℝ ℂ) t := by
    have h : HasDerivAt (fun t' : ℝ => Complex.exp ((-(c * (τ * t')) : ℝ) * Complex.I))
        (Complex.exp ((-(c * (τ * t)) : ℝ) * Complex.I) * ((-(c * τ) : ℝ) * Complex.I)) t := by
      simpa [mul_assoc] using
        ((((hasDerivAt_id t).const_mul τ).const_mul c).neg.ofReal_comp.mul_const Complex.I).cexp
    exact h.smul_const (ContinuousLinearMap.id ℝ ℂ)
  have he : Complex.exp ((-(c * (τ * t)) : ℝ) * Complex.I) *
      Complex.exp (-((-(c * (τ * t)) : ℝ) * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hinv : (Complex.exp ((-(c * (τ * t)) : ℝ) * Complex.I) •
      ContinuousLinearMap.id ℝ ℂ).inverse =
      Complex.exp (-((-(c * (τ * t)) : ℝ) * Complex.I)) • ContinuousLinearMap.id ℝ ℂ :=
    ContinuousLinearMap.inverse_eq
      (by ext z; simp [← mul_assoc, ← Complex.exp_add])
      (by ext z; simp [← mul_assoc, ← Complex.exp_add])
  unfold asymptoticPotential
  rw [show (fun t' : ℝ => framedFlow (TwistTube.twistForm c) (TwistStructure.structureMap c)
      (TwistStructure.field c) (TwistTube.flow c) (SaddleTube.axis a) (τ * t')) =
      fun t' => Complex.exp ((-(c * (τ * t')) : ℝ) * Complex.I) • ContinuousLinearMap.id ℝ ℂ from
    funext fun t' => framedFlow_axis c a (τ * t'), hd.deriv, framedFlow_axis, hinv]
  ext z
  simp only [neg_apply, ContinuousLinearMap.comp_apply, mulI, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul]
  push_cast at he ⊢
  linear_combination ((c : ℂ) * τ * Complex.I * Complex.I * z) * he +
    ((c : ℂ) * τ * z) * Complex.I_mul_I

/-- No positive whole number is a multiple of `2π`. -/
theorem neg_natCast_ne {k : ℕ} (hk : 0 < k) (n : ℤ) : -(k : ℝ) ≠ 2 * Real.pi * n := fun h => by
  rcases eq_or_ne n 0 with rfl | hn
  · simp at h
    exact hk.ne' h
  · refine irrational_pi ⟨-(k : ℚ) / (2 * n), ?_⟩
    have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
    push_cast
    field_simp
    linarith

/-- For speed one the axis is the only closed orbit. -/
theorem reebOrbits_eq : reebOrbits (TwistTube.twistForm 1) = {range SaddleTube.axis} := by
  ext C
  constructor
  · rintro ⟨γ, T, ⟨hT, hγ, hper, -⟩, rfl⟩
    have hflow : γ = fun t => TwistTube.flow 1 t (γ 0) :=
      Reeb.trajectory_eq (TwistTube.isContactForm_twistForm 1) (isReebFlow_flow 1) hγ
        ((isReebFlow_flow 1).2.2 (γ 0)) (t₀ := 0) ((isReebFlow_flow 1).2.1 (γ 0)).symm
    have hback : TwistTube.flow 1 T (γ 0) = γ 0 := by
      conv_rhs => rw [← hper 0, zero_add]
      exact (congrFun hflow T).symm
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).1
      (add_eq_left.1 (congrArg Prod.snd hback))
    obtain rfl : T = n := by simpa using hn.symm
    have hn0 : n ≠ 0 := fun e => by simp [e] at hT
    have hcos : Real.cos (1 * (n : ℝ)) ≠ 1 := by
      rw [one_mul]
      intro h
      obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 h
      rcases eq_or_ne k 0 with rfl | hk0
      · exact hn0 (by exact_mod_cast (show (n : ℝ) = 0 by simpa using hk.symm))
      · refine irrational_pi ⟨(n : ℚ) / (2 * k), ?_⟩
        have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk0
        push_cast
        field_simp
        linarith
    obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (γ 0).2
    have h0 : γ 0 = SaddleTube.axis a := by
      have e0 := congrArg (fun r : SolidTube => r.1.1) hback
      have e1 := congrArg (fun r : SolidTube => r.1.2) hback
      simp only [TwistTube.flow] at e0 e1
      have hs : (γ 0).1.1 * (γ 0).1.1 + (γ 0).1.2 * (γ 0).1.2 = 0 := by
        refine (mul_eq_zero.1 (show (2 - 2 * Real.cos (1 * (n : ℝ))) *
          ((γ 0).1.1 * (γ 0).1.1 + (γ 0).1.2 * (γ 0).1.2) = 0 by
            linear_combination (-2 * (γ 0).1.1) * e0 - 2 * (γ 0).1.2 * e1)).resolve_left ?_
        exact fun e => hcos (by linarith)
      obtain ⟨hx, hy⟩ := mul_self_add_mul_self_eq_zero.1 hs
      exact Prod.ext (Prod.ext hx hy) ha.symm
    rw [mem_singleton_iff, hflow, h0]
    simp only [flow_axis]
    exact (Equiv.addLeft a).surjective.range_comp SaddleTube.axis
  · rintro rfl
    refine ⟨SaddleTube.axis, 1, ⟨one_pos, ?_, SaddleTube.axis_periodic, SaddleTube.axis_injOn⟩,
      rfl⟩
    rw [show SaddleTube.axis = fun t => TwistTube.flow 1 t (SaddleTube.axis 0) from
      funext fun t => by rw [flow_axis, zero_add]]
    exact (isReebFlow_flow 1).2.2 _

/-- The end operator of the `k`-fold axis is `∂ₛ + i ∂ₜ - k`. -/
theorem endOperator_axis (k : ℕ) :
    endOperator (TwistTube.twistForm 1) (TwistStructure.structureMap 1) (TwistStructure.field 1)
      (TwistTube.flow 1) (SaddleTube.axis 0) ((k : ℝ) * 1) =
      cylinderOperator fun _ _ => ((-(k : ℝ) : ℝ) : ℂ) • ContinuousLinearMap.id ℝ ℂ := by
  unfold endOperator
  rw [funext (asymptoticPotential_axis 1 0 _)]
  simp only [mul_one]
  rw [switchedPotential_scalar]

end FarFloer.Taubes.TwistModel

end
