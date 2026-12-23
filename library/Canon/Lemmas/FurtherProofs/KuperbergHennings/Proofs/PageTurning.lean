/-
How an isotopy of the page turns directions.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.PageTurn
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# The turning of directions by an isotopy

An isotopy which starts at the identity turns every direction at every point by a well-defined
angle.  So the image of a curve at the end of the isotopy has a continuous angle: that of the curve,
changed by this turning.

## Main results

* `FurtherProofs.KuperbergHennings.PageIsotopy.exists_turning`: the turning of directions.
-/

open scoped ContDiff Topology
open Complex (I)
open Filter Set DefectTQFT.SurgeryHQFT.OpenBook

noncomputable section

namespace FurtherProofs.KuperbergHennings

theorem exp_eq_norm_mul (z : ℂ) (θ : ℝ) : Complex.exp (z + θ * I) =
    ‖Complex.exp (z + θ * I)‖ * Complex.exp ((θ + z.im : ℝ) * I) := by
  rw [Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  exact Complex.ext (by simp) (by simp [add_comm])

namespace PageIsotopy

variable {n : ℕ} (Ψ : PageIsotopy n)

/-- The differentials of an isotopy are injective. -/
theorem fderiv_ne_zero (t : ℝ) (p : ℂ) {v : ℂ} (hv : v ≠ 0) : fderiv ℝ (Ψ.toFun t) p v ≠ 0 :=
  fun h => hv <| by
    simpa [h] using (congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (Ψ.fderiv_inv_comp t p)).symm

/-- **The turning of directions.**  There is a continuous function `Δ` such that the isotopy turns
the direction of the angle `θ` at the point `p` by the angle `Δ (p, θ)`.  It vanishes where the maps
of the isotopy are translations. -/
theorem exists_turning : ∃ Δ : ℂ × ℝ → ℝ, Continuous Δ ∧
    (∀ (p : ℂ) (θ : ℝ), fderiv ℝ (Ψ.toFun 1) p (Complex.exp (θ * I)) =
      ‖fderiv ℝ (Ψ.toFun 1) p (Complex.exp (θ * I))‖ * Complex.exp ((θ + Δ (p, θ) : ℝ) * I)) ∧
    ∀ (p : ℂ) (θ : ℝ), (∀ t, fderiv ℝ (Ψ.toFun t) p = ContinuousLinearMap.id ℝ ℂ) →
      Δ (p, θ) = 0 := by
  let v : ℝ × ℂ × ℝ → ℂ := fun x => fderiv ℝ (Ψ.toFun x.1) x.2.1 (Complex.exp (x.2.2 * I))
  have hv0 : ∀ x, v x / Complex.exp (x.2.2 * I) ≠ 0 := fun x =>
    div_ne_zero (Ψ.fderiv_ne_zero _ _ (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
  have hv : Continuous v := by
    have h : ContDiff ℝ ∞ fun y : (ℝ × ℂ × ℝ) × ℂ => Ψ.toFun y.1.1 y.2 :=
      Ψ.contDiff_toFun.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    have h1 : ContDiff ℝ ∞ fun x : ℝ × ℂ × ℝ => Complex.exp (x.2.2 * I) :=
      Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
        (contDiff_snd.comp contDiff_snd)).mul contDiff_const)
    exact (ContDiff.fderiv_apply (f := fun x : ℝ × ℂ × ℝ => Ψ.toFun x.1) (m := 1) (n := 0)
      (h.of_le (WithTop.coe_le_coe.2 le_top)) (contDiff_fst.comp contDiff_snd)
      (h1.of_le (by simp)) (by norm_num)).continuous
  let H : C(unitInterval × (ℂ × ℝ), {z : ℂ // z ≠ 0}) :=
    ⟨fun x => ⟨v (x.1, x.2) / Complex.exp (x.2.2 * I), hv0 (x.1, x.2)⟩, by
      refine Continuous.subtype_mk (Continuous.div (hv.comp (by fun_prop)) (by fun_prop)
        fun x => Complex.exp_ne_zero _) _⟩
  have H0 : ∀ y, H (0, y) = ⟨_, Complex.exp_ne_zero ((ContinuousMap.const _ 0 : C(ℂ × ℝ, ℂ)) y)⟩ :=
    fun y => by
    refine Subtype.ext ?_
    have h0 : Ψ.toFun 0 = id := funext Ψ.toFun_zero
    simp [H, v, h0]
  let Λ := Complex.isCoveringMap_exp.liftHomotopy H _ H0
  have hΛ : ∀ x, Complex.exp (Λ x) = H x := fun x =>
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H _ H0) x)
  have hΛ0 : ∀ p, Λ (0, p) = 0 := fun p =>
    Complex.isCoveringMap_exp.liftHomotopy_zero H _ H0 p
  refine ⟨fun y => (Λ (1, y)).im, by fun_prop, fun p θ => ?_, fun p θ h => ?_⟩
  · have h1 : Complex.exp (Λ (1, p, θ)) =
        fderiv ℝ (Ψ.toFun 1) p (Complex.exp (θ * I)) / Complex.exp (θ * I) := hΛ (1, p, θ)
    rw [eq_div_iff (Complex.exp_ne_zero _), ← Complex.exp_add] at h1
    rw [← h1]
    exact exp_eq_norm_mul (Λ (1, p, θ)) θ
  · have h1 : Λ (1, p, θ) = 0 :=
      congrFun (Complex.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun t => Λ (t, p, θ))
        (g₂ := fun _ => 0) (by fun_prop) continuous_const (funext fun t => Subtype.ext <| by
          refine (hΛ (t, p, θ)).trans ?_
          change fderiv ℝ (Ψ.toFun t) p (Complex.exp (θ * I)) / Complex.exp (θ * I) = _
          rw [h]
          simp) 0 (hΛ0 _)) 1
    simp [h1]

variable {Ψ}

/-- The angle of the image of a curve. -/
theorem deriv_toFun_comp {Δ : ℂ × ℝ → ℝ}
    (hΔ : ∀ (p : ℂ) (θ : ℝ), fderiv ℝ (Ψ.toFun 1) p (Complex.exp (θ * I)) =
      ‖fderiv ℝ (Ψ.toFun 1) p (Complex.exp (θ * I))‖ * Complex.exp ((θ + Δ (p, θ) : ℝ) * I))
    {c : ℝ → ℂ} {v : ℂ} {s α : ℝ} (hc : HasDerivAt c v s) (hv : v = ‖v‖ * Complex.exp (α * I)) :
    deriv (fun s => Ψ.toFun 1 (c s)) s =
      ‖deriv (fun s => Ψ.toFun 1 (c s)) s‖ * Complex.exp ((α + Δ (c s, α) : ℝ) * I) := by
  have h1 : HasDerivAt (fun s => Ψ.toFun 1 (c s)) (fderiv ℝ (Ψ.toFun 1) (c s) v) s :=
    (((Ψ.contDiff_toFun_apply 1).differentiable (by simp)) (c s)).hasFDerivAt.comp_hasDerivAt s hc
  have h2 : fderiv ℝ (Ψ.toFun 1) (c s) v =
      ‖v‖ * fderiv ℝ (Ψ.toFun 1) (c s) (Complex.exp (α * I)) := by
    conv_lhs => rw [hv, ← Complex.real_smul, map_smul, Complex.real_smul]
  rw [h1.deriv, h2, norm_mul, Complex.norm_real, norm_norm]
  conv_lhs => rw [hΔ]
  push_cast
  ring

end PageIsotopy

end FurtherProofs.KuperbergHennings

end
