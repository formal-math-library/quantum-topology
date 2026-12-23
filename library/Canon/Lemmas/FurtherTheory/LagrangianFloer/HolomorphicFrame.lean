/-
Holomorphic frames of square roots of canonical bundles.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LineBundle
import Canon.Lemmas.FurtherTheory.SkeinFloer.VolumeForm
import Canon.FurtherTheory.LagrangianFloer.SpinLagrangian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The holomorphic structure of a square root of a canonical bundle

A square root of the canonical bundle, a topological line bundle, has near each point a section
whose square is the form `dz₁ ∧ … ∧ dzₙ` of a chart.  The quotient of two sections with holomorphic
squares is holomorphic.  So these sections are the frames of a holomorphic structure.

## Main results

* `FurtherTheory.LagrangianFloer.exists_holomorphicFrame`
* `FurtherTheory.LagrangianFloer.contMDiffAt_lineRatio`
-/

open Bundle Topology Filter Set FurtherTheory.SkeinFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer

variable {n : ℕ} {L : Type} [TopologicalSpace L] [ChartedSpace (Coord n) L]

/-- A continuous function whose square is holomorphic is holomorphic where it is not zero. -/
theorem contMDiffAt_of_sq {g : L → ℂ} {x : L} (hg : ContinuousAt g x) (h0 : g x ≠ 0)
    (h : ContMDiffAt 𝓘(ℂ, Coord n) 𝓘(ℂ) ω (fun y => g y ^ 2) x) :
    ContMDiffAt 𝓘(ℂ, Coord n) 𝓘(ℂ) ω g x := by
  have hp : ContDiffAt ℂ ω (fun z : ℂ => z ^ 2) (g x) := (contDiff_id.pow 2).contDiffAt
  have hd : HasFDerivAt (fun z : ℂ => z ^ 2)
      (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (2 * g x) (by simpa using h0)) : ℂ →L[ℂ] ℂ)
      (g x) := by
    refine ((hasDerivAt_pow 2 (g x)).hasFDerivAt).congr_fderiv ?_
    ext
    simp
  have hl := hp.to_localInverse hd (by simp)
  refine (ContMDiffAt.comp x (g := hp.localInverse hd (by simp)) hl.contMDiffAt h).congr_of_eventuallyEq ?_
  have he := (hp.hasStrictFDerivAt' hd (by simp)).eventually_left_inverse
  exact (hg.eventually he).mono fun y hy => hy.symm

variable [IsManifold 𝓘(ℂ, Coord n) ω L] (S : CanonicalRoot n L)

/-- A continuous section which is not zero at a point is not zero near it. -/
theorem eventually_ne_zero {s : ∀ x, S.fibre x} {x : L}
    (hs : ContinuousAt (fun y => TotalSpace.mk' ℂ y (s y)) x) (h0 : s x ≠ 0) :
    ∀ᶠ y in 𝓝 x, s y ≠ 0 := by
  have h1 : lineRatio S.fibre (s x) (s x) = 1 := by
    simpa using lineRatio_smul (E₁ := S.fibre) 1 h0
  filter_upwards [(continuousAt_lineRatio hs hs h0).eventually_ne (h1.trans_ne one_ne_zero)]
    with y hy hy0
  let e := (trivializationAt ℂ S.fibre y).continuousLinearEquivAt ℂ y
    (FiberBundle.mem_baseSet_trivializationAt' y)
  refine hy (show e (s y) / e (s y) = 0 from ?_)
  rw [hy0, map_zero, div_zero]

/-- **Quotients of sections with holomorphic squares**: when the square of one continuous section is
a holomorphic multiple of the square of another, then so is the section, where both are not zero. -/
theorem contMDiffAt_lineRatio {s t : ∀ x, S.fibre x} {x : L}
    (hs : ContinuousAt (fun y => TotalSpace.mk' ℂ y (s y)) x)
    (ht : ContinuousAt (fun y => TotalSpace.mk' ℂ y (t y)) x) (hs0 : s x ≠ 0) (ht0 : t x ≠ 0)
    {f : L → ℂ} (hf : ContMDiffAt 𝓘(ℂ, Coord n) 𝓘(ℂ) ω f x)
    (h : ∀ᶠ y in 𝓝 x, S.square y (t y) = f y • S.square y (s y)) :
    ContMDiffAt 𝓘(ℂ, Coord n) 𝓘(ℂ) ω (fun y => lineRatio S.fibre (t y) (s y)) x := by
  refine contMDiffAt_of_sq (continuousAt_lineRatio ht hs hs0) (fun h0 => ht0 ?_)
    (hf.congr_of_eventuallyEq ?_)
  · rw [← lineRatio_smul_self (t x) hs0, h0, zero_smul]
  · filter_upwards [h, eventually_ne_zero S hs hs0] with y hy hy0
    have h1 := S.square_smul y (lineRatio S.fibre (t y) (s y)) (s y)
    rw [lineRatio_smul_self (t y) hy0, hy] at h1
    exact (mul_right_cancel₀ (alternating_basis_ne_zero (S.square_ne_zero y _ hy0)
      (Pi.basisFun ℂ (Fin n))) (congrArg (fun α : TangentSpace 𝓘(ℂ, Coord n) y [⋀^Fin n]→L[ℂ] ℂ =>
        α (Pi.basisFun ℂ (Fin n))) h1)).symm

/-- **Holomorphic frames**: near each point there is a continuous section whose square is the form
`dz₁ ∧ … ∧ dzₙ` of the chart. -/
theorem exists_holomorphicFrame (x₀ : L) : ∃ s : ∀ x, S.fibre x, ∀ᶠ x in 𝓝 x₀,
    ContinuousAt (fun x => TotalSpace.mk' ℂ x (s x)) x ∧
      S.square x (s x) = (coordVolume n).compContinuousLinearMap
        (mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) (chartAt (Coord n) x₀) x) := by
  obtain ⟨t, U, hU, hx₀, ht⟩ := exists_section S.fibre x₀
  let e := trivializationAt (Coord n) (TangentSpace 𝓘(ℂ, Coord n) : L → Type _) x₀
  have he : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let v : ∀ x : L, Fin n → TangentSpace 𝓘(ℂ, Coord n) x := fun x i => e.symm x (Pi.single i 1)
  let η : ∀ x : L, TangentSpace 𝓘(ℂ, Coord n) x [⋀^Fin n]→L[ℂ] ℂ := fun x =>
    (coordVolume n).compContinuousLinearMap
      (mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) (chartAt (Coord n) x₀) x)
  have hη : ∀ x ∈ e.baseSet, η x (v x) = 1 := fun x hx => by
    have h : ∀ w : Coord n, mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) (chartAt (Coord n) x₀) x
        (e.symm x w) = w := fun w => by
      have h1 := TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓘(ℂ, Coord n)) hx
      have h2 := e.continuousLinearMapAt_symmL (R := ℂ) hx w
      rw [h1, e.symmL_apply hx] at h2
      exact h2
    exact (congrArg (fun w : Fin n → Coord n => (Matrix.of w).det)
      (funext fun i => h (Pi.single i 1))).trans (det_coordVectors n)
  let q : L → ℂ := fun x => S.square x (t x) (v x)
  have hq : ∀ x ∈ U ∩ e.baseSet, ContinuousAt q x ∧ q x ≠ 0 ∧ S.square x (t x) = q x • η x := by
    rintro x ⟨hx, hxe⟩
    have hv : ContinuousAt (fun x i => (⟨x, v x i⟩ : TangentBundle 𝓘(ℂ, Coord n) L)) x :=
      continuousAt_pi.2 fun i => (e.continuousOn_symm.continuousAt
        (x := (x, (Pi.single i 1 : Coord n)))
        ((e.open_baseSet.prod isOpen_univ).mem_nhds ⟨hxe, trivial⟩)).comp
        (f := fun x : L => (x, (Pi.single i 1 : Coord n))) (by fun_prop)
    have h : S.square x (t x) = q x • η x := ContinuousAlternatingMap.ext fun u => by
      have h1 := alternating_mul_comm (S.square x (t x)) (η x) u (v x)
      exact (mul_one _).symm.trans ((congrArg (S.square x (t x) u * ·) (hη x hxe)).symm.trans h1)
    refine ⟨S.continuous_square.continuousAt.comp (f := fun x : L =>
        (⟨(⟨x, t x⟩, fun i => ⟨x, v x i⟩), fun _ => rfl⟩ : {p : TotalSpace ℂ S.fibre ×
          (Fin n → TangentBundle 𝓘(ℂ, Coord n) L) // ∀ i, (p.2 i).proj = p.1.proj}))
        (IsInducing.subtypeVal.continuousAt_iff.2 ((ht x hx).2.prodMk hv)), fun h0 => ?_, h⟩
    refine S.square_ne_zero x _ (ht x hx).1 (h.trans ?_)
    rw [h0]
    exact zero_smul ℂ (η x)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (q x₀)⁻¹ two_pos
  have h₀ := hq x₀ ⟨hx₀, he⟩
  have hs : ∀ᶠ x in 𝓝 x₀, q x / q x₀ ∈ Complex.slitPlane :=
    (h₀.1.div_const _).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by simp [h₀.2.1]))
  refine ⟨fun x => (r * Complex.exp (-Complex.log (q x / q x₀) / 2)) • t x, ?_⟩
  filter_upwards [hs, (hU.inter e.open_baseSet).mem_nhds ⟨hx₀, he⟩] with x hx hxU
  have h₁ := hq x hxU
  refine ⟨continuousAt_line_smul ?_ (ht x hxU.1).2, ?_⟩
  · exact continuousAt_const.mul (((h₁.1.div_const _).clog hx).neg.div_const 2).cexp
  · have hc : (r * Complex.exp (-Complex.log (q x / q x₀) / 2)) ^ 2 * q x = 1 := by
      rw [mul_pow, hr, ← Complex.exp_nat_mul, Nat.cast_two, mul_div_cancel₀ _ two_ne_zero,
        Complex.exp_neg, Complex.exp_log (div_ne_zero h₁.2.1 h₀.2.1)]
      field_simp [h₁.2.1, h₀.2.1]
    rw [S.square_smul, h₁.2.2]
    exact (smul_smul _ _ (η x)).trans ((congrArg (· • η x) hc).trans (one_smul ℂ (η x)))

end FurtherTheory.LagrangianFloer

end
