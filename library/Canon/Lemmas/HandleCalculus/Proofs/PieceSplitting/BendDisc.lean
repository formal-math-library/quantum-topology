/-
Coordinates in which the sweep of a bend is a quadratic form.
-/
import Canon.Lemmas.HandleCalculus.Proofs.PieceSplitting.BendSweep
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The disc of the sweep of a bend

Inside the cut-off and down to depth one the sweep of a bend is exactly `‖W‖² - ‖V‖²` in two
complex coordinates `(V, W)`.  So the orbits of the linear field which end at its critical point
fill the disc `W = 0`, and this disc meets the top in the convex oval on which `discShift` is one.
The oval passes through the lower critical point of the birth; each ray from the origin crosses it
once, and along it the birth is monotone on either side of the axis.

## Main definitions

* `HandleCalculus.PieceSplitting.discCoord`, `discDomain`: the coordinates and where they are used.
* `HandleCalculus.PieceSplitting.discShare`: the share of the birth in the coordinates.

## Main results

* `HandleCalculus.PieceSplitting.bendSweep_eq`: the quadratic form.
* `HandleCalculus.PieceSplitting.injOn_discCoord`, `bijective_fderiv_discCoord`.
-/

open Set Function Filter
open scoped ContDiff Topology Manifold

noncomputable section

namespace HandleCalculus.PieceSplitting

open Canon Canon.BirthModel

/-- The convex function of `x₀` and `y` which is one on the oval. -/
def discShift (x y : ℝ) : ℝ := 2 / 3 * x + x ^ 2 / 3 + 2 * y ^ 2 / (6 + x)

/-- The second coordinate of the plane of the disc. -/
def discSide (p : Space) : ℝ := p 2 * √((6 + p 0) / (6 - p 0))

/-- The first transverse coordinate of the disc. -/
def discLift (q : Space × ℝ) : ℝ := 1 - 2 * sweepWeight q.2 + discShift (q.1 0) (discSide q.1)

/-- The coordinates of the disc: along it and across it. -/
def discCoord (q : Space × ℝ) : ℂ × ℂ :=
  (⟨√(2 / 3) * (q.1 0 - 3 / 4 * discLift q), discSide q.1⟩, ⟨√(3 / 8) * discLift q, q.1 1⟩)

/-- Where the coordinates are used: inside the cut-off, left of `6`, above depth one. -/
def discDomain : Set (Space × ℝ) := {q | ‖q.1‖ ^ 2 < 1024 ∧ |q.1 0| < 6 ∧ q.2 < 1}

/-- The share of the birth, less one half and times `-2`, in the coordinates of the disc. -/
def discShare (r : ℂ × ℂ) : ℝ :=
  √(8 / 3) * r.2.re - discShift (√(3 / 2) * r.1.re + 3 / 4 * (√(8 / 3) * r.2.re)) r.1.im

/-- The domain is open. -/
theorem isOpen_discDomain : IsOpen discDomain :=
  (isOpen_lt ((continuous_fst.norm).pow 2) continuous_const).inter
    ((isOpen_lt ((EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).continuous.comp
      continuous_fst).abs continuous_const).inter
      (isOpen_lt continuous_snd continuous_const))

private theorem ratio_pos {p : Space} (hp : |p 0| < 6) : 0 < (6 + p 0) / (6 - p 0) :=
  div_pos (by linarith [abs_lt.1 hp]) (by linarith [abs_lt.1 hp])

private theorem sqrt_pairs : √(3 / 2) * √(2 / 3) = 1 ∧ √(8 / 3) * √(3 / 8) = 1 := by
  constructor <;> rw [← Real.sqrt_mul (by norm_num)] <;> norm_num

/-- **The quadratic form.** -/
theorem bendSweep_eq {q : Space × ℝ} (hq : q ∈ discDomain) :
    bendSweep q = ‖(discCoord q).2‖ ^ 2 - ‖(discCoord q).1‖ ^ 2 := by
  obtain ⟨h1, h2, -⟩ := hq
  have hd : 6 + q.1 0 ≠ 0 := by linarith [abs_lt.1 h2]
  have hd' : 6 - q.1 0 ≠ 0 := by linarith [abs_lt.1 h2]
  have hs : √((6 + q.1 0) / (6 - q.1 0)) ^ 2 = (6 + q.1 0) / (6 - q.1 0) :=
    Real.sq_sqrt (ratio_pos h2).le
  have h23 : √(2 / 3 : ℝ) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have h38 : √(3 / 8 : ℝ) ^ 2 = 3 / 8 := Real.sq_sqrt (by norm_num)
  simp only [bendSweep, flat, cutoff_eq_one h1.le, discCoord, Complex.sq_norm,
    Complex.normSq_apply, ← sq, discLift, discShift, discSide, mul_pow, hs, h23, h38]
  field_simp
  ring

/-- In the coordinates the share is what the depth makes it. -/
theorem discShare_discCoord (q : Space × ℝ) :
    discShare (discCoord q) = 1 - 2 * sweepWeight q.2 := by
  have e1 : ∀ a : ℝ, √(3 / 2) * (√(2 / 3) * a) = a := fun a => by
    rw [← mul_assoc, sqrt_pairs.1, one_mul]
  have e2 : ∀ a : ℝ, √(8 / 3) * (√(3 / 8) * a) = a := fun a => by
    rw [← mul_assoc, sqrt_pairs.2, one_mul]
  simp only [discShare, discCoord, e1, e2]
  rw [show q.1 0 - 3 / 4 * discLift q + 3 / 4 * discLift q = q.1 0 by ring, discLift]
  ring

/-- The coordinates are injective on the domain. -/
theorem injOn_discCoord : InjOn discCoord discDomain := by
  intro q hq q' hq' e
  have hw : sweepWeight q.2 = sweepWeight q'.2 := by
    linarith [congrArg discShare e, discShare_discCoord q, discShare_discCoord q']
  have hz : q.2 = q'.2 := (strictAntiOn_of_deriv_neg (convex_Iio 1)
    contDiff_sweepWeight.continuous.continuousOn
    fun x hx => deriv_sweepWeight_neg (by rwa [interior_Iio] at hx)).injOn hq.2.2 hq'.2.2 hw
  simp only [discCoord, Prod.mk.injEq, Complex.mk.injEq] at e
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ := e
  have hu : discLift q = discLift q' :=
    mul_left_cancel₀ (Real.sqrt_pos.2 (by norm_num)).ne' e3
  have h0 : q.1 0 = q'.1 0 := by
    have := mul_left_cancel₀ (Real.sqrt_pos.2 (show (0 : ℝ) < 2 / 3 by norm_num)).ne' e1
    linarith
  have h2 : q.1 2 = q'.1 2 := by
    simp only [discSide, h0] at e2
    exact mul_right_cancel₀ (Real.sqrt_pos.2 (ratio_pos hq'.2.1)).ne' e2
  refine Prod.ext (PiLp.ext fun i => ?_) hz
  fin_cases i
  exacts [h0, e4, h2]

/-- The coordinates are smooth on the domain. -/
theorem contDiffOn_discCoord : ContDiffOn ℝ ∞ discCoord discDomain := by
  intro q hq
  refine ContDiffAt.contDiffWithinAt ?_
  have hp : ∀ i, ContDiffAt ℝ ∞ (fun q : Space × ℝ => q.1 i) q := fun i =>
    ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp contDiff_fst).contDiffAt
  have hd : (6 : ℝ) + q.1 0 ≠ 0 := by linarith [abs_lt.1 hq.2.1]
  have hy : ContDiffAt ℝ ∞ (fun q : Space × ℝ => discSide q.1) q :=
    (hp 2).mul (((contDiffAt_const.add (hp 0)).div (contDiffAt_const.sub (hp 0))
      (by linarith [abs_lt.1 hq.2.1])).sqrt (ratio_pos hq.2.1).ne')
  have hu : ContDiffAt ℝ ∞ discLift q :=
    (contDiffAt_const.sub (contDiffAt_const.mul
      (contDiff_sweepWeight.contDiffAt.comp q contDiffAt_snd))).add
      (((contDiffAt_const.mul (hp 0)).add (((hp 0).pow 2).div_const 3)).add
        ((contDiffAt_const.mul (hy.pow 2)).div (contDiffAt_const.add (hp 0)) hd))
  have hmk : ∀ f g : Space × ℝ → ℝ, ContDiffAt ℝ ∞ f q → ContDiffAt ℝ ∞ g q →
      ContDiffAt ℝ ∞ (fun q => (⟨f q, g q⟩ : ℂ)) q := fun f g hf hg =>
    Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp q (hf.prodMk hg)
  exact (hmk _ _ (contDiffAt_const.mul ((hp 0).sub (contDiffAt_const.mul hu))) hy).prodMk
    (hmk _ _ (contDiffAt_const.mul hu) (hp 1))

/-- The derivative of the coordinates is bijective on the domain. -/
theorem bijective_fderiv_discCoord {q : Space × ℝ} (hq : q ∈ discDomain) :
    Bijective (fderiv ℝ discCoord q) := by
  set A := fderiv ℝ discCoord q
  have hA : DifferentiableAt ℝ discCoord q :=
    (contDiffOn_discCoord.differentiableOn (by simp)).differentiableAt
      (isOpen_discDomain.mem_nhds hq)
  have hs : DifferentiableAt ℝ discShare (discCoord q) := by
    refine (ContDiffAt.differentiableAt (n := (1 : ℕ∞)) ?_ (by simp))
    have hre : ContDiff ℝ 1 fun r : ℂ × ℂ => r.2.re := Complex.reCLM.contDiff.comp contDiff_snd
    have hx : ContDiff ℝ 1 fun r : ℂ × ℂ =>
        √(3 / 2) * r.1.re + 3 / 4 * (√(8 / 3) * r.2.re) :=
      (contDiff_const.mul (Complex.reCLM.contDiff.comp contDiff_fst)).add
        (contDiff_const.mul (contDiff_const.mul hre))
    refine (contDiff_const.mul hre).contDiffAt.sub ?_
    refine ((contDiff_const.mul hx).add ((hx.pow 2).div_const 3)).contDiffAt.add
      ((contDiff_const.mul ((Complex.imCLM.contDiff.comp contDiff_fst).pow 2)).contDiffAt.div
        (contDiff_const.add hx).contDiffAt ?_)
    have e : √(3 / 2) * (discCoord q).1.re + 3 / 4 * (√(8 / 3) * (discCoord q).2.re) = q.1 0 := by
      simp only [discCoord]
      rw [← mul_assoc √(3 / 2), sqrt_pairs.1, ← mul_assoc √(8 / 3), sqrt_pairs.2]
      ring
    rw [e]
    linarith [abs_lt.1 hq.2.1]
  have hinj : Injective A := by
    refine (injective_iff_map_eq_zero A).2 fun v hv => ?_
    -- the coordinates read back from those of the disc
    have hp : ∀ (F : ℂ × ℂ →L[ℝ] ℝ) (G : Space × ℝ → ℝ), (∀ᶠ x in 𝓝 q, F (discCoord x) = G x) →
        DifferentiableAt ℝ G q → fderiv ℝ G q v = 0 := fun F G hG hGd => by
      have e : fderiv ℝ (fun x => F (discCoord x)) q = F.comp A :=
        (F.hasFDerivAt.comp q hA.hasFDerivAt).fderiv
      rw [← EventuallyEq.fderiv_eq hG, e, ContinuousLinearMap.comp_apply, hv, map_zero]
    have hproj : ∀ i, DifferentiableAt ℝ (fun x : Space × ℝ => x.1 i) q := fun i => by fun_prop
    have hprojd : ∀ i, fderiv ℝ (fun x : Space × ℝ => x.1 i) q v = v.1 i := fun i => by
      exact DFunLike.congr_fun (HasFDerivAt.fderiv (f := fun x : Space × ℝ => x.1 i)
        ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp q
          (hasFDerivAt_fst (𝕜 := ℝ) (p := q)))) v
    have hv1 : v.1 1 = 0 := (hprojd 1).symm.trans (hp (Complex.imCLM.comp
      (ContinuousLinearMap.snd ℝ ℂ ℂ)) _ (Eventually.of_forall fun _ => rfl) (hproj 1))
    have hv0 : v.1 0 = 0 := (hprojd 0).symm.trans (hp (√(3 / 2) • Complex.reCLM.comp
      (ContinuousLinearMap.fst ℝ ℂ ℂ) + (3 / 4 * √(8 / 3)) • Complex.reCLM.comp
      (ContinuousLinearMap.snd ℝ ℂ ℂ)) _ (Eventually.of_forall fun x => by
        simp only [discCoord, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Complex.reCLM_apply,
          smul_eq_mul, mul_assoc]
        rw [← mul_assoc √(3 / 2), sqrt_pairs.1, ← mul_assoc √(8 / 3), sqrt_pairs.2]
        ring) (hproj 0))
    have hside : DifferentiableAt ℝ (fun x : Space × ℝ => discSide x.1) q :=
      (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).differentiableAt.comp q hA
    have hv2 : v.1 2 = 0 := by
      have hd : (6 : ℝ) - q.1 0 ≠ 0 := by linarith [abs_lt.1 hq.2.1]
      have hr : DifferentiableAt ℝ (fun s : ℝ => √((6 + s) / (6 - s))) (q.1 0) :=
        ((differentiableAt_const _).add differentiableAt_id |>.div
          ((differentiableAt_const _).sub differentiableAt_id) hd).sqrt (ratio_pos hq.2.1).ne'
      have h : HasFDerivAt (fun x : Space × ℝ => discSide x.1) _ q :=
        ((EuclideanSpace.proj 2 : Space →L[ℝ] ℝ).hasFDerivAt.comp q (hasFDerivAt_fst (p := q))).mul
          (HasFDerivAt.comp (g := fun s : ℝ => √((6 + s) / (6 - s)))
            (f := fun x : Space × ℝ => x.1 0) q hr.hasFDerivAt
            ((EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).hasFDerivAt.comp q
              (hasFDerivAt_fst (p := q))))
      have h0 := hp (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))
        (fun x => discSide x.1) (Eventually.of_forall fun _ => rfl) hside
      rw [h.fderiv] at h0
      simp [hv0, (Real.sqrt_pos.2 (ratio_pos hq.2.1)).ne'] at h0
      exact h0
    have hvz : v.2 = 0 := by
      have h : HasFDerivAt (fun x : Space × ℝ => 1 - 2 * sweepWeight x.2)
          ((-2 * deriv sweepWeight q.2) • ContinuousLinearMap.snd ℝ Space ℝ) q := by
        have := (((contDiff_sweepWeight.differentiable (by simp) q.2).hasDerivAt.const_mul
          2).const_sub 1).comp_hasFDerivAt q (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
        refine this.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
        simp
      have hc : HasFDerivAt (fun x => discShare (discCoord x))
          ((fderiv ℝ discShare (discCoord q)).comp A) q := hs.hasFDerivAt.comp q hA.hasFDerivAt
      simp only [discShare_discCoord] at hc
      have := DFunLike.congr_fun (h.unique hc) v
      rw [ContinuousLinearMap.comp_apply, hv, map_zero] at this
      simpa [(deriv_sweepWeight_neg hq.2.2).ne] using this
    refine Prod.ext (PiLp.ext fun i => ?_) hvz
    fin_cases i
    exacts [hv0, hv1, hv2]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap)
    (by simp [Space, Complex.finrank_real_complex])).1 hinj⟩

end HandleCalculus.PieceSplitting

end
