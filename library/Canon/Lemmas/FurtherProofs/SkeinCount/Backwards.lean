/-
The winding of the core circle and of links that are run backwards.
-/
import Canon.Lemmas.Homfly.Annulus.CoreCircle
import Canon.Lemmas.Homfly.Writhe.Chart
import Canon.Lemmas.FurtherProofs.SkeinCount.Meridian

/-!
# The core circle and links run backwards

## Main definitions and results

* `SkeinCount.integral_coreCircle`: the core circle winds once around the axis.
* `SkeinCount.backwards T`: the closed curves of `T`, run backwards.
* `SkeinCount.isSurfaceTangle_backwards`: they are a framed link when those of `T` are.
* `SkeinCount.integral_backwards`: they wind around the axis as often in the other direction.
-/

noncomputable section

namespace SkeinCount

open Set Function Homfly
open scoped ContDiff Real

/-- The core circle winds once around the axis. -/
theorem integral_coreCircle (j : Fin Annulus.coreCircle.1.2.1) :
    ∫ t in (0 : ℝ)..1, deriv (fun t => shadow ((Annulus.coreCircle.1.2.2.2 j).1 t)) t /
      shadow ((Annulus.coreCircle.1.2.2.2 j).1 t) = 2 * π * Complex.I := by
  let f : ℝ → ℂ := fun t => Real.log (3 / 2) + (2 * π * t : ℝ) * Complex.I
  have hf : ContDiff ℝ 1 f := contDiff_const.add ((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul contDiff_id)).mul contDiff_const)
  have he : ∀ t, Complex.exp (f t) = shadow ((Annulus.coreCircle.1.2.2.2 j).1 t) := fun t => by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    apply Complex.ext
    · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      rfl
    · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      rfl
  rw [integral_deriv_div_eq hf he]
  simp [f]

/-- The closed curves of `T`, run backwards. -/
def backwards (T : FramedCurves) : FramedCurves :=
  ⟨0, T.2.1, Fin.elim0, fun j => (fun t => (T.2.2.2 j).1 (-t), fun t => (T.2.2.2 j).2 (-t))⟩

variable {F : Set ℂ} {T : FramedCurves}

/-- A framed link that is run backwards is a framed link. -/
theorem isSurfaceTangle_backwards (hT : IsSurfaceTangle F ∅ ∅ T) :
    IsSurfaceTangle F ∅ ∅ (backwards T) := by
  have h := hT.isFramed
  obtain ⟨h1, h2, h3, h4, h5, -, -, h8⟩ := isSurfaceTangle_univ (backwards T).2.2.2
    { contDiff := fun j => (h.contDiff j).comp contDiff_neg
      contDiff_field := fun j => (h.contDiff_field j).comp contDiff_neg
      periodic := fun j t => by
        show (T.2.2.2 j).1 (-(t + 1)) = (T.2.2.2 j).1 (-t)
        rw [neg_add, ← sub_eq_add_neg]
        exact (h.periodic j).sub_eq _
      periodic_field := fun j t => by
        show (T.2.2.2 j).2 (-(t + 1)) = (T.2.2.2 j).2 (-t)
        rw [neg_add, ← sub_eq_add_neg]
        exact (h.periodic_field j).sub_eq _
      inj := fun i j s t e => by
        obtain ⟨hij, k, hk⟩ := h.inj i j _ _ e
        exact ⟨hij, -k, by push_cast; linarith⟩
      indep := fun j t => by
        show LinearIndependent ℝ ![deriv (fun t => (T.2.2.2 j).1 (-t)) t, (T.2.2.2 j).2 (-t)]
        rw [deriv_comp_neg]
        exact LinearIndependent.pair_neg_left_iff.2 (h.indep j (-t)) }
  exact ⟨h1, h2, h3, h4, h5, fun i => i.elim0, fun j t => hT.2.2.2.2.2.2.1 j (-t), h8⟩

/-- The components of a link that is run backwards wind around the axis as often in the other
direction. -/
theorem integral_backwards (hT : IsSurfaceTangle Annulus.region ∅ ∅ T) (j : Fin T.2.1) :
    ∫ t in (0 : ℝ)..1, deriv (fun t => shadow (((backwards T).2.2.2 j).1 t)) t /
        shadow (((backwards T).2.2.2 j).1 t) =
      -∫ t in (0 : ℝ)..1, deriv (fun t => shadow ((T.2.2.2 j).1 t)) t /
        shadow ((T.2.2.2 j).1 t) := by
  obtain ⟨f, k, hf, he, hk, hi⟩ := exists_log (contDiff_shadow.comp (hT.2.1 j).1)
    (fun t => congrArg shadow ((hT.2.1 j).2.2.1 t)) fun t h => by
      have := (Annulus.mem_thickening_region.1 (hT.2.2.2.2.2.2.1 j t)).1
      rw [show shadow _ = 0 from h, norm_zero] at this
      linarith
  have h1 := hk (-1)
  rw [neg_add_cancel] at h1
  refine (integral_deriv_div_eq (f := fun t => f (-t)) ((hf.comp contDiff_neg).of_le (by norm_cast))
    fun t => he (-t)).trans ?_
  rw [neg_zero, h1, sub_add_cancel_left]
  exact congrArg Neg.neg hi.symm

end SkeinCount
