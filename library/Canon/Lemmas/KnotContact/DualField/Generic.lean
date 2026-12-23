/-
Almost every constant makes the rays of a field transverse to given maps.
-/
import Canon.KnotContact.Conormal
import Canon.Lemmas.FloerAnalysis.SS.MorseSard
import Canon.Manifold.Intersection
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Rays of generic fields

The rays of a vector field of three-space make up a map to the phase space.  A constant is added to
the field.  By the theorem of Sard the rays are then transverse to a given map of a plane and miss a
given curve for almost every constant.

## Main results

* `KnotContact.transverse_rays`: regular values give transverse rays.
* `KnotContact.ae_transverse_rays`: almost every constant is good for a map of the plane.
* `KnotContact.ae_notMem_rays`: almost every constant is good for a curve.
-/

open Function MeasureTheory Module Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace KnotContact

/-- The vector by which the field `w` differs at the base point of `f a` from a multiple of the
covector. -/
def rayOffset (w : Space → Space) {E : Type*} (f : E → Phase) (x : E × ℝ) : Space :=
  Real.exp (-x.2) • (f x.1).2 - w (f x.1).1

/-- The offset is the constant that has to be added to the field. -/
theorem rayOffset_eq_of_eq {w : Space → Space} {E : Type*} {f : E → Phase} {a : E} {b : ℝ × Space}
    {c : Space} (h : f a = (b.2, Real.exp b.1 • (w b.2 + c))) : rayOffset w f (a, b.1) = c := by
  rw [rayOffset, h, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  exact add_sub_cancel_left _ _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : Space → Space} {f : E → Phase}

theorem contDiff_rayOffset {n : WithTop ℕ∞} (hw : ContDiff ℝ n w) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (rayOffset w f) := by
  have h := hf.comp (contDiff_fst (𝕜 := ℝ) (E := E) (F := ℝ))
  exact ((Real.contDiff_exp (n := n)).comp contDiff_snd.neg |>.smul h.snd).sub (hw.comp h.fst)

/-- The derivative of the offset. -/
theorem fderiv_rayOffset (hw : Differentiable ℝ w) (hf : Differentiable ℝ f) (a : E) (t : ℝ)
    (u : E × ℝ) : fderiv ℝ (rayOffset w f) (a, t) u =
      Real.exp (-t) • (fderiv ℝ f a u.1).2 - (u.2 * Real.exp (-t)) • (f a).2 -
        fderiv ℝ w (f a).1 (fderiv ℝ f a u.1).1 := by
  have h1 : HasFDerivAt (fun x : E × ℝ => f x.1) ((fderiv ℝ f a).comp (.fst ℝ E ℝ)) (a, t) :=
    (hf a).hasFDerivAt.comp (a, t) hasFDerivAt_fst
  have h2 : HasFDerivAt (fun x : E × ℝ => Real.exp (-x.2))
      (Real.exp (-t) • -(ContinuousLinearMap.snd ℝ E ℝ)) (a, t) :=
    (hasFDerivAt_snd (p := (a, t))).neg.exp
  have h3 := (h2.smul h1.snd).sub ((hw (f a).1).hasFDerivAt.comp (a, t) h1.fst)
  rw [show rayOffset w f = fun x : E × ℝ => Real.exp (-x.2) • (f x.1).2 - w (f x.1).1 from rfl]
  refine (congrArg (fun L : E × ℝ →L[ℝ] Space => L u) h3.fderiv).trans ?_
  simp
  module

/-- The derivative of the rays. -/
theorem fderiv_rays (hw : Differentiable ℝ w) (c : Space) (b u : ℝ × Space) :
    fderiv ℝ (fun b : ℝ × Space => ((b.2, Real.exp b.1 • (w b.2 + c)) : Phase)) b u =
      (u.2, Real.exp b.1 • (fderiv ℝ w b.2 u.2 + u.1 • (w b.2 + c))) := by
  have h1 : HasFDerivAt (fun b : ℝ × Space => w b.2 + c)
      ((fderiv ℝ w b.2).comp (.snd ℝ ℝ Space)) b :=
    ((hw b.2).hasFDerivAt.comp b hasFDerivAt_snd).add_const c
  have h2 : HasFDerivAt (fun b : ℝ × Space => Real.exp b.1)
      (Real.exp b.1 • ContinuousLinearMap.fst ℝ ℝ Space) b := hasFDerivAt_fst.exp
  refine (congrArg (fun L : ℝ × Space →L[ℝ] Phase => L u)
    ((hasFDerivAt_snd (p := b)).prodMk (h2.smul h1)).fderiv).trans ?_
  refine Prod.ext rfl ?_
  simp
  module

/-- **Regular values of the offset give transverse rays.** -/
theorem surjective_fderiv_add_rays (hw : Differentiable ℝ w) (hf : Differentiable ℝ f) {c : Space}
    {a : E} {b : ℝ × Space} (h : f a = (b.2, Real.exp b.1 • (w b.2 + c)))
    (hs : Surjective (fderiv ℝ (rayOffset w f) (a, b.1))) :
    Surjective fun u : E × (ℝ × Space) => fderiv ℝ f a u.1 +
      fderiv ℝ (fun b : ℝ × Space => ((b.2, Real.exp b.1 • (w b.2 + c)) : Phase)) b u.2 := by
  rintro ⟨x, z⟩
  obtain ⟨⟨u, τ⟩, hu⟩ := hs (Real.exp (-b.1) • z - fderiv ℝ w b.2 x)
  rw [fderiv_rayOffset hw hf, h] at hu
  have he : Real.exp b.1 * Real.exp (-b.1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  refine ⟨(u, -τ, x - (fderiv ℝ f a u).1), ?_⟩
  simp only [fderiv_rays hw]
  refine Prod.ext (add_sub_cancel _ _) ?_
  have h1 := congrArg (Real.exp b.1 • ·) hu
  have h2 : Real.exp b.1 * (τ * Real.exp (-b.1) * Real.exp b.1) = Real.exp b.1 * τ := by
    linear_combination Real.exp b.1 * τ * he
  simp only [smul_sub, smul_smul, he, one_smul, h2] at h1
  simp only [Prod.snd_add, map_sub, smul_add, smul_sub, smul_smul]
  linear_combination (norm := module) h1

variable [FiniteDimensional ℝ E]

/-- **Almost every constant makes the rays transverse to a map of a plane.** -/
theorem ae_transverse_rays (hE : finrank ℝ E < 3) (hw : ContDiff ℝ ∞ w) (hf : ContDiff ℝ ∞ f) :
    ∀ᵐ c : Space, Manifold.Transverse 𝓘(ℝ, E) 𝓘(ℝ, ℝ × Space) 𝓘(ℝ, Phase) f
      fun b : ℝ × Space => (b.2, Real.exp b.1 • (w b.2 + c)) := by
  have h := FloerAnalysis.MorseSard.addHaar_image_not_surjective_fderiv_eq_zero
    (volume : Measure Space) le_rfl (by simp; omega) isOpen_univ
    ((contDiff_rayOffset hw hf).of_le (by simp)).contDiffOn
  refine measure_mono_null (fun c hc => ?_) h
  simp only [Manifold.Transverse, mem_compl_iff, mem_ofPred_eq, not_forall] at hc
  obtain ⟨a, b, hab, hs⟩ := hc
  refine ⟨(a, b.1), ⟨mem_univ _, fun h1 => hs ?_⟩, rayOffset_eq_of_eq hab⟩
  have h2 := surjective_fderiv_add_rays (hw.differentiable (by simp)) (hf.differentiable (by simp))
    hab h1
  simp only [Manifold.sumDeriv, mfderiv_eq_fderiv]
  exact h2

/-- **Almost every constant makes the rays miss a curve.** -/
theorem ae_notMem_rays (hE : finrank ℝ E < 2) (hw : ContDiff ℝ ∞ w) (hf : ContDiff ℝ ∞ f) :
    ∀ᵐ c : Space, ∀ a, ∀ b : ℝ × Space, f a ≠ (b.2, Real.exp b.1 • (w b.2 + c)) := by
  have h := FloerAnalysis.MorseSard.addHaar_image_not_surjective_fderiv_eq_zero
    (volume : Measure Space) le_rfl (by simp; omega) isOpen_univ
    ((contDiff_rayOffset hw hf).of_le (by simp)).contDiffOn
  refine measure_mono_null (fun c hc => ?_) h
  simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_not] at hc
  obtain ⟨a, b, hab⟩ := hc
  refine ⟨(a, b.1), ⟨mem_univ _, fun hs => ?_⟩, rayOffset_eq_of_eq hab⟩
  have h1 := LinearMap.finrank_le_finrank_of_surjective
    (f := (fderiv ℝ (rayOffset w f) (a, b.1)).toLinearMap) hs
  simp at h1
  omega

end KnotContact
