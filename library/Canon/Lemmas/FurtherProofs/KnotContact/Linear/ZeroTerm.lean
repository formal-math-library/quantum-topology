/-
The term of order zero of a linearised equation in the coordinate of a strip.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Target
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Gauge
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.StripCoordinate
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# The term of order zero in the coordinate of a strip

The term of order zero of the linearised equation at a map is a function of the value and of the
derivative of the map.  It is invariant under the scaling of covectors, and in the coordinate
`z = x + exp w` of a strip it is a function of the same kind.

## Main definitions

* `KnotContact.FramedTarget.zeroTerm`: the term as a function of the value and the derivative.
* `KnotContact.FramedTarget.endVector`: the argument that changes in the coordinate of the strip.

## Main results

* `KnotContact.fderivWithin_comp_exp`: derivatives in the coordinate of the strip.
* `KnotContact.FramedTarget.IsComplex.conj_exp_smul_zeroTerm`: the term in this coordinate.
-/

open Set Topology
open scoped ContDiff
open KnotContact.Compactness (fibreScaling)
open ScaledHalfPlane (stripPoint stripInv stripPoint_stripInv stripInv_stripPoint stripInv_mem
  stripPoint_mem contDiffAt_stripInv)

noncomputable section

namespace KnotContact

/-- A map of the half plane that is differentiable in the coordinate of the strip is
differentiable. -/
theorem differentiableWithinAt_of_comp_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℂ → E} {x : ℝ} {w : ℂ} (hw : w ∈ endStrip)
    (h : DifferentiableWithinAt ℝ (fun w => u (x + Complex.exp w)) endStrip w) :
    DifferentiableWithinAt ℝ u upperHalf (x + Complex.exp w) := by
  have hπ := Real.pi_pos
  let L : ℂ → ℂ := fun z =>
    Real.pi * ((stripInv (z - x)).2 + (1 - (stripInv (z - x)).1) * Complex.I)
  have hL : ∀ z ∈ upperHalf, L z ∈ endStrip := fun z hz => by
    have h := (stripInv_mem (z := z - x) (by simpa [upperHalf] using hz)).1
    have h' : (L z).im = Real.pi * (1 - (stripInv (z - x)).1) := by simp [L]
    rw [endStrip, mem_ofPred_eq, h']
    exact ⟨mul_nonneg hπ.le (by linarith [h.2]), mul_le_of_le_one_right hπ.le (by linarith [h.1])⟩
  have hp : Complex.exp w = stripPoint (1 - w.im / Real.pi, w.re / Real.pi) := by
    rw [stripPoint]
    congr 1
    refine Complex.ext ?_ ?_ <;> simp <;> field_simp
  have hpm : (1 - w.im / Real.pi, w.re / Real.pi) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
    ⟨⟨by simpa using (div_le_one hπ).2 hw.2, by simpa using div_nonneg hw.1 hπ.le⟩, mem_univ _⟩
  have hz := stripPoint_mem hpm
  have hLw : L (x + Complex.exp w) = w := by
    simp only [L, add_sub_cancel_left, hp, stripInv_stripPoint hpm]
    refine Complex.ext ?_ ?_ <;> simp <;> field_simp
  have hd : DifferentiableAt ℝ L (x + Complex.exp w) := by
    have h1 : DifferentiableAt ℝ (fun z : ℂ => stripInv (z - x)) (x + Complex.exp w) := by
      refine DifferentiableAt.comp (g := stripInv) _ ?_ (differentiableAt_id.sub_const _)
      rw [add_sub_cancel_left, hp]
      exact (contDiffAt_stripInv hz).differentiableAt (by simp)
    exact ((Complex.ofRealCLM.differentiableAt.comp _ h1.snd).add (((differentiableAt_const _).sub
      (Complex.ofRealCLM.differentiableAt.comp _ h1.fst)).mul_const _)).const_mul _
  have hne : (x : ℂ) + Complex.exp w ≠ x := by simp
  refine (DifferentiableWithinAt.comp (g := fun w => u (x + Complex.exp w)) (t := endStrip) _
    (by rwa [hLw]) hd.differentiableWithinAt hL).congr_of_eventuallyEq_of_mem ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (isOpen_compl_singleton.mem_nhds hne)] with z hz hz'
    have h1 : Complex.exp (L z) = z - x := stripPoint_stripInv (sub_ne_zero.2 hz')
    simp [h1]
  · have h1 := hz.1
    rw [← hp] at h1
    simpa [upperHalf] using h1

/-- The derivative in the coordinate of the strip. -/
theorem fderivWithin_comp_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℂ → E} {x : ℝ} {w : ℂ} (hw : w ∈ endStrip)
    (h : DifferentiableWithinAt ℝ (fun w => u (x + Complex.exp w)) endStrip w) (a : ℂ) :
    fderivWithin ℝ (fun w => u (x + Complex.exp w)) endStrip w a =
      fderivWithin ℝ u upperHalf (x + Complex.exp w) (Complex.exp w * a) := by
  have h1 : HasFDerivWithinAt (fun w : ℂ => x + Complex.exp w)
      (ContinuousLinearMap.mul ℝ ℂ (Complex.exp w)) endStrip w := by
    refine (((Complex.hasDerivAt_exp w).hasFDerivAt.restrictScalars ℝ).const_add
      (x : ℂ)).hasFDerivWithinAt.congr_fderiv ?_
    ext
    simp [mul_comm]
  have h2 := (differentiableWithinAt_of_comp_exp hw h).hasFDerivWithinAt.comp (t := upperHalf) w h1
    fun v hv => by simpa [upperHalf] using mapsTo_exp_upperHalf hv
  exact DFunLike.congr_fun (h2.fderivWithin (uniqueDiffOn_endStrip w hw)) a

private theorem isOpen_fibre_ne_zero : IsOpen {x : Phase | x.2 ≠ 0} :=
  isOpen_ne_fun continuous_snd continuous_const

namespace FramedTarget

variable {T : FramedTarget} {u : ℂ → Phase}

variable (T) in
/-- The term of order zero of a linearised equation at the point `y`, where the map has the
derivative `A` and the derivative of the structure is taken at the vector `c`. -/
def zeroTerm (y : Phase) (A : ℂ →L[ℝ] Phase) (c : Phase) : Vec →L[ℝ] Vec :=
  (T.frame y).inverse.comp (fderiv ℝ T.frame y (A 1) +
    (T.acs y).comp (fderiv ℝ T.frame y (A Complex.I)) +
      ((fderiv ℝ T.acs y).comp (T.frame y)).flip c)

namespace IsComplex

variable (hT : T.IsComplex)

include hT

theorem contDiffAt_frame {x : Phase} (hx : x.2 ≠ 0) : ContDiffAt ℝ ∞ T.frame x :=
  hT.contDiffOn_frame.contDiffAt (isOpen_fibre_ne_zero.mem_nhds hx)

theorem contDiffAt_acs {x : Phase} (hx : x.2 ≠ 0) : ContDiffAt ℝ ∞ T.acs x :=
  hT.contDiffOn_acs.contDiffAt (isOpen_fibre_ne_zero.mem_nhds hx)

/-- The term of order zero at a map. -/
theorem termOn_eq {S : Set ℂ} {z : ℂ} (hS : UniqueDiffWithinAt ℝ S z)
    (hu : DifferentiableWithinAt ℝ u S z) (h0 : (u z).2 ≠ 0) :
    T.termOn S u z =
      T.zeroTerm (u z) (fderivWithin ℝ u S z) (fderivWithin ℝ u S z Complex.I) := by
  have h := fderiv_comp_fderivWithin (𝕜 := ℝ) z
    ((hT.contDiffAt_frame h0).differentiableAt (by simp)) hu hS
  rw [termOn, zeroTerm, show (fun w => T.frame (u w)) = T.frame ∘ u from rfl, h]
  rfl

section Invariant

variable {c : ℝ} (hc : 0 < c) {y : Phase} (hy : y.2 ≠ 0)

include hc hy

/-- The derivative of a frame that is invariant near a point. -/
theorem fderiv_frame_scale
    (hi : ∀ᶠ x in 𝓝 y, ∀ ζ, T.frame (scaleFibre c x) ζ = scaleFibre c (T.frame x ζ)) (v : Phase)
    (ζ : Vec) : fderiv ℝ T.frame (scaleFibre c y) (scaleFibre c v) ζ =
      scaleFibre c (fderiv ℝ T.frame y v ζ) := by
  have hy' : (scaleFibre c y).2 ≠ 0 := smul_ne_zero hc.ne' hy
  have h1 : HasFDerivAt (fun x => T.frame (fibreScaling c x)) _ y :=
    HasFDerivAt.comp (g := T.frame) y ((hT.contDiffAt_frame hy').differentiableAt
      (by simp)).hasFDerivAt (fibreScaling c).hasFDerivAt
  have h2 := ((ContinuousLinearMap.compL ℝ Vec Phase Phase (fibreScaling c)).hasFDerivAt.comp y
    ((hT.contDiffAt_frame hy).differentiableAt (by simp)).hasFDerivAt)
  have h3 := h1.unique (h2.congr_of_eventuallyEq (hi.mono fun x hx => ContinuousLinearMap.ext hx))
  exact DFunLike.congr_fun (DFunLike.congr_fun h3 v) ζ

/-- The derivative of a structure that is invariant near a point. -/
theorem fderiv_acs_scale
    (hi : ∀ᶠ x in 𝓝 y, ∀ v, T.acs (scaleFibre c x) (scaleFibre c v) = scaleFibre c (T.acs x v))
    (v b : Phase) : fderiv ℝ T.acs (scaleFibre c y) (scaleFibre c v) (scaleFibre c b) =
      scaleFibre c (fderiv ℝ T.acs y v b) := by
  have hy' : (scaleFibre c y).2 ≠ 0 := smul_ne_zero hc.ne' hy
  have h1 : HasFDerivAt (fun x => T.acs (fibreScaling c x)) _ y :=
    HasFDerivAt.comp (g := T.acs) y ((hT.contDiffAt_acs hy').differentiableAt
      (by simp)).hasFDerivAt (fibreScaling c).hasFDerivAt
  have h1' := ((ContinuousLinearMap.compL ℝ Phase Phase Phase).flip
    (fibreScaling c)).hasFDerivAt.comp y h1
  have h2 := ((ContinuousLinearMap.compL ℝ Phase Phase Phase (fibreScaling c)).hasFDerivAt.comp y
    ((hT.contDiffAt_acs hy).differentiableAt (by simp)).hasFDerivAt)
  have h3 := h1'.unique (h2.congr_of_eventuallyEq (hi.mono fun x hx => ContinuousLinearMap.ext hx))
  exact DFunLike.congr_fun (DFunLike.congr_fun h3 v) b

/-- The term of order zero does not see a scaling of covectors under which the structure and the
frame are invariant near the point. -/
theorem zeroTerm_scale_of_eventually
    (hi : ∀ᶠ x in 𝓝 y, ∀ v, T.acs (scaleFibre c x) (scaleFibre c v) = scaleFibre c (T.acs x v))
    (hi' : ∀ᶠ x in 𝓝 y, ∀ ζ, T.frame (scaleFibre c x) ζ = scaleFibre c (T.frame x ζ))
    (A : ℂ →L[ℝ] Phase) (b : Phase) :
    T.zeroTerm (scaleFibre c y) ((fibreScaling c).comp A) (scaleFibre c b) = T.zeroTerm y A b := by
  have hy' : (scaleFibre c y).2 ≠ 0 := smul_ne_zero hc.ne' hy
  refine ContinuousLinearMap.ext fun ζ => (hT.isInvertible hy').inverse_apply_eq.2 ?_
  rw [hi'.self_of_nhds]
  refine Eq.trans ?_ (congrArg (scaleFibre c) ((hT.isInvertible hy).self_apply_inverse _)).symm
  change fderiv ℝ T.frame (scaleFibre c y) (scaleFibre c (A 1)) ζ + T.acs (scaleFibre c y)
    (fderiv ℝ T.frame (scaleFibre c y) (scaleFibre c (A Complex.I)) ζ) +
      fderiv ℝ T.acs (scaleFibre c y) (T.frame (scaleFibre c y) ζ) (scaleFibre c b) = _
  rw [hT.fderiv_frame_scale hc hy hi', hT.fderiv_frame_scale hc hy hi', hi'.self_of_nhds,
    hi.self_of_nhds, hT.fderiv_acs_scale hc hy hi]
  exact (congrArg (· + _) (map_add (fibreScaling c) _ _).symm).trans
    (map_add (fibreScaling c) _ _).symm

/-- The term of order zero is invariant under the scaling of covectors. -/
theorem zeroTerm_scale (hi : T.IsInvariant) (A : ℂ →L[ℝ] Phase) (b : Phase) :
    T.zeroTerm (scaleFibre c y) ((fibreScaling c).comp A) (scaleFibre c b) = T.zeroTerm y A b :=
  have h := isOpen_fibre_ne_zero.mem_nhds hy
  hT.zeroTerm_scale_of_eventually hc hy (Filter.mem_of_superset h fun x hx => (hi c x hc hx).1)
    (Filter.mem_of_superset h fun x hx => (hi c x hc hx).2) A b

end Invariant

/-- The derivatives of the structure anticommute with it. -/
theorem acs_fderiv_acs {y : Phase} (hy : y.2 ≠ 0) (v b : Phase) :
    T.acs y (fderiv ℝ T.acs y v b) = -fderiv ℝ T.acs y v (T.acs y b) := by
  have h := ((hT.contDiffAt_acs hy).differentiableAt (by simp)).hasFDerivAt
  have h1 := (h.clm_comp h).unique ((hasFDerivAt_const (-ContinuousLinearMap.id ℝ Phase)
    y).congr_of_eventuallyEq (Filter.mem_of_superset (isOpen_fibre_ne_zero.mem_nhds hy)
      fun x hx => ContinuousLinearMap.ext (hT.apply_apply x hx)))
  exact eq_neg_of_add_eq_zero_left (DFunLike.congr_fun (DFunLike.congr_fun h1 v) b)

end IsComplex

variable (T) in
/-- The vector at which the derivative of the structure is taken in the coordinate of the strip, at
the height `θ`, for a map with the derivative `B`. -/
def endVector (θ : ℝ) (y : Phase) (B : ℂ →L[ℝ] Phase) : Phase :=
  B Complex.I + Real.sin θ • (Real.cos θ • (B 1 + T.acs y (B Complex.I)) +
    Real.sin θ • T.acs y (B 1 + T.acs y (B Complex.I)))

/-- The term of order zero in the coordinate of the strip. -/
theorem IsComplex.conj_exp_smul_zeroTerm (hT : T.IsComplex) {y : Phase} (hy : y.2 ≠ 0) (w : ℂ)
    (A : ℂ →L[ℝ] Phase) :
    (starRingEnd ℂ) (Complex.exp w) • T.zeroTerm y A (A Complex.I) =
      T.zeroTerm y (A.comp (ContinuousLinearMap.mul ℝ ℂ (Complex.exp w)))
        (T.endVector w.im y (A.comp (ContinuousLinearMap.mul ℝ ℂ (Complex.exp w)))) := by
  set p := (Complex.exp w).re with hp
  set q := (Complex.exp w).im with hq
  have hA : ∀ z : ℂ, A z = z.re • A 1 + z.im • A Complex.I := fun z => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    exact Complex.ext (by simp) (by simp)
  have h1 : A (Complex.exp w * 1) = p • A 1 + q • A Complex.I := by rw [mul_one, hA]
  have h2 : A (Complex.exp w * Complex.I) = -q • A 1 + p • A Complex.I := by
    rw [hA]
    simp [hp, hq]
  have hJ := hT.apply_apply y hy
  have hv : T.endVector w.im y (A.comp (ContinuousLinearMap.mul ℝ ℂ (Complex.exp w))) =
      p • A Complex.I + q • T.acs y (A Complex.I) := by
    change A (Complex.exp w * Complex.I) + Real.sin w.im • (Real.cos w.im • (A (Complex.exp w * 1) +
      T.acs y (A (Complex.exp w * Complex.I))) + Real.sin w.im • T.acs y (A (Complex.exp w * 1) +
        T.acs y (A (Complex.exp w * Complex.I)))) = _
    rw [h1, h2, hp, hq, Complex.exp_re, Complex.exp_im]
    simp only [map_add, map_smul, hJ]
    have h3 := Real.sin_sq_add_cos_sq w.im
    match_scalars <;>
      first | ring1 | linear_combination (Real.exp w.re * Real.sin w.im) * h3
  rw [hv]
  refine ContinuousLinearMap.ext fun ζ => ?_
  have h3 : (starRingEnd ℂ) (Complex.exp w) = p - q * Complex.I :=
    Complex.ext (by simp [hp]) (by simp [hq])
  have h4 : ∀ v, ((p : ℂ) - q * Complex.I) • (T.frame y).inverse v =
      (T.frame y).inverse (p • v - q • T.acs y v) := fun v => by
    rw [map_sub, map_smul, map_smul, hT.inverse_acs hy, sub_smul, mul_smul]
    simp
  rw [smul_apply, h3]
  refine (h4 _).trans (congrArg (T.frame y).inverse ?_)
  change p • (fderiv ℝ T.frame y (A 1) ζ + T.acs y (fderiv ℝ T.frame y (A Complex.I) ζ) +
      fderiv ℝ T.acs y (T.frame y ζ) (A Complex.I)) -
    q • T.acs y (fderiv ℝ T.frame y (A 1) ζ + T.acs y (fderiv ℝ T.frame y (A Complex.I) ζ) +
      fderiv ℝ T.acs y (T.frame y ζ) (A Complex.I)) =
    fderiv ℝ T.frame y (A (Complex.exp w * 1)) ζ +
      T.acs y (fderiv ℝ T.frame y (A (Complex.exp w * Complex.I)) ζ) +
        fderiv ℝ T.acs y (T.frame y ζ) (p • A Complex.I + q • T.acs y (A Complex.I))
  simp only [h1, h2, map_add, map_smul, add_apply, smul_apply, hJ, hT.acs_fderiv_acs hy]
  module

/-- The term of order zero depends smoothly on the point, the derivative and the vector. -/
theorem IsComplex.contDiffOn_zeroTerm (hT : T.IsComplex) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} {f b : E → Phase} {A : E → ℂ →L[ℝ] Phase}
    (hf : ContDiffOn ℝ ∞ f S) (h0 : ∀ z ∈ S, (f z).2 ≠ 0) (hA : ContDiffOn ℝ ∞ A S)
    (hb : ContDiffOn ℝ ∞ b S) : ContDiffOn ℝ ∞ (fun z => T.zeroTerm (f z) (A z) (b z)) S := by
  have h1 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ T.frame (f z)) S :=
    (hT.contDiffOn_frame.fderiv_of_isOpen isOpen_fibre_ne_zero (by simp)).comp hf h0
  have h2 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ T.acs (f z)) S :=
    (hT.contDiffOn_acs.fderiv_of_isOpen isOpen_fibre_ne_zero (by simp)).comp hf h0
  have h3 : ContDiffOn ℝ ∞ (fun z => T.acs (f z)) S := hT.contDiffOn_acs.comp hf h0
  have h4 : ContDiffOn ℝ ∞ (fun z => T.frame (f z)) S := hT.contDiffOn_frame.comp hf h0
  have h5 : ContDiffOn ℝ ∞ (fun z => ((fderiv ℝ T.acs (f z)).comp (T.frame (f z))).flip (b z)) S :=
    contDiffOn_clm_apply.2 fun ζ => (h2.clm_apply (h4.clm_apply contDiffOn_const)).clm_apply hb
  exact (hT.contDiffOn_inverse hf h0).clm_comp (((h1.clm_apply (hA.clm_apply contDiffOn_const)).add
    (h3.clm_comp (h1.clm_apply (hA.clm_apply contDiffOn_const)))).add h5)

/-- The vector in the coordinate of the strip depends smoothly on the map. -/
theorem IsComplex.contDiffOn_endVector (hT : T.IsComplex) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} {t : E → ℝ} {f : E → Phase} {B : E → ℂ →L[ℝ] Phase}
    (ht : ContDiffOn ℝ ∞ t S) (hf : ContDiffOn ℝ ∞ f S) (h0 : ∀ z ∈ S, (f z).2 ≠ 0)
    (hB : ContDiffOn ℝ ∞ B S) : ContDiffOn ℝ ∞ (fun z => T.endVector (t z) (f z) (B z)) S := by
  have h1 : ContDiffOn ℝ ∞ (fun z => T.acs (f z)) S := hT.contDiffOn_acs.comp hf h0
  have h2 : ∀ c : ℂ, ContDiffOn ℝ ∞ (fun z => B z c) S := fun c => hB.clm_apply contDiffOn_const
  have h3 := (h2 1).add (h1.clm_apply (h2 Complex.I))
  exact (h2 _).add (ht.sin.smul ((ht.cos.smul h3).add (ht.sin.smul (h1.clm_apply h3))))

/-- The vector in the coordinate of the strip is invariant under the scaling of covectors. -/
theorem IsInvariant.endVector_scale (hi : T.IsInvariant) {c : ℝ} (hc : 0 < c) {y : Phase}
    (hy : y.2 ≠ 0) (θ : ℝ) (B : ℂ →L[ℝ] Phase) :
    T.endVector θ (scaleFibre c y) ((fibreScaling c).comp B) =
      scaleFibre c (T.endVector θ y B) := by
  have h1 : ∀ v, T.acs (scaleFibre c y) (fibreScaling c v) = fibreScaling c (T.acs y v) :=
    (hi c y hc hy).1
  change _ = fibreScaling c (T.endVector θ y B)
  simp only [endVector, ContinuousLinearMap.comp_apply, h1, map_add, map_smul]

end FramedTarget

end KnotContact

end
