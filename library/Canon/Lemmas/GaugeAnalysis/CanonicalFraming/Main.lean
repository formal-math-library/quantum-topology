/-
The canonical framing of an elliptic end does not depend on the deformation.
-/
import Canon.Lemmas.GaugeAnalysis.CanonicalFraming.Rotation
import Canon.Lemmas.GaugeAnalysis.CanonicalFraming.ScalarEnd
import Canon.Lemmas.FloerApplications.Taubes.FramingAlgebra

/-!
# Independence of the deformation

All deformations of a potential end at a scalar whose class is read from the index, so one
complex border frames every operator of every deformation.  Transport is computed by this border,
so all canonical framings have the relative sign one.

## Main results

* `GaugeAnalysis.exists_endBorder_relSign_eq_one`: the border and its sign.
* `GaugeAnalysis.relSign_eq_one_of_isCanonicalFraming`: independence of the deformation.
-/

open scoped ContDiff RealInnerProductSpace
open Set SingularInstanton FarFloer.Taubes

noncomputable section

namespace GaugeAnalysis

/-- A map that commutes with `i` and sends `1` to a real number is a scalar. -/
theorem eq_scalar_of_commutes {L : ℂ →L[ℝ] ℂ} (h : ∀ z, L (Complex.I * z) = Complex.I * L z)
    (h1 : (L 1).im = 0) : L = ((L 1).re : ℂ) • ContinuousLinearMap.id ℝ ℂ := by
  refine ContinuousLinearMap.ext fun z => ?_
  have e : L 1 = ((L 1).re : ℂ) := Complex.ext rfl (by simpa using h1)
  have eI : L Complex.I = Complex.I * L 1 := by simpa using h 1
  conv_lhs => rw [← Complex.re_add_im z, map_add,
    show ((z.re : ℝ) : ℂ) = z.re • (1 : ℂ) by rw [Complex.real_smul, mul_one],
    show ((z.im : ℝ) : ℂ) * Complex.I = z.im • Complex.I from (Complex.real_smul).symm,
    map_smul, map_smul, eI, e]
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Complex.real_smul]
  conv_rhs => rw [← Complex.re_add_im z]
  ring

/-- A symmetric map that commutes with `i` sends `1` to a real number. -/
theorem im_apply_one_of_commutes {L : ℂ →L[ℝ] ℂ} (hs : ∀ v w, ⟪L v, w⟫ = ⟪v, L w⟫)
    (h : ∀ z, L (Complex.I * z) = Complex.I * L z) : (L 1).im = 0 := by
  have e := hs 1 Complex.I
  rw [show L Complex.I = Complex.I * L 1 by simpa using h 1] at e
  simp [Complex.inner] at e
  linarith

/-- The complex linear part of a symmetric map is symmetric at `1`. -/
theorem im_complexPart_one {L : ℂ →L[ℝ] ℂ} (hs : ∀ v w, ⟪L v, w⟫ = ⟪v, L w⟫) :
    (complexPart L 1).im = 0 := by
  have e := hs 1 Complex.I
  simp [Complex.inner] at e
  simp [complexPart, mulI]
  linarith

/-- Along every deformation that carries a border, one complex border of the scalar of the
complex linear part frames the operator at the start and has the sign one against the border. -/
theorem exists_endBorder_relSign_eq_one {P : ℝ → ℝ → ℂ →L[ℝ] ℂ} {S : ℝ → ℂ →L[ℝ] ℂ}
    (hP : IsEllipticDeformation P S) {b : Border CylinderField CylinderField}
    (h : IsCarriedToComplex
      (fun r => cylinderOperator (switchedPotential (P r) fun t => complexPart (S t)))
      rotateField rotateField cylinderFields cylinderFields cylinderForms b) :
    ∃ k : ℤ, b.IsFraming (cylinderOperator (switchedPotential S fun t => complexPart (S t)))
        cylinderFields cylinderFields cylinderForms ∧
      (endBorder (fun t => (complexPart (S t) 1).re) k).IsFraming
        (cylinderOperator (switchedPotential S fun t => complexPart (S t)))
        cylinderFields cylinderFields cylinderForms ∧
      b.n + (endBorder (fun t => (complexPart (S t) 1).re) k).m =
        (endBorder (fun t => (complexPart (S t) 1).re) k).n + b.m ∧
      relSign (cylinderOperator (switchedPotential S fun t => complexPart (S t)))
        cylinderFields cylinderFields cylinderForms b
        (endBorder (fun t => (complexPart (S t) 1).re) k) = 1 := by
  set σ : ℝ → ℝ := fun t => (complexPart (S t) 1).re
  set q : ℝ → ℝ := fun t => (P 1 t 1).re
  obtain ⟨h0, -, hr, hI⟩ := id hP
  have mem0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have mem1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨hS, hSp, hSs, -⟩ := h0 ▸ hr 0 mem0
  obtain ⟨h1, h1p, h1s, -⟩ := hr 1 mem1
  have eS : (fun t => complexPart (S t)) = fun t => (σ t : ℂ) • ContinuousLinearMap.id ℝ ℂ :=
    funext fun t => eq_scalar_of_commutes (complexPart_commutes (S t)) (im_complexPart_one (hSs t))
  have e1 : P 1 = fun t => (q t : ℂ) • ContinuousLinearMap.id ℝ ℂ :=
    funext fun t => eq_scalar_of_commutes (hI t) (im_apply_one_of_commutes (h1s t) (hI t))
  have hσ : ContDiff ℝ ∞ σ := by
    show ContDiff ℝ ∞ fun t => Complex.reCLM (complexPart (S t) 1)
    simp only [complexPart, smul_apply, sub_apply, ContinuousLinearMap.comp_apply]
    exact Complex.reCLM.contDiff.comp (((hS.clm_apply contDiff_const).sub
      (mulI.contDiff.comp (hS.clm_apply contDiff_const))).const_smul _)
  have hσp : Function.Periodic σ 1 := fun t => by simp only [σ, hSp t]
  have hq : ContDiff ℝ ∞ q := Complex.reCLM.contDiff.comp (h1.clm_apply contDiff_const)
  have hqp : Function.Periodic q 1 := fun t => by simp only [q, h1p t]
  obtain ⟨hn, hrot⟩ := rotatesBelow_of_isEllipticDeformation hP fun t => congrFun e1 t
  set k := ⌊mean q / (2 * Real.pi)⌋
  set G := endBorder σ k
  have hlin : ∀ r ∈ Icc (0 : ℝ) 1, IsLinearMap ℝ fun u : cylinderSubmodule =>
      cylinderOperator (switchedPotential (P r) fun t => complexPart (S t)) u :=
    fun r hr' => by
      obtain ⟨c, -, hl, -⟩ := h
      obtain ⟨⟨E, hE, hE'⟩, -⟩ := hl r hr'
      obtain rfl : E = cylinderSubmodule := SetLike.coe_injective hE
      exact hE'
  obtain ⟨c, hc, ht⟩ := h
  obtain ⟨k', l, ψ, Q, M, hcdef, hcQ, hcf⟩ := hc
  have hG1 : G.IsFraming (cylinderOperator (switchedPotential (P 1) fun t => complexPart (S t)))
      cylinderFields cylinderFields cylinderForms := by
    rw [eS, e1]
    exact isFraming_endBorder_scalar hq hqp hσ hσp hn (e1 ▸ hrot 1 mem1)
  obtain ⟨hidx, hg⟩ := exists_framing_of_transportSign (U0 := cylinderSubmodule)
    (T0 := cylinderSubmodule) ht one_ne_zero
  have hc1 := Border.IsFraming.index_eq (U0 := cylinderSubmodule) (T0 := cylinderSubmodule)
    (hlin 1 mem1) hG1 hcf
  have hG : ∀ r ∈ Icc (0 : ℝ) 1,
      G.IsFraming (cylinderOperator (switchedPotential (P r) fun t => complexPart (S t)))
        cylinderFields cylinderFields cylinderForms := fun r hr' => by
    obtain ⟨g, hgf, hgi⟩ := hg r hr'
    obtain ⟨hψ, hQ, hadd, hsmul, -⟩ := id hG1
    obtain ⟨hrS, hrp, hrs, -⟩ := hr r hr'
    refine isFraming_of_injective (U0 := cylinderSubmodule) (T0 := cylinderSubmodule)
      (hlin r hr') hgf (by omega) hψ hQ hadd hsmul fun x hx he => ?_
    rw [eS] at he
    exact endBorder_injective (isSwitched_switchedPotential hrS hrp hrs hσ hσp) (hrot r hr') x hx he
  have hidx' : G.n + b.m = b.n + G.m := by omega
  have hs := transportSign_eq_mul (U0 := cylinderSubmodule) (T0 := cylinderSubmodule) hlin ht
    one_ne_zero hidx' hG
  have hGc : G.IsComplexFraming (cylinderOperator (switchedPotential (P 1) fun t => complexPart (S t)))
      rotateField rotateField cylinderFields cylinderFields cylinderForms :=
    ⟨_, _, _, _, _, rfl, fun u _ i => rfl, hG1⟩
  have hone := relSign_eq_one_of_isComplexFraming (U0 := cylinderSubmodule)
    (T0 := cylinderSubmodule) (JT := rotateField) (hlin 1 mem1) (fun _ => rotateField_mem)
    (fun u _ => IsEllipticDeformation.commutes hP u) (fun _ => rotateField_mem)
    rotateField_rotateField hGc ⟨k', l, ψ, Q, M, hcdef, hcQ, hcf⟩ hc1
  rw [hone, mul_one] at hs
  obtain ⟨hb, -, -⟩ := isFraming_of_relSign_ne_zero (hs.symm.trans_ne one_ne_zero)
  exact ⟨k, h0 ▸ hb, h0 ▸ hG 0 mem0, hidx'.symm, h0 ▸ hs.symm⟩

/-- The canonical framing does not depend on the deformation: any two, along any two
deformations, give one orientation of the operator of the end. -/
theorem relSign_eq_one_of_isCanonicalFraming {S : ℝ → ℂ →L[ℝ] ℂ}
    {b b' : Border CylinderField CylinderField} (h : IsCanonicalFraming S b)
    (h' : IsCanonicalFraming S b') :
    relSign (cylinderOperator (switchedPotential S fun t => complexPart (S t)))
      cylinderFields cylinderFields cylinderForms b b' = 1 := by
  obtain ⟨P, hP, hb⟩ := h
  obtain ⟨P', hP', hb'⟩ := h'
  obtain ⟨k, hf, hG, hi, hs⟩ := exists_endBorder_relSign_eq_one hP hb
  obtain ⟨k', hf', hG', hi', hs'⟩ := exists_endBorder_relSign_eq_one hP' hb'
  have hlin := IsLinearOn.isLinearMap (U0 := cylinderSubmodule)
    (isLinearOn_cylinderOperator (switchedPotential S fun t => complexPart (S t)))
  have hk : k = k' := by
    have e := Border.IsFraming.index_eq (U0 := cylinderSubmodule) (T0 := cylinderSubmodule)
      hlin hG hG'
    simp only [endBorder, Border.ofComplex, Border.n, Border.m] at e
    omega
  subst hk
  have := relSign_mul (U0 := cylinderSubmodule) (T0 := cylinderSubmodule) hlin hf hG hf' hi
    hi'.symm
  rw [relSign_comm (U0 := cylinderSubmodule) (f := endBorder _ k) hlin] at this
  simp only [coe_cylinderSubmodule, hs, hs', mul_one] at this
  exact this.symm

end GaugeAnalysis

end
