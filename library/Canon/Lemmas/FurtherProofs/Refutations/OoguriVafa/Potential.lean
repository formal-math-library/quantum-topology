/-
Forms on the resolved conifold that come from a potential.
-/
import Canon.Lemmas.Geometry.Conifold.StandardForm

/-!
# Potentials on the resolved conifold

A smooth function `g` of the matrix of a point of the resolved conifold gives the exact two-form
`d(-dg ∘ i)`, which is invariant under the complex structure.

## Main results

* `FurtherProofs.OoguriVafa.potentialForm_apply`: the form in terms of the second derivative.
* `FurtherProofs.OoguriVafa.extDeriv_potentialForm`: the form is closed.
-/

open ConifoldTransition ConifoldTransition.ResolvedConifoldTest
open scoped ContDiff

noncomputable section

namespace FurtherProofs.OoguriVafa

/-- The matrix part of a vector, multiplied by `i`. -/
def turnedMatrix : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →L[ℝ] Fin 2 → Fin 2 → ℂ :=
  (ContinuousLinearMap.lsmul ℝ ℂ Complex.I).comp (ContinuousLinearMap.snd ℝ _ _)

/-- The one-form `-dg ∘ i` of a function `g` of the matrix. -/
def potentialOneForm (g : (Fin 2 → Fin 2 → ℂ) → ℝ) (x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :
    ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ 0 (-(fderiv ℝ g x.2).comp turnedMatrix)

/-- The two-form `d(-dg ∘ i)` of a function `g` of the matrix. -/
def potentialForm (g : (Fin 2 → Fin 2 → ℂ) → ℝ) (x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :
    ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ :=
  extDeriv (potentialOneForm g) x

variable {g : (Fin 2 → Fin 2 → ℂ) → ℝ}

/-- The value of the one-form. -/
theorem potentialOneForm_apply (x v : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :
    potentialOneForm g x ![v] = -fderiv ℝ g x.2 (Complex.I • v.2) := by
  simp [potentialOneForm, turnedMatrix]

/-- The one-form of a smooth function is smooth. -/
theorem contDiff_potentialOneForm (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (potentialOneForm g) := by
  have h : ContDiff ℝ ∞ fun x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) => fderiv ℝ g x.2 :=
    (hg.fderiv_right (by simp)).comp contDiff_snd
  exact ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ)
    (E := (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap).contDiff.comp
        (h.clm_comp contDiff_const).neg

/-- The form in terms of the second derivative of the potential. -/
theorem potentialForm_apply (hg : ContDiff ℝ ∞ g) (x u v : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :
    potentialForm g x ![u, v] = fderiv ℝ (fderiv ℝ g) x.2 v.2 (Complex.I • u.2) -
      fderiv ℝ (fderiv ℝ g) x.2 u.2 (Complex.I • v.2) := by
  have h : ∀ w z : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ),
      fderiv ℝ (fun y => potentialOneForm g y ![w]) x z =
        -fderiv ℝ (fderiv ℝ g) x.2 z.2 (Complex.I • w.2) := fun w z => by
    have h1 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x.2) x.2 :=
      ((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x.2).hasFDerivAt
    have h2 := (h1.comp x (hasFDerivAt_snd (𝕜 := ℝ))).clm_apply
      (hasFDerivAt_const (Complex.I • w.2) x)
    have h3 : (fun y => potentialOneForm g y ![w]) =
        fun y => -fderiv ℝ g y.2 (Complex.I • w.2) := funext fun y => potentialOneForm_apply y w
    rw [h3, HasFDerivAt.fderiv (f := fun y : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) =>
      -fderiv ℝ g y.2 (Complex.I • w.2)) h2.neg]
    simp
  rw [potentialForm, extDeriv_one_apply ((contDiff_potentialOneForm hg).differentiable (by simp) x),
    h, h]
  ring

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X]
  [NormedSpace ℝ X]

/-- The two-form `H(v, i u) - H(u, i v)` of a bilinear form `H` on matrices, pulled back by a linear
map. -/
def hessianForm (H : (Fin 2 → Fin 2 → ℂ) →L[ℝ] (Fin 2 → Fin 2 → ℂ) →L[ℝ] ℝ)
    (A : E →L[ℝ] (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) : E [⋀^Fin 2]→L[ℝ] ℝ :=
  antisymmL E (-((ContinuousLinearMap.compL ℝ E (Fin 2 → Fin 2 → ℂ) ℝ).flip
    (turnedMatrix.comp A)).comp (H.comp ((ContinuousLinearMap.snd ℝ _ _).comp A)))

/-- The values of the form of a bilinear form. -/
theorem hessianForm_apply (H : (Fin 2 → Fin 2 → ℂ) →L[ℝ] (Fin 2 → Fin 2 → ℂ) →L[ℝ] ℝ)
    (A : E →L[ℝ] (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) (u v : E) :
    hessianForm H A ![u, v] =
      H (A v).2 (Complex.I • (A u).2) - H (A u).2 (Complex.I • (A v).2) := by
  refine (antisymm_apply _ u v).trans ?_
  simp [turnedMatrix]
  ring

/-- The form depends smoothly on the bilinear form and the linear map. -/
theorem contDiffAt_hessianForm {H : X → (Fin 2 → Fin 2 → ℂ) →L[ℝ] (Fin 2 → Fin 2 → ℂ) →L[ℝ] ℝ}
    {A : X → E →L[ℝ] (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} {x : X} (hH : ContDiffAt ℝ ∞ H x)
    (hA : ContDiffAt ℝ ∞ A x) : ContDiffAt ℝ ∞ (fun y => hessianForm (H y) (A y)) x := by
  have h1 : ContDiffAt ℝ ∞ (fun y => turnedMatrix.comp (A y)) x := contDiffAt_const.clm_comp hA
  have h2 : ContDiffAt ℝ ∞ (fun y => (H y).comp ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ)
      (Fin 2 → Fin 2 → ℂ)).comp (A y))) x := hH.clm_comp (contDiffAt_const.clm_comp hA)
  have h3 : ContDiffAt ℝ ∞ (fun y => (ContinuousLinearMap.compL ℝ E (Fin 2 → Fin 2 → ℂ) ℝ).flip
      (turnedMatrix.comp (A y))) x := contDiffAt_const.clm_apply h1
  exact (antisymmL E).contDiff.contDiffAt.comp x (h3.clm_comp h2).neg

/-- The form of a potential is the form of its second derivative. -/
theorem potentialForm_eq (hg : ContDiff ℝ ∞ g) (x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :
    potentialForm g x = hessianForm (fderiv ℝ (fderiv ℝ g) x.2) (.id ℝ _) :=
  twoForm_ext fun u v => by rw [potentialForm_apply hg, hessianForm_apply]; rfl

/-- The pullback of the form of a potential. -/
theorem pullbackTwoForm_potentialForm (hg : ContDiff ℝ ∞ g)
    (f : E → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) (a : E) :
    pullbackTwoForm f (potentialForm g) a =
      hessianForm (fderiv ℝ (fderiv ℝ g) (f a).2) (fderiv ℝ f a) :=
  twoForm_ext fun u v => by
    rw [pullbackTwoForm_apply, potentialForm_apply hg, hessianForm_apply]

/-- The form of a smooth potential is smooth. -/
theorem contDiff_potentialForm (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (potentialForm g) := by
  rw [funext (potentialForm_eq hg)]
  exact contDiff_iff_contDiffAt.2 fun x => contDiffAt_hessianForm
    (((hg.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).comp
      contDiff_snd).contDiffAt contDiffAt_const

/-- The form of a smooth potential is closed. -/
theorem extDeriv_potentialForm (hg : ContDiff ℝ ∞ g) : extDeriv (potentialForm g) = 0 :=
  extDeriv_extDeriv (contDiff_potentialOneForm hg) minSmoothness_two_le

/-- The form of a smooth potential is invariant under the complex structure. -/
theorem potentialForm_complexStructure (hg : ContDiff ℝ ∞ g)
    (x u v : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :
    potentialForm g x ![complexStructure x u, complexStructure x v] =
      potentialForm g x ![u, v] := by
  have hs : IsSymmSndFDerivAt ℝ g x.2 :=
    hg.contDiffAt.isSymmSndFDerivAt minSmoothness_two_le
  have hI : ∀ W : Fin 2 → Fin 2 → ℂ, Complex.I • Complex.I • W = -W := fun W => by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  simp only [potentialForm_apply hg, complexStructure, hI, map_neg]
  rw [hs.eq (Complex.I • v.2) u.2, hs.eq (Complex.I • u.2) v.2]
  ring

/-- The form of a smooth potential on a vector and its multiple by `i`. -/
theorem potentialForm_self (hg : ContDiff ℝ ∞ g) (x v : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :
    potentialForm g x ![v, complexStructure x v] =
      fderiv ℝ (fderiv ℝ g) x.2 (Complex.I • v.2) (Complex.I • v.2) +
        fderiv ℝ (fderiv ℝ g) x.2 v.2 v.2 := by
  simp [potentialForm_apply hg, complexStructure, smul_smul]

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
