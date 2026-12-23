/-
Elements of the cokernel on the cylinder and on its covering.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CoverField
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CoveredAdjoint
import Canon.Lemmas.FurtherProofs.PropertyP.Number.StripCover

/-!
# The cokernel on the cylinder

The product of the plane and the covering of the curve of genus two covers the cylinder.  Elements
of the cokernel for an anti-self-dual connection on the cylinder give ones on the covering.

## Main result

* `FurtherProofs.PropertyP.isCoverField_comp`
-/

open scoped ContDiff Manifold Quaternion
open Set Manifold
open FloerAnalysis.Diag.Hyperelliptic

noncomputable section

namespace FurtherProofs.PropertyP

variable {n : Fin 3 → Curve 2 → ℝ} {u : Fin 3 → (r : Curve 2) → TangentSpace 𝓘(ℝ, ℂ) r}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MulAction (Fin 2 → ℤˣ) M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {τ : M → ℝ} {P : ℂ × curveRoots.Cover → M} {a : Fin 2 → ℤˣ} {s : M → ℍ[ℝ]}
  {A : Fin 4 → M → ℍ[ℝ]} {w : M → FormSpace}

/-- **The cokernel on the covering**: an anti-self-dual connection and a solution of the adjoint
equation without component along the Kähler form. -/
theorem isCoverField_comp (hn : IsStableFrame 𝓘(ℝ, ℂ) n u)
    (hP : IsStripCover a (coverFrame n u) e τ P) (he : IsLocalFrameOn I E ∞ e univ)
    (hsP : ∀ z, s (P z) = normalField n (curveRoots.proj z.2)) (hA : IsConnection I pairTwist A)
    (hF : ∀ j x, selfDualCurvature he A j x = 0) (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w)
    (hwc : IsCarried (twistForm pairTwist) imaginaryForms w)
    (hD : ∀ x, deformationAdjointAt he A w x = 0) (hw0 : ∀ x, w x 0 = 0)
    (hw1 : ∀ x, formLeft (s x) (w x) 0 = 0) :
    IsCoverField hn a (fun k z => A k (P z)) fun z => w (P z) where
  contMDiff_connection k := (hA k).1.comp hP.isLocalDiffeomorph.contMDiff
  contMDiff_form := hw.comp hP.isLocalDiffeomorph.contMDiff
  re_eq k z := (hA k).2.1 (P z)
  mem z := hwc.mem (P z)
  isNormalFree := ⟨fun z => hw0 (P z), fun z => by
    have h1 := hw1 (P z)
    rw [hsP] at h1
    have h2 : (0 : ℝ) • w (P z) 0 - n 0 (curveRoots.proj z.2) • w (P z) 1 -
      n 1 (curveRoots.proj z.2) • w (P z) 2 - n 2 (curveRoots.proj z.2) • w (P z) 3 = 0 := h1
    rw [Fin.sum_univ_three]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc]
    linear_combination (norm := module) -h2⟩
  selfDualCurvature_eq j z := by
    have h1 := curvature_eq_of_mfderiv he (isLocalFrameOn_coverFrame hn)
      hP.isLocalDiffeomorph.contMDiff hP.mfderiv_eq (x := z)
      fun i => ((hA i).1 (P z)).mdifferentiableAt (by simp)
    simp only [selfDualCurvature, selfDual, h1]
    exact hF j (P z)
  deformationAdjointAt_eq z := by
    rw [deformationAdjointAt_eq_of_mfderiv he (isLocalFrameOn_coverFrame hn)
      hP.isLocalDiffeomorph.contMDiff (fun i z => hP.mfderiv_eq z i) A
      ((hw (P z)).mdifferentiableAt (by simp)), hD]
  connection_smul k g z p := by rw [hP.smul, (hA k).2.2]
  form_smul g z p := by rw [hP.smul, hwc.smul]
  connection_add_I k z p := by rw [hP.add_I]
  form_add_I z p := by rw [hP.add_I]

end FurtherProofs.PropertyP
