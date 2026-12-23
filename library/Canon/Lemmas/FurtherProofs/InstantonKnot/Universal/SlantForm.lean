/-
Chern-Weil forms on families of connections.
-/
import Canon.Lemmas.Manifold.Pontryagin.ChernSimons
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Bivector
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.CurvatureFamily

/-!
# The slant product of the universal form with a closed form

A smooth family `B` of connections over `M`, with parameters in an open set `U`, together with a
family `Θ` of one-forms on `U`, is a connection over `U × M`.  The exterior product of the square of
its curvature with a closed form `β` on `M` is integrated over `M` and gives a two-form on `U`.
Up to an exact form it is the integral of `β ∧ ⟪b ∧ c⟫`, for the derivatives `b`, `c` of the family.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.mixedCurvature`: the curvature in the direction of
  a parameter and a vector of the manifold.
* `FurtherProofs.InstantonKnot.QuaternionBundle.slantForm`: the two-form.
* `FurtherProofs.InstantonKnot.QuaternionBundle.slantPrimitive`: the one-form.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.slantForm_eq`: the two-form up to an exact form.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {P : Type*} [NormedAddCommGroup P]
  [NormedSpace ℝ P] (F : QuaternionBundle T)
  (β : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ)
  (B : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (Θ : P → M → P →L[ℝ] ℍ[ℝ])

/-- The curvature of the connection with the parts `B` and `Θ` in the direction `v` of the
parameters and the vectors of the frame. -/
def mixedCurvature (p v : P) (x : M) : PiLp 2 fun _ : Fin n => ℍ[ℝ] :=
  fderiv ℝ (fun q => B q x) p v - F.covForm (B p) (fun y => Θ p y v) x

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M]

/-- The two-form on the parameters: the integral of the product of `β` with the square of the
curvature. -/
def slantForm (p v w : P) : ℝ :=
  ∫ x, ∑ i, ∑ j, β x i j * (⟪localCurvature (fun q => Θ q x) univ p v w, F.curvature (B p) i j x⟫ -
    2 * ⟪F.mixedCurvature B Θ p v x i, F.mixedCurvature B Θ p w x j⟫) ∂T.volume

/-- The one-form on the parameters: the integral of the product of `β` with the pairing of `Θ` and
the curvature. -/
def slantPrimitive (p v : P) : ℝ :=
  ∫ x, ∑ i, ∑ j, β x i j * ⟪Θ p x v, F.curvature (B p) i j x⟫ ∂T.volume

variable {F β B Θ} [BoundarylessManifold I M] [T2Space M] {U : Set P} {p : P}

omit [TopologicalSpace M] [T2Space M] [BorelSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] in
private theorem integral_combine {μ : Measure M} {l r₁ r₂ r₃ z₁ z₂ z₃ : M → ℝ}
    (h₁ : Integrable r₁ μ) (h₂ : Integrable r₂ μ) (h₃ : Integrable r₃ μ) (k₁ : Integrable z₁ μ)
    (k₂ : Integrable z₂ μ) (k₃ : Integrable z₃ μ) (e₁ : ∫ x, z₁ x ∂μ = 0) (e₂ : ∫ x, z₂ x ∂μ = 0)
    (e₃ : ∫ x, z₃ x ∂μ = 0)
    (h : ∀ x, l x = r₁ x - r₂ x - 2 * r₃ x - z₁ x + z₂ x - z₃ x) :
    ∫ x, l x ∂μ = ∫ x, r₁ x ∂μ - ∫ x, r₂ x ∂μ - 2 * ∫ x, r₃ x ∂μ := by
  have h4 := (h₁.sub h₂).sub (h₃.const_mul 2)
  have e : l = r₁ - r₂ - (fun x => 2 * r₃ x) - z₁ + z₂ - z₃ := funext h
  rw [e, integral_sub' ((h4.sub k₁).add k₂) k₃, integral_add' (h4.sub k₁) k₂, integral_sub' h4 k₁,
    integral_sub' (h₁.sub h₂) (h₃.const_mul 2), integral_sub' h₁ h₂, integral_const_mul, e₁, e₂, e₃,
    sub_zero, sub_zero, add_zero]

/-- **The two-form is the integral of `β ∧ ⟪b ∧ c⟫` up to an exact form.** -/
theorem slantForm_eq [FiniteDimensional ℝ P] [I.Boundaryless] [SigmaCompactSpace M]
    (hβ : IsClosedBivector T β) (hU : IsOpen U) (hB : F.forms.IsSmoothFamily U B)
    (hΘ : ∀ v, F.IsSmoothFamily U fun p x => Θ p x v) (hp : p ∈ U) (v w : P) :
    F.slantForm β B Θ p v w = fderiv ℝ (fun q => F.slantPrimitive β B Θ q w) p v -
      fderiv ℝ (fun q => F.slantPrimitive β B Θ q v) p w -
      2 * ∫ x, ∑ i, ∑ j, β x i j *
        ⟪fderiv ℝ (fun q => B q x) p v i, fderiv ℝ (fun q => B q x) p w j⟫ ∂T.volume := by
  have hF := isSmoothFamily_curvatureForm hU hB
  have h1 (w : P) := F.isParallelPairing_innerForm.forms.isSmoothFamily (hΘ w) hF
  have h2 (v w : P) : fderiv ℝ (fun q => F.slantPrimitive β B Θ q w) p v =
      ∫ x, ∑ i, ∑ j, β x i j * (⟪fderiv ℝ (fun q => Θ q x w) p v, F.curvature (B p) i j x⟫ +
        ⟪Θ p x w, F.covExtDeriv (B p) (fun y => fderiv ℝ (fun q => B q y) p v) i j x⟫)
        ∂T.volume := by
    refine (hβ.fderiv_integral hU (h1 w) hp v).trans (integral_congr_ae (ae_of_all _ fun x => ?_))
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg _ ?_
    have hd : DifferentiableAt ℝ (fun q => F.curvatureForm (B q) x) p :=
      ((hF.contDiffOn x).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    have hd1 : DifferentiableAt ℝ (fun q => F.curvature (B q) i j x) p :=
      differentiableWithinAt_univ.1 ((differentiableWithinAt_piLp 2).1
        ((differentiableWithinAt_piLp 2).1 hd.differentiableWithinAt i) j)
    have hd2 : DifferentiableAt ℝ (fun q => Θ q x w) p :=
      (((hΘ w).contDiffOn x).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    exact (fderiv_inner_apply ℝ hd2 hd1 v).trans ((add_comm _ _).trans
      (congrArg (_ + ⟪Θ p x w, ·⟫) (fderiv_curvature hU hB hp v i j x)))
  have hA := hB.isSmooth hp
  have ha (v : P) := (hB.fderiv hU v).isSmooth hp
  have hθ (v : P) := (hΘ v).isSmooth hp
  have hdθ (v : P) := isSmooth_covForm hA (hθ v)
  have z1 := hβ.integral_covExtDeriv (hθ w) (ha v) (B p)
  have z2 := hβ.integral_covExtDeriv (hθ v) (ha w) (B p)
  have z3 := hβ.integral_covExtDeriv (hθ v) (hdθ w) (B p)
  have hP {θ : M → ℍ[ℝ]} {c : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℍ[ℝ]}
      (hθ : F.IsSmooth θ) (hc : F.forms.forms.IsSmooth c) :=
    F.isParallelPairing_innerForm.forms.isSmooth hθ hc
  have hQ {b c : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hb : F.forms.IsSmooth b)
      (hc : F.forms.IsSmooth c) := F.isParallelPairing_innerForm.flip.forms.isSmooth hc hb
  have i1 (v w : P) : Integrable (fun x => ∑ i, ∑ j, β x i j *
      (⟪fderiv ℝ (fun q => Θ q x w) p v, F.curvature (B p) i j x⟫ +
        ⟪Θ p x w, F.covExtDeriv (B p) (fun y => fderiv ℝ (fun q => B q y) p v) i j x⟫))
      T.volume := by
    have h := hβ.integrable ((hP (((hΘ w).fderiv hU v).isSmooth hp) (hF.isSmooth hp)).add
      (hP (hθ w) (isSmooth_covExtDeriv hA (ha v))))
    exact h
  have i2 : Integrable (fun x => ∑ i, ∑ j, β x i j *
      ⟪fderiv ℝ (fun q => B q x) p v i, fderiv ℝ (fun q => B q x) p w j⟫) T.volume := by
    have h := hβ.integrable (hQ (ha v) (ha w))
    exact h
  have i3 {θ : M → ℍ[ℝ]} {b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hθ : F.IsSmooth θ)
      (hb : F.forms.IsSmooth b) : Integrable (fun x => ∑ i, ∑ j, β x i j *
        (⟪θ x, F.covExtDeriv (B p) b i j x⟫ + 2 * ⟪F.covForm (B p) θ x i, b x j⟫)) T.volume := by
    have h := hβ.integrable ((hP hθ (isSmooth_covExtDeriv hA hb)).add
      ((hQ (isSmooth_covForm hA hθ) hb).const_smul 2))
    exact h
  rw [h2, h2]
  refine integral_combine (i1 v w) (i1 w v) i2 (i3 (hθ w) (ha v)) (i3 (hθ v) (ha w))
    (i3 (hθ v) (hdθ w)) z1 z2 z3 fun x => ?_
  have hs := hβ.sum_mul_swap x fun i j =>
    ⟪F.covForm (B p) (fun y => Θ p y w) x i, fderiv ℝ (fun q => B q x) p v j⟫
  have hd : DifferentiableAt ℝ (fun q => Θ q x) p :=
    ((contDiffOn_clm_apply.2 fun v => (hΘ v).contDiffOn x).contDiffAt
      (hU.mem_nhds hp)).differentiableAt (by simp)
  have e (v w : P) : fderiv ℝ (fun q => Θ q x w) p v = fderiv ℝ (fun q => Θ q x) p v w :=
    congrArg (· v) (hasFDerivAt_apply_const hd w).fderiv
  have h (i j : Fin n) : β x i j * (⟪localCurvature (fun q => Θ q x) univ p v w,
      F.curvature (B p) i j x⟫ - 2 * ⟪F.mixedCurvature B Θ p v x i, F.mixedCurvature B Θ p w x j⟫) =
      β x i j * (⟪fderiv ℝ (fun q => Θ q x w) p v, F.curvature (B p) i j x⟫ +
        ⟪Θ p x w, F.covExtDeriv (B p) (fun y => fderiv ℝ (fun q => B q y) p v) i j x⟫) -
      β x i j * (⟪fderiv ℝ (fun q => Θ q x v) p w, F.curvature (B p) i j x⟫ +
        ⟪Θ p x v, F.covExtDeriv (B p) (fun y => fderiv ℝ (fun q => B q y) p w) i j x⟫) -
      2 * (β x i j * ⟪fderiv ℝ (fun q => B q x) p v i, fderiv ℝ (fun q => B q x) p w j⟫) -
      β x i j * (⟪Θ p x w, F.covExtDeriv (B p) (fun y => fderiv ℝ (fun q => B q y) p v) i j x⟫ +
        2 * ⟪F.covForm (B p) (fun y => Θ p y w) x i, fderiv ℝ (fun q => B q x) p v j⟫) +
      β x i j * (⟪Θ p x v, F.covExtDeriv (B p) (fun y => fderiv ℝ (fun q => B q y) p w) i j x⟫ +
        2 * ⟪F.covForm (B p) (fun y => Θ p y v) x i, fderiv ℝ (fun q => B q x) p w j⟫) -
      β x i j * (⟪Θ p x v, F.covExtDeriv (B p) (F.covForm (B p) fun y => Θ p y w) i j x⟫ +
        2 * ⟪F.covForm (B p) (fun y => Θ p y v) x i, F.covForm (B p) (fun y => Θ p y w) x j⟫) +
      2 * (β x i j * ⟪F.covForm (B p) (fun y => Θ p y w) x j, fderiv ℝ (fun q => B q x) p v i⟫ +
        β x i j * ⟪F.covForm (B p) (fun y => Θ p y w) x i, fderiv ℝ (fun q => B q x) p v j⟫) := by
    rw [covExtDeriv_covForm (hA.isDiffAt x) ((hθ w).isSmoothAt x), mixedCurvature, mixedCurvature,
      localCurvature]
    simp only [fderivWithin_univ, e, PiLp.sub_apply, inner_sub_left, inner_sub_right,
      inner_add_left, Ring.lie_def]
    have h1 := inner_lie_left (Θ p x w) (Θ p x v) (F.curvature (B p) i j x)
    have h2 := real_inner_comm (fderiv ℝ (fun q => B q x) p v i)
      (F.covForm (B p) (fun y => Θ p y w) x j)
    simp only [Ring.lie_def, inner_sub_left, inner_sub_right] at h1
    linear_combination -β x i j * h1 - 2 * β x i j * h2
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs]
  ring

end FurtherProofs.InstantonKnot.QuaternionBundle
