/-
The four-form of a connection on a vector space, and its change under a change of the connection.
-/
import Canon.Lemmas.Manifold.Pontryagin.ChernSimons
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Bivector

/-!
# The four-form of a connection

A one-form `θ` on a vector space with values in the quaternions is a connection with the curvature
`F = dθ + θ ∧ θ`.  The four-form `⟪F ∧ F⟫ / 2` changes by an exact form if `θ` is changed.

## Main definitions

* `FurtherProofs.InstantonKnot.pointForm`: the four-form.
* `FurtherProofs.InstantonKnot.pointTransgression`: the three-form for two connections.

## Main result

* `FurtherProofs.InstantonKnot.sum_fderiv_pointTransgression`: the exterior derivative of the
  three-form is the difference of the two four-forms.
-/

open scoped ContDiff Quaternion RealInnerProductSpace
open Set Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The four-form of the connection `θ`. -/
def pointForm (θ : P → P →L[ℝ] ℍ[ℝ]) (p s t u v : P) : ℝ :=
  ⟪localCurvature θ univ p s t, localCurvature θ univ p u v⟫ -
    ⟪localCurvature θ univ p s u, localCurvature θ univ p t v⟫ +
      ⟪localCurvature θ univ p s v, localCurvature θ univ p t u⟫

/-- The product of a one-form with the curvature of `θ`. -/
def curvatureProduct (θ a : P → P →L[ℝ] ℍ[ℝ]) (p s t u : P) : ℝ :=
  ⟪a p s, localCurvature θ univ p t u⟫ - ⟪a p t, localCurvature θ univ p s u⟫ +
    ⟪a p u, localCurvature θ univ p s t⟫

/-- The three-form for the connections `θ` and `θ'`: by Simpson's rule it is the integral over the
segment between them of the product of their difference with the curvature. -/
def pointTransgression (θ θ' : P → P →L[ℝ] ℍ[ℝ]) (p s t u : P) : ℝ :=
  (1 / 6) * (curvatureProduct θ (θ' - θ) p s t u +
    4 * curvatureProduct ((1 / 2 : ℝ) • (θ + θ')) (θ' - θ) p s t u +
      curvatureProduct θ' (θ' - θ) p s t u)

variable {θ θ' a : P → P →L[ℝ] ℍ[ℝ]} {p : P}

/-- The covariant derivative of the one-form `a` along `s`, antisymmetrised. -/
def parameterExtDeriv (θ a : P → P →L[ℝ] ℍ[ℝ]) (p s t : P) : ℍ[ℝ] :=
  fderiv ℝ a p s t - fderiv ℝ a p t s + ⁅θ p s, a p t⁆ - ⁅θ p t, a p s⁆

private theorem hasFDerivAt_localCurvature (hθ : ContDiffAt ℝ 2 θ p) (t u : P) :
    ∃ L : P →L[ℝ] ℍ[ℝ], HasFDerivAt (fun q => localCurvature θ univ q t u) L p ∧ ∀ s, L s =
      fderiv ℝ (fderiv ℝ θ) p s t u - fderiv ℝ (fderiv ℝ θ) p s u t +
        (fderiv ℝ θ p s t * θ p u + θ p t * fderiv ℝ θ p s u -
          (fderiv ℝ θ p s u * θ p t + θ p u * fderiv ℝ θ p s t)) := by
  have h1 : DifferentiableAt ℝ θ p := hθ.differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fderiv ℝ θ) p :=
    (hθ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h3 (t u : P) : HasFDerivAt (fun q => fderiv ℝ θ q t u)
      (((fderiv ℝ (fderiv ℝ θ) p).flip t).flip u) p := by
    have h := (h2.hasFDerivAt.clm_apply (hasFDerivAt_const t p)).clm_apply (hasFDerivAt_const u p)
    simpa using h
  have h4 (t u : P) := (hasFDerivAt_apply_const h1 t).mul' (hasFDerivAt_apply_const h1 u)
  exact ⟨_, (((h3 t u).sub (h3 u t)).add ((h4 t u).sub (h4 u t))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q => by simp [localCurvature]), fun s => by simp [add_comm]⟩

theorem differentiableAt_localCurvature (hθ : ContDiffAt ℝ 2 θ p) (t u : P) :
    DifferentiableAt ℝ (fun q => localCurvature θ univ q t u) p :=
  (hasFDerivAt_localCurvature hθ t u).choose_spec.1.differentiableAt

/-- The derivative of the curvature. -/
theorem fderiv_localCurvature (hθ : ContDiffAt ℝ 2 θ p) (s t u : P) :
    fderiv ℝ (fun q => localCurvature θ univ q t u) p s =
      fderiv ℝ (fderiv ℝ θ) p s t u - fderiv ℝ (fderiv ℝ θ) p s u t +
        (fderiv ℝ θ p s t * θ p u + θ p t * fderiv ℝ θ p s u -
          (fderiv ℝ θ p s u * θ p t + θ p u * fderiv ℝ θ p s t)) := by
  obtain ⟨L, hL, h⟩ := hasFDerivAt_localCurvature hθ t u
  rw [hL.fderiv, h]

/-- **The identity of Bianchi.** -/
theorem fderiv_localCurvature_add (hθ : ContDiffAt ℝ 2 θ p) (s t u : P) :
    (fderiv ℝ (fun q => localCurvature θ univ q t u) p s + ⁅θ p s, localCurvature θ univ p t u⁆) -
      (fderiv ℝ (fun q => localCurvature θ univ q s u) p t + ⁅θ p t, localCurvature θ univ p s u⁆) +
      (fderiv ℝ (fun q => localCurvature θ univ q s t) p u + ⁅θ p u, localCurvature θ univ p s t⁆) =
      0 := by
  have h := hθ.isSymmSndFDerivAt (by simp)
  rw [fderiv_localCurvature hθ, fderiv_localCurvature hθ, fderiv_localCurvature hθ, h.eq t s,
    h.eq u s, h.eq u t]
  simp only [localCurvature, fderivWithin_univ, Ring.lie_def]
  noncomm_ring

/-- **The exterior derivative of the product of a one-form with the curvature.** -/
theorem sum_fderiv_curvatureProduct (hθ : ContDiffAt ℝ 2 θ p) (ha : DifferentiableAt ℝ a p)
    (s t u v : P) :
    fderiv ℝ (fun q => curvatureProduct θ a q t u v) p s -
        fderiv ℝ (fun q => curvatureProduct θ a q s u v) p t +
        fderiv ℝ (fun q => curvatureProduct θ a q s t v) p u -
        fderiv ℝ (fun q => curvatureProduct θ a q s t u) p v =
      ⟪parameterExtDeriv θ a p s t, localCurvature θ univ p u v⟫ -
        ⟪parameterExtDeriv θ a p s u, localCurvature θ univ p t v⟫ +
        ⟪parameterExtDeriv θ a p s v, localCurvature θ univ p t u⟫ +
        ⟪localCurvature θ univ p s v, parameterExtDeriv θ a p t u⟫ -
        ⟪localCurvature θ univ p s u, parameterExtDeriv θ a p t v⟫ +
        ⟪localCurvature θ univ p s t, parameterExtDeriv θ a p u v⟫ := by
  rw [real_inner_comm (parameterExtDeriv θ a p t u), real_inner_comm (parameterExtDeriv θ a p t v),
    real_inner_comm (parameterExtDeriv θ a p u v)]
  have h1 (s t u v : P) : fderiv ℝ (fun q => curvatureProduct θ a q t u v) p s =
      (⟪a p t, fderiv ℝ (fun q => localCurvature θ univ q u v) p s⟫ +
        ⟪fderiv ℝ a p s t, localCurvature θ univ p u v⟫) -
      (⟪a p u, fderiv ℝ (fun q => localCurvature θ univ q t v) p s⟫ +
        ⟪fderiv ℝ a p s u, localCurvature θ univ p t v⟫) +
      (⟪a p v, fderiv ℝ (fun q => localCurvature θ univ q t u) p s⟫ +
        ⟪fderiv ℝ a p s v, localCurvature θ univ p t u⟫) := by
    have h2 (t u v : P) := (hasFDerivAt_apply_const ha t).inner ℝ
      (differentiableAt_localCurvature hθ u v).hasFDerivAt
    exact congrArg (· s) (((h2 t u v).sub (h2 u t v)).add (h2 v t u)).fderiv
  have b1 := congrArg (fun x => ⟪a p s, x⟫) (fderiv_localCurvature_add hθ t u v)
  have b2 := congrArg (fun x => ⟪a p t, x⟫) (fderiv_localCurvature_add hθ s u v)
  have b3 := congrArg (fun x => ⟪a p u, x⟫) (fderiv_localCurvature_add hθ s t v)
  have b4 := congrArg (fun x => ⟪a p v, x⟫) (fderiv_localCurvature_add hθ s t u)
  simp only [inner_add_right, inner_sub_right, inner_zero_right] at b1 b2 b3 b4
  simp only [h1, parameterExtDeriv, inner_add_left, inner_sub_left, inner_lie_left]
  linear_combination -b1 + b2 - b3 + b4

theorem differentiableAt_curvatureProduct (hθ : ContDiffAt ℝ 2 θ p) (ha : DifferentiableAt ℝ a p)
    (t u v : P) : DifferentiableAt ℝ (fun q => curvatureProduct θ a q t u v) p := by
  have h (t u v : P) := (hasFDerivAt_apply_const ha t).differentiableAt.inner ℝ
    (differentiableAt_localCurvature hθ u v)
  exact ((h t u v).sub (h u t v)).add (h v t u)

/-- The curvature on a segment of connections. -/
theorem localCurvature_add_smul (hθ : DifferentiableAt ℝ θ p) (ha : DifferentiableAt ℝ a p) (r : ℝ)
    (s t : P) : localCurvature (θ + r • a) univ p s t =
      localCurvature θ univ p s t + r • parameterExtDeriv θ a p s t + r ^ 2 • ⁅a p s, a p t⁆ := by
  have h : fderiv ℝ (θ + r • a) p = fderiv ℝ θ p + r • fderiv ℝ a p := by
    rw [fderiv_add hθ (ha.const_smul r), fderiv_const_smul ha]
  simp only [localCurvature, fderivWithin_univ, h, parameterExtDeriv, Ring.lie_def, Pi.add_apply,
    Pi.smul_apply, add_apply, smul_apply, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add,
    smul_sub, smul_smul, pow_two]
  abel

/-- The covariant derivative on a segment of connections. -/
theorem parameterExtDeriv_add_smul (r : ℝ) (s t : P) : parameterExtDeriv (θ + r • a) a p s t =
    parameterExtDeriv θ a p s t + (2 * r) • ⁅a p s, a p t⁆ := by
  simp only [parameterExtDeriv, Ring.lie_def, Pi.add_apply, Pi.smul_apply, add_apply, smul_apply,
    add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  module

/-- **The change of the four-form is exact.** -/
theorem sum_fderiv_pointTransgression (hθ : ContDiffAt ℝ 2 θ p) (hθ' : ContDiffAt ℝ 2 θ' p)
    (s t u v : P) :
    fderiv ℝ (fun q => pointTransgression θ θ' q t u v) p s -
        fderiv ℝ (fun q => pointTransgression θ θ' q s u v) p t +
        fderiv ℝ (fun q => pointTransgression θ θ' q s t v) p u -
        fderiv ℝ (fun q => pointTransgression θ θ' q s t u) p v =
      pointForm θ' p s t u v - pointForm θ p s t u v := by
  obtain ⟨a, rfl⟩ : ∃ a, θ' = θ + a := ⟨θ' - θ, (add_sub_cancel _ _).symm⟩
  have e1 : (1 / 2 : ℝ) • (θ + (θ + a)) = θ + (1 / 2 : ℝ) • a := by module
  have e2 : θ + a = θ + (1 : ℝ) • a := by rw [one_smul]
  have ha' : ContDiffAt ℝ 2 a p := by simpa using hθ'.sub hθ
  have ha := ha'.differentiableAt (by simp)
  have hθ1 : ContDiffAt ℝ 2 (θ + (1 / 2 : ℝ) • a) p := hθ.add (ha'.const_smul (1 / 2 : ℝ))
  have hd (s t u v : P) : fderiv ℝ (fun q => pointTransgression θ (θ + a) q t u v) p s =
      (1 / 6) * (fderiv ℝ (fun q => curvatureProduct θ a q t u v) p s +
        4 * fderiv ℝ (fun q => curvatureProduct (θ + (1 / 2 : ℝ) • a) a q t u v) p s +
        fderiv ℝ (fun q => curvatureProduct (θ + a) a q t u v) p s) := by
    have h := ((((differentiableAt_curvatureProduct hθ ha t u v).hasFDerivAt.add
      ((differentiableAt_curvatureProduct hθ1 ha t u v).hasFDerivAt.const_mul 4)).add
        (differentiableAt_curvatureProduct hθ' ha t u v).hasFDerivAt).const_mul (1 / 6)).fderiv
    simp only [pointTransgression, add_sub_cancel_left, e1]
    exact congrArg (· s) h
  have h0 := sum_fderiv_curvatureProduct hθ ha s t u v
  have h1 := sum_fderiv_curvatureProduct hθ1 ha s t u v
  have h2 := sum_fderiv_curvatureProduct hθ' ha s t u v
  have hF := localCurvature_add_smul (hθ.differentiableAt (by simp)) ha
  rw [hd, hd, hd, hd]
  rw [e2] at h2 ⊢
  simp only [parameterExtDeriv_add_smul, hF, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right] at h1 h2
  simp only [pointForm, hF, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]
  linear_combination (1 / 6) * h0 + (4 / 6) * h1 + (1 / 6) * h2

end FurtherProofs.InstantonKnot
