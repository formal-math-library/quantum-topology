/-
An isotopy of contact structures of the three-sphere that moves the planes.
-/
import Canon.Lemmas.Manifold3.SphereBook
import Canon.Manifold3.Contact

/-!
# Turning the standard contact structure of the three-sphere

For the complex structures `cos θ · I + sin θ · J` of the quaternion plane the forms
`cos θ (y₀ dy₁ - y₁ dy₀ + y₂ dy₃ - y₃ dy₂) + sin θ (y₀ dy₂ - y₂ dy₀ + y₃ dy₁ - y₁ dy₃)` are
positive contact forms of the sphere.  They join two structures with different planes.

## Main results

* `FloerTheory.ContactIsotopy.isContactForm_turnedForm`: every form of the family is contact.
* `FloerTheory.ContactIsotopy.isContactIsotopic_sphereForm_quarterTurn`: the two ends are isotopic.
* `FloerTheory.ContactIsotopy.exists_ker_ne`: their planes differ.
-/

namespace FloerTheory.ContactIsotopy

open scoped Manifold ContDiff
open Set Module Manifold Manifold3 Manifold3.ContactSanity

/-- The form `c (y₀ dy₁ - y₁ dy₀ + y₂ dy₃ - y₃ dy₂) + s (y₀ dy₂ - y₂ dy₀ + y₃ dy₁ - y₁ dy₃)`,
linear in the point. -/
noncomputable def ambientTurned (c s : ℝ) : E4 →L[ℝ] (E4 [⋀^Fin 1]→L[ℝ] ℝ) :=
  c • ((EuclideanSpace.proj (0 : Fin 4) : E4 →L[ℝ] ℝ).smulRight (dy 1) -
      (EuclideanSpace.proj (1 : Fin 4) : E4 →L[ℝ] ℝ).smulRight (dy 0) +
      (EuclideanSpace.proj (2 : Fin 4) : E4 →L[ℝ] ℝ).smulRight (dy 3) -
      (EuclideanSpace.proj (3 : Fin 4) : E4 →L[ℝ] ℝ).smulRight (dy 2)) +
    s • ((EuclideanSpace.proj (0 : Fin 4) : E4 →L[ℝ] ℝ).smulRight (dy 2) -
      (EuclideanSpace.proj (2 : Fin 4) : E4 →L[ℝ] ℝ).smulRight (dy 0) +
      (EuclideanSpace.proj (3 : Fin 4) : E4 →L[ℝ] ℝ).smulRight (dy 1) -
      (EuclideanSpace.proj (1 : Fin 4) : E4 →L[ℝ] ℝ).smulRight (dy 3))

/-- The standard form of the sphere turned by the pair `(c, s)`. -/
noncomputable def turnedForm (c s : ℝ) : (x : S3) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ :=
  Manifold.pullback (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) fun y => ambientTurned c s y

theorem turnedForm_apply (c s : ℝ) (x : S3) (v : TangentSpace (𝓡 3) x)
    (w : Fin 1 → TangentSpace (𝓡 3) x) (hw : w 0 = v) :
    turnedForm c s x w =
      c * ((x : E4) 0 * img x v 1 - (x : E4) 1 * img x v 0 + (x : E4) 2 * img x v 3 -
          (x : E4) 3 * img x v 2) +
        s * ((x : E4) 0 * img x v 2 - (x : E4) 2 * img x v 0 + (x : E4) 3 * img x v 1 -
          (x : E4) 1 * img x v 3) := by
  subst hw
  rfl

theorem turnedForm_one_zero : turnedForm 1 0 = ContactSanity.sphereForm := by
  funext x
  ext w
  rw [turnedForm_apply 1 0 x (w 0) w rfl, sphereForm_apply x (w 0) w rfl]
  ring

theorem turnedForm_eq_combination (c s : ℝ) (x : S3) :
    turnedForm c s x = c • turnedForm 1 0 x + s • turnedForm 0 1 x := by
  ext w
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, turnedForm_apply c s x (w 0) w rfl, turnedForm_apply 1 0 x (w 0) w rfl,
    turnedForm_apply 0 1 x (w 0) w rfl]
  ring

theorem isSmoothForm_ambientTurned (c s : ℝ) :
    IsSmoothForm 𝓘(ℝ, E4) (M := E4) fun y => ambientTurned c s y :=
  (isSmoothForm_self_iff (V := ℝ) (k := 1) _).2 (ambientTurned c s).contDiff

theorem isSmoothForm_turnedForm (c s : ℝ) : IsSmoothForm (𝓡 3) (turnedForm c s) :=
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  (isSmoothForm_ambientTurned c s).pullback contMDiff_coe_sphere

theorem extDeriv_turnedForm (c s : ℝ) (x : S3) (u v : TangentSpace (𝓡 3) x) :
    Manifold.extDeriv (𝓡 3) (turnedForm c s) x ![u, v] =
      2 * c * (img x u 0 * img x v 1 - img x u 1 * img x v 0 + img x u 2 * img x v 3 -
          img x u 3 * img x v 2) +
        2 * s * (img x u 0 * img x v 2 - img x u 2 * img x v 0 + img x u 3 * img x v 1 -
          img x u 1 * img x v 3) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have h : ∀ a b : E4, _root_.extDeriv (fun y => ambientTurned c s y) (x : E4) ![a, b] =
      2 * c * (a 0 * b 1 - a 1 * b 0 + a 2 * b 3 - a 3 * b 2) +
        2 * s * (a 0 * b 2 - a 2 * b 0 + a 3 * b 1 - a 1 * b 3) := by
    intro a b
    rw [← extDerivWithin_univ, Manifold.extDerivWithin_apply_pair, fderivWithin_univ,
      (ambientTurned c s).fderiv]
    simp [ambientTurned, dy]
    ring
  rw [turnedForm, extDeriv_pullback (isSmoothForm_ambientTurned c s) contMDiff_coe_sphere,
    Manifold.pullback_apply,
    extDeriv_self (E := E4) (V := ℝ) (k := 1) (fun y => ambientTurned c s y)]
  refine Eq.trans (congrArg (_root_.extDeriv (fun y => ambientTurned c s y) (x : E4)) ?_)
    (h (img x u) (img x v))
  funext i
  fin_cases i <;> rfl

/-- Every form of the family is a positive contact form. -/
theorem isContactForm_turnedForm {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    IsContactForm (Manifold.sphereOrientation 3) (turnedForm c s) := by
  refine ⟨isSmoothForm_turnedForm c s, fun x b hb => ?_⟩
  have hv : (fun i => b (finCongr finrank_euclideanSpace_fin.symm i)) =
      ![b (finCongr finrank_euclideanSpace_fin.symm 0),
        b (finCongr finrank_euclideanSpace_fin.symm 1),
        b (finCongr finrank_euclideanSpace_fin.symm 2)] := by
    funext i; fin_cases i <;> rfl
  rw [hv, wedgeOne_apply_two]
  simp only [ContinuousLinearMap.mul_apply']
  rw [extDeriv_turnedForm, extDeriv_turnedForm, extDeriv_turnedForm,
    turnedForm_apply c s x _ _ rfl, turnedForm_apply c s x _ _ rfl,
    turnedForm_apply c s x _ _ rfl]
  refine lt_of_lt_of_eq (mul_pos two_pos (frameDet_pos hb)) ?_
  refine (one_mul _).symm.trans ((congrArg (· * _) hcs.symm).trans ?_)
  rw [frameDet, Manifold3.det_basisFun_fin_four]
  simp only [Matrix.cons_val]
  ring

/-- The standard form and its quarter turn are isotopic. -/
theorem isContactIsotopic_sphereForm_quarterTurn :
    IsContactIsotopic (Manifold.sphereOrientation 3) ContactSanity.sphereForm (turnedForm 0 1) := by
  refine ⟨inferInstance, inferInstance,
    fun t => turnedForm (Real.cos (Real.pi / 2 * t)) (Real.sin (Real.pi / 2 * t)), fun x₀ => ?_,
    fun t => isContactForm_turnedForm (Real.cos_sq_add_sin_sq _), by simp [turnedForm_one_zero],
    by simp⟩
  have h1 := (isSmoothForm_turnedForm 1 0 x₀).comp contDiffOn_snd
    (s := (univ : Set ℝ) ×ˢ (extChartAt (𝓡 3) x₀).target) fun p hp => hp.2
  have h2 := (isSmoothForm_turnedForm 0 1 x₀).comp contDiffOn_snd
    (s := (univ : Set ℝ) ×ˢ (extChartAt (𝓡 3) x₀).target) fun p hp => hp.2
  have hc : ContDiff ℝ ∞ fun p : ℝ × E3 => Real.cos (Real.pi / 2 * p.1) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)
  have hs : ContDiff ℝ ∞ fun p : ℝ × E3 => Real.sin (Real.pi / 2 * p.1) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)
  refine ((hc.contDiffOn.smul h1).add (hs.contDiffOn.smul h2)).congr fun p _ => ?_
  ext w
  simp only [formInChartB, Function.comp_apply,
    turnedForm_eq_combination (Real.cos (Real.pi / 2 * p.1)), Pi.smul_apply']
  rfl

/-- The planes of the two isotopic structures differ: some vector lies in one and not in the
other, so neither form is a multiple of the other. -/
theorem exists_ker_ne :
    ∃ (x : S3) (v : TangentSpace (𝓡 3) x),
      turnedForm 0 1 x (fun _ => v) = 0 ∧ ContactSanity.sphereForm x (fun _ => v) ≠ 0 := by
  let x : S3 := ⟨EuclideanSpace.single 0 1, by simp⟩
  refine ⟨x, quatFrame x (EuclideanSpace.single 0 1), ?_⟩
  rw [turnedForm_apply 0 1 x _ _ rfl, sphereForm_apply x _ _ rfl,
    show img x (quatFrame x (EuclideanSpace.single 0 1)) =
        quatMul (x : E4) (EuclideanSpace.single 0 1) from mvfderiv_coe_quatFrame x _,
    quatMul_apply_zero, quatMul_apply_one, quatMul_apply_two, quatMul_apply_three]
  simp [x]

/-- Isotopy of contact structures moves planes: on the three-sphere two isotopic forms have
different kernels. -/
theorem exists_isContactIsotopic_ker_ne :
    ∃ α α' : (x : S3) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ,
      IsContactIsotopic (Manifold.sphereOrientation 3) α α' ∧
        ∃ x v, α' x (fun _ => v) = 0 ∧ α x (fun _ => v) ≠ 0 :=
  ⟨_, _, isContactIsotopic_sphereForm_quarterTurn, exists_ker_ne⟩

end FloerTheory.ContactIsotopy
