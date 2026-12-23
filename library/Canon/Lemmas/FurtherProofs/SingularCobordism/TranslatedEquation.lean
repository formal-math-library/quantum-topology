/-
The derivative of the equations over a family of cobordisms with translated pieces.
-/
import Canon.Lemmas.FurtherProofs.SingularCobordism.FamilyEquation

/-!
# The equations over translated pieces

The pieces of a cobordism are translated against each other in the time, and the connection is
carried along.  Where the metrics are carried along, too, the equations change by the derivatives of
the displacement and by the derivative of the perturbation.

## Main result

* `FurtherProofs.SingularCobordism.fderiv_familyEquation`
-/

open Set Filter Topology SingularInstanton TranslationFamily
open scoped Quaternion ContDiff

noncomputable section

namespace FurtherProofs.SingularCobordism

variable {n : ℕ} {K : Finset (Fin n)} {χ : Fin n → ℍ[ℝ] → ℝ} {G : (Fin n → ℝ) → Gram4}
  {P : (Fin n → ℝ) → ℝ → Form → Form} {τ : parameterSpace K} {A : PairPath} {t : ℝ} {x : ℍ[ℝ]}

/-- The derivative of the displacement along the frame of the sphere. -/
theorem frameDeriv_displacement (hχ : ∀ i, SmoothOn (χ i) (Metric.sphere 0 1)) (hx : ‖x‖ = 1)
    (l : Fin 3) (v : Fin n → ℝ) :
    frameDeriv l (displacement χ v) x = ∑ i, v i * frameDeriv l (χ i) x := by
  have h1 (i : Fin n) : HasFDerivAt (fun y : ℍ[ℝ] => χ i (‖y‖⁻¹ • y)) _ x :=
    (((hχ i).contDiffAt_radial isOpen_univ (univ_inter _).symm
      (mem_sphere_zero_iff_norm.2 hx)).differentiableAt (by simp)).hasFDerivAt
  have h2 (f : ℍ[ℝ] → ℝ) :
      frameDeriv l f x = frameDeriv l (fun y : ℍ[ℝ] => f (‖y‖⁻¹ • y)) x :=
    frameDeriv_congr_sphere l (fun y hy => by simp [hy]) hx
  have h3 := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (h1 i).const_mul (v i)
  rw [h2]
  refine (frameDeriv_eq_of_hasFDerivAt l h3).trans ?_
  simp only [h2 (χ _), frameDeriv_eq_of_hasFDerivAt l (h1 _)]
  simp

/-- The Hodge star is linear in the two parts of a two-form. -/
private theorem starElectric_add (g : Matrix (Fin 4) (Fin 4) ℝ) (E β β' : Fin 3 → ℍ[ℝ]) (k : Fin 3) :
    starElectric g E (fun l => β l + β' l) k = starElectric g E β k + starElectric g 0 β' k := by
  simp only [starElectric, smul_add, Finset.sum_add_distrib, Pi.zero_apply, smul_zero, zero_add,
    add_assoc]

/-- **The derivative of the equations** over a family of translated pieces. -/
theorem fderiv_familyEquation (hχ : ∀ i, SmoothOn (χ i) (Metric.sphere 0 1)) (hx : ‖x‖ = 1)
    (hG : ∀ᶠ v : parameterSpace K in 𝓝 0, G (τ + v) (t + displacement χ v x) x = G τ t x)
    {k : Fin 3} (hP : DifferentiableAt ℝ (fun v : parameterSpace K =>
      P (τ + v : parameterSpace K) (t + displacement χ v x)
        (slide (displacement χ v) A (t + displacement χ v x)).2 k x) 0) :
    DifferentiableAt ℝ (familyEquation K G P χ τ A t k x) 0 ∧
    ∀ v : parameterSpace K, fderiv ℝ (familyEquation K G P χ τ A t k x) 0 v =
      starElectric (G τ t x) 0 (fun l => frameDeriv (l + 2) (displacement χ v) x •
        curvatureElectric A t (l + 1) x - frameDeriv (l + 1) (displacement χ v) x •
          curvatureElectric A t (l + 2) x) k +
      fderiv ℝ (fun v : parameterSpace K => P (τ + v : parameterSpace K) (t + displacement χ v x)
        (slide (displacement χ v) A (t + displacement χ v x)).2 k x) 0 v := by
  let D (l : Fin 3) : parameterSpace K →L[ℝ] ℝ := ∑ i, frameDeriv l (χ i) x •
    (ContinuousLinearMap.proj (R := ℝ) i).comp (parameterSpace K).subtypeL
  have hD (l : Fin 3) (v : parameterSpace K) : D l v = frameDeriv l (displacement χ v) x := by
    rw [frameDeriv_displacement hχ hx]
    simp [D, mul_comm]
  set E : Fin 3 → ℍ[ℝ] := fun l => curvatureElectric A t l x
  set g := G τ t x
  let L : parameterSpace K →L[ℝ] ℍ[ℝ] := √g.det • ∑ l : Fin 3,
    (g⁻¹ (k + 1).succ (l + 1).succ * g⁻¹ (k + 2).succ (l + 2).succ -
      g⁻¹ (k + 1).succ (l + 2).succ * g⁻¹ (k + 2).succ (l + 1).succ) •
        ((D (l + 2)).smulRight (E (l + 1)) - (D (l + 1)).smulRight (E (l + 2)))
  have hL (v : parameterSpace K) : L v = starElectric g 0 (fun l =>
      frameDeriv (l + 2) (displacement χ v) x • E (l + 1) -
        frameDeriv (l + 1) (displacement χ v) x • E (l + 2)) k := by
    simp [L, starElectric, hD]
  have h1 : familyEquation K G P χ τ A t k x =ᶠ[𝓝 0] fun v =>
      selfDualPart (G τ) (curvatureElectric A) (fun r => curvatureForm (A r).2) t k x + L v +
        P (τ + v : parameterSpace K) (t + displacement χ v x)
          (slide (displacement χ v) A (t + displacement χ v x)).2 k x := by
    filter_upwards [hG] with v hv
    refine congrArg (· + _) ?_
    rw [hL, selfDualPart, selfDualPart, add_assoc, ← starElectric_add, pullback, hv]
    exact congrArg _ (starElectric_shear g (fun l => frameDeriv l (displacement χ v) x) E _ k)
  have h2 := ((L.hasFDerivAt (x := (0 : parameterSpace K))).const_add (selfDualPart (G τ)
    (curvatureElectric A) (fun r => curvatureForm (A r).2) t k x)).fun_add hP.hasFDerivAt
  have h3 := h2.congr_of_eventuallyEq h1
  refine ⟨h3.differentiableAt, fun v => ?_⟩
  rw [h3.fderiv, ← hL]
  rfl

end FurtherProofs.SingularCobordism
