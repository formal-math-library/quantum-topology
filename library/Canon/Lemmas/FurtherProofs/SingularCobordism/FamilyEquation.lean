/-
The anti-self-duality equations over a family of cobordisms that are carried to each other by maps
that move every point of the sphere by its own time.
-/
import Canon.Lemmas.InstantonFloer.LeftInvariant
import Canon.Lemmas.FurtherProofs.SingularCobordism.Shear

/-!
# The equations over a family of translated metrics

The shear `(t, x) ↦ (t + h x, x)` of `ℝ × S³` pulls metrics back and pushes connections forward, and
the self-dual part of the curvature is the same on both sides.  So the equations of the cobordism at
a parameter `τ + v`, read on the cobordism at `τ`, are those of the connection that is carried along
with the pieces.

## Main results

* `starElectric_shear`: the Hodge star in the two frames.
* `selfDualPart_pullback`: the self-dual part of the curvature.
* `familyEquation_eq`: the equations over the family.
-/

open Set Filter Topology SingularInstanton TranslationFamily
open scoped Quaternion ContDiff

noncomputable section

namespace FurtherProofs.SingularCobordism

/-! ### The Hodge star -/

/-- The derivative of a shear: only the row of the time differs from the identity matrix. -/
theorem updateRow_eq_shear (a : Fin 3 → ℝ) :
    (1 : Matrix (Fin 4) (Fin 4) ℝ).updateRow 0 (Fin.cons 1 a) =
      !![1, a 0, a 1, a 2; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The derivative of a shear is inverse to that of the opposite one. -/
theorem shear_mul_shear (a b c : ℝ) :
    !![1, a, b, c; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] *
      !![1, -a, -b, -c; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- A shear preserves volumes. -/
theorem det_shear (a b c : ℝ) :
    (!![1, a, b, c; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℝ).det = 1 := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]

/-- **The Hodge star does not depend on the frame.**  The frame that a shear carries to the frame
`(∂/∂t, e₁, e₂, e₃)` has the pulled back Gram matrix, and a 2-form has other components in it. -/
theorem starElectric_shear (G : Matrix (Fin 4) (Fin 4) ℝ) (a : Fin 3 → ℝ) (E β : Fin 3 → ℍ[ℝ])
    (k : Fin 3) :
    starElectric (((1 : Matrix (Fin 4) (Fin 4) ℝ).updateRow 0 (Fin.cons 1 a)).transpose * G *
        (1 : Matrix (Fin 4) (Fin 4) ℝ).updateRow 0 (Fin.cons 1 a)) E β k =
      starElectric G E
        (fun l => β l + (a (l + 2) • E (l + 1) - a (l + 1) • E (l + 2))) k := by
  rw [updateRow_eq_shear]
  set T : Matrix (Fin 4) (Fin 4) ℝ := !![1, a 0, a 1, a 2; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  have h1 : T⁻¹ = !![1, -a 0, -a 1, -a 2; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] :=
    Matrix.inv_eq_right_inv (shear_mul_shear (a 0) (a 1) (a 2))
  have h2 : T.det = 1 := det_shear ..
  simp only [starElectric, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv, h1,
    Matrix.det_mul, Matrix.det_transpose, h2, one_mul, mul_one]
  congr 1
  set H := G⁻¹
  fin_cases k <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four] <;> module

/-- The curvature at a point of the sphere only depends on the connection on the sphere. -/
theorem curvature_congr_sphere {A A' : PairPath} {x : ℍ[ℝ]} (hx : ‖x‖ = 1)
    (h : ∀ t, ∀ y : ℍ[ℝ], ‖y‖ = 1 → (A t).1 y = (A' t).1 y ∧ ∀ k, (A t).2 k y = (A' t).2 k y)
    (t : ℝ) (k : Fin 3) : curvatureElectric A t k x = curvatureElectric A' t k x ∧
      curvatureForm (A t).2 k x = curvatureForm (A' t).2 k x := by
  constructor
  · simp only [curvatureElectric, SingularInstanton.covDeriv, fun s => (h s x hx).2 k,
      (h t x hx).1, frameDeriv_congr_sphere k (fun y hy => (h t y hy).1) hx]
  · simp only [curvatureForm, fun l => (h t x hx).2 l,
      fun l m => frameDeriv_congr_sphere l (fun y hy => (h t y hy).2 m) hx]

/-- **The self-dual part of the curvature** for the pulled back metric is that of the connection
that is pushed forward. -/
theorem selfDualPart_pullback {h : ℍ[ℝ] → ℝ} (hh : SmoothOn h (Metric.sphere 0 1)) (g : Gram4)
    {A : PairPath} {t : ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1)
    (hc : DifferentiableAt ℝ (fun q : ℝ × ℍ[ℝ] => (A q.1).1 (‖q.2‖⁻¹ • q.2)) (t, x))
    (hB : ∀ k, DifferentiableAt ℝ (fun q : ℝ × ℍ[ℝ] => (A q.1).2 k (‖q.2‖⁻¹ • q.2)) (t, x))
    (k : Fin 3) :
    selfDualPart (pullback h g) (curvatureElectric A) (fun r => curvatureForm (A r).2) t k x =
      selfDualPart g (curvatureElectric (slide h A)) (fun r => curvatureForm (slide h A r).2)
        (t + h x) k x := by
  set h' : ℍ[ℝ] → ℝ := fun y => h (‖y‖⁻¹ • y)
  have e (y : ℍ[ℝ]) (hy : ‖y‖ = 1) : h y = h' y := by simp [h', hy]
  have hs : ContDiffAt ℝ ∞ h' x := SmoothOn.contDiffAt_radial isOpen_univ (univ_inter _).symm hh
    (mem_sphere_zero_iff_norm.2 hx)
  have e' (l : Fin 3) (y : ℍ[ℝ]) (hy : ‖y‖ = 1) : frameDeriv l h y = frameDeriv l h' y :=
    frameDeriv_congr_sphere l e hy
  have hcurv := curvature_congr_sphere (A := slide h A) (A' := slide h' A) hx (fun s y hy => by
    simp [slide, e y hy, fun l => e' l y hy])
  have ht : t + h x - h' x = t := by rw [← e x hx, add_sub_cancel_right]
  rw [← ht] at hc hB
  have hE (l : Fin 3) :
      curvatureElectric (slide h A) (t + h x) l x = curvatureElectric A t l x := by
    rw [(hcurv _ l).1, curvatureElectric_slide hx hc hB (hs.differentiableAt (by simp)) l, ht]
  have hF (l : Fin 3) := (hcurv (t + h x) l).2.trans
    (curvatureForm_slide hx hc hB (hs.of_le (by exact ENat.LEInfty.out)) l)
  simp only [selfDualPart, hE, hF, ht, pullback, ← fun l => e' l x hx]
  rw [starElectric_shear (g (t + h x) x) fun l => frameDeriv l h x]

/-! ### Families -/

variable {N : ℕ} {I : Finset (Fin N)} {hI : I.Nonempty} {W : (Fin N → ℝ) → ℝ → Set ℍ[ℝ]}
  {G : (Fin N → ℝ) → Gram4} {P : (Fin N → ℝ) → ℝ → Form → Form} {A₀ : (Fin N → ℝ) → PairPath}
  {χ : Fin N → ℍ[ℝ] → ℝ} {τ : parameterSpace I} {M₁ M₀ β₁ β₀ : Form} {A : PairPath}

/-- The displacement by smooth functions is smooth. -/
theorem smoothOn_displacement (hχ : ∀ i, SmoothOn (χ i) (Metric.sphere 0 1)) (v : Fin N → ℝ) :
    SmoothOn (displacement χ v) (Metric.sphere 0 1) :=
  ContDiffOn.sum fun i _ => contDiffOn_const.mul (hχ i)

/-- **The equation over the family.**  The equation of the parameter `τ + v`, read on the cobordism
at `τ`, is that of the connection that is carried along to the cobordism at `τ + v`. -/
theorem familyEquation_eq (hχ : ∀ i, SmoothOn (χ i) (Metric.sphere 0 1)) (σ : Fin N → ℝ) {t : ℝ}
    {x : ℍ[ℝ]} (hx : ‖x‖ = 1)
    (hc : DifferentiableAt ℝ (fun q : ℝ × ℍ[ℝ] => (A q.1).1 (‖q.2‖⁻¹ • q.2)) (t, x))
    (hB : ∀ k, DifferentiableAt ℝ (fun q : ℝ × ℍ[ℝ] => (A q.1).2 k (‖q.2‖⁻¹ • q.2)) (t, x))
    (k : Fin 3) (v : parameterSpace I) :
    familyEquation I G P χ σ A t k x v =
      TranslationFamily.equation (G (σ + v))
        (fun r => P (σ + v) r (slide (displacement χ v) A r).2) (slide (displacement χ v) A)
        (t + displacement χ v x) k x :=
  congrArg (· + _) (selfDualPart_pullback (smoothOn_displacement hχ v) _ hx hc hB k)

end FurtherProofs.SingularCobordism
