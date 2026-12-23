/-
The formal adjoint of the deformation operator in a turned frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Forms
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TurnedDeformation
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.EndCoercive

/-!
# The formal adjoint in a turned frame

The formal adjoint of the deformation operator is determined by the deformation operator and by the
divergence, so it turns with the frame as they do.

## Main results

* `FurtherProofs.PropertyP.inner_deformationAdjointAt`: the formula of Green at a point.
* `FurtherProofs.PropertyP.deformationAdjointAt_formIn`: the formal adjoint in a turned frame.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Matrix
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section Turn

variable {R : Matrix (Fin 4) (Fin 4) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
include hR

/-- Rotations of forms preserve inner products. -/
theorem inner_formTurn (a b : FormSpace) : ⟪formTurn R a, formTurn R b⟫ = ⟪a, b⟫ :=
  (⟨(formTurn R).toLinearMap, norm_formTurn (Matrix.mem_specialOrthogonalGroup_iff.1 hR).1⟩ :
    FormSpace →ₗᵢ[ℝ] FormSpace).inner_map_map a b

/-- Rotations of values preserve inner products. -/
theorem inner_formTurn_valueTurn (a b : FormSpace) :
    ⟪formTurn (valueTurn R) a, formTurn (valueTurn R) b⟫ = ⟪a, b⟫ :=
  (⟨(formTurn (valueTurn R)).toLinearMap, norm_formTurn_valueTurn hR⟩ :
    FormSpace →ₗᵢ[ℝ] FormSpace).inner_map_map a b

/-- The pairing of the symbol in a turned frame. -/
theorem inner_deformationSymbol_formTurn (k : Fin 4) (a b : FormSpace) :
    ⟪deformationSymbol k (formTurn R a), formTurn (valueTurn R) b⟫ =
      ∑ l, R k l * ⟪deformationSymbol l a, b⟫ := by
  have h (l : Fin 4) : ⟪deformationSymbol l a, b⟫ =
      ∑ m, R m l * ⟪deformationSymbol m (formTurn R a), formTurn (valueTurn R) b⟫ := by
    rw [← inner_formTurn_valueTurn hR, formTurn_deformationSymbol hR, sum_inner]
    simp only [real_inner_smul_left]
  have h1 (m : Fin 4) : ∑ l, R k l * R m l = if k = m then 1 else 0 := by
    have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).1
      (Matrix.mem_specialOrthogonalGroup_iff.1 hR).1) k) m
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    exact h
  simp only [h, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, h1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]

end Turn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e f : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {hf : IsLocalFrameOn I E ∞ f univ} {A : Fin 4 → M → ℍ[ℝ]} {u w : M → FormSpace} {x : M}

/-- **The formula of Green** at a point: the two operators are adjoint up to a divergence. -/
theorem inner_deformationAdjointAt (hu : MDifferentiableAt I 𝓘(ℝ, FormSpace) u x)
    (hw : MDifferentiableAt I 𝓘(ℝ, FormSpace) w x) :
    ⟪u x, deformationAdjointAt he A w x⟫ = ⟪deformationAt he A u x, w x⟫ -
      ∑ l, (frameDeriv e l (fun y => ⟪deformationSymbol l (u y), w y⟫) x +
        frameDivergence he l x * ⟪deformationSymbol l (u x), w x⟫) := by
  have h1 (l : Fin 4) : frameDeriv e l (fun y => ⟪deformationSymbol l (u y), w y⟫) x =
      ⟪deformationSymbol l (frameDeriv e l u x), w x⟫ +
        ⟪deformationSymbol l (u x), frameDeriv e l w x⟫ :=
    frameDeriv_fun_bilin e l ((innerSL ℝ : FormSpace →L[ℝ] FormSpace →L[ℝ] ℝ) ∘L
      deformationSymbol l) hu hw
  simp only [h1, deformationAt, deformationAdjointAt, inner_add_left, inner_add_right, sum_inner,
    inner_sum, inner_neg_right, ContinuousLinearMap.adjoint_inner_right, sub_apply, inner_sub_right,
    FunLike.coe_sum, Finset.sum_apply, smul_apply, real_inner_smul_right, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]
  ring

/-- The deformation operator on a form is that on its components. -/
theorem deformationAt_eq (hu : MDifferentiableAt I 𝓘(ℝ, FormSpace) u x) :
    deformationAt he A u x = WithLp.toLp 2 fun i => deformation he A (components u) i x := by
  have h2 (k : Fin 4) : frameDeriv e k u x =
      WithLp.toLp 2 fun i => frameDeriv e k (components u i) x := by
    ext i : 1
    exact (frameDeriv_clm_apply e k (PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) i : FormSpace →L[ℝ] ℍ[ℝ])
      hu).symm
  rw [deformationAt, toLp_deformation]
  simp only [h2]
  rfl

omit [IsManifold I ∞ M] in
/-- Turned forms are smooth. -/
theorem contMDiffAt_turned {S : M → Matrix (Fin 4) (Fin 4) ℝ}
    (hS : ∀ i k, ContMDiffAt I 𝓘(ℝ) ∞ (fun y => S y i k) x)
    (hu : ContMDiffAt I 𝓘(ℝ, FormSpace) ∞ u x) :
    ContMDiffAt I 𝓘(ℝ, FormSpace) ∞ (fun y => formTurn (S y) (u y)) x := by
  have h1 : ∀ k, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => u y k) x := fun k =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) k).contDiff.contMDiff.contMDiffAt.comp x hu
  have h2 : ContMDiffAt I 𝓘(ℝ, Fin 4 → ℍ[ℝ]) ∞ (fun y i => ∑ k, S y i k • u y k) x :=
    contMDiffAt_pi_space.2 fun i => contMDiffAt_finsetSum fun k _ => (hS i k).smul (h1 k)
  exact (PiLp.continuousLinearEquiv 2 ℝ
    fun _ : Fin 4 => ℍ[ℝ]).symm.contDiff.contMDiff.contMDiffAt.comp x h2

omit [IsManifold I ∞ M] in
/-- The rotation of the values is smooth. -/
theorem contMDiffAt_valueTurn {S : M → Matrix (Fin 4) (Fin 4) ℝ}
    (hS : ∀ i k, ContMDiffAt I 𝓘(ℝ) ∞ (fun y => S y i k) x) (i k : Fin 4) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y => valueTurn (S y) i k) x := by
  have h (i j k l) : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => minor (S y i) (S y j) k l) x :=
    ((hS i k).mul (hS j l)).sub ((hS i l).mul (hS j k))
  refine Fin.cases contMDiffAt_const (fun i => ?_) i
  refine Fin.cases contMDiffAt_const (fun j => ?_) k
  exact (h 0 i.succ 0 j.succ).add (h 0 i.succ (j + 1).succ (j + 2).succ)

variable [CompleteSpace E]

/-- **The deformation operator in a turned frame.** -/
theorem deformationAt_formIn
    (hR : ∀ x, frameMatrix he f x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hu : ContMDiffAt I 𝓘(ℝ, FormSpace) ∞ u x) :
    deformationAt hf (formIn he f A) (fun y => formTurn (frameMatrix he f y) (u y)) x =
      formTurn (valueTurn (frameMatrix he f x)) (deformationAt he A u x) := by
  have h1 := contMDiffAt_turned (fun i k => contMDiff_frameMatrix he hf i k x) hu
  have h2 : (components fun y => formTurn (frameMatrix he f y) (u y)) =
      formIn he f (components u) := rfl
  have h3 : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (components u i) x := fun i =>
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i).contDiff.contMDiff.contMDiffAt.comp x
      hu).mdifferentiableAt (by simp)
  rw [deformationAt_eq (h1.mdifferentiableAt (by simp)),
    deformationAt_eq (hu.mdifferentiableAt (by simp)), h2, deformation_formIn hR h3]

/-- **The divergence of a field in a turned frame.** -/
theorem sum_frameDeriv_frameMatrix
    (hR : ∀ x, frameMatrix he f x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) {X : Fin 4 → M → ℝ}
    (hX : ∀ l, MDifferentiableAt I 𝓘(ℝ) (X l) x) :
    ∑ i, (frameDeriv f i (fun y => ∑ l, frameMatrix he f y i l * X l y) x +
        frameDivergence hf i x * ∑ l, frameMatrix he f x i l * X l x) =
      ∑ l, (frameDeriv e l (X l) x + frameDivergence he l x * X l x) := by
  let L : ℝ →L[ℝ] ℍ[ℝ] := (ContinuousLinearMap.id ℝ ℝ).smulRight 1
  have hS := fun i k => (contMDiff_frameMatrix he hf i k x).mdifferentiableAt (by simp)
  have h1 := covDivergence_formIn (he := he) (hf := hf) (A := 0) (a := fun l y => L (X l y))
    (x := x) (fun y => (Matrix.mem_specialOrthogonalGroup_iff.1 (hR y)).1) fun i =>
      L.differentiableAt.mdifferentiableAt.comp x (hX i)
  have h2 : formIn he f (0 : Fin 4 → M → ℍ[ℝ]) = 0 := by
    funext i y
    simp [formIn]
  have h3 : formIn he f (fun l y => L (X l y)) =
      fun i y => L (∑ l, frameMatrix he f y i l * X l y) := by
    funext i y
    simp only [formIn, map_sum, ← smul_eq_mul, map_smul]
  have h4 : ∀ (g : Fin 4 → (x : M) → TangentSpace I x) (i : Fin 4) (Y : M → ℝ),
      MDifferentiableAt I 𝓘(ℝ) Y x → frameDeriv g i (fun y => L (Y y)) x = L (frameDeriv g i Y x) :=
    fun g i Y hY => frameDeriv_clm_apply g i L hY
  have h5 : ∀ v : ℍ[ℝ], ⁅(0 : ℍ[ℝ]), v⁆ = 0 := fun v => by simp [Ring.lie_def]
  rw [h2, h3] at h1
  have h6 : ∀ i, MDifferentiableAt I 𝓘(ℝ) (fun y => ∑ l, frameMatrix he f y i l * X l y) x :=
    fun i => (congrArg (MDifferentiableAt I 𝓘(ℝ) · x) (funext fun y => by simp)).mp
      (MDifferentiableAt.sum (t := Finset.univ) fun l _ => (hS i l).mul (hX l))
  simp only [covDivergence, Pi.zero_apply, h5, add_zero, h4 _ _ _ (h6 _), h4 _ _ _ (hX _),
    ← map_smul, ← map_add, ← map_sum] at h1
  exact smul_left_injective ℝ (one_ne_zero (α := ℍ[ℝ])) h1

/-- **The formal adjoint in a turned frame.** -/
theorem deformationAdjointAt_formIn
    (hR : ∀ x, frameMatrix he f x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hw : ContMDiffAt I 𝓘(ℝ, FormSpace) ∞ w x) :
    deformationAdjointAt hf (formIn he f A)
        (fun y => formTurn (valueTurn (frameMatrix he f y)) (w y)) x =
      formTurn (frameMatrix he f x) (deformationAdjointAt he A w x) := by
  have hS := fun i k => contMDiff_frameMatrix he hf i k x
  have hw' := contMDiffAt_turned (contMDiffAt_valueTurn hS) hw
  have hs : Function.Surjective (formTurn (frameMatrix he f x)) :=
    LinearMap.surjective_of_injective (f := (formTurn (frameMatrix he f x)).toLinearMap)
      ((injective_iff_map_eq_zero (formTurn (frameMatrix he f x))).2 fun p hp => by
        rw [← inner_self_eq_zero (𝕜 := ℝ), ← inner_formTurn (hR x), hp, inner_zero_left])
  refine ext_inner_left ℝ fun p => ?_
  obtain ⟨p, rfl⟩ := hs p
  have hp : ContMDiffAt I 𝓘(ℝ, FormSpace) ∞ (fun _ => p) x := contMDiffAt_const
  have hp' := contMDiffAt_turned hS hp
  have h1 := inner_deformationAdjointAt (he := hf) (A := formIn he f A)
    (hp'.mdifferentiableAt (by simp)) (hw'.mdifferentiableAt (by simp))
  have h2 := inner_deformationAdjointAt (he := he) (A := A)
    (hp.mdifferentiableAt (by simp)) (hw.mdifferentiableAt (by simp))
  rw [inner_formTurn (hR x), h1, h2, deformationAt_formIn hR hp, inner_formTurn_valueTurn (hR x)]
  have h3 := sum_frameDeriv_frameMatrix (hf := hf) hR (X := fun l y => ⟪deformationSymbol l p, w y⟫)
    (x := x) fun l => ((innerSL ℝ (deformationSymbol l p)).contDiff.contMDiff.contMDiffAt.comp x
      hw).mdifferentiableAt (by simp)
  simp only [inner_deformationSymbol_formTurn (hR _), h3]

end FurtherProofs.PropertyP
