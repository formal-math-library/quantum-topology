/-
Coefficients in a smooth family of independent functions.
-/
import Canon.Lemmas.FurtherTheory.Faithful.FlatSections.Generators

/-!
# Coefficients in a smooth frame

The coefficients of a function in a frame that depends smoothly on a parameter are combinations of
the values of the function at finitely many points, with coefficients that are smooth functions of
the parameter.

## Main result

* `LaszloRoute.exists_coefficients`
-/

open Set
open scoped ContDiff

namespace LaszloRoute

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ} {U : Set E} {t₀ : E}

/-- **The coefficients in a smooth frame** are smooth combinations of the values at finitely many
points. -/
theorem exists_coefficients {X : Type*} {F : Fin d → E → X → ℂ} (hU : IsOpen U) (ht₀ : t₀ ∈ U)
    (hF : ∀ i x, ContDiffOn ℝ ∞ (fun t => F i t x) U) (hi : LinearIndependent ℂ fun i => F i t₀) :
    ∃ (O : Set E) (x : Fin d → X) (m : Fin d → Fin d → E → ℂ), IsOpen O ∧ t₀ ∈ O ∧ O ⊆ U ∧
      (∀ i j, ContDiffOn ℝ ∞ (m i j) O) ∧ ∀ t ∈ O, ∀ s ∈ Submodule.span ℂ (range fun i => F i t),
        s = ∑ i, (∑ j, m i j t * s (x j)) • F i t := by
  obtain ⟨x, hx⟩ := FurtherTheory.Faithful.exists_isUnit_values hi
  let A (t : E) : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => F i t (x j)
  have hdet : ContDiffOn ℝ ∞ (fun t => (A t).det) U := by
    simp only [Matrix.det_apply']
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => hF _ _)
  have hadj : ∀ i j, ContDiffOn ℝ ∞ (fun t => (A t).adjugate i j) U := fun i j => by
    simp only [Matrix.adjugate_apply, Matrix.det_apply', Matrix.updateRow_apply]
    refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun l _ => ?_)
    split_ifs
    · exact contDiffOn_const
    · exact hF _ _
  refine ⟨U ∩ (fun t => (A t).det) ⁻¹' {0}ᶜ, x, fun i j t => ((A t).det)⁻¹ * (A t).adjugate j i,
    hdet.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton,
    ⟨ht₀, (Matrix.isUnit_iff_isUnit_det _ |>.1 hx).ne_zero⟩, inter_subset_left,
    fun i j => ((hdet.mono inter_subset_left).inv fun t ht => ht.2).mul
      ((hadj j i).mono inter_subset_left), fun t ht s hs => ?_⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hs
  refine Finset.sum_congr rfl fun i _ => congrArg (· • F i t) ?_
  have h1 : (fun j => (∑ i, c i • F i t) (x j)) = Matrix.vecMul c (A t) := by
    funext j
    simp [Matrix.vecMul, dotProduct, A]
  have h2 : Matrix.vecMul (fun j => (∑ i, c i • F i t) (x j)) (A t)⁻¹ = c := by
    rw [h1, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 ht.2),
      Matrix.vecMul_one]
  rw [← congrFun h2 i]
  simp only [Matrix.vecMul, dotProduct, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The coefficients in a smooth frame of linear forms. -/
theorem exists_coefficients_dual {V : Type*} [AddCommGroup V] [Module ℂ V]
    {F : Fin d → E → Module.Dual ℂ V} (hU : IsOpen U) (ht₀ : t₀ ∈ U)
    (hF : ∀ i v, ContDiffOn ℝ ∞ (fun t => F i t v) U) (hi : LinearIndependent ℂ fun i => F i t₀) :
    ∃ (O : Set E) (x : Fin d → V) (m : Fin d → Fin d → E → ℂ), IsOpen O ∧ t₀ ∈ O ∧ O ⊆ U ∧
      (∀ i j, ContDiffOn ℝ ∞ (m i j) O) ∧ ∀ t ∈ O, ∀ φ ∈ Submodule.span ℂ (range fun i => F i t),
        φ = ∑ i, (∑ j, m i j t * φ (x j)) • F i t := by
  have hi' : LinearIndependent ℂ fun i => (F i t₀ : V → ℂ) :=
    hi.map' (LinearMap.ltoFun ℂ V ℂ ℂ) (LinearMap.ker_eq_bot.2 DFunLike.coe_injective)
  obtain ⟨O, x, m, hO, hxO, hOU, hm, h⟩ :=
    exists_coefficients (F := fun i t => (F i t : V → ℂ)) hU ht₀ hF hi'
  refine ⟨O, x, m, hO, hxO, hOU, hm, fun t ht φ hφ => LinearMap.ext fun v => ?_⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hφ
  have h1 := h t ht _ ((Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨c, rfl⟩)
  simpa using congrFun h1 v

end LaszloRoute
