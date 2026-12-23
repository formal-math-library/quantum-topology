/-
The Reeb field of a contact form on a closed three-manifold is smooth.
-/
import Canon.Lemmas.ContactOpenBook.Existence
import Canon.Lemmas.GaugeAnalysis.ContactExistence.Perturbation
import Canon.Lemmas.Manifold.DifferentialForm.ApplyFields
import Canon.Lemmas.Manifold3.ReebVector
import Canon.Lemmas.FurtherProofs.LightFloer.Manifold3.SeifertIsotopy.Thin.GeneralPosition.Family
import Canon.Lemmas.ContactOpenBook.LinearForms
import Canon.Lemmas.ContactOpenBook.Existence.Core
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Geometry.Manifold.Sheaf.Basic

/-!
# Smooth Reeb fields

The Reeb field of a contact form on a closed three-manifold is smooth.

## Main results

* `FurtherProofs.ContactClass.plucker`: the Plücker relation between the values of a two-form on
  four vectors of a three-dimensional space.
* `FurtherProofs.ContactClass.exists_reebField`: the Reeb field of a contact form on a closed
  three-manifold is smooth.
-/

open Module GaugeAnalysis.ContactExistence ContactOpenBook
open scoped Manifold ContDiff

namespace FurtherProofs.ContactClass

/-- The Plücker relation between the values of a two-form on four vectors of a three-dimensional
space. -/
theorem plucker {V : Type*} [AddCommGroup V] [Module ℝ V] {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hB : ∀ u v, B v u = -B u v) (b : Basis (Fin 3) ℝ V) (p q r v : V) :
    B p q * B r v - B p r * B q v + B p v * B q r = 0 := by
  have h0 : ∀ u, B u u = 0 := fun u => by linarith [hB u u]
  have e : ∀ u, ∃ x y z : ℝ, u = x • b 0 + y • b 1 + z • b 2 := fun u =>
    ⟨b.repr u 0, b.repr u 1, b.repr u 2, by
      rw [← Fin.sum_univ_three fun i => b.repr u i • b i, b.sum_repr]⟩
  obtain ⟨p₀, p₁, p₂, rfl⟩ := e p
  obtain ⟨q₀, q₁, q₂, rfl⟩ := e q
  obtain ⟨r₀, r₁, r₂, rfl⟩ := e r
  obtain ⟨v₀, v₁, v₂, rfl⟩ := e v
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h0,
    hB (b 0) (b 1), hB (b 0) (b 2), hB (b 1) (b 2)]
  ring

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **The Reeb field of a contact form on a closed three-manifold is smooth.** -/
theorem exists_reebField (hα : Manifold3.IsContactForm o α) :
    ∃ X : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ x, α x ![X x] = 1) ∧ ∀ x v, Manifold.extDeriv (𝓡 3) α x ![X x, v] = 0 := by
  have hone : ∀ (x : M) (v : TangentSpace (𝓡 3) x), (fun _ : Fin 1 => v) = ![v] := fun x v => by
    funext k
    fin_cases k
    rfl
  have hX := fun x => (Manifold3.Reeb.existsUnique_isReebVector hα x).choose_spec.1
  refine ⟨Manifold3.Reeb.field hα, ?_, fun x => hone x _ ▸ (hX x).1, fun x => (hX x).2⟩
  obtain ⟨ι, _, Z, hZ, hspan⟩ := Manifold3.SeifertIsotopy.Thin.exists_spanning_fields' (M := M)
  intro x₀
  obtain ⟨b, hb⟩ := exists_positive_basis o x₀
  choose w hw using hspan x₀
  let P : Fin 3 → (x : M) → TangentSpace (𝓡 3) x := fun k x => ∑ i, w (frame b k) i • Z i x
  have hP : ∀ k, ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, P k x⟩ : TangentBundle (𝓡 3) M) := fun k =>
    ContMDiff.sum_section fun i _ => contMDiff_const.smul_section (hZ i)
  have hd := hα.1.extDeriv
  have hA := fun k => hα.1.contMDiff_apply_vectorField (hP k)
  have hB := fun j k => hd.contMDiff_apply_vectorFields (hP j) (hP k)
  let vol : M → ℝ := fun x =>
    α x ![P 0 x] * Manifold.extDeriv (𝓡 3) α x ![P 1 x, P 2 x] -
      α x ![P 1 x] * Manifold.extDeriv (𝓡 3) α x ![P 0 x, P 2 x] +
        α x ![P 2 x] * Manifold.extDeriv (𝓡 3) α x ![P 0 x, P 1 x]
  have hvol : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ vol :=
    (((hA 0).mul (hB 1 2)).sub ((hA 1).mul (hB 0 2))).add ((hA 2).mul (hB 0 1))
  have h0 : vol x₀ ≠ 0 := by
    have h := hα.2 x₀ b hb
    rw [show (fun i => b (finCongr finrank_euclideanSpace_fin.symm i)) =
      ![P 0 x₀, P 1 x₀, P 2 x₀] by funext i; fin_cases i <;> exact (hw _).symm,
      Manifold.wedgeOne_apply_two] at h
    exact h.ne'
  have hs : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, (vol x)⁻¹ •
      (Manifold.extDeriv (𝓡 3) α x ![P 1 x, P 2 x] • P 0 x -
        Manifold.extDeriv (𝓡 3) α x ![P 0 x, P 2 x] • P 1 x +
          Manifold.extDeriv (𝓡 3) α x ![P 0 x, P 1 x] • P 2 x)⟩ : TangentBundle (𝓡 3) M)) x₀ :=
    ((hvol x₀).inv₀ h0).smul_section (((((hB 1 2).smul_section (hP 0)).sub_section
      ((hB 0 2).smul_section (hP 1))).add_section ((hB 0 1).smul_section (hP 2))) x₀)
  refine hs.congr_of_eventuallyEq ?_
  filter_upwards [hvol.continuous.continuousAt.eventually_ne h0] with x hx
  obtain ⟨A, B, hAx, hBx, hBs⟩ :=
    exists_linear_bilinear (α x) (Manifold.extDeriv (𝓡 3) α x)
  have hv : vol x = A (P 0 x) * B (P 1 x) (P 2 x) - A (P 1 x) * B (P 0 x) (P 2 x) +
      A (P 2 x) * B (P 0 x) (P 1 x) := by simp only [vol, hAx, hBx]
  refine congrArg (fun v => (⟨x, v⟩ : TangentBundle (𝓡 3) M))
    (Manifold3.Reeb.eq_field hα ⟨?_, fun v => ?_⟩).symm
  · rw [hone, hAx]
    simp only [map_smul, map_add, map_sub, smul_eq_mul, hBx]
    rw [inv_mul_eq_one₀ hx, hv]
    ring
  · rw [hBx]
    simp only [map_smul, map_add, map_sub, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.sub_apply, smul_eq_mul, hBx]
    rw [mul_eq_zero]
    refine Or.inr ?_
    linarith [plucker hBs (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (P 0 x) (P 1 x) (P 2 x) v]

end FurtherProofs.ContactClass
