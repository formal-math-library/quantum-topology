/-
Real combinations of closed curves on a closed surface and their winding numbers.
-/
import Canon.Lemmas.Links2.AttachingCircles.ClassRank
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Real homology classes of closed curves on a surface

A combination of closed curves of a closed surface with real coefficients is null-homologous exactly
when no map of the surface to the circle turns along it.

## Main results

* `Supplements.SignOrdering.sum_tmul_curveClass_eq_iff`: two combinations are homologous exactly
  when every map of the surface to the circle turns equally often along both.
-/

open Module Function Set AlgebraicTopology StandardForms.Blanchfield Bruschlinsky
open scoped TensorProduct

noncomputable section

namespace Supplements.SignOrdering

variable {X : Type} [TopologicalSpace X] {g n : ℕ}

/-- A real combination of closed curves of a closed surface is null-homologous exactly when no map
of the surface to the circle turns along it. -/
theorem sum_tmul_curveClass_eq_zero_iff (hX : Surface.IsOfType X g 0 0) (c : Fin n → C(Circle, X))
    (w : Fin n → ℝ) : ∑ k, w k ⊗ₜ[ℤ] curveClass (c k) = 0 ↔
      ∀ f : C(X, Circle), ∑ k, w k * Circle.degree (f.comp (c k)) = 0 := by
  let φ := Fintype.linearCombination ℤ fun k => curveClass (c k)
  constructor
  · intro h f
    let δ := (Hurewicz.circleHomologyOneEquiv (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
      ULift.moduleEquiv).toLinearMap ∘ₗ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)).hom
    have hδ : ∀ k, δ (curveClass (c k)) = Circle.degree (f.comp (c k)) := fun k =>
      (congrArg _ (Published2.Homology.map_curveClass f (c k))).trans
        (Published2.Links.AttachingCircles.circleHomologyOneEquiv_curveClass (f.comp (c k)))
    have h1 := congrArg (fun z => TensorProduct.rid ℤ ℝ (δ.lTensor ℝ z)) h
    simpa [map_sum, hδ, mul_comm] using h1
  · intro h
    obtain ⟨r, x, hx⟩ := (hX.finite_and_finrank_H1_of_closed.1).exists_fin
    let Ψ : (Fin n → ℤ) →ₗ[ℤ] (Fin r → ℤ) :=
      LinearMap.pi fun s => Fintype.linearCombination ℤ fun k => degree (c k) (x s)
    have hker : ∀ m, Ψ m = 0 → φ m = 0 := by
      intro m hm
      refine (Published2.Links.AttachingCircles.linearCombination_curveClass_eq_zero_iff hX c m).2
        fun f => ?_
      have h0 : ∑ k, m k • degree (c k) = 0 := LinearMap.ext_on_range hx fun s => by
        simpa [Ψ, Fintype.linearCombination_apply] using congrFun hm s
      simpa using LinearMap.congr_fun h0 (cls f)
    have hex := Module.Flat.lTensor_exact ℝ (LinearMap.exact_subtype_ker_map Ψ)
    let W : ℝ ⊗[ℤ] (Fin n → ℤ) := ∑ k, w k ⊗ₜ Pi.single k 1
    have hW : Ψ.lTensor ℝ W = 0 := by
      refine (TensorProduct.piScalarRight ℤ ℤ ℝ (Fin r)).injective (funext fun s => ?_)
      obtain ⟨f, hf⟩ := cls_surjective (x s)
      simpa [W, Ψ, map_sum, ← hf, mul_comm, Fintype.linearCombination_apply_single] using h f
    obtain ⟨y, hy⟩ := (hex W).1 hW
    have h1 : φ.lTensor ℝ W = ∑ k, w k ⊗ₜ[ℤ] curveClass (c k) := by
      simp only [W, φ, map_sum, LinearMap.lTensor_tmul, Fintype.linearCombination_apply_single]
      exact Finset.sum_congr rfl fun k _ =>
        congrArg _ (@one_smul ℤ _ _ (ModuleCat.isModule _).toMulAction _)
    rw [← h1, ← hy, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    have h2 : φ ∘ₗ (LinearMap.ker Ψ).subtype = 0 := LinearMap.ext fun m => hker m m.2
    rw [h2, LinearMap.lTensor_zero, LinearMap.zero_apply]

/-- Two real combinations of closed curves of a closed surface are homologous exactly when every map
of the surface to the circle turns equally often along both. -/
theorem sum_tmul_curveClass_eq_iff (hX : Surface.IsOfType X g 0 0) (a b : Fin n → C(Circle, X))
    (u v : Fin n → ℝ) :
    ∑ k, u k ⊗ₜ[ℤ] curveClass (a k) = ∑ k, v k ⊗ₜ[ℤ] curveClass (b k) ↔ ∀ f : C(X, Circle),
      ∑ k, u k * Circle.degree (f.comp (a k)) = ∑ k, v k * Circle.degree (f.comp (b k)) := by
  have h := sum_tmul_curveClass_eq_zero_iff hX (Fin.append a b) (Fin.append u (-v))
  simpa only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.neg_apply, neg_mul,
    TensorProduct.neg_tmul, Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero] using h

end Supplements.SignOrdering
