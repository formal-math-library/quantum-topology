/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.OddVanishing

/-!
# Bijections on all suspensions

An equivariant map that is bijective on equivariant `K_0` between algebras whose suspensions by
the line have zero `K_0` is bijective on the `K_0` of all suspensions, by periodicity.

## Main results

* `KTheory.AlgAction.bijective_k0Map_mapValues_euclidean`: the bijection in every degree.
-/

open scoped ZeroAtInfty
open ZeroAtInftyContinuousMap (mapValues)

namespace KTheory.AlgAction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {A B : Type*}
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [CompleteSpace A] [CompleteSpace B] {α : AlgAction G A} {β : AlgAction G B}

omit [IsTopologicalGroup G] [CompleteSpace A] [CompleteSpace B] in
/-- A bijection on `K_0` is one on the suspension by the point. -/
theorem bijective_k0Map_mapValues_point {f : A →ₙₐ[ℂ] B} (hf : α.IsEquivariant β f)
    (hc : Continuous f) (h₀ : Function.Bijective (k0Map f hf)) :
    Function.Bijective (k0Map (mapValues (EuclideanSpace ℝ (Fin 0)) f hc) (hf.mapValues hc)) := by
  have h : ∀ x, β.k0EquivEuclideanZero
      (k0Map (mapValues (EuclideanSpace ℝ (Fin 0)) f hc) (hf.mapValues hc) x) =
      k0Map f hf (α.k0EquivEuclideanZero x) := fun x => by
    simp only [k0EquivEuclideanZero, k0Equiv, AddEquiv.coe_mk, Equiv.coe_fn_mk]
    have hg : ∀ φ : C₀(EuclideanSpace ℝ (Fin 0), A),
        (ZeroAtInftyContinuousMap.evalHom (0 : EuclideanSpace ℝ (Fin 0))).comp (mapValues _ f hc) φ =
          f.comp (ZeroAtInftyContinuousMap.evalHom (0 : EuclideanSpace ℝ (Fin 0))) φ := fun φ => by
      simp only [NonUnitalAlgHom.comp_apply, ZeroAtInftyContinuousMap.evalHom_apply,
        ZeroAtInftyContinuousMap.mapValues_apply]
    exact (k0Map_k0Map (hf.mapValues hc) (β.isEquivariant_evalHom 0) x).trans
      ((k0Map_congr _ (hf.comp (α.isEquivariant_evalHom 0)) hg x).trans
        (k0Map_k0Map (α.isEquivariant_evalHom 0) hf x).symm)
  have h' : ⇑(k0Map (mapValues (EuclideanSpace ℝ (Fin 0)) f hc) (hf.mapValues hc)) =
      β.k0EquivEuclideanZero.symm ∘ k0Map f hf ∘ α.k0EquivEuclideanZero := funext fun x =>
    (β.k0EquivEuclideanZero).injective (by
      rw [Function.comp_apply, Function.comp_apply, AddEquiv.apply_symm_apply, h])
  rw [h']
  exact (AddEquiv.bijective _).comp (h₀.comp (AddEquiv.bijective _))

/-- **A bijection on `K_0` between algebras with vanishing odd groups is one in every degree.** -/
theorem bijective_k0Map_mapValues_euclidean {f : A →ₙₐ[ℂ] B} (hf : α.IsEquivariant β f)
    (hc : Continuous f) (h₀ : Function.Bijective (k0Map f hf))
    (hA : ∀ x : (α.zeroAtInfty ℝ).k0, x = 0) (hB : ∀ x : (β.zeroAtInfty ℝ).k0, x = 0) (j : ℕ) :
    Function.Bijective (k0Map (mapValues (EuclideanSpace ℝ (Fin j)) f hc) (hf.mapValues hc)) := by
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · induction k with
    | zero => exact bijective_k0Map_mapValues_point hf hc h₀
    | succ k ih =>
      have h : ⇑(k0Map (mapValues (EuclideanSpace ℝ (Fin (2 * k + 2))) f hc) (hf.mapValues hc)) =
          β.euclideanPeriodicity (2 * k) ∘
            k0Map (mapValues (EuclideanSpace ℝ (Fin (2 * k))) f hc) (hf.mapValues hc) ∘
              (α.euclideanPeriodicity (2 * k)).symm := funext fun x => by
        rw [Function.comp_apply, Function.comp_apply, euclideanPeriodicity_natural (2 * k) hf hc,
          AddEquiv.apply_symm_apply]
      show Function.Bijective (k0Map (mapValues (EuclideanSpace ℝ (Fin (2 * k + 2))) f hc) _)
      rw [h]
      exact (AddEquiv.bijective _).comp (ih.comp (AddEquiv.bijective _))
  · exact ⟨fun x y _ => (α.k0_zeroAtInfty_euclidean_odd_eq_zero_of_real hA k x).trans
        (α.k0_zeroAtInfty_euclidean_odd_eq_zero_of_real hA k y).symm,
      fun y => ⟨0, (map_zero _).trans (β.k0_zeroAtInfty_euclidean_odd_eq_zero_of_real hB k y).symm⟩⟩

end KTheory.AlgAction
