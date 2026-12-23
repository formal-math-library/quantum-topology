/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.EquivariantTrace
import Canon.Lemmas.KTheory.ScalarTwisting
import Canon.Lemmas.FurtherNotions.RepresentationClass.Splitting

/-!
# The class of a representation at an untwisted point

For a twisting of a point by `ℂ` a splitting is a character of the group, and the value at the
point takes the class of a representation to that representation, up to the character.

## Main results

* `FurtherNotions.RepresentationClass.IsClassFor.mul_character_restrictPoint`: the character of the
  value for a given splitting.
* `FurtherNotions.RepresentationClass.exists_mul_character_restrictPoint`: the character of the value.
-/

noncomputable section

open KTheory CompactOperatorBundle

namespace FurtherNotions.RepresentationClass

variable {G Z Q : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace Z] [Unique Z]
  [MulAction G Z] [ContinuousSMul G Z] [TopologicalSpace Q] [MulAction G Q]
  {σ : CompactOperatorBundle G Z ℂ Q} {k : ℕ} {V : G →* Matrix (Fin k) (Fin k) ℂ}
  {c : equivariantK0 σ.action}

/-- **At an untwisted point the class of a representation is the representation**, divided by the
character that splits the twisting. -/
theorem IsClassFor.mul_character_restrictPoint {p : Q} {π : G →* unitary (ℂ →L[ℂ] ℂ)}
    (h : IsClassFor σ p π V c) (q : Q) (g : G) :
    (π g : ℂ →L[ℂ] ℂ) 1 * equivariantK0.character g
      (σ.restrictPoint q (fun _ => Subsingleton.elim _ _) c) = (V g).trace := by
  obtain ⟨e, T, he, rfl, hT, hr, hV⟩ := h
  let A : Matrix (Fin e.rank) (Fin e.rank) ℂ := e.matrix.map (σ.valueAt q)
  have hA : ∀ i j, A i j = (e.matrix i j).snd.1 p 1 := fun i j => by
    refine (σ.valueAt_apply q (e.matrix i j)).trans ?_
    rw [he, zero_add, σ.apply_eq_of_proj_eq _ (Subsingleton.elim (σ.proj q) (σ.proj p))]
  have hAA : A * A = A := by rw [← Matrix.map_mul, e.isIdempotentElem.eq]
  have hop : ∀ x : Fin e.rank → ℂ, matrixOperator p e.matrix x = A.mulVec x := fun x =>
    funext fun i => by
      rw [matrixOperator_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [operatorAt_apply, he, map_zero, zero_add, clm_apply_eq_mul]
      exact congrArg (· * x j) (hA i j).symm
  rw [matrixOperator_idempotent e p he] at hr
  obtain ⟨S, hS⟩ := exists_coordinates (matrixOperator p e.matrix) T hT hr
  let B := LinearMap.toMatrix' T
  let C := LinearMap.toMatrix' (S : (Fin e.rank → ℂ) →ₗ[ℂ] Fin k → ℂ)
  have hST : ∀ w, S (T w) = w := fun w => hT (by
    obtain ⟨x, hx⟩ : T w ∈ Set.range (matrixOperator p e.matrix) := hr ▸ ⟨w, rfl⟩
    rw [hS, ← hx, hop, hop, Matrix.mulVec_mulVec, hAA])
  have hBC : B * C = A := by
    refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
    rw [← LinearMap.toMatrix'_comp, Matrix.toLin'_toMatrix', Matrix.toLin'_apply, ← hop, ← hS]
    rfl
  have hCB : C * B = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    exact congrArg _ (LinearMap.ext hST)
  have hB : (π g : ℂ →L[ℂ] ℂ) 1 • (e.rep g * B) = B * V g := by
    refine Matrix.toLin'.injective (LinearMap.ext fun w => funext fun i => ?_)
    have h : T ((V g).mulVec w) i =
        (π g : ℂ →L[ℂ] ℂ) 1 * (e.rep g).mulVec (T w) i := by
      rw [hV g w i, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [clm_apply_eq_mul (π g : ℂ →L[ℂ] ℂ) (T w j), smul_eq_mul, mul_left_comm]
    rw [map_smul, Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
    exact h.symm
  have hc : equivariantK0.character g (σ.restrictPoint q (fun _ => Subsingleton.elim _ _)
      (equivariantK0.of e)) = (e.rep g * A).trace :=
    (congrArg _ (equivariantK0.map_of _ _ e)).trans (equivariantK0.character_of g _)
  rw [hc, ← hBC, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← smul_eq_mul, ← Matrix.trace_smul,
    ← Matrix.mul_smul, hB, ← Matrix.mul_assoc, hCB, Matrix.one_mul]

/-- **At an untwisted point the class of a representation is the representation**, up to the
character of the group by which two splittings differ. -/
theorem exists_mul_character_restrictPoint (h : σ.IsSplitRepresentationClass V c) (q : Q) :
    ∃ χ : G →* Circle, Continuous χ ∧ ∀ g, (χ g : ℂ) * equivariantK0.character g
      (σ.restrictPoint q (fun _ => Subsingleton.elim _ _) c) = (V g).trace := by
  obtain ⟨p, π, e, T, hπc, hπ, h⟩ := h
  have hone : ∀ g, ‖(π g : ℂ →L[ℂ] ℂ) 1‖ = 1 := fun g =>
    (Unitary.norm_map (π g) 1).trans norm_one
  let χ : G →* Circle :=
    { toFun := fun g => ⟨(π g : ℂ →L[ℂ] ℂ) 1, mem_sphere_zero_iff_norm.2 (hone g)⟩
      map_one' := Subtype.ext (congrArg (fun u : unitary (ℂ →L[ℂ] ℂ) => (u : ℂ →L[ℂ] ℂ) 1)
        (map_one π))
      map_mul' := fun g g' => Subtype.ext ((congrArg (fun u : unitary (ℂ →L[ℂ] ℂ) =>
        (u : ℂ →L[ℂ] ℂ) 1) (map_mul π g g')).trans
          (clm_apply_eq_mul (π g : ℂ →L[ℂ] ℂ) ((π g' : ℂ →L[ℂ] ℂ) 1))) }
  exact ⟨χ, (hπc 1).subtype_mk _, IsClassFor.mul_character_restrictPoint ⟨e, T, h⟩ q⟩

end FurtherNotions.RepresentationClass
