/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.DefectTQFT.AssociatorBlocks
import Canon.FurtherTheorems.GraphHQFT.StateSum

/-!
# The `6j`-symbols as coefficients of partition functions

The `6j`-symbols in the state sum of a plexus are the coefficients of the partition functions of
tetrahedra in the model of Barrett and Westbury.

## Main results

* `FurtherTheory.GraphHQFT.tetrahedronWeight_eq_sixJ`
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open FurtherTheory.AssociatorBlocks

universe w v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]

theorem vec_fin {X Y : C} [Module.Finite k (X ⟶ Y)] (n : Fin (Module.finrank k (X ⟶ Y))) :
    vec k X Y n = Module.finBasis k (X ⟶ Y) n :=
  dif_pos n.2

theorem covec_fin {X Y : C} [Module.Finite k (X ⟶ Y)] (n : Fin (Module.finrank k (X ⟶ Y))) :
    covec k X Y n = StateSum.inverseOrZero (StateSum.tracePairing (StateSum.sphericalTrace k) Y X)
      ((Module.finBasis k (X ⟶ Y)).coord n) := by
  have h : StateSum.tracePairing (StateSum.sphericalTrace k) Y X =
      (StateSum.tracePairing (StateSum.sphericalTrace k) X Y).flip :=
    LinearMap.ext₂ fun f g => StateSum.sphericalTrace_comp_comm k f g
  rw [h]
  exact dif_pos n.2

theorem vec_eq_zero {X Y : C} {n : ℕ} (h : Module.finrank k (X ⟶ Y) ≤ n) : vec k X Y n = 0 :=
  dif_neg h.not_gt

theorem covec_eq_zero {X Y : C} {n : ℕ} (h : Module.finrank k (X ⟶ Y) ≤ n) : covec k X Y n = 0 :=
  dif_neg h.not_gt

/-- A `6j`-symbol is zero if a state is beyond the rank. -/
theorem sixJ_eq_zero (pos : Prop) [Decidable pos] {a b c d e f : C} {s : Fin 4 → ℕ}
    (h : Module.finrank k (e ⟶ d ⊗ c) ≤ s 0 ∨ Module.finrank k (f ⟶ d ⊗ b) ≤ s 1 ∨
      Module.finrank k (f ⟶ e ⊗ a) ≤ s 2 ∨ Module.finrank k (b ⟶ c ⊗ a) ≤ s 3) :
    sixJ k pos a b c d e f s = 0 := by
  unfold sixJ
  rcases h with h | h | h | h <;> simp [vec_eq_zero h, covec_eq_zero h]

section Coefficients

variable {a b c d e f : {Y : C // IsSimpleObject k Y}}

attribute [local instance] IsAdditiveSpherical.finite_hom

theorem repr_pos_eq_sixJ (s₀ : Fin (Module.finrank k (e.1 ⟶ d.1 ⊗ c.1)))
    (s₁ : Fin (Module.finrank k (f.1 ⟶ d.1 ⊗ b.1))) (s₂ : Fin (Module.finrank k (f.1 ⟶ e.1 ⊗ a.1)))
    (s₃ : Fin (Module.finrank k (b.1 ⟶ c.1 ⊗ a.1))) :
    ((Module.finBasis k (e.1 ⟶ d.1 ⊗ c.1)).tensorProduct (Module.finBasis k (f.1 ⟶ e.1 ⊗ a.1))).repr
      ((StateSum.categoryModel k C).pos a b c d e f (Module.finBasis k (f.1 ⟶ d.1 ⊗ b.1) s₁ ⊗ₜ[k]
        Module.finBasis k (b.1 ⟶ c.1 ⊗ a.1) s₃)) (s₀, s₂) =
      sixJ k True a.1 b.1 c.1 d.1 e.1 f.1 ![s₀, s₁, s₂, s₃] := by
  refine (repr_inverseOrZero_eq ..).trans ((StateSum.posForm_tmul ..).trans ?_)
  simp [sixJ, vec_fin, covec_fin, StateSum.posWeight]

theorem repr_neg_eq_sixJ (s₀ : Fin (Module.finrank k (e.1 ⟶ d.1 ⊗ c.1)))
    (s₁ : Fin (Module.finrank k (f.1 ⟶ d.1 ⊗ b.1))) (s₂ : Fin (Module.finrank k (f.1 ⟶ e.1 ⊗ a.1)))
    (s₃ : Fin (Module.finrank k (b.1 ⟶ c.1 ⊗ a.1))) :
    ((Module.finBasis k (f.1 ⟶ d.1 ⊗ b.1)).tensorProduct (Module.finBasis k (b.1 ⟶ c.1 ⊗ a.1))).repr
      ((StateSum.categoryModel k C).neg a b c d e f (Module.finBasis k (e.1 ⟶ d.1 ⊗ c.1) s₀ ⊗ₜ[k]
        Module.finBasis k (f.1 ⟶ e.1 ⊗ a.1) s₂)) (s₁, s₃) =
      sixJ k False a.1 b.1 c.1 d.1 e.1 f.1 ![s₀, s₁, s₂, s₃] := by
  refine (repr_inverseOrZero_eq ..).trans ((StateSum.negForm_tmul ..).trans ?_)
  simp [sixJ, vec_fin, covec_fin, StateSum.negWeight]

end Coefficients

open Classical in
/-- **The `6j`-symbols** are the coefficients of the partition functions of the tetrahedra. -/
theorem tetrahedronWeight_eq_sixJ {V : Type*} [LinearOrder V]
    {K : PreAbstractSimplicialComplex V} [K.IsOrdered] (P : Set (Fin 4 → V))
    (ℓ : K.OrdEdge → {Y : C // IsSimpleObject k Y})
    (s : ∀ t : K.OrdTriangle, Fin (Module.finrank k ((StateSum.categoryModel k C).H (ℓ t.edge0)
      (ℓ t.edge1) (ℓ t.edge2)))) (σ : K.OrdTetrahedron) :
    (StateSum.categoryModel k C).tetrahedronWeight
        (fun a b d => Module.finBasis k ((StateSum.categoryModel k C).H a b d)) P ℓ s σ =
      sixJ k (σ.toFun ∈ P) (ℓ σ.face3.edge2).1 (ℓ σ.face3.edge1).1 (ℓ σ.face3.edge0).1
        (ℓ σ.face0.edge0).1 (ℓ σ.face0.edge1).1 (ℓ σ.face1.edge1).1
        ![s σ.face0, s σ.face1, s σ.face2, s σ.face3] := by
  unfold StateSum.Model.tetrahedronWeight
  split_ifs with h
  · simp only [h]
    exact repr_pos_eq_sixJ (s σ.face0) (s σ.face1) (s σ.face2) (s σ.face3)
  · simp only [h]
    exact repr_neg_eq_sixJ (s σ.face0) (s σ.face1) (s σ.face2) (s σ.face3)

end FurtherTheory.GraphHQFT
