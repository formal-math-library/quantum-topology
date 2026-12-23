import Canon.GradedModule.Restriction
import Canon.Lemmas.GradedModule.InduceHom
import Canon.Lemmas.GradedModule.Linear
import Canon.Lemmas.KTheory.Induction
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Frobenius reciprocity for induction and restriction of graded modules

Let `φ : A → B` be a homomorphism of graded algebras over a commutative ring `k` that preserves
degrees and scalars and need not preserve `1`, and `e = φ 1`. Induction `M ↦ B e ⊗_A M` is left
adjoint to restriction `N ↦ e N`, and the bijection on morphisms is linear over `k`.

## Main definitions and results

* `GradedModuleCatB.induceColift`, `GradedModuleCatB.induceLiftHom`: the two maps on morphisms,
  `F ↦ (m ↦ F (φ(1) ⊗ m))` and `g ↦ (b ⊗ m ↦ b • g m)`.
* `GradedModuleCatB.induceHomEquiv`: the `k`-linear equivalence between the morphisms
  `B e ⊗_A M ⟶ N` and the morphisms `M ⟶ e N`, made of these two maps.
* `GradedModuleCatB.finrank_induce_hom`: the two spaces of morphisms have the same dimension.
-/

universe u v

open CategoryTheory TensorProduct

namespace GradedModuleCatB

variable {k : Type v} [CommRing k] {A B : Type u} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  (φ : A →ₙ+* B) (hφ : ∀ n, ∀ a ∈ 𝒜 n, φ a ∈ ℬ n)

/-- The linear map underlying a morphism out of an induced module, as a map on the quotient of
`B ⊗ M` that carries the induced module. -/
def induceHomLinear {M : GradedModuleCatB 𝒜} {N : GradedModuleCatB ℬ}
    (F : (induce φ hφ).obj M ⟶ N) : (B ⊗[ℤ] M) ⧸ induceRel φ M →ₗ[B] N :=
  F.1

/-- The morphism from `M` to the restriction `e N` of `N`, `m ↦ F (φ(1) ⊗ m)`, attached to a
morphism `F` from the induced module `B e ⊗_A M` to `N`. -/
noncomputable def induceColift {M : GradedModuleCatB 𝒜} {N : GradedModuleCatB ℬ}
    (F : (induce φ hφ).obj M ⟶ N) : M ⟶ (restrict φ hφ).obj N :=
  ⟨{ toFun := fun m => (⟨induceHomLinear φ hφ F (induceMk φ M (φ 1) m), by
        show φ 1 • induceHomLinear φ hφ F (induceMk φ M (φ 1) m) =
          induceHomLinear φ hφ F (induceMk φ M (φ 1) m)
        rw [← map_smul, smul_induceMk, ← map_mul, one_mul]⟩ : restrictCarrier φ N)
     map_add' := fun m m' => Subtype.ext (by
        show induceHomLinear φ hφ F (induceMk φ M (φ 1) (m + m')) =
          induceHomLinear φ hφ F (induceMk φ M (φ 1) m) +
            induceHomLinear φ hφ F (induceMk φ M (φ 1) m')
        rw [induceMk_add_right, map_add])
     map_smul' := fun a m => Subtype.ext (by
        show induceHomLinear φ hφ F (induceMk φ M (φ 1) (a • m)) =
          φ a • induceHomLinear φ hφ F (induceMk φ M (φ 1) m)
        rw [← induceMk_mul_map, ← map_smul, smul_induceMk, ← map_mul, ← map_mul, one_mul,
          mul_one]) },
    fun n m hm => by
      have h := F.2 (0 + n) _ (GradedModule.mk_tmul_mem_quotientTensorDeg ℬ (induceRel φ M)
        (hφ 0 1 SetLike.GradedOne.one_mem) hm)
      rwa [zero_add] at h⟩

/-- The morphism attached to `F` sends `m` to `F (φ(1) ⊗ m)`. -/
theorem induceColift_apply {M : GradedModuleCatB 𝒜} {N : GradedModuleCatB ℬ}
    (F : (induce φ hφ).obj M ⟶ N) (m : M) :
    (restrictCarrier φ N).subtype ((induceColift φ hφ F).1 m) =
      induceHomLinear φ hφ F (induceMk φ M (φ 1) m) :=
  rfl

/-- The additive map `M → N` underlying a morphism from `M` to the restriction `e N`. -/
def restrictHomAdd {M : GradedModuleCatB 𝒜} {N : GradedModuleCatB ℬ}
    (g : M ⟶ (restrict φ hφ).obj N) : M →+ N :=
  (restrictCarrier φ N).subtype.comp g.1.toAddMonoidHom

/-- The additive map underlying a morphism to the restriction `e N` turns the action of `a`
into the action of `φ a`. -/
theorem restrictHomAdd_smul {M : GradedModuleCatB 𝒜} {N : GradedModuleCatB ℬ}
    (g : M ⟶ (restrict φ hφ).obj N) (a : A) (m : M) :
    restrictHomAdd φ hφ g (a • m) = φ a • restrictHomAdd φ hφ g m := by
  show (restrictCarrier φ N).subtype (g.1 (a • m)) = _
  rw [map_smul]
  rfl

/-- The morphism from the induced module `B e ⊗_A M` to `N`, `b ⊗ m ↦ b • g m`, attached to a
morphism `g` from `M` to the restriction `e N` of `N`. -/
noncomputable def induceLiftHom {M : GradedModuleCatB 𝒜} {N : GradedModuleCatB ℬ}
    (g : M ⟶ (restrict φ hφ).obj N) : (induce φ hφ).obj M ⟶ N :=
  ⟨induceLift φ (restrictHomAdd φ hφ g) (restrictHomAdd_smul φ hφ g),
    induceLift_mem_deg φ (restrictHomAdd φ hφ g) (restrictHomAdd_smul φ hφ g)
      (fun j m hm => g.2 j m hm)⟩

/-- The morphism attached to `g` sends the class of `b ⊗ m` to `b • g m`. -/
theorem induceLiftHom_mk {M : GradedModuleCatB 𝒜} {N : GradedModuleCatB ℬ}
    (g : M ⟶ (restrict φ hφ).obj N) (b : B) (m : M) :
    induceHomLinear φ hφ (induceLiftHom φ hφ g) (induceMk φ M b m) =
      b • (restrictCarrier φ N).subtype (g.1 m) :=
  rfl

/-- **Frobenius reciprocity for graded modules.** For a homomorphism `φ : A → B` of graded
algebras over `k` that preserves degrees and scalars, and need not preserve `1`, the morphisms
from the induced module `B e ⊗_A M` to `N` correspond to the morphisms from `M` to the
restriction `e N`, linearly over `k`: a morphism `F` goes to `m ↦ F (φ(1) ⊗ m)`, and a morphism
`g` comes from `b ⊗ m ↦ b • g m`. -/
noncomputable def induceHomEquiv (hk : ∀ (c : k) (a : A), φ (c • a) = c • φ a)
    (M : GradedModuleCatB 𝒜) (N : GradedModuleCatB ℬ) :
    ((induce φ hφ).obj M ⟶ N) ≃ₗ[k] (M ⟶ (restrict φ hφ).obj N) where
  toFun := induceColift φ hφ
  map_add' F G := hom_ext_apply fun m => Subtype.ext rfl
  map_smul' c F := hom_ext_apply fun m => Subtype.ext (by
    show algebraMap k B c • induceHomLinear φ hφ F (induceMk φ M (φ 1) m) =
      φ (algebraMap k A c) • induceHomLinear φ hφ F (induceMk φ M (φ 1) m)
    have h1 : φ (algebraMap k A c) = algebraMap k B c * φ 1 := by
      rw [Algebra.algebraMap_eq_smul_one, hk, Algebra.smul_def]
    have h2 : φ 1 • induceHomLinear φ hφ F (induceMk φ M (φ 1) m) =
        induceHomLinear φ hφ F (induceMk φ M (φ 1) m) := by
      rw [← map_smul, smul_induceMk, ← map_mul, one_mul]
    rw [h1, mul_smul, h2])
  invFun := induceLiftHom φ hφ
  left_inv F := hom_ext_apply fun y => by
    refine induce_induction φ M (motive := fun y =>
      induceHomLinear φ hφ (induceLiftHom φ hφ (induceColift φ hφ F)) y =
        induceHomLinear φ hφ F y) (by rw [map_zero, map_zero]) ?_ ?_ y
    · intro y z hy hz
      rw [map_add, map_add, hy, hz]
    · intro b m
      rw [induceLiftHom_mk, induceColift_apply, ← map_smul, smul_induceMk,
        induceMk_mul_map, one_smul]
  right_inv g := hom_ext_apply fun m =>
    Subtype.ext ((induceLiftHom_mk φ hφ g (φ 1) m).trans (g.1 m).2)

/-- The morphisms from an induced module to `N` and the morphisms to the restriction of `N`
have the same dimension. -/
theorem finrank_induce_hom (hk : ∀ (c : k) (a : A), φ (c • a) = c • φ a)
    (M : GradedModuleCatB 𝒜) (N : GradedModuleCatB ℬ) :
    Module.finrank k ((induce φ hφ).obj M ⟶ N) = Module.finrank k (M ⟶ (restrict φ hφ).obj N) :=
  (induceHomEquiv φ hφ hk M N).finrank_eq

end GradedModuleCatB
