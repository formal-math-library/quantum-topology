/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.SmoothMaps.Bundles

/-!
# Isomorphisms of equivariant vector bundles

## Main definitions

* `KTheory.EquivariantVectorBundle.Iso`: isomorphisms of equivariant vector bundles.
* `KTheory.EquivariantVectorBundle.trivialBundle`: the product with `ℝᵃ`.
-/

noncomputable section

open Bundle Function Module Set Topology

namespace KTheory

namespace EquivariantVectorBundle

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X]

/-- An **isomorphism** of equivariant vector bundles: an equivariant homeomorphism of the total
spaces that maps each fibre to the fibre over the same point by a linear map. -/
structure Iso (E E' : EquivariantVectorBundle G X) where
  /-- The homeomorphism. -/
  toHomeomorph : E.Total ≃ₜ E'.Total
  /-- It is equivariant. -/
  map_smul (g : G) (v : E.Total) : toHomeomorph (g • v) = g • toHomeomorph v
  /-- It is linear on the fibres. -/
  exists_linearMap (x : X) : ∃ L : E.Fibre x →ₗ[ℝ] E'.Fibre x, ∀ v, toHomeomorph ⟨x, v⟩ = ⟨x, L v⟩

namespace Iso

variable {E E' : EquivariantVectorBundle G X} (c : Iso E E')

/-- It covers the identity of the base. -/
theorem proj_apply (v : E.Total) : (c.toHomeomorph v).1 = v.1 :=
  let ⟨_, h⟩ := c.exists_linearMap v.1
  congrArg TotalSpace.proj (h v.2)

/-- It maps zero to zero. -/
theorem apply_zeroAt (x : X) : c.toHomeomorph (E.zeroAt x) = E'.zeroAt x :=
  let ⟨L, h⟩ := c.exists_linearMap x
  (h 0).trans (congrArg (TotalSpace.mk x) L.map_zero)

include c in
/-- Isomorphic bundles have fibres of the same dimension. -/
theorem finrank_eq (x : X) : finrank ℝ (E.Fibre x) = finrank ℝ (E'.Fibre x) := by
  obtain ⟨L, h⟩ := c.exists_linearMap x
  refine (LinearEquiv.ofBijective L ⟨fun v w hvw => ?_, fun w => ?_⟩).finrank_eq
  · exact TotalSpace.mk_injective (F := ℝ) x (c.toHomeomorph.injective
      ((h v).trans ((congrArg (TotalSpace.mk x) hvw).trans (h w).symm)))
  · obtain ⟨⟨y, v⟩, hv⟩ := c.toHomeomorph.surjective ⟨x, w⟩
    obtain rfl : y = x := (c.proj_apply ⟨y, v⟩).symm.trans (congrArg TotalSpace.proj hv)
    exact ⟨v, TotalSpace.mk_injective (F := ℝ) y ((h v).symm.trans hv)⟩

end Iso

section product

variable {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [T2Space V] [MulAction G V] [ContinuousSMul G V]
  (E : EquivariantVectorBundle G X) (h : FiniteDimensional ℝ V)
  (hV : ∀ g : G, ∃ f : V →ₗ[ℝ] V, ∀ v, f v = g • v)

/-- The total space of the sum with a product bundle is the product of the total space with the
representation. -/
def sumProduct : (E.sum (product X h hV)).Total ≃ₜ E.Total × V where
  toFun v := (⟨v.1, v.2.1⟩, v.2.2)
  invFun v := ⟨v.1.1, v.1.2, v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    have h1 := (E.sumComponents (product X h hV)).1.continuous
    (continuous_fst.comp h1).prodMk (continuous_snd.comp
      ((productHomeomorph X h hV).continuous.comp (continuous_snd.comp h1)))
  continuous_invFun := (E.isEmbedding_sumComponents _).continuous_iff.2 <| continuous_fst.prodMk <|
    (productHomeomorph X h hV).symm.continuous.comp
      ((E.continuous_proj.comp continuous_fst).prodMk continuous_snd)

/-- The homeomorphism is equivariant. -/
theorem sumProduct_smul (g : G) (v : (E.sum (product X h hV)).Total) :
    E.sumProduct h hV (g • v) = g • E.sumProduct h hV v := by
  have h1 := Prod.ext_iff.1 ((E.sumComponents (product X h hV)).2 g v)
  exact Prod.ext h1.1 (congrArg (fun w : (product X h hV).Total => (w.2 : V)) h1.2)

/-- So is its inverse. -/
theorem sumProduct_symm_smul (g : G) (v : E.Total × V) :
    (E.sumProduct h hV).symm (g • v) = g • (E.sumProduct h hV).symm v :=
  (E.sumProduct h hV).symm_apply_eq.2 (by rw [sumProduct_smul, Homeomorph.apply_symm_apply])

end product

section splitting

instance {d : ℕ} : IsTopologicalAddGroup (WithTrivialAction G (EuclideanSpace ℝ (Fin d))) :=
  inferInstanceAs (IsTopologicalAddGroup (EuclideanSpace ℝ (Fin d)))

instance {d : ℕ} : ContinuousSMul ℝ (WithTrivialAction G (EuclideanSpace ℝ (Fin d))) :=
  inferInstanceAs (ContinuousSMul ℝ (EuclideanSpace ℝ (Fin d)))

instance {d : ℕ} : FiniteDimensional ℝ (WithTrivialAction G (EuclideanSpace ℝ (Fin d))) :=
  inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin d)))

variable (G X) in
/-- The product bundle with fibre `ℝᵃ`, on which the group acts trivially. -/
abbrev trivialBundle (a : ℕ) : EquivariantVectorBundle G X :=
  product X (V := WithTrivialAction G (EuclideanSpace ℝ (Fin a))) inferInstance
    fun _ => ⟨.id, fun _ => rfl⟩

variable {E₁ E₂ N : EquivariantVectorBundle G X} {a b : ℕ} {S : Type} [AddCommGroup S] [Module ℝ S]
  [TopologicalSpace S] [IsTopologicalAddGroup S] [ContinuousSMul ℝ S] [T2Space S] [MulAction G S]
  [ContinuousSMul G S] {h : FiniteDimensional ℝ S} {hS : ∀ g : G, ∃ f : S →ₗ[ℝ] S, ∀ v, f v = g • v}

namespace Iso

variable (c : Iso ((E₁.sum (trivialBundle G X b)).sum (product X h hS))
  ((N.sum (trivialBundle G X a)).sum E₂))

/-- The components of the image of a vector under an isomorphism of sums. -/
def components : EquivariantMap G (Suspended G E₁.Total b × S) (Suspended G N.Total a × E₂.Total) :=
  let i (z : Suspended G E₁.Total b × S) : ((N.sum (trivialBundle G X a)).sum E₂).Total :=
    c.toHomeomorph (((E₁.sum (trivialBundle G X b)).sumProduct h hS).symm
      ((E₁.sumProduct _ _).symm z.1, z.2))
  let j := (N.sum (trivialBundle G X a)).sumComponents E₂
  ⟨⟨fun z => (N.sumProduct _ _ (j.1 (i z)).1, (j.1 (i z)).2), by fun_prop⟩, fun g z => by
    have h1 : i (g • z) = g • i z := by
      refine Eq.trans (congrArg c.toHomeomorph ?_) (c.map_smul g _)
      have h2 := (E₁.sum (trivialBundle G X b)).sumProduct_symm_smul h hS g
        ((E₁.sumProduct _ _).symm z.1, z.2)
      exact (congrArg (fun v => (sumProduct _ h hS).symm (v, g • z.2))
        (E₁.sumProduct_symm_smul _ _ g z.1)).trans h2
    have h2 := Prod.ext_iff.1 ((congrArg j.1 h1).trans (j.2 g (i z)))
    exact Prod.ext ((congrArg (N.sumProduct _ _) h2.1).trans (N.sumProduct_smul _ _ g _)) h2.2⟩

/-- They determine the vector. -/
theorem injective_components : Injective c.components.1 := fun z w hzw => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hzw
  have h3 := ((N.sum (trivialBundle G X a)).isEmbedding_sumComponents E₂).injective
    (Prod.ext ((N.sumProduct _ _).injective h1) h2)
  obtain ⟨h4, h5⟩ := Prod.ext_iff.1 (((E₁.sum (trivialBundle G X b)).sumProduct h hS).symm.injective
    (c.toHomeomorph.injective h3))
  exact Prod.ext ((E₁.sumProduct _ _).symm.injective h4) h5

/-- They lie over the same point. -/
theorem components_proj (z : Suspended G E₁.Total b × S) :
    (c.components.1 z).1.1.1 = z.1.1.1 ∧ (c.components.1 z).2.1 = z.1.1.1 :=
  ⟨c.proj_apply _, c.proj_apply _⟩

/-- They are zero for zero. -/
theorem components_zeroAt (x : X) :
    c.components.1 ((E₁.zeroAt x, .mk 0), 0) = ((N.zeroAt x, .mk 0), E₂.zeroAt x) :=
  congrArg (fun v => (N.sumProduct _ _ (((N.sum (trivialBundle G X a)).sumComponents E₂).1 v).1,
    (((N.sum (trivialBundle G X a)).sumComponents E₂).1 v).2)) (c.apply_zeroAt x)

end Iso

end splitting

end EquivariantVectorBundle

end KTheory
