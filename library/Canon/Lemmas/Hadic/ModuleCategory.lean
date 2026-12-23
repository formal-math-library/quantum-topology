/-
The monoidal and braided category of topologically free modules over a quasitriangular bialgebra
over a power series ring.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Canon.Hadic.ModuleCategory
import Canon.Hadic.Quasitriangular

/-!
# The braided monoidal category of topologically free modules

Let `A` be an algebra over `k⟦X⟧` with a coproduct `Δ : A → A ⊗̂ A` and a counit `ε : A → k⟦X⟧`
satisfying the bialgebra axioms `Hadic.IsBialgebra k Δ ε`.  The tensor product, the unit and the
constraints `Hadic.TopologicallyFreeModule.monoidalStruct` satisfy the laws of a monoidal
category, and for a universal R-matrix `R` the morphisms
`Hadic.TopologicallyFreeModule.braidHom Δ R X Y` are a braiding of it: they are invertible
because `R` is, and the two hexagon identities follow from `(id ⊗̂ Δ)(R) = R₁₃ R₁₂` and
`(Δ ⊗̂ id)(R) = R₁₃ R₂₃`.

## Main results

* `Hadic.TopologicallyFreeModule.monoidalCategory`: the monoidal category of a bialgebra.
* `Hadic.TopologicallyFreeModule.braidedCategory`: its braiding for a universal R-matrix.
* `Hadic.TopologicallyFreeModule.exists_braidedCategory`: the two together, as an existence
  statement that names only `monoidalStruct` and `braidHom`.

## Implementation notes

The hexagon identities are proved on series of linear maps.  An element of `A ⊗̂ (A ⊗̂ A)` acts
on `(U ⊗ (V ⊗ W))[[h]]` by `Hadic.tripleActionRight`, and the action of `(id ⊗̂ Δ)(R)` on the
tensor product of `U` with `V ⊗ W` is the action of `R₁₃ R₁₂`; the reassociation carries the
action of `R` on the first two factors to that of `R₁₂`, and the exchange of the first two
factors carries the action of `R₁₃` to that of `R` on the outer factors
(`FormalHom.hexagon_of_intertwines`).  The second identity is symmetric, with
`Hadic.tripleActionLeft`.
-/

universe u v

open CategoryTheory PowerSeries
open scoped TensorProduct

namespace FormalHom

variable {k : Type*} [CommRing k] {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W]

/-- A series of endomorphisms followed by a linear equivalence is inverted on the left by the
inverse equivalence followed by a left inverse of the series. -/
theorem comp_ofSeries_const_symm_comp (e : V ≃ₗ[k] W) {r r' : PowerSeries (Module.End k V)}
    (h : r' * r = 1) :
    comp (comp (ofSeries r') (const e.symm.toLinearMap)) (comp (const e.toLinearMap) (ofSeries r)) =
      const LinearMap.id := by
  rw [comp_assoc, ← comp_assoc (const _) (const _), const_comp_const, LinearEquiv.symm_comp,
    const_id_comp, ← ofSeries_mul, h, ofSeries_one]

/-- A series of endomorphisms followed by a linear equivalence is inverted on the right by the
inverse equivalence followed by a right inverse of the series. -/
theorem comp_const_ofSeries_comp (e : V ≃ₗ[k] W) {r r' : PowerSeries (Module.End k V)}
    (h : r * r' = 1) :
    comp (comp (const e.toLinearMap) (ofSeries r)) (comp (ofSeries r') (const e.symm.toLinearMap)) =
      const LinearMap.id := by
  rw [comp_assoc, ← comp_assoc (ofSeries _) (ofSeries _), ← ofSeries_mul, h, ofSeries_one,
    const_id_comp, const_comp_const, LinearEquiv.comp_symm]

variable {V₀ V₁ V₃ V₄ V₅ V₆ : Type*} [AddCommGroup V₀] [Module k V₀]
  [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₃] [Module k V₃] [AddCommGroup V₄]
  [Module k V₄] [AddCommGroup V₅] [Module k V₅] [AddCommGroup V₆] [Module k V₆]

/-- The algebra of a hexagon identity for braidings of the form "an operator, then an exchange
of factors": if the operator `r` of the long braiding is a product `p ∘ q`, the reassociation
`a₀` carries the operator `rr` of the first short braiding to `q`, and a constant map `σ`
carries `p` to the operator `lr` of the second short braiding, then the hexagon follows from
two identities between the constant maps. -/
theorem hexagon_of_intertwines {a₀ : ℕ → (V₀ →ₗ[k] V₁)} {a₁ : ℕ → (V₃ →ₗ[k] V₄)}
    {a₂ : ℕ → (V₅ →ₗ[k] V₆)} {c : ℕ → (V₁ →ₗ[k] V₃)} {lc : ℕ → (V₆ →ₗ[k] V₄)}
    {rc : ℕ → (V₀ →ₗ[k] V₅)} {σ : ℕ → (V₁ →ₗ[k] V₆)} {r p q : ℕ → (V₁ →ₗ[k] V₁)}
    {lr : ℕ → (V₆ →ₗ[k] V₆)} {rr : ℕ → (V₀ →ₗ[k] V₀)} (h₁ : r = comp p q)
    (h₂ : comp a₀ rr = comp q a₀) (h₃ : comp σ p = comp lr σ) (h₄ : comp a₂ rc = comp σ a₀)
    (h₅ : comp a₁ c = comp lc σ) :
    comp (comp a₁ (comp c r)) a₀ = comp (comp (comp lc lr) a₂) (comp rc rr) := by
  subst h₁
  calc comp (comp a₁ (comp c (comp p q))) a₀
      = comp (comp a₁ c) (comp p (comp q a₀)) := by simp only [comp_assoc]
    _ = comp (comp lc σ) (comp p (comp a₀ rr)) := by rw [h₅, h₂]
    _ = comp lc (comp (comp σ p) (comp a₀ rr)) := by simp only [comp_assoc]
    _ = comp lc (comp (comp lr σ) (comp a₀ rr)) := by rw [h₃]
    _ = comp lc (comp lr (comp (comp σ a₀) rr)) := by simp only [comp_assoc]
    _ = comp lc (comp lr (comp (comp a₂ rc) rr)) := by rw [h₄]
    _ = comp (comp (comp lc lr) a₂) (comp rc rr) := by simp only [comp_assoc]

section Exchange

variable {V W Z : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup Z] [Module k Z]

/-- Exchanging the first two factors and reassociating is reassociating and then exchanging the
first factor with the second. -/
theorem assoc_comp_rTensor_comm :
    comp (const (TensorProduct.assoc k W V Z).toLinearMap)
        (rTensor Z (const (TensorProduct.comm k V W).toLinearMap)) =
      comp (const (TensorProduct.leftComm k V W Z).toLinearMap)
        (const (TensorProduct.assoc k V W Z).toLinearMap) := by
  rw [rTensor_const, const_comp_const, const_comp_const]
  congr 1
  apply TensorProduct.ext_threefold
  intro v w z
  simp

/-- Moving the first factor past the other two is moving it past the second and then past the
third. -/
theorem assoc_comp_comm :
    comp (const (TensorProduct.assoc k W Z V).toLinearMap)
        (const (TensorProduct.comm k V (W ⊗[k] Z)).toLinearMap) =
      comp (lTensor W (const (TensorProduct.comm k V Z).toLinearMap))
        (const (TensorProduct.leftComm k V W Z).toLinearMap) := by
  rw [lTensor_const, const_comp_const, const_comp_const]
  congr 1
  apply TensorProduct.ext_threefold'
  intro v w z
  simp

/-- Exchanging the last two factors and reassociating is reassociating and then exchanging the
third factor with the second. -/
theorem assoc_symm_comp_lTensor_comm :
    comp (const (TensorProduct.assoc k V Z W).symm.toLinearMap)
        (lTensor V (const (TensorProduct.comm k W Z).toLinearMap)) =
      comp (const (TensorProduct.rightComm k V W Z).toLinearMap)
        (const (TensorProduct.assoc k V W Z).symm.toLinearMap) := by
  rw [lTensor_const, const_comp_const, const_comp_const]
  congr 1
  apply TensorProduct.ext_threefold'
  intro v w z
  simp

/-- Moving the third factor past the other two is moving it past the second and then past the
first. -/
theorem assoc_symm_comp_comm :
    comp (const (TensorProduct.assoc k Z V W).symm.toLinearMap)
        (const (TensorProduct.comm k (V ⊗[k] W) Z).toLinearMap) =
      comp (rTensor W (const (TensorProduct.comm k V Z).toLinearMap))
        (const (TensorProduct.rightComm k V W Z).toLinearMap) := by
  rw [rTensor_const, const_comp_const, const_comp_const]
  congr 1
  apply TensorProduct.ext_threefold
  intro v w z
  simp

end Exchange

end FormalHom

namespace Hadic

section Tensor

variable (k : Type*) [CommRing k] {B C B' C' : Type*} [Ring B] [Algebra k⟦X⟧ B] [Ring C]
  [Algebra k⟦X⟧ C] [Ring B'] [Algebra k⟦X⟧ B'] [Ring C'] [Algebra k⟦X⟧ C']

theorem completedTensorMap_inl (f : B →ₐ[k⟦X⟧] B') (g : C →ₐ[k⟦X⟧] C') (b : B) :
    completedTensorMap k f g (inl k B C b) = inl k B' C' (f b) := by
  rw [inl_apply, inl_apply, completedTensorMap_tmul, map_one]

theorem completedTensorMap_inr (f : B →ₐ[k⟦X⟧] B') (g : C →ₐ[k⟦X⟧] C') (c : C) :
    completedTensorMap k f g (inr k B C c) = inr k B' C' (g c) := by
  rw [inr_apply, inr_apply, completedTensorMap_tmul, map_one]

end Tensor

section Intertwine

variable {k : Type*} [CommRing k] {V W Z : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup Z] [Module k Z]

/-- The exchange `u ⊗ (v ⊗ w) ↦ v ⊗ (u ⊗ w)` intertwines `a ⊗ (1 ⊗ 1)` and `1 ⊗ (a ⊗ 1)`. -/
theorem intertwines_leftComm_fst (a : FormalSeries (Module.End k V)) :
    Intertwines (FormalHom.const (TensorProduct.leftComm k V W Z).toLinearMap)
      (FormalSeries.map (Module.End.rTensorAlgHom k V (W ⊗[k] Z)) a)
      (FormalSeries.map (Module.End.lTensorAlgHom k (V ⊗[k] Z) W)
        (FormalSeries.map (Module.End.rTensorAlgHom k V Z) a)) := by
  unfold Intertwines
  rw [FormalHom.const_comp, FormalHom.comp_const]
  funext n
  rw [toPowerSeries_map_rTensor, toPowerSeries_map_lTensor, toPowerSeries_map_rTensor,
    FormalHom.ofSeries_apply, FormalHom.ofSeries_apply, FormalHom.coeff_mapAlgHom_rTensor,
    FormalHom.coeff_mapAlgHom_lTensor, FormalHom.coeff_mapAlgHom_rTensor]
  apply TensorProduct.ext_threefold'
  intro v w z
  simp

/-- The exchange `u ⊗ (v ⊗ w) ↦ v ⊗ (u ⊗ w)` intertwines `1 ⊗ (1 ⊗ c)` and `1 ⊗ (1 ⊗ c)`. -/
theorem intertwines_leftComm_thd (c : FormalSeries (Module.End k Z)) :
    Intertwines (FormalHom.const (TensorProduct.leftComm k V W Z).toLinearMap)
      (FormalSeries.map (Module.End.lTensorAlgHom k (W ⊗[k] Z) V)
        (FormalSeries.map (Module.End.lTensorAlgHom k Z W) c))
      (FormalSeries.map (Module.End.lTensorAlgHom k (V ⊗[k] Z) W)
        (FormalSeries.map (Module.End.lTensorAlgHom k Z V) c)) := by
  unfold Intertwines
  rw [FormalHom.const_comp, FormalHom.comp_const]
  funext n
  rw [toPowerSeries_map_lTensor, toPowerSeries_map_lTensor, toPowerSeries_map_lTensor,
    toPowerSeries_map_lTensor, FormalHom.ofSeries_apply, FormalHom.ofSeries_apply,
    FormalHom.coeff_mapAlgHom_lTensor, FormalHom.coeff_mapAlgHom_lTensor,
    FormalHom.coeff_mapAlgHom_lTensor, FormalHom.coeff_mapAlgHom_lTensor]
  apply TensorProduct.ext_threefold'
  intro v w z
  simp

/-- The exchange `(u ⊗ v) ⊗ w ↦ (u ⊗ w) ⊗ v` intertwines `(a ⊗ 1) ⊗ 1` and `(a ⊗ 1) ⊗ 1`. -/
theorem intertwines_rightComm_fst (a : FormalSeries (Module.End k V)) :
    Intertwines (FormalHom.const (TensorProduct.rightComm k V W Z).toLinearMap)
      (FormalSeries.map (Module.End.rTensorAlgHom k (V ⊗[k] W) Z)
        (FormalSeries.map (Module.End.rTensorAlgHom k V W) a))
      (FormalSeries.map (Module.End.rTensorAlgHom k (V ⊗[k] Z) W)
        (FormalSeries.map (Module.End.rTensorAlgHom k V Z) a)) := by
  unfold Intertwines
  rw [FormalHom.const_comp, FormalHom.comp_const]
  funext n
  rw [toPowerSeries_map_rTensor, toPowerSeries_map_rTensor, toPowerSeries_map_rTensor,
    toPowerSeries_map_rTensor, FormalHom.ofSeries_apply, FormalHom.ofSeries_apply,
    FormalHom.coeff_mapAlgHom_rTensor, FormalHom.coeff_mapAlgHom_rTensor,
    FormalHom.coeff_mapAlgHom_rTensor, FormalHom.coeff_mapAlgHom_rTensor]
  apply TensorProduct.ext_threefold
  intro v w z
  simp

/-- The exchange `(u ⊗ v) ⊗ w ↦ (u ⊗ w) ⊗ v` intertwines `(1 ⊗ 1) ⊗ c` and `(1 ⊗ c) ⊗ 1`. -/
theorem intertwines_rightComm_thd (c : FormalSeries (Module.End k Z)) :
    Intertwines (FormalHom.const (TensorProduct.rightComm k V W Z).toLinearMap)
      (FormalSeries.map (Module.End.lTensorAlgHom k Z (V ⊗[k] W)) c)
      (FormalSeries.map (Module.End.rTensorAlgHom k (V ⊗[k] Z) W)
        (FormalSeries.map (Module.End.lTensorAlgHom k Z V) c)) := by
  unfold Intertwines
  rw [FormalHom.const_comp, FormalHom.comp_const]
  funext n
  rw [toPowerSeries_map_lTensor, toPowerSeries_map_rTensor, toPowerSeries_map_lTensor,
    FormalHom.ofSeries_apply, FormalHom.ofSeries_apply, FormalHom.coeff_mapAlgHom_lTensor,
    FormalHom.coeff_mapAlgHom_rTensor, FormalHom.coeff_mapAlgHom_lTensor]
  apply TensorProduct.ext_threefold
  intro v w z
  simp

/-- The inverse of a linear equivalence intertwines in the other direction. -/
theorem Intertwines.symm {e : V ≃ₗ[k] W} {a : FormalSeries (Module.End k V)}
    {b : FormalSeries (Module.End k W)} (h : Intertwines (FormalHom.const e.toLinearMap) a b) :
    Intertwines (FormalHom.const e.symm.toLinearMap) b a :=
  h.inverse (by rw [FormalHom.const_comp_const, LinearEquiv.symm_comp])
    (by rw [FormalHom.const_comp_const, LinearEquiv.comp_symm])

end Intertwine

end Hadic

namespace Hadic.TopologicallyFreeModule

/-! ### The monoidal category -/

section Monoidal

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k⟦X⟧ A]
  {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧} (h : IsBialgebra k Δ ε)

/-- The triangle identity. -/
theorem monoidalStruct_triangle (M N : TopologicallyFreeModule k A) :
    ((monoidalStruct h).associator M (monoidalStruct h).tensorUnit N).hom ≫
        (monoidalStruct h).whiskerLeft M ((monoidalStruct h).leftUnitor N).hom =
      (monoidalStruct h).whiskerRight ((monoidalStruct h).rightUnitor M).hom N :=
  Subtype.ext FormalHom.triangle_const

/-- The pentagon identity. -/
theorem monoidalStruct_pentagon (M N P Q : TopologicallyFreeModule k A) :
    (monoidalStruct h).whiskerRight ((monoidalStruct h).associator M N P).hom Q ≫
        ((monoidalStruct h).associator M ((monoidalStruct h).tensorObj N P) Q).hom ≫
          (monoidalStruct h).whiskerLeft M ((monoidalStruct h).associator N P Q).hom =
      ((monoidalStruct h).associator ((monoidalStruct h).tensorObj M N) P Q).hom ≫
        ((monoidalStruct h).associator M N ((monoidalStruct h).tensorObj P Q)).hom :=
  Subtype.ext FormalHom.pentagon_const.symm

/-- The associativity constraint is natural in the first module. -/
theorem monoidalStruct_associator_naturality_left {M M' : TopologicallyFreeModule k A}
    (f : M ⟶ M') (N P : TopologicallyFreeModule k A) :
    (monoidalStruct h).whiskerRight ((monoidalStruct h).whiskerRight f N) P ≫
        ((monoidalStruct h).associator M' N P).hom =
      ((monoidalStruct h).associator M N P).hom ≫
        (monoidalStruct h).whiskerRight f ((monoidalStruct h).tensorObj N P) :=
  Subtype.ext (FormalHom.assoc_rTensor_rTensor f.1)

/-- The associativity constraint is natural in the second module. -/
theorem monoidalStruct_associator_naturality_middle (M : TopologicallyFreeModule k A)
    {N N' : TopologicallyFreeModule k A} (f : N ⟶ N') (P : TopologicallyFreeModule k A) :
    (monoidalStruct h).whiskerRight ((monoidalStruct h).whiskerLeft M f) P ≫
        ((monoidalStruct h).associator M N' P).hom =
      ((monoidalStruct h).associator M N P).hom ≫
        (monoidalStruct h).whiskerLeft M ((monoidalStruct h).whiskerRight f P) :=
  Subtype.ext (FormalHom.assoc_rTensor_lTensor f.1)

/-- The associativity constraint is natural in the third module. -/
theorem monoidalStruct_associator_naturality_right (M N : TopologicallyFreeModule k A)
    {P P' : TopologicallyFreeModule k A} (f : P ⟶ P') :
    (monoidalStruct h).whiskerLeft ((monoidalStruct h).tensorObj M N) f ≫
        ((monoidalStruct h).associator M N P').hom =
      ((monoidalStruct h).associator M N P).hom ≫
        (monoidalStruct h).whiskerLeft M ((monoidalStruct h).whiskerLeft N f) :=
  Subtype.ext (FormalHom.assoc_lTensor f.1)

/-- The left unit constraint is natural. -/
theorem monoidalStruct_leftUnitor_naturality {M M' : TopologicallyFreeModule k A}
    (f : M ⟶ M') :
    (monoidalStruct h).whiskerLeft (monoidalStruct h).tensorUnit f ≫
        ((monoidalStruct h).leftUnitor M').hom =
      ((monoidalStruct h).leftUnitor M).hom ≫ f :=
  Subtype.ext (FormalHom.lid_lTensor f.1)

/-- The right unit constraint is natural. -/
theorem monoidalStruct_rightUnitor_naturality {M M' : TopologicallyFreeModule k A}
    (f : M ⟶ M') :
    (monoidalStruct h).whiskerRight f (monoidalStruct h).tensorUnit ≫
        ((monoidalStruct h).rightUnitor M').hom =
      ((monoidalStruct h).rightUnitor M).hom ≫ f :=
  Subtype.ext (FormalHom.rid_rTensor f.1)

/-- The two tensor products of morphisms commute with each other. -/
theorem monoidalStruct_whisker_exchange {M M' N N' : TopologicallyFreeModule k A} (f : M ⟶ M')
    (g : N ⟶ N') :
    (monoidalStruct h).whiskerLeft M g ≫ (monoidalStruct h).whiskerRight f N' =
      (monoidalStruct h).whiskerRight f N ≫ (monoidalStruct h).whiskerLeft M' g :=
  Subtype.ext (FormalHom.rTensor_comp_lTensor f.1 g.1)

/-- The tensor product `f ⊗ id` of morphisms respects composition. -/
theorem monoidalStruct_whiskerRight_comp {M M' M'' : TopologicallyFreeModule k A} (f : M ⟶ M')
    (g : M' ⟶ M'') (N : TopologicallyFreeModule k A) :
    (monoidalStruct h).whiskerRight (f ≫ g) N =
      (monoidalStruct h).whiskerRight f N ≫ (monoidalStruct h).whiskerRight g N :=
  Subtype.ext (FormalHom.rTensor_comp g.1 f.1)

/-- The tensor product `id ⊗ f` of morphisms respects composition. -/
theorem monoidalStruct_whiskerLeft_comp (M : TopologicallyFreeModule k A)
    {N N' N'' : TopologicallyFreeModule k A} (f : N ⟶ N') (g : N' ⟶ N'') :
    (monoidalStruct h).whiskerLeft M (f ≫ g) =
      (monoidalStruct h).whiskerLeft M f ≫ (monoidalStruct h).whiskerLeft M g :=
  Subtype.ext (FormalHom.lTensor_comp g.1 f.1)

/-- The tensor product `id ⊗ id` is the identity. -/
theorem monoidalStruct_whiskerLeft_id (M N : TopologicallyFreeModule k A) :
    (monoidalStruct h).whiskerLeft M (𝟙 N) = 𝟙 ((monoidalStruct h).tensorObj M N) :=
  Subtype.ext FormalHom.lTensor_const_id

/-- The tensor product `id ⊗ id` is the identity. -/
theorem monoidalStruct_id_whiskerRight (M N : TopologicallyFreeModule k A) :
    (monoidalStruct h).whiskerRight (𝟙 M) N = 𝟙 ((monoidalStruct h).tensorObj M N) :=
  Subtype.ext FormalHom.rTensor_const_id

/-- The tensor product of two morphisms is `f ⊗ id` followed by `id ⊗ g`. -/
theorem monoidalStruct_tensorHom_def {M M' N N' : TopologicallyFreeModule k A} (f : M ⟶ M')
    (g : N ⟶ N') :
    (monoidalStruct h).tensorHom f g =
      (monoidalStruct h).whiskerRight f N ≫ (monoidalStruct h).whiskerLeft M' g :=
  rfl

/-- The tensor product of morphisms respects composition. -/
theorem monoidalStruct_tensorHom_comp {M M' M'' N N' N'' : TopologicallyFreeModule k A}
    (f : M ⟶ M') (g : N ⟶ N') (f' : M' ⟶ M'') (g' : N' ⟶ N'') :
    (monoidalStruct h).tensorHom f g ≫ (monoidalStruct h).tensorHom f' g' =
      (monoidalStruct h).tensorHom (f ≫ f') (g ≫ g') := by
  rw [monoidalStruct_tensorHom_def, monoidalStruct_tensorHom_def, monoidalStruct_tensorHom_def,
    monoidalStruct_whiskerRight_comp, monoidalStruct_whiskerLeft_comp, Category.assoc,
    Category.assoc, ← Category.assoc ((monoidalStruct h).whiskerLeft M' g),
    monoidalStruct_whisker_exchange, Category.assoc]

/-- The associativity constraint is natural in the three modules. -/
theorem monoidalStruct_associator_naturality {M M' N N' P P' : TopologicallyFreeModule k A}
    (f : M ⟶ M') (g : N ⟶ N') (l : P ⟶ P') :
    (monoidalStruct h).tensorHom ((monoidalStruct h).tensorHom f g) l ≫
        ((monoidalStruct h).associator M' N' P').hom =
      ((monoidalStruct h).associator M N P).hom ≫
        (monoidalStruct h).tensorHom f ((monoidalStruct h).tensorHom g l) := by
  rw [monoidalStruct_tensorHom_def, monoidalStruct_tensorHom_def, monoidalStruct_tensorHom_def,
    monoidalStruct_tensorHom_def, monoidalStruct_whiskerRight_comp,
    monoidalStruct_whiskerLeft_comp, Category.assoc, Category.assoc,
    monoidalStruct_associator_naturality_right,
    ← Category.assoc ((monoidalStruct h).whiskerRight ((monoidalStruct h).whiskerLeft M' g) P),
    monoidalStruct_associator_naturality_middle, Category.assoc,
    ← Category.assoc ((monoidalStruct h).whiskerRight ((monoidalStruct h).whiskerRight f N) P),
    monoidalStruct_associator_naturality_left, Category.assoc]

/-- The monoidal category of topologically free modules over a bialgebra over `k⟦X⟧`: the
tensor product, the unit and the constraints are those of `monoidalStruct`. -/
@[instance_reducible]
noncomputable def monoidalCategory : MonoidalCategory (TopologicallyFreeModule k A) where
  toMonoidalCategoryStruct := monoidalStruct h
  tensorHom_def f g := monoidalStruct_tensorHom_def h f g
  id_tensorHom_id M N := by
    rw [monoidalStruct_tensorHom_def, monoidalStruct_id_whiskerRight,
      monoidalStruct_whiskerLeft_id, Category.comp_id]
  tensorHom_comp_tensorHom f g f' g' := monoidalStruct_tensorHom_comp h f g f' g'
  whiskerLeft_id M N := monoidalStruct_whiskerLeft_id h M N
  id_whiskerRight M N := monoidalStruct_id_whiskerRight h M N
  associator_naturality f g l := monoidalStruct_associator_naturality h f g l
  leftUnitor_naturality f := monoidalStruct_leftUnitor_naturality h f
  rightUnitor_naturality f := monoidalStruct_rightUnitor_naturality h f
  pentagon M N P Q := monoidalStruct_pentagon h M N P Q
  triangle M N := monoidalStruct_triangle h M N

end Monoidal

/-! ### The braiding -/

section Braiding

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k⟦X⟧ A]
  (Δ : A →ₐ[k⟦X⟧] completedTensor k A A)

/-- The braiding morphism is natural in the first module. -/
theorem braidHom_naturality_left (R : completedTensor k A A) {M M' : TopologicallyFreeModule k A}
    (f : M ⟶ M') (N : TopologicallyFreeModule k A) :
    rTensorHom Δ f N ≫ braidHom Δ R M' N = braidHom Δ R M N ≫ lTensorHom Δ N f := by
  apply Subtype.ext
  change FormalHom.comp (FormalHom.comp
      (FormalHom.const (TensorProduct.comm k M'.V N.V).toLinearMap)
      (FormalHom.ofSeries (FormalSeries.toPowerSeries (tensorAction M' N (braidElement Δ R)))))
      (FormalHom.rTensor N.V f.1) =
    FormalHom.comp (FormalHom.lTensor N.V f.1) (FormalHom.comp
      (FormalHom.const (TensorProduct.comm k M.V N.V).toLinearMap)
      (FormalHom.ofSeries (FormalSeries.toPowerSeries (tensorAction M N (braidElement Δ R)))))
  have h1 : FormalHom.comp (FormalHom.rTensor N.V f.1) (FormalHom.ofSeries
      (FormalSeries.toPowerSeries (tensorAction M N (braidElement Δ R)))) =
      FormalHom.comp (FormalHom.ofSeries (FormalSeries.toPowerSeries
        (tensorAction M' N (braidElement Δ R)))) (FormalHom.rTensor N.V f.1) :=
    intertwines_rTensor N f.2 _
  rw [FormalHom.comp_assoc, ← h1, ← FormalHom.comp_assoc, FormalHom.comm_rTensor,
    FormalHom.comp_assoc]

/-- The braiding morphism is natural in the second module. -/
theorem braidHom_naturality_right (R : completedTensor k A A) (M : TopologicallyFreeModule k A)
    {N N' : TopologicallyFreeModule k A} (f : N ⟶ N') :
    lTensorHom Δ M f ≫ braidHom Δ R M N' = braidHom Δ R M N ≫ rTensorHom Δ f M := by
  apply Subtype.ext
  change FormalHom.comp (FormalHom.comp
      (FormalHom.const (TensorProduct.comm k M.V N'.V).toLinearMap)
      (FormalHom.ofSeries (FormalSeries.toPowerSeries (tensorAction M N' (braidElement Δ R)))))
      (FormalHom.lTensor M.V f.1) =
    FormalHom.comp (FormalHom.rTensor M.V f.1) (FormalHom.comp
      (FormalHom.const (TensorProduct.comm k M.V N.V).toLinearMap)
      (FormalHom.ofSeries (FormalSeries.toPowerSeries (tensorAction M N (braidElement Δ R)))))
  have h1 : FormalHom.comp (FormalHom.lTensor M.V f.1) (FormalHom.ofSeries
      (FormalSeries.toPowerSeries (tensorAction M N (braidElement Δ R)))) =
      FormalHom.comp (FormalHom.ofSeries (FormalSeries.toPowerSeries
        (tensorAction M N' (braidElement Δ R)))) (FormalHom.lTensor M.V f.1) :=
    intertwines_lTensor M f.2 _
  rw [FormalHom.comp_assoc, ← h1, ← FormalHom.comp_assoc, FormalHom.comm_lTensor,
    FormalHom.comp_assoc]

variable {Δ}

/-- The series of the braiding morphism of an element `R` with `R Δ(a) = Δᵒᵖ(a) R`: the action
of `R` followed by the exchange of the factors. -/
theorem braidHom_val {R : completedTensor k A A}
    (hR : ∀ a : A, R * Δ a = completedTensorComm k A A (Δ a) * R)
    (M N : TopologicallyFreeModule k A) :
    (braidHom Δ R M N).1 =
      FormalHom.comp (FormalHom.const (TensorProduct.comm k M.V N.V).toLinearMap)
        (FormalHom.ofSeries (FormalSeries.toPowerSeries (tensorAction M N R))) := by
  change FormalHom.comp (FormalHom.const (TensorProduct.comm k M.V N.V).toLinearMap)
    (FormalHom.ofSeries (FormalSeries.toPowerSeries (tensorAction M N (braidElement Δ R)))) = _
  rw [braidElement_of_forall Δ hR]

/-- Two elements of `A ⊗̂ A` with product `1` act by series of operators with product `1`. -/
theorem toPowerSeries_tensorAction_mul (M N : TopologicallyFreeModule k A)
    {R R' : completedTensor k A A} (h : R' * R = 1) :
    FormalSeries.toPowerSeries (tensorAction M N R') *
      FormalSeries.toPowerSeries (tensorAction M N R) = 1 := by
  rw [← map_mul, ← map_mul, h, map_one, map_one]

/-- An isomorphism of topologically free modules from a morphism whose series of linear maps
has a two-sided inverse. -/
def isoOfInverse {M N : TopologicallyFreeModule k A} (f : M ⟶ N) (g : ℕ → (N.V →ₗ[k] M.V))
    (h₁ : FormalHom.comp g f.1 = FormalHom.const LinearMap.id)
    (h₂ : FormalHom.comp f.1 g = FormalHom.const LinearMap.id) : M ≅ N where
  hom := f
  inv := ⟨g, fun a => (f.2 a).inverse h₁ h₂⟩
  hom_inv_id := Subtype.ext h₁
  inv_hom_id := Subtype.ext h₂

/-- The braiding isomorphism of a universal R-matrix. -/
noncomputable def braidIso {R : completedTensor k A A} (hR : IsUniversalRMatrix k Δ R)
    (M N : TopologicallyFreeModule k A) : tensorObj Δ M N ≅ tensorObj Δ N M :=
  isoOfInverse (braidHom Δ R M N)
    (FormalHom.comp (FormalHom.ofSeries (FormalSeries.toPowerSeries
        (tensorAction M N (hR.isUnit.unit⁻¹ : (completedTensor k A A)ˣ))))
      (FormalHom.const (TensorProduct.comm k M.V N.V).symm.toLinearMap))
    ((congrArg (FormalHom.comp _) (braidHom_val hR.mul_comul M N)).trans
      (FormalHom.comp_ofSeries_const_symm_comp (TensorProduct.comm k M.V N.V)
        (toPowerSeries_tensorAction_mul M N hR.isUnit.val_inv_mul)))
    ((congrArg (FormalHom.comp · _) (braidHom_val hR.mul_comul M N)).trans
      (FormalHom.comp_const_ofSeries_comp (TensorProduct.comm k M.V N.V)
        (toPowerSeries_tensorAction_mul M N hR.isUnit.mul_val_inv)))

end Braiding

/-! ### The actions of the triple tensor products -/

section Triple

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k⟦X⟧ A]

theorem tensorAction_inl (X Y : TopologicallyFreeModule k A) (a : A) :
    tensorAction X Y (inl k A A a) =
      FormalSeries.map (Module.End.rTensorAlgHom k X.V Y.V) (X.ρ a) := by
  rw [inl_apply, tensorAction_tmul, map_one, map_one, mul_one]

theorem tensorAction_inr (X Y : TopologicallyFreeModule k A) (b : A) :
    tensorAction X Y (inr k A A b) =
      FormalSeries.map (Module.End.lTensorAlgHom k Y.V X.V) (Y.ρ b) := by
  rw [inr_apply, tensorAction_tmul, map_one, map_one, one_mul]

/-- The series by which `a ⊗̂ z` in `A ⊗̂ (A ⊗̂ A)` acts on `(U ⊗ (V ⊗ W))[[h]]`. -/
noncomputable def tripleActRightTmul (X Y Z : TopologicallyFreeModule k A) (a : A)
    (z : completedTensor k A A) : FormalSeries (Module.End k (X.V ⊗[k] (Y.V ⊗[k] Z.V))) :=
  tripleActionRight X Y Z (tmul k a z)

/-- The series by which `z ⊗̂ c` in `(A ⊗̂ A) ⊗̂ A` acts on `((U ⊗ V) ⊗ W)[[h]]`. -/
noncomputable def tripleActLeftTmul (X Y Z : TopologicallyFreeModule k A)
    (z : completedTensor k A A) (c : A) :
    FormalSeries (Module.End k ((X.V ⊗[k] Y.V) ⊗[k] Z.V)) :=
  tripleActionLeft X Y Z (tmul k z c)

theorem tripleActRightTmul_eq (X Y Z : TopologicallyFreeModule k A) (a : A)
    (z : completedTensor k A A) :
    tripleActRightTmul X Y Z a z =
      FormalSeries.map (Module.End.rTensorAlgHom k X.V (Y.V ⊗[k] Z.V)) (X.ρ a) *
        FormalSeries.map (Module.End.lTensorAlgHom k (Y.V ⊗[k] Z.V) X.V) (tensorAction Y Z z) :=
  (congrArg (tripleLiftRight X Y Z) (completedTensorMap_tmul k X.ρ (tensorAction Y Z) a z)).trans
    (FormalSeries.tensorLift_tmul _ _ _ _ _)

theorem tripleActLeftTmul_eq (X Y Z : TopologicallyFreeModule k A) (z : completedTensor k A A)
    (c : A) :
    tripleActLeftTmul X Y Z z c =
      FormalSeries.map (Module.End.rTensorAlgHom k (X.V ⊗[k] Y.V) Z.V) (tensorAction X Y z) *
        FormalSeries.map (Module.End.lTensorAlgHom k Z.V (X.V ⊗[k] Y.V)) (Z.ρ c) :=
  (congrArg (tripleLiftLeft X Y Z) (completedTensorMap_tmul k (tensorAction X Y) Z.ρ z c)).trans
    (FormalSeries.tensorLift_tmul _ _ _ _ _)

theorem tripleActRightTmul_one (X Y Z : TopologicallyFreeModule k A) (a : A) :
    tripleActRightTmul X Y Z a 1 =
      FormalSeries.map (Module.End.rTensorAlgHom k X.V (Y.V ⊗[k] Z.V)) (X.ρ a) := by
  rw [tripleActRightTmul_eq, map_one, map_one, mul_one]

theorem tripleActRightTmul_one_left (X Y Z : TopologicallyFreeModule k A)
    (z : completedTensor k A A) :
    tripleActRightTmul X Y Z 1 z =
      FormalSeries.map (Module.End.lTensorAlgHom k (Y.V ⊗[k] Z.V) X.V) (tensorAction Y Z z) := by
  rw [tripleActRightTmul_eq, map_one, map_one, one_mul]

theorem tripleActLeftTmul_one (X Y Z : TopologicallyFreeModule k A) (z : completedTensor k A A) :
    tripleActLeftTmul X Y Z z 1 =
      FormalSeries.map (Module.End.rTensorAlgHom k (X.V ⊗[k] Y.V) Z.V) (tensorAction X Y z) := by
  rw [tripleActLeftTmul_eq, map_one, map_one, mul_one]

theorem tripleActLeftTmul_one_left (X Y Z : TopologicallyFreeModule k A) (c : A) :
    tripleActLeftTmul X Y Z 1 c =
      FormalSeries.map (Module.End.lTensorAlgHom k Z.V (X.V ⊗[k] Y.V)) (Z.ρ c) := by
  rw [tripleActLeftTmul_eq, map_one, map_one, one_mul]

/-- The action on `(U ⊗ (V ⊗ W))[[h]]` of the image of an element of `A ⊗̂ A` under
`a ⊗̂ b ↦ a ⊗̂ (b ⊗̂ 1)`. -/
noncomputable def tripleActRightInl (X Y Z : TopologicallyFreeModule k A) :
    completedTensor k A A →ₐ[k⟦X⟧] FormalSeries (Module.End k (X.V ⊗[k] (Y.V ⊗[k] Z.V))) :=
  (tripleActionRight X Y Z).comp (completedTensorMap k (AlgHom.id k⟦X⟧ A) (inl k A A))

/-- The action on `(U ⊗ (V ⊗ W))[[h]]` of the image of an element of `A ⊗̂ A` under
`a ⊗̂ b ↦ a ⊗̂ (1 ⊗̂ b)`. -/
noncomputable def tripleActRightInr (X Y Z : TopologicallyFreeModule k A) :
    completedTensor k A A →ₐ[k⟦X⟧] FormalSeries (Module.End k (X.V ⊗[k] (Y.V ⊗[k] Z.V))) :=
  (tripleActionRight X Y Z).comp (completedTensorMap k (AlgHom.id k⟦X⟧ A) (inr k A A))

/-- The action on `((U ⊗ V) ⊗ W)[[h]]` of the image of an element of `A ⊗̂ A` under
`a ⊗̂ b ↦ (a ⊗̂ 1) ⊗̂ b`. -/
noncomputable def tripleActLeftInl (X Y Z : TopologicallyFreeModule k A) :
    completedTensor k A A →ₐ[k⟦X⟧] FormalSeries (Module.End k ((X.V ⊗[k] Y.V) ⊗[k] Z.V)) :=
  (tripleActionLeft X Y Z).comp (completedTensorMap k (inl k A A) (AlgHom.id k⟦X⟧ A))

/-- The action on `((U ⊗ V) ⊗ W)[[h]]` of the image of an element of `A ⊗̂ A` under
`a ⊗̂ b ↦ (1 ⊗̂ a) ⊗̂ b`. -/
noncomputable def tripleActLeftInr (X Y Z : TopologicallyFreeModule k A) :
    completedTensor k A A →ₐ[k⟦X⟧] FormalSeries (Module.End k ((X.V ⊗[k] Y.V) ⊗[k] Z.V)) :=
  (tripleActionLeft X Y Z).comp (completedTensorMap k (inr k A A) (AlgHom.id k⟦X⟧ A))

theorem tripleActRightInl_inl (X Y Z : TopologicallyFreeModule k A) (a : A) :
    tripleActRightInl X Y Z (inl k A A a) =
      FormalSeries.map (Module.End.rTensorAlgHom k X.V (Y.V ⊗[k] Z.V)) (X.ρ a) :=
  (congrArg (tripleActionRight X Y Z)
    ((completedTensorMap_inl k _ _ a).trans (inl_apply k a))).trans
    (tripleActRightTmul_one X Y Z a)

theorem tripleActRightInl_inr (X Y Z : TopologicallyFreeModule k A) (b : A) :
    tripleActRightInl X Y Z (inr k A A b) =
      FormalSeries.map (Module.End.lTensorAlgHom k (Y.V ⊗[k] Z.V) X.V)
        (FormalSeries.map (Module.End.rTensorAlgHom k Y.V Z.V) (Y.ρ b)) :=
  (congrArg (tripleActionRight X Y Z)
    ((completedTensorMap_inr k _ _ b).trans (inr_apply k _))).trans
    ((tripleActRightTmul_one_left X Y Z (inl k A A b)).trans
      (congrArg _ (tensorAction_inl Y Z b)))

theorem tripleActRightInr_inl (X Y Z : TopologicallyFreeModule k A) (a : A) :
    tripleActRightInr X Y Z (inl k A A a) =
      FormalSeries.map (Module.End.rTensorAlgHom k X.V (Y.V ⊗[k] Z.V)) (X.ρ a) :=
  (congrArg (tripleActionRight X Y Z)
    ((completedTensorMap_inl k _ _ a).trans (inl_apply k a))).trans
    (tripleActRightTmul_one X Y Z a)

theorem tripleActRightInr_inr (X Y Z : TopologicallyFreeModule k A) (c : A) :
    tripleActRightInr X Y Z (inr k A A c) =
      FormalSeries.map (Module.End.lTensorAlgHom k (Y.V ⊗[k] Z.V) X.V)
        (FormalSeries.map (Module.End.lTensorAlgHom k Z.V Y.V) (Z.ρ c)) :=
  (congrArg (tripleActionRight X Y Z)
    ((completedTensorMap_inr k _ _ c).trans (inr_apply k _))).trans
    ((tripleActRightTmul_one_left X Y Z (inr k A A c)).trans
      (congrArg _ (tensorAction_inr Y Z c)))

theorem tripleActLeftInl_inl (X Y Z : TopologicallyFreeModule k A) (a : A) :
    tripleActLeftInl X Y Z (inl k A A a) =
      FormalSeries.map (Module.End.rTensorAlgHom k (X.V ⊗[k] Y.V) Z.V)
        (FormalSeries.map (Module.End.rTensorAlgHom k X.V Y.V) (X.ρ a)) :=
  (congrArg (tripleActionLeft X Y Z)
    ((completedTensorMap_inl k _ _ a).trans (inl_apply k _))).trans
    ((tripleActLeftTmul_one X Y Z (inl k A A a)).trans
      (congrArg _ (tensorAction_inl X Y a)))

theorem tripleActLeftInl_inr (X Y Z : TopologicallyFreeModule k A) (c : A) :
    tripleActLeftInl X Y Z (inr k A A c) =
      FormalSeries.map (Module.End.lTensorAlgHom k Z.V (X.V ⊗[k] Y.V)) (Z.ρ c) :=
  (congrArg (tripleActionLeft X Y Z)
    ((completedTensorMap_inr k _ _ c).trans (inr_apply k c))).trans
    (tripleActLeftTmul_one_left X Y Z c)

theorem tripleActLeftInr_inl (X Y Z : TopologicallyFreeModule k A) (b : A) :
    tripleActLeftInr X Y Z (inl k A A b) =
      FormalSeries.map (Module.End.rTensorAlgHom k (X.V ⊗[k] Y.V) Z.V)
        (FormalSeries.map (Module.End.lTensorAlgHom k Y.V X.V) (Y.ρ b)) :=
  (congrArg (tripleActionLeft X Y Z)
    ((completedTensorMap_inl k _ _ b).trans (inl_apply k _))).trans
    ((tripleActLeftTmul_one X Y Z (inr k A A b)).trans
      (congrArg _ (tensorAction_inr X Y b)))

theorem tripleActLeftInr_inr (X Y Z : TopologicallyFreeModule k A) (c : A) :
    tripleActLeftInr X Y Z (inr k A A c) =
      FormalSeries.map (Module.End.lTensorAlgHom k Z.V (X.V ⊗[k] Y.V)) (Z.ρ c) :=
  (congrArg (tripleActionLeft X Y Z)
    ((completedTensorMap_inr k _ _ c).trans (inr_apply k c))).trans
    (tripleActLeftTmul_one_left X Y Z c)

variable {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {R : completedTensor k A A}

/-- On the tensor product of `X` with `Y ⊗ Z` a universal R-matrix acts as `R₁₃ R₁₂`, by
`(id ⊗̂ Δ)(R) = R₁₃ R₁₂`. -/
theorem tensorAction_tensorObj_right (hR : IsUniversalRMatrix k Δ R)
    (X Y Z : TopologicallyFreeModule k A) :
    tensorAction X (tensorObj Δ Y Z) R =
      tripleActRightInr X Y Z R * tripleActRightInl X Y Z R :=
  (comp_completedTensorMap_comp_right (tripleLiftRight X Y Z) X.ρ (tensorAction Y Z) Δ R).trans
    ((congrArg (tripleActionRight X Y Z) hR.comul_snd).trans
      (map_mul (tripleActionRight X Y Z) _ _))

/-- On the tensor product of `X ⊗ Y` with `Z` a universal R-matrix acts as `R₁₃ R₂₃`, by
`(Δ ⊗̂ id)(R) = R₁₃ R₂₃`. -/
theorem tensorAction_tensorObj_left (hR : IsUniversalRMatrix k Δ R)
    (X Y Z : TopologicallyFreeModule k A) :
    tensorAction (tensorObj Δ X Y) Z R =
      tripleActLeftInl X Y Z R * tripleActLeftInr X Y Z R :=
  (comp_completedTensorMap_comp_left (tripleLiftLeft X Y Z) (tensorAction X Y) Δ Z.ρ R).trans
    ((congrArg (tripleActionLeft X Y Z) hR.comul_fst).trans
      (map_mul (tripleActionLeft X Y Z) _ _))

set_option maxSynthPendingDepth 3 in
/-- The associativity constraint carries the action of `z ⊗̂ 1` on `((U ⊗ V) ⊗ W)[[h]]`, for `z`
in `A ⊗̂ A`, to the action of the image of `z` under `a ⊗̂ b ↦ a ⊗̂ (b ⊗̂ 1)`. -/
theorem intertwines_assoc_tripleActRightInl (X Y Z : TopologicallyFreeModule k A)
    (z : completedTensor k A A) :
    Intertwines (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap)
      (FormalSeries.map (Module.End.rTensorAlgHom k (X.V ⊗[k] Y.V) Z.V) (tensorAction X Y z))
      (tripleActRightInl X Y Z z) :=
  intertwines_of_inl_inr
    ((FormalSeries.map (Module.End.rTensorAlgHom k (X.V ⊗[k] Y.V) Z.V)).comp (tensorAction X Y))
    (tripleActRightInl X Y Z) _
    (fun a => Eq.mpr (congrArg₂ (Intertwines _)
      (congrArg (FormalSeries.map (Module.End.rTensorAlgHom k (X.V ⊗[k] Y.V) Z.V))
        (tensorAction_inl X Y a)) (tripleActRightInl_inl X Y Z a))
      (intertwines_assoc_fst (X.ρ a)))
    (fun b => Eq.mpr (congrArg₂ (Intertwines _)
      (congrArg (FormalSeries.map (Module.End.rTensorAlgHom k (X.V ⊗[k] Y.V) Z.V))
        (tensorAction_inr X Y b)) (tripleActRightInl_inr X Y Z b))
      (intertwines_assoc_snd (Y.ρ b))) z

/-- The exchange `u ⊗ (v ⊗ w) ↦ v ⊗ (u ⊗ w)` carries the action on `(U ⊗ (V ⊗ W))[[h]]` of the
image of `z` under `a ⊗̂ b ↦ a ⊗̂ (1 ⊗̂ b)` to the action of `1 ⊗̂ z` on `(V ⊗ (U ⊗ W))[[h]]`. -/
theorem intertwines_leftComm_tripleActRightInr (X Y Z : TopologicallyFreeModule k A)
    (z : completedTensor k A A) :
    Intertwines (FormalHom.const (TensorProduct.leftComm k X.V Y.V Z.V).toLinearMap)
      (tripleActRightInr X Y Z z)
      (FormalSeries.map (Module.End.lTensorAlgHom k (X.V ⊗[k] Z.V) Y.V) (tensorAction X Z z)) :=
  intertwines_of_inl_inr (tripleActRightInr X Y Z)
    ((FormalSeries.map (Module.End.lTensorAlgHom k (X.V ⊗[k] Z.V) Y.V)).comp (tensorAction X Z)) _
    (fun a => Eq.mpr (congrArg₂ (Intertwines _) (tripleActRightInr_inl X Y Z a)
      (congrArg (FormalSeries.map (Module.End.lTensorAlgHom k (X.V ⊗[k] Z.V) Y.V))
        (tensorAction_inl X Z a)))
      (intertwines_leftComm_fst (X.ρ a)))
    (fun c => Eq.mpr (congrArg₂ (Intertwines _) (tripleActRightInr_inr X Y Z c)
      (congrArg (FormalSeries.map (Module.End.lTensorAlgHom k (X.V ⊗[k] Z.V) Y.V))
        (tensorAction_inr X Z c)))
      (intertwines_leftComm_thd (Z.ρ c))) z

/-- The inverse associativity constraint carries the action of `1 ⊗̂ z` on
`(U ⊗ (V ⊗ W))[[h]]`, for `z` in `A ⊗̂ A`, to the action of the image of `z` under
`a ⊗̂ b ↦ (1 ⊗̂ a) ⊗̂ b`. -/
theorem intertwines_assoc_symm_tripleActLeftInr (X Y Z : TopologicallyFreeModule k A)
    (z : completedTensor k A A) :
    Intertwines (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).symm.toLinearMap)
      (FormalSeries.map (Module.End.lTensorAlgHom k (Y.V ⊗[k] Z.V) X.V) (tensorAction Y Z z))
      (tripleActLeftInr X Y Z z) :=
  intertwines_of_inl_inr
    ((FormalSeries.map (Module.End.lTensorAlgHom k (Y.V ⊗[k] Z.V) X.V)).comp (tensorAction Y Z))
    (tripleActLeftInr X Y Z) _
    (fun b => Eq.mpr (congrArg₂ (Intertwines _)
      (congrArg (FormalSeries.map (Module.End.lTensorAlgHom k (Y.V ⊗[k] Z.V) X.V))
        (tensorAction_inl Y Z b)) (tripleActLeftInr_inl X Y Z b))
      (intertwines_assoc_snd (Y.ρ b)).symm)
    (fun c => Eq.mpr (congrArg₂ (Intertwines _)
      (congrArg (FormalSeries.map (Module.End.lTensorAlgHom k (Y.V ⊗[k] Z.V) X.V))
        (tensorAction_inr Y Z c)) (tripleActLeftInr_inr X Y Z c))
      (intertwines_assoc_thd (Z.ρ c)).symm) z

set_option maxSynthPendingDepth 3 in
/-- The exchange `(u ⊗ v) ⊗ w ↦ (u ⊗ w) ⊗ v` carries the action on `((U ⊗ V) ⊗ W)[[h]]` of the
image of `z` under `a ⊗̂ b ↦ (a ⊗̂ 1) ⊗̂ b` to the action of `z ⊗̂ 1` on `((U ⊗ W) ⊗ V)[[h]]`. -/
theorem intertwines_rightComm_tripleActLeftInl (X Y Z : TopologicallyFreeModule k A)
    (z : completedTensor k A A) :
    Intertwines (FormalHom.const (TensorProduct.rightComm k X.V Y.V Z.V).toLinearMap)
      (tripleActLeftInl X Y Z z)
      (FormalSeries.map (Module.End.rTensorAlgHom k (X.V ⊗[k] Z.V) Y.V) (tensorAction X Z z)) :=
  intertwines_of_inl_inr (tripleActLeftInl X Y Z)
    ((FormalSeries.map (Module.End.rTensorAlgHom k (X.V ⊗[k] Z.V) Y.V)).comp (tensorAction X Z)) _
    (fun a => Eq.mpr (congrArg₂ (Intertwines _) (tripleActLeftInl_inl X Y Z a)
      (congrArg (FormalSeries.map (Module.End.rTensorAlgHom k (X.V ⊗[k] Z.V) Y.V))
        (tensorAction_inl X Z a)))
      (intertwines_rightComm_fst (X.ρ a)))
    (fun c => Eq.mpr (congrArg₂ (Intertwines _) (tripleActLeftInl_inr X Y Z c)
      (congrArg (FormalSeries.map (Module.End.rTensorAlgHom k (X.V ⊗[k] Z.V) Y.V))
        (tensorAction_inr X Z c)))
      (intertwines_rightComm_thd (Z.ρ c))) z

end Triple

/-! ### The hexagon identities and the braided category -/

section Hexagon

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k⟦X⟧ A]
  {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {R : completedTensor k A A}

/-- The first hexagon identity for the braiding morphisms of a universal R-matrix, from
`(id ⊗̂ Δ)(R) = R₁₃ R₁₂`. -/
theorem hexagon_forward_braidHom (hR : IsUniversalRMatrix k Δ R)
    (X Y Z : TopologicallyFreeModule k A) :
    FormalHom.comp (FormalHom.comp
          (FormalHom.const (TensorProduct.assoc k Y.V Z.V X.V).toLinearMap)
          (braidHom Δ R X (tensorObj Δ Y Z)).1)
        (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap) =
      FormalHom.comp (FormalHom.comp (FormalHom.lTensor Y.V (braidHom Δ R X Z).1)
          (FormalHom.const (TensorProduct.assoc k Y.V X.V Z.V).toLinearMap))
        (FormalHom.rTensor Z.V (braidHom Δ R X Y).1) := by
  have h₁ : FormalHom.ofSeries (FormalSeries.toPowerSeries
      (tensorAction X (tensorObj Δ Y Z) R)) =
      FormalHom.comp
        (FormalHom.ofSeries (FormalSeries.toPowerSeries (tripleActRightInr X Y Z R)))
        (FormalHom.ofSeries (FormalSeries.toPowerSeries (tripleActRightInl X Y Z R))) :=
    (congrArg (fun s => FormalHom.ofSeries (FormalSeries.toPowerSeries s))
      (tensorAction_tensorObj_right hR X Y Z)).trans
      ((congrArg FormalHom.ofSeries (map_mul FormalSeries.toPowerSeries _ _)).trans
        (FormalHom.ofSeries_mul _ _))
  have h₂ : FormalHom.comp (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap)
      (FormalHom.rTensor Z.V (FormalHom.ofSeries (FormalSeries.toPowerSeries
        (tensorAction X Y R)))) =
      FormalHom.comp (FormalHom.ofSeries (FormalSeries.toPowerSeries
          (tripleActRightInl X Y Z R)))
        (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap) :=
    (congrArg (FormalHom.comp _) (FormalHom.rTensor_ofSeries _)).trans
      (intertwines_assoc_tripleActRightInl X Y Z R)
  have h₃ : FormalHom.comp (FormalHom.const (TensorProduct.leftComm k X.V Y.V Z.V).toLinearMap)
      (FormalHom.ofSeries (FormalSeries.toPowerSeries (tripleActRightInr X Y Z R))) =
      FormalHom.comp (FormalHom.lTensor Y.V (FormalHom.ofSeries (FormalSeries.toPowerSeries
          (tensorAction X Z R))))
        (FormalHom.const (TensorProduct.leftComm k X.V Y.V Z.V).toLinearMap) :=
    (intertwines_leftComm_tripleActRightInr X Y Z R).trans
      (congrArg (FormalHom.comp · _) (FormalHom.lTensor_ofSeries _).symm)
  exact (congrArg (fun b => FormalHom.comp (FormalHom.comp
      (FormalHom.const (TensorProduct.assoc k Y.V Z.V X.V).toLinearMap) b)
      (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap))
      (braidHom_val hR.mul_comul X (tensorObj Δ Y Z))).trans
    ((FormalHom.hexagon_of_intertwines h₁ h₂ h₃ FormalHom.assoc_comp_rTensor_comm
      FormalHom.assoc_comp_comm).trans
      (congrArg₂ (fun u v => FormalHom.comp (FormalHom.comp u
          (FormalHom.const (TensorProduct.assoc k Y.V X.V Z.V).toLinearMap)) v)
        ((FormalHom.lTensor_comp _ _).symm.trans
          (congrArg (FormalHom.lTensor Y.V) (braidHom_val hR.mul_comul X Z).symm))
        ((FormalHom.rTensor_comp _ _).symm.trans
          (congrArg (FormalHom.rTensor Z.V) (braidHom_val hR.mul_comul X Y).symm))))

/-- The second hexagon identity for the braiding morphisms of a universal R-matrix, from
`(Δ ⊗̂ id)(R) = R₁₃ R₂₃`. -/
theorem hexagon_reverse_braidHom (hR : IsUniversalRMatrix k Δ R)
    (X Y Z : TopologicallyFreeModule k A) :
    FormalHom.comp (FormalHom.comp
          (FormalHom.const (TensorProduct.assoc k Z.V X.V Y.V).symm.toLinearMap)
          (braidHom Δ R (tensorObj Δ X Y) Z).1)
        (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).symm.toLinearMap) =
      FormalHom.comp (FormalHom.comp (FormalHom.rTensor Y.V (braidHom Δ R X Z).1)
          (FormalHom.const (TensorProduct.assoc k X.V Z.V Y.V).symm.toLinearMap))
        (FormalHom.lTensor X.V (braidHom Δ R Y Z).1) := by
  have h₁ : FormalHom.ofSeries (FormalSeries.toPowerSeries
      (tensorAction (tensorObj Δ X Y) Z R)) =
      FormalHom.comp
        (FormalHom.ofSeries (FormalSeries.toPowerSeries (tripleActLeftInl X Y Z R)))
        (FormalHom.ofSeries (FormalSeries.toPowerSeries (tripleActLeftInr X Y Z R))) :=
    (congrArg (fun s => FormalHom.ofSeries (FormalSeries.toPowerSeries s))
      (tensorAction_tensorObj_left hR X Y Z)).trans
      ((congrArg FormalHom.ofSeries (map_mul FormalSeries.toPowerSeries _ _)).trans
        (FormalHom.ofSeries_mul _ _))
  have h₂ : FormalHom.comp
      (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).symm.toLinearMap)
      (FormalHom.lTensor X.V (FormalHom.ofSeries (FormalSeries.toPowerSeries
        (tensorAction Y Z R)))) =
      FormalHom.comp (FormalHom.ofSeries (FormalSeries.toPowerSeries
          (tripleActLeftInr X Y Z R)))
        (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).symm.toLinearMap) :=
    (congrArg (FormalHom.comp _) (FormalHom.lTensor_ofSeries _)).trans
      (intertwines_assoc_symm_tripleActLeftInr X Y Z R)
  have h₃ : FormalHom.comp
      (FormalHom.const (TensorProduct.rightComm k X.V Y.V Z.V).toLinearMap)
      (FormalHom.ofSeries (FormalSeries.toPowerSeries (tripleActLeftInl X Y Z R))) =
      FormalHom.comp (FormalHom.rTensor Y.V (FormalHom.ofSeries (FormalSeries.toPowerSeries
          (tensorAction X Z R))))
        (FormalHom.const (TensorProduct.rightComm k X.V Y.V Z.V).toLinearMap) :=
    (intertwines_rightComm_tripleActLeftInl X Y Z R).trans
      (congrArg (FormalHom.comp · _) (FormalHom.rTensor_ofSeries _).symm)
  exact (congrArg (fun b => FormalHom.comp (FormalHom.comp
      (FormalHom.const (TensorProduct.assoc k Z.V X.V Y.V).symm.toLinearMap) b)
      (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).symm.toLinearMap))
      (braidHom_val hR.mul_comul (tensorObj Δ X Y) Z)).trans
    ((FormalHom.hexagon_of_intertwines h₁ h₂ h₃ FormalHom.assoc_symm_comp_lTensor_comm
      FormalHom.assoc_symm_comp_comm).trans
      (congrArg₂ (fun u v => FormalHom.comp (FormalHom.comp u
          (FormalHom.const (TensorProduct.assoc k X.V Z.V Y.V).symm.toLinearMap)) v)
        ((FormalHom.rTensor_comp _ _).symm.trans
          (congrArg (FormalHom.rTensor Y.V) (braidHom_val hR.mul_comul X Z).symm))
        ((FormalHom.lTensor_comp _ _).symm.trans
          (congrArg (FormalHom.lTensor X.V) (braidHom_val hR.mul_comul Y Z).symm))))

end Hexagon

section Braided

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k⟦X⟧ A]
  {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {R : completedTensor k A A}
  {ε : A →ₐ[k⟦X⟧] k⟦X⟧}

/-- The braided monoidal category of topologically free modules over a bialgebra over `k⟦X⟧`
with a universal R-matrix `R`: the braiding of `X` and `Y` is `braidHom Δ R X Y`, the action of
`R` followed by the exchange of the factors. -/
@[instance_reducible]
noncomputable def braidedCategory (hΔ : IsBialgebra k Δ ε) (hR : IsUniversalRMatrix k Δ R) :
    @BraidedCategory (TopologicallyFreeModule k A) _ (monoidalCategory hΔ) :=
  letI := monoidalCategory hΔ
  { braiding := braidIso hR
    braiding_naturality_right := fun X {_ _} f => braidHom_naturality_right Δ R X f
    braiding_naturality_left := fun {_ _} f Z => braidHom_naturality_left Δ R f Z
    hexagon_forward := fun X Y Z => Subtype.ext (hexagon_forward_braidHom hR X Y Z)
    hexagon_reverse := fun X Y Z => Subtype.ext (hexagon_reverse_braidHom hR X Y Z) }

/-- The topologically free modules over a bialgebra over `k⟦X⟧` with a universal R-matrix `R`
form a braided monoidal category: the tensor product, the unit and the constraints are those of
`monoidalStruct`, and the braiding is `braidHom Δ R`. -/
theorem exists_braidedCategory (hΔ : IsBialgebra k Δ ε) (hR : IsUniversalRMatrix k Δ R) :
    ∃ (M : MonoidalCategory (TopologicallyFreeModule k A))
      (B : @BraidedCategory (TopologicallyFreeModule k A) _ M),
      M.toMonoidalCategoryStruct = monoidalStruct hΔ ∧
        ∀ X Y : TopologicallyFreeModule k A,
          HEq (@BraidedCategory.braiding (TopologicallyFreeModule k A) _ M B X Y).hom
            (braidHom Δ R X Y) :=
  ⟨monoidalCategory hΔ, braidedCategory hΔ hR, rfl, fun _ _ => HEq.rfl⟩

end Braided

end Hadic.TopologicallyFreeModule
