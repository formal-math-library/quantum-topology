/-
The fundamental group of a product.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Product
import Mathlib.Algebra.Group.Prod

/-!
# The fundamental group of a product

The fundamental group of a product of two spaces is the product of the fundamental groups.

## Main definitions and results

* `FundamentalGroup.prodMulEquiv x y`: the isomorphism
  `FundamentalGroup (X × Y) (x, y) ≃* FundamentalGroup X x × FundamentalGroup Y y` whose
  components are induced by the two projections.
* `FundamentalGroup.prodMulEquiv_mk_prod`: the class of a product of two loops goes to the pair
  of their classes.
* `FundamentalGroup.prodMulEquiv_map_inl`, `FundamentalGroup.prodMulEquiv_map_inr`: the slice
  inclusions `a ↦ (a, y)` and `b ↦ (x, b)` induce `α ↦ (α, 1)` and `β ↦ (1, β)`.
* `FundamentalGroup.fstMulEquiv`: if the second factor is simply connected, the first projection
  induces an isomorphism of fundamental groups.
* `SimplyConnectedSpace.prod`: a product of two simply connected spaces is simply connected.
-/

open Topology unitInterval

namespace FundamentalGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The fundamental group of a product is the product of the fundamental groups; the two
components are the maps induced by the projections. -/
noncomputable def prodMulEquiv (x : X) (y : Y) :
    FundamentalGroup (X × Y) (x, y) ≃* FundamentalGroup X x × FundamentalGroup Y y where
  toFun α := (fromPath (Path.Homotopic.projLeft (toPath α)),
    fromPath (Path.Homotopic.projRight (toPath α)))
  invFun β := fromPath (Path.Homotopic.prod (toPath β.1) (toPath β.2))
  left_inv α := Path.Homotopic.prod_projLeft_projRight (toPath α)
  right_inv β := Prod.ext (Path.Homotopic.projLeft_prod (toPath β.1) (toPath β.2))
    (Path.Homotopic.projRight_prod (toPath β.1) (toPath β.2))
  map_mul' α β := Prod.ext
    ((map ContinuousMap.fst (x, y)).map_mul α β) ((map ContinuousMap.snd (x, y)).map_mul α β)

/-- The first component of `prodMulEquiv` is the map induced by the first projection. -/
theorem prodMulEquiv_fst (x : X) (y : Y) (α : FundamentalGroup (X × Y) (x, y)) :
    (prodMulEquiv x y α).1 = map ContinuousMap.fst (x, y) α := rfl

/-- The second component of `prodMulEquiv` is the map induced by the second projection. -/
theorem prodMulEquiv_snd (x : X) (y : Y) (α : FundamentalGroup (X × Y) (x, y)) :
    (prodMulEquiv x y α).2 = map ContinuousMap.snd (x, y) α := rfl

/-- The class of a product of two loops corresponds to the pair of their classes. -/
theorem prodMulEquiv_mk_prod {x : X} {y : Y} (γ : Path x x) (δ : Path y y) :
    prodMulEquiv x y (fromPath (Path.Homotopic.Quotient.mk (γ.prod δ))) =
      (fromPath (Path.Homotopic.Quotient.mk γ), fromPath (Path.Homotopic.Quotient.mk δ)) := by
  have h : fromPath (Path.Homotopic.Quotient.mk (γ.prod δ)) =
      (prodMulEquiv x y).symm
        (fromPath (Path.Homotopic.Quotient.mk γ), fromPath (Path.Homotopic.Quotient.mk δ)) := rfl
  rw [h, MulEquiv.apply_symm_apply]

/-- The class of a loop in a product corresponds to the pair of classes of its two
coordinate loops. -/
theorem prodMulEquiv_mk {x : X} {y : Y} (γ : Path (x, y) (x, y)) :
    prodMulEquiv x y (fromPath (Path.Homotopic.Quotient.mk γ)) =
      (fromPath (Path.Homotopic.Quotient.mk (γ.map continuous_fst)),
        fromPath (Path.Homotopic.Quotient.mk (γ.map continuous_snd))) := rfl

/-- The slice inclusion `a ↦ (a, y)` of the first factor. -/
def sliceLeft (y : Y) : C(X, X × Y) := ⟨fun a => (a, y), by fun_prop⟩

/-- The slice inclusion `b ↦ (x, b)` of the second factor. -/
def sliceRight (x : X) : C(Y, X × Y) := ⟨fun b => (x, b), by fun_prop⟩

/-- The slice inclusion `a ↦ (a, y)` induces `α ↦ (α, 1)` on fundamental groups. -/
theorem prodMulEquiv_map_inl (x : X) (y : Y) (α : FundamentalGroup X x) :
    prodMulEquiv x y (map (sliceLeft y) x α) = (α, 1) := by
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (toPath α)
  refine Prod.ext ?_ ?_
  · show fromPath (Path.Homotopic.Quotient.mk
      ((γ.map (sliceLeft y).continuous).map continuous_fst)) = _
    congr 2
  · show fromPath (Path.Homotopic.Quotient.mk
      ((γ.map (sliceLeft y).continuous).map continuous_snd)) =
      fromPath (Path.Homotopic.Quotient.mk (Path.refl y))
    congr 2

/-- The slice inclusion `b ↦ (x, b)` induces `β ↦ (1, β)` on fundamental groups. -/
theorem prodMulEquiv_map_inr (x : X) (y : Y) (β : FundamentalGroup Y y) :
    prodMulEquiv x y (map (sliceRight x) y β) = (1, β) := by
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (toPath β)
  refine Prod.ext ?_ ?_
  · show fromPath (Path.Homotopic.Quotient.mk
      ((γ.map (sliceRight x).continuous).map continuous_fst)) =
      fromPath (Path.Homotopic.Quotient.mk (Path.refl x))
    congr 2
  · show fromPath (Path.Homotopic.Quotient.mk
      ((γ.map (sliceRight x).continuous).map continuous_snd)) = _
    congr 2

/-- If the second factor is simply connected, the first projection induces an isomorphism of
fundamental groups. -/
noncomputable def fstMulEquiv [SimplyConnectedSpace Y] (x : X) (y : Y) :
    FundamentalGroup (X × Y) (x, y) ≃* FundamentalGroup X x where
  toFun α := (prodMulEquiv x y α).1
  invFun α := map (sliceLeft y) x α
  left_inv α := by
    apply (prodMulEquiv x y).injective
    rw [prodMulEquiv_map_inl]
    exact Prod.ext rfl (Subsingleton.elim _ _)
  right_inv α := congrArg Prod.fst (prodMulEquiv_map_inl x y α)
  map_mul' α β := by rw [map_mul, Prod.fst_mul]

/-- The isomorphism `fstMulEquiv` is the map induced by the first projection. -/
theorem fstMulEquiv_apply [SimplyConnectedSpace Y] (x : X) (y : Y)
    (α : FundamentalGroup (X × Y) (x, y)) :
    fstMulEquiv x y α = map ContinuousMap.fst (x, y) α := rfl

/-- The inverse of `fstMulEquiv` is the map induced by the slice inclusion `a ↦ (a, y)`. -/
theorem fstMulEquiv_symm_apply [SimplyConnectedSpace Y] (x : X) (y : Y)
    (α : FundamentalGroup X x) :
    (fstMulEquiv x y).symm α = map (sliceLeft y) x α := rfl

/-- If the second factor is simply connected, a loop in the product is null-homotopic as soon
as its first coordinate loop is. -/
theorem eq_one_of_map_fst_eq_one [SimplyConnectedSpace Y] {x : X} {y : Y}
    {α : FundamentalGroup (X × Y) (x, y)} (h : map ContinuousMap.fst (x, y) α = 1) : α = 1 := by
  apply (fstMulEquiv x y).injective
  rw [map_one]
  exact h

end FundamentalGroup

/-- A product of two simply connected spaces is simply connected. -/
theorem SimplyConnectedSpace.prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y] : SimplyConnectedSpace (X × Y) := by
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨inferInstance, ?_⟩
  rintro ⟨x, y⟩ γ
  have h : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl (x, y))) :=
    (FundamentalGroup.prodMulEquiv x y).injective (Subsingleton.elim _ _)
  exact Quotient.exact h
