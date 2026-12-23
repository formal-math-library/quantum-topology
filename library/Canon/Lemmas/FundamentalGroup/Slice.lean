/-
Fundamental groups of slices of a product.
-/
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.BasePoint

/-!
# Fundamental groups of slices of a product

How the fundamental group of a subset of a product `X × Y` of the form `X × {y₀}` or `X × s`
sits in the fundamental group of the product.

## Main results

* `FundamentalGroup.map_eq_one_of_forall_eq`: a constant map is trivial on fundamental groups.
* `FundamentalGroup.range_map_subtype_snd_eq`: the image of the fundamental group of the slice
  `X × {y₀}` is the kernel of the map induced by the second projection.
* `FundamentalGroup.surjective_map_subtype_of_snd_mem`: if `Y` is simply connected, the
  inclusion of `X × s` induces a surjection of fundamental groups.
-/

open Topology unitInterval

namespace FundamentalGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A constant map induces the trivial map on fundamental groups. -/
theorem map_eq_one_of_forall_eq (f : C(X, Y)) {y₀ : Y} (h : ∀ a, f a = y₀) (x : X)
    (α : FundamentalGroup X x) : map f x α = 1 := by
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (toPath α)
  show fromPath (Path.Homotopic.Quotient.mk (γ.map f.continuous)) =
    fromPath (Path.Homotopic.Quotient.mk (Path.refl (f x)))
  congr 2
  ext t
  simp [h]

/-- The slice `X × {y₀}` of a product: the image of its fundamental group in that of the
product is the kernel of the map induced by the second projection. -/
theorem range_map_subtype_snd_eq (y₀ : Y) (a : {p : X × Y | p.2 = y₀}) :
    (map ⟨((↑) : {p : X × Y | p.2 = y₀} → X × Y), continuous_subtype_val⟩ a).range =
      (map ContinuousMap.snd (a : X × Y)).ker := by
  obtain ⟨⟨x, y⟩, hy⟩ := a
  obtain rfl : y = y₀ := hy
  ext α
  rw [MonoidHom.mem_range, MonoidHom.mem_ker]
  constructor
  · rintro ⟨β, rfl⟩
    exact (map_comp_apply ContinuousMap.snd _ _ β).symm.trans
      (map_eq_one_of_forall_eq _ (y₀ := y) (fun p => p.2) _ β)
  · intro h
    let j : C(X, {p : X × Y | p.2 = y}) := ⟨fun b => ⟨(b, y), rfl⟩, by fun_prop⟩
    refine ⟨map j x (map ContinuousMap.fst (x, y) α), ?_⟩
    refine (map_comp_apply _ j x _).symm.trans ?_
    show map (sliceLeft y) x (map ContinuousMap.fst (x, y) α) = α
    apply (prodMulEquiv x y).injective
    exact (prodMulEquiv_map_inl x y _).trans (Prod.ext rfl h.symm)

/-- In a product `X × Y` with `Y` simply connected, every subset `X × s` carries the whole
fundamental group: the map induced by its inclusion is surjective. -/
theorem surjective_map_subtype_of_snd_mem [SimplyConnectedSpace Y] (s : Set Y)
    (a : {p : X × Y | p.2 ∈ s}) :
    Function.Surjective
      (map ⟨((↑) : {p : X × Y | p.2 ∈ s} → X × Y), continuous_subtype_val⟩ a) := by
  obtain ⟨⟨x, y⟩, hy⟩ := a
  intro α
  let j : C(X, {p : X × Y | p.2 ∈ s}) := ⟨fun b => ⟨(b, y), hy⟩, by fun_prop⟩
  refine ⟨map j x (map ContinuousMap.fst (x, y) α), ?_⟩
  refine (map_comp_apply _ j x _).symm.trans ?_
  exact (fstMulEquiv x y).symm_apply_apply α

end FundamentalGroup
