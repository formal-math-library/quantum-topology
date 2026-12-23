/-
Duals in the products of the categories of regions.
-/
import Canon.DefectTQFT.RTDefect.RegionProduct
import Canon.Lemmas.CategoryTheory.ExactPairingBiproduct
import Canon.Lemmas.CategoryTheory.MonoidalDual

/-!
# Duals in products of regions

The regions have duals, every object of their product is a finite direct sum of tensor products of
objects of the regions, and so it has a dual.

## Main results

* `DefectTQFT.RTDefect.RegionProduct.instRightRigidCategory`
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

/-- A tensor product of objects with right duals has a right dual. -/
theorem nonempty_hasRightDual_orderedTensor {D : Type u} [Category.{v} D] [MonoidalCategory D] :
    ∀ {m : ℕ} (Z : Fin m → D), (∀ a, Nonempty (HasRightDual (Z a))) →
      Nonempty (HasRightDual (orderedTensor Z))
  | 0, _, _ => ⟨(inferInstance : HasRightDual (𝟙_ D))⟩
  | _ + 1, Z, h => by
    have := (h 0).some
    have := (nonempty_hasRightDual_orderedTensor (fun a => Z a.succ) fun a => h a.succ).some
    exact ⟨hasRightDualTensor⟩

namespace RegionProduct

variable {k : Type v} [Field k] {n : ℕ} {C : Fin n → Type u}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)]
  {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)} (E : RegionProduct k θ)

/-- Every object of the product has a right dual. -/
theorem nonempty_hasRightDual (Z : E.carrier) : Nonempty (HasRightDual Z) := by
  obtain ⟨m, X, b, ⟨hb⟩, ⟨e⟩⟩ := E.exists_biproduct Z
  have := E.hasFiniteBiproducts
  refine nonempty_hasRightDual_of_decomposition
    (fun a => nonempty_hasRightDual_orderedTensor (fun i => (E.slot i).obj (X a i)) fun i => ?_)
    (fun a => b.ι a ≫ e.hom) (fun a => e.inv ≫ b.π a) (fun a => ?_) (fun a c hac => ?_) ?_
  · have := (E.nonempty_rightRigidCategory i).some
    exact ⟨{ rightDual := (E.slot i).obj (X a i)ᘁ
             exact := Functor.Monoidal.mapExactPairing (E.slot i) _ _ }⟩
  · simp
  · simp [b.ι_π, hac]
  · simpa [Preadditive.sum_comp, Preadditive.comp_sum] using
      congrArg (e.inv ≫ · ≫ e.hom) (Limits.IsBilimit.total hb)

/-- The right duals of the objects of the product, which are unique up to isomorphism. -/
instance instRightRigidCategory : RightRigidCategory E.carrier where
  rightDual Z := (E.nonempty_hasRightDual Z).some

end RegionProduct

end DefectTQFT.RTDefect

end
