/-
Covers of objects and tensor products.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.Cover

/-!
# Covers and tensor products

Covers that split after two pseudofunctors to a linear monoidal 2-category split after the tensor
product of the pseudofunctors, and covers that split after a pseudofunctor split after its composite
with one that is additive on 2-morphisms.

* `FurtherProofs.EmergentFermions.ObjectCover.Splits.tensor`,
  `FurtherProofs.EmergentFermions.ObjectCover.Splits.comp`: these statements.
-/

universe w w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {L : Type u₂} [Bicategory.{w₂, v₂} L]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] [∀ a b : D, Preadditive (a ⟶ b)]

section Tensor

variable {k : Type w} [Field k] [∀ a b : D, Linear k (a ⟶ b)] {MD : MonoidalBicategory D}

/-- The tensor product of two sums of 2-morphisms is the sum of the tensor products. -/
theorem tensorHom₂_sum_sum (hMD : MD.IsLinear k) {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a a' b b' : D} {f g : a ⟶ a'} {f' g' : b ⟶ b'} (η : ι → (f ⟶ g)) (θ : κ → (f' ⟶ g')) :
    ∑ p : ι × κ, MD.tensorHom₂ (η p.1) (θ p.2) = MD.tensorHom₂ (∑ i, η i) (∑ j, θ j) := by
  rw [Fintype.sum_prod_type, tensorHom₂_sum hMD]
  exact Finset.sum_congr rfl fun i _ ↦ (map_sum (AddMonoidHom.mk'
    (fun t : f' ⟶ g' ↦ MD.tensorHom₂ (η i) t)
    fun x y ↦ by simpa using hMD.map₂_add_smul_right (η i) x y 1) _ _).symm

/-- Covers that split after two pseudofunctors split after their tensor product. -/
theorem ObjectCover.Splits.tensor (hMD : MD.IsLinear k) {ι ι' : Type*} {R : ι → M} {R' : ι' → L}
    {X : M} {Y : L} {c : ObjectCover R X} {d : ObjectCover R' Y} {F : M ⥤ᵖ D} {F' : L ⥤ᵖ D}
    (hc : c.Splits F) (hd : d.Splits F') : (c.prod d).Splits ((F.prod F').comp MD.tensor) := by
  have h := tensorHom₂_sum_sum hMD (fun i ↦ F.map₂ (c.part i)) fun j ↦ F'.map₂ (d.part j)
  rw [show ∑ i, F.map₂ (c.part i) = _ from hc, show ∑ j, F'.map₂ (d.part j) = _ from hd] at h
  exact h.trans (MD.tensor.map₂_id _)

end Tensor

/-- Covers that split after a pseudofunctor split after its composite with an additive one. -/
theorem ObjectCover.Splits.comp [∀ a b : M, Preadditive (a ⟶ b)] {ι : Type*} {R : ι → L} {X : L}
    {c : ObjectCover R X} {F : L ⥤ᵖ M} (hc : c.Splits F) (G : M ⥤ᵖ D)
    [∀ a b : M, (G.mapFunctor a b).Additive] : c.Splits (F.comp G) :=
  ((G.mapFunctor _ _).map_sum (fun i ↦ F.map₂ (c.part i)) Finset.univ).symm.trans
    ((congrArg G.map₂ hc).trans (G.map₂_id _))

end FurtherProofs.EmergentFermions

end
