/-
Objects that meet all simple objects of a finite semisimple 2-category cover.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Components
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.Cover

/-!
# Covers by simple objects

Every object of a finite semisimple 2-category is a direct sum of simple objects. So a family of
objects to which all simple objects are equivalent covers
(`FurtherProofs.EmergentFermions.exists_cover_of_simple`).
-/

universe w w₁ v₁ u₁ u₂

open CategoryTheory Bicategory Limits HigherFusion

namespace FurtherProofs.EmergentFermions

variable {D : Type u₁} [Bicategory.{w₁, v₁} D] [∀ a b : D, Preadditive (a ⟶ b)] {k : Type w}
  [Field k] [IsAlgClosed k] [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D] {ι : Type u₂}

/-- Objects that meet all simple objects cover. -/
theorem exists_cover_of_simple (hD : IsFiniteSemisimpleTwoCategory D k) {R : ι → D}
    (hR : ∀ X : D, Simple (𝟙 X) → ∃ i, Nonempty (Bicategory.Equivalence X (R i))) (X : D) :
    ∃ c : ObjectCover R X, ∑ i, c.part i = 𝟙 (𝟙 X) := by
  obtain ⟨S⟩ := exists_simpleSummands hD X
  choose x e using fun i => hR (S.obj i) (S.simple i)
  let e i := (e i).some
  let m (i : Fin S.n) : S.ρ i ≫ S.ι i ≅ (S.ρ i ≫ (e i).hom) ≫ (e i).inv ≫ S.ι i :=
    whiskerLeftIso _ ((λ_ _).symm ≪≫ whiskerRightIso (e i).unit _ ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm
  refine ⟨{ index := Fin S.n, obj := x, point := fun i => (e i).inv ≫ S.ι i,
            back := fun i => S.ρ i ≫ (e i).hom,
            sec := fun i => S.ptIso.inv ≫ S.bicone.π i ≫ (m i).hom,
            ret := fun i => (m i).inv ≫ S.bicone.ι i ≫ S.ptIso.hom }, ?_⟩
  have h := S.ptIso.inv ≫= IsBilimit.total S.isBilimit =≫ S.ptIso.hom
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc, Category.id_comp,
    Iso.inv_hom_id] at h
  refine (Finset.sum_congr rfl fun (i : Fin S.n) _ => ?_).trans h
  change (S.ptIso.inv ≫ S.bicone.π i ≫ (m i).hom) ≫ (m i).inv ≫ S.bicone.ι i ≫ S.ptIso.hom = _
  simp

end FurtherProofs.EmergentFermions
