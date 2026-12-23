/-
Compatible 1-morphisms from the unit, over a fusion 2-category without line operators.
-/
import Canon.Lemmas.HigherFusion.CentreNondegenerate.CompatibleLifts
import Canon.Lemmas.HigherFusion.CentreNondegenerate.DenseImages
import Canon.Lemmas.HigherFusion.CentreNondegenerate.MeetUnit

/-!
# Bosonic boundaries

Let the unit of a fusion 2-category have no simple endomorphism but the identity. The images of its
Drinfeld centre are dense, so that all 1-morphisms between images of objects of the sylleptic centre
come from compatible ones. So the unit meets every object of the sylleptic centre by compatible
1-morphisms.

## Main result

* `HigherFusion.CentreNondegenerate.exists_isCompatible_of_simple_iso`
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory Limits FarTopology.Fusion

namespace HigherFusion.CentreNondegenerate

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {D : Type u₂} [Bicategory.{w₂, v₂} D] {MD : MonoidalBicategory D}
  {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] [∀ a b : D, Preadditive (a ⟶ b)]
  [∀ a b : D, Linear k (a ⟶ b)] [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear k (a ⟶ b)]

/-- **The unit meets the objects of the sylleptic centre** by compatible 1-morphisms, if the unit of
the fusion 2-category has no simple endomorphism but the identity. -/
theorem exists_isCompatible_of_simple_iso (hD : IsFusionTwoCategory k MD)
    (hB : IsLinearDrinfeldCentre Br k MD)
    (hΩ : ∀ s : MD.tensorUnit.unit ⟶ MD.tensorUnit.unit, Simple s → Nonempty (s ≅ 𝟙 _))
    {a₀ : SyllepticCentre Br} (ha₀ : a₀.obj = MZ.tensorUnit.unit) (a : SyllepticCentre Br)
    (e : a.obj ⟶ a.obj) (he : ¬ IsZero e) (r : Nonempty (Retract e (𝟙 a.obj))) :
    ∃ w : a₀.obj ⟶ a.obj, SyllepticCentre.IsCompatible a₀ a w ∧ ¬ IsZero (w ≫ e) := by
  obtain ⟨-, -, K, hK, hl⟩ := id hB
  obtain ⟨w₀, hw₀⟩ : ∃ w : a₀.obj ⟶ a.obj, ¬ IsZero (w ≫ e) :=
    ha₀ ▸ exists_hom_of_syllepticCentre hD hB a e he r
  obtain ⟨hcov, hmor⟩ := exists_dense hD hΩ hK
  obtain ⟨w, hw, ⟨i⟩⟩ := exists_isCompatible hD.isLinear hK hcov hmor (K.map w₀)
  have := hK.isEquivalence_lift
  have := hl.additive a₀.obj a.obj
  refine ⟨w, hw, fun h => hw₀ ((IsZero.iff_id_eq_zero _).2
    ((K.lift a₀.obj a.obj).map_injective (Subtype.ext (IsZero.eq_of_src ?_ _ _))))⟩
  exact ((K.mapFunctor a₀.obj a.obj).map_isZero h).of_iso (K.mapComp w₀ e ≪≫
    whiskerRightIso i (K.map e) ≪≫ (K.mapComp w e).symm)

end HigherFusion.CentreNondegenerate
