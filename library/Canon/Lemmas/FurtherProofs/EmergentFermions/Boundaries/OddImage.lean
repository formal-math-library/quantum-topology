/-
The image of the odd object under an equivalence of marked objects.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Obstruction.Invertible
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.CentralizesRelated
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.UnitFromRelated
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.Central
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.InverseObjects
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.OddHom

/-!
# The image of the odd object

Let `s` and `s'` be involutions of the units of fusion 2-categories `C` and `D`. The odd object is
the unit with the negative of the unit mark. Let `Φ` be a homomorphism from the marked objects of
`C` to those of `D` that is an equivalence on the categories of 1-morphisms. Suppose that `s`
exchanges with itself by the sign and that every simple 1-morphism of the unit of `C` is isomorphic
to the identity or to `s`. If the image of the odd object is equivalent to an object that
centralizes the centre of `D`, then the odd object has a nonzero 1-morphism to it.

* `FurtherProofs.EmergentFermions.exists_hom_image_oddObject`
-/

universe w₀ w w₁ w₂ w₃ v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory Bicategory Limits HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod

namespace FurtherProofs.EmergentFermions

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {M : Type u₂} [Bicategory.{w₂, v₂} M] {C : MonoidalBicategory M}
  {D : Type u₃} [Bicategory.{w₃, v₃} D] {MD : MonoidalBicategory D}

variable {k : Type w₀} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]
  {U : CentreUnit C} {s : (unitBraided U).obj ⟶ (unitBraided U).obj}
  {μ : s ≫ s ≅ 𝟙 (unitBraided U).obj}
  {U' : CentreUnit MD} {s' : (unitBraided U').obj ⟶ (unitBraided U').obj}
  {μ' : s' ≫ s' ≅ 𝟙 (unitBraided U').obj} {K : CentralHomomorphism Br MD}
  {m' : ∀ z, (marked μ').Mark (K.obj z)} (hm' : (marked μ').Lifts K m')
  {Φ : MonoidalHomomorphismData (marked μ).monoidal.tensorUnit (marked μ').monoidal.tensorUnit}
  [∀ a b : (marked μ).Obj, (Φ.toPseudofunctor.mapFunctor a b).IsEquivalence]

/-- **The odd object meets the image of the odd object.** -/
theorem exists_hom_image_oddObject (hC : IsFusionTwoCategory k C) (hD : IsFusionTwoCategory k MD)
    (hK : K.IsDrinfeldCentre) {Γ : Type} [Group Γ] [Finite Γ]
    {R : Γ → D} (hR : ∀ g, Simple (𝟙 (R g)))
    (hR' : ∀ X : D, Simple (𝟙 X) → ∃ g, Nonempty (Bicategory.Equivalence X (R g)))
    (h₁ : ∃ e : MD.tensorUnit.unit ⟶ R 1, Bicategory.IsEquivalence e)
    (p : ∀ a b, MD.tensorObj (R a) (R b) ⟶ R (a * b)) (hp : ∀ a b, Bicategory.IsEquivalence (p a b))
    (hs : ∀ θ, (C.tensorUnit.endSwap θ s s).hom = -𝟙 (s ≫ s))
    (hend : ∀ f : C.tensorUnit.unit ⟶ C.tensorUnit.unit, Simple f →
      Nonempty (f ≅ 𝟙 _) ∨ Nonempty (f ≅ s))
    {n : HalfBraided (marked μ').monoidal} (hn : Centralizes hm'.central n)
    (e : Bicategory.Equivalence n.obj (Φ.obj (oddObject μ hC.isLinear))) :
    ∃ y : oddObject μ' hD.isLinear ⟶ Φ.obj (oddObject μ hC.isLinear), ¬ IsZero y := by
  have := hD.isLinear.toLocallyLinear
  let m := oddObject μ hC.isLinear
  have : Simple (𝟙 m) := (simple_id_marked_iff hC).2 hC.simple_unit
  have : Simple (𝟙 (Φ.obj m)) :=
    @Simple.of_iso _ _ _ _ _ (simple_obj (Φ.toPseudofunctor.mapFunctor m m) (𝟙 m)) (Φ.mapId m).symm
  have hn' : Simple (𝟙 n.obj) :=
    Reduction.simple_id_of_equivalent ⟨e.hom, e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩
  obtain ⟨x, hx⟩ := exists_hom_unit_of_related hD hK hR hR' h₁ p hp
    ((simple_id_marked_iff hD).1 hn') fun φ => congrArg Restriction.Cell.val
      (hn.related (f := _) (g := _) ⟨φ⟩)
  have he {c : (marked μ').Obj} {y : c ⟶ n.obj} (hy : ¬ IsZero y) : ¬ IsZero (y ≫ e.hom) :=
    fun h => hy ((isZero_comp_left k h e.inv).of_iso
      ((ρ_ y).symm ≪≫ whiskerLeftIso y e.unit ≪≫ (α_ _ _ _).symm))
  obtain ⟨y, hy⟩ | ⟨y, hy⟩ := exists_hom_unitObj_or_oddObject (μ := μ') hD n.obj hx
  · let F := Φ.toPseudofunctor.mapFunctor (marked μ).unitObj m
    have h : IsZero (Φ.ι.inv ≫ y ≫ e.hom) :=
      (F.map_isZero (isZero_unitObj_oddObject hC hs hend (F.objPreimage _))).of_iso
        (F.objObjPreimageIso _).symm
    exact absurd ((isZero_comp_right k Φ.ι.hom h).of_iso
      ((λ_ _).symm ≪≫ whiskerRightIso Φ.ι.unit _ ≪≫ α_ _ _ _)) (he hy)
  · exact ⟨y ≫ e.hom, he hy⟩

end FurtherProofs.EmergentFermions
