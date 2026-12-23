/-
Restriction of representations is a symmetric monoidal functor.
-/
import Canon.Lemmas.Links2.GroupFunctor.SameAction
import Canon.Published2.GroupFunctor.Restrict

/-!
# Restriction is symmetric monoidal

The restriction of a tensor product of representations along a morphism of group functors is the
tensor product of the restrictions, on the same module.  This makes restriction a symmetric monoidal
functor.

* `Published2.GroupFunctor.Rep.restrictUnit`, `Published2.GroupFunctor.Rep.restrictTensor`: the
  identities of the modules as isomorphisms of representations.
* `Published2.GroupFunctor.Rep.braidedRestrict`: restriction is symmetric monoidal.
-/

universe u

open CategoryTheory MonoidalCategory

noncomputable section

namespace Published2.GroupFunctor.Rep

variable {k : Type u} [CommRing k] {G H K : CommAlgCat.{u} k ⥤ GrpCat.{u}}

/-- The unit is the restriction of the unit. -/
def restrictUnit (α : H ⟶ G) : 𝟙_ (Rep H) ≅ (restrict α).obj (𝟙_ (Rep G)) :=
  isoOfAct _ _ fun _ _ => rfl

/-- The tensor product of restrictions is the restriction of the tensor product. -/
def restrictTensor (α : H ⟶ G) (V W : Rep G) :
    (restrict α).obj V ⊗ (restrict α).obj W ≅ (restrict α).obj (V ⊗ W) :=
  isoOfAct _ _ fun _ _ => rfl

variable (α : H ⟶ G)

/-- The isomorphisms for tensor products are natural in the first representation. -/
theorem restrictTensor_natural_left {V V' : Rep G} (f : V ⟶ V') (W : Rep G) :
    (restrict α).map f ▷ (restrict α).obj W ≫ (restrictTensor α V' W).hom =
      (restrictTensor α V W).hom ≫ (restrict α).map (f ▷ W) :=
  hom_ext (TensorProduct.ext' fun _ _ => rfl)

/-- The isomorphisms for tensor products are natural in the second representation. -/
theorem restrictTensor_natural_right {V V' : Rep G} (W : Rep G) (f : V ⟶ V') :
    (restrict α).obj W ◁ (restrict α).map f ≫ (restrictTensor α W V').hom =
      (restrictTensor α W V).hom ≫ (restrict α).map (W ◁ f) :=
  hom_ext (TensorProduct.ext' fun _ _ => rfl)

/-- The isomorphisms for tensor products respect the left unit. -/
theorem leftUnitor_restrict (V : Rep G) : (λ_ ((restrict α).obj V)).hom =
    (restrictUnit α).hom ▷ (restrict α).obj V ≫ (restrictTensor α _ V).hom ≫
      (restrict α).map (λ_ V).hom :=
  hom_ext (TensorProduct.ext' fun _ _ => rfl)

/-- The isomorphisms for tensor products respect the right unit. -/
theorem rightUnitor_restrict (V : Rep G) : (ρ_ ((restrict α).obj V)).hom =
    (restrict α).obj V ◁ (restrictUnit α).hom ≫ (restrictTensor α V _).hom ≫
      (restrict α).map (ρ_ V).hom :=
  hom_ext (TensorProduct.ext' fun _ _ => rfl)

/-- The isomorphisms for tensor products respect the associativity. -/
theorem restrictTensor_assoc (V W U : Rep G) :
    (restrictTensor α V W).hom ▷ (restrict α).obj U ≫ (restrictTensor α _ U).hom ≫
        (restrict α).map (α_ V W U).hom =
      (α_ _ _ _).hom ≫ (restrict α).obj V ◁ (restrictTensor α W U).hom ≫
        (restrictTensor α V _).hom :=
  hom_ext (TensorProduct.ext_threefold (R := k) (M := V) (N := W) (P := U) fun _ _ _ => rfl)

/-- Restriction is a monoidal functor. -/
instance monoidalRestrict : (restrict α).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := restrictUnit α
      μIso := restrictTensor α
      μIso_hom_natural_left := restrictTensor_natural_left α
      μIso_hom_natural_right := restrictTensor_natural_right α
      associativity := restrictTensor_assoc α
      left_unitality := leftUnitor_restrict α
      right_unitality := rightUnitor_restrict α }

/-- Restriction is a symmetric monoidal functor. -/
instance braidedRestrict : (restrict α).Braided where
  braided V W := (hom_ext (TensorProduct.ext' fun _ _ => rfl) :
    (restrictTensor α V W).hom ≫ (restrict α).map (β_ V W).hom =
      (β_ _ _).hom ≫ (restrictTensor α W V).hom)

/-- The isomorphism for the unit along a composite. -/
theorem restrictUnit_comp (β : K ⟶ H) : (restrictUnit (β ≫ α)).hom =
    (restrictUnit β).hom ≫ (restrict β).map (restrictUnit α).hom :=
  hom_ext rfl

/-- The isomorphisms for tensor products along a composite. -/
theorem restrictTensor_comp (β : K ⟶ H) (V W : Rep G) : (restrictTensor (β ≫ α) V W).hom =
    (restrictTensor β ((restrict α).obj V) ((restrict α).obj W)).hom ≫
      (restrict β).map (restrictTensor α V W).hom :=
  hom_ext (TensorProduct.ext' fun _ _ => rfl)

end Published2.GroupFunctor.Rep
