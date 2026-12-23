/-
The objects of a monoidal category that absorb a direct summand of the unit.
-/
import Canon.BraidedDualizability.BrFus.Proofs.Closure.Products
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Invertible.Splitting
import Mathlib.CategoryTheory.Monoidal.Center

/-!
# The column of a direct summand of the unit

Let `U` be a direct summand of the unit of a monoidal category.  The objects `x` with `x ⊗ U = x`
are kept by tensoring on the left and by tensoring with central objects.  Tensoring with `U` is both
the left and the right adjoint of their inclusion, so in a multifusion category they form a finite
semisimple category.

## Main definitions

* `FurtherProofs.WittPowers.absorbing p`: the objects that absorb the morphism `p`.

## Main results

* `FurtherProofs.WittPowers.exists_isIndFiniteSemisimple_absorbing`: semisimplicity.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace FurtherProofs.WittPowers

section

variable {C : Type*} [Category* C] [MonoidalCategory C] {U : C} (p : 𝟙_ C ⟶ U)

/-- The objects that absorb a morphism out of the unit: tensoring with it is invertible. -/
def absorbing : ObjectProperty C := fun x => IsIso (x ◁ p)

/-- Tensoring on the left keeps absorbing objects. -/
theorem absorbing_tensor (c : C) {x : C} (hx : absorbing p x) : absorbing p (c ⊗ x) := by
  have : IsIso (x ◁ p) := hx
  change IsIso ((c ⊗ x) ◁ p)
  rw [tensor_whiskerLeft]
  infer_instance

/-- Tensoring with a central object keeps absorbing objects. -/
theorem absorbing_tensor_center {x : C} (hx : absorbing p x) (W : Center C) :
    absorbing p (x ⊗ W.1) := by
  have : IsIso (x ◁ p) := hx
  have h1 : W.1 ◁ p = (W.2.β (𝟙_ C)).hom ≫ p ▷ W.1 ≫ (W.2.β U).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact W.2.naturality p
  have h2 : x ◁ p ▷ W.1 = (α_ _ _ _).inv ≫ (x ◁ p) ▷ W.1 ≫ (α_ _ _ _).hom := by
    simp
  change IsIso ((x ⊗ W.1) ◁ p)
  rw [tensor_whiskerLeft, h1, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
    h2]
  infer_instance

end

section Retract

variable {C : Type*} [Category* C] [MonoidalCategory C] {U : C} (r : Retract U (𝟙_ C))

/-- On an absorbing object the section inverts the retraction. -/
theorem whiskerLeft_r_comp_i {x : C} (hx : absorbing r.r x) : x ◁ r.r ≫ x ◁ r.i = 𝟙 _ := by
  have : IsIso (x ◁ r.r) := hx
  rw [← cancel_mono (x ◁ r.r), Category.assoc, ← MonoidalCategory.whiskerLeft_comp, r.retract]
  simp

/-- A direct summand of the unit absorbs itself. -/
theorem absorbing_summand : absorbing r.r U := by
  have h1 : U ◁ r.i ≫ U ◁ r.r = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, r.retract, MonoidalCategory.whiskerLeft_id]
  refine ⟨U ◁ r.i, ?_, h1⟩
  have h2 : IsSplitMono (r.i ▷ 𝟙_ C) := ⟨⟨⟨r.r ▷ 𝟙_ C, by
    rw [← comp_whiskerRight, r.retract, id_whiskerRight]⟩⟩⟩
  rw [← cancel_mono (r.i ▷ 𝟙_ C), Category.assoc, whisker_exchange, whisker_exchange_assoc]
  simp [← unitors_inv_equal]

/-- The projection on the absorbing objects. -/
def column : C ⥤ (absorbing r.r).FullSubcategory :=
  (absorbing r.r).lift (tensorRight U) fun x => absorbing_tensor _ x (absorbing_summand r)

/-- Objects are mapped naturally to their products with the summand. -/
theorem comp_whiskerLeft_r {x y : C} (f : x ⟶ y) :
    f ≫ (ρ_ y).inv ≫ y ◁ r.r = ((ρ_ x).inv ≫ x ◁ r.r) ≫ f ▷ U := by
  rw [Category.assoc, whisker_exchange, rightUnitor_inv_naturality_assoc]

/-- The products with the summand are mapped naturally to the objects. -/
theorem whiskerRight_comp_whiskerLeft_i {x y : C} (f : x ⟶ y) :
    f ▷ U ≫ y ◁ r.i ≫ (ρ_ y).hom = (x ◁ r.i ≫ (ρ_ x).hom) ≫ f := by
  rw [Category.assoc, ← whisker_exchange_assoc, rightUnitor_naturality]

/-- An absorbing object is a retract of its product with the summand. -/
theorem comp_eq_id_of_absorbing {x : C} (hx : absorbing r.r x) :
    ((ρ_ x).inv ≫ x ◁ r.r) ≫ x ◁ r.i ≫ (ρ_ x).hom = 𝟙 x := by
  rw [Category.assoc, reassoc_of% whiskerLeft_r_comp_i r hx, Iso.inv_hom_id]

/-- A product with the summand is a retract of the first factor. -/
theorem comp_eq_id (x : C) : (x ◁ r.i ≫ (ρ_ x).hom) ≫ (ρ_ x).inv ≫ x ◁ r.r = 𝟙 (x ⊗ U) := by
  rw [Category.assoc, Iso.hom_inv_id_assoc, ← MonoidalCategory.whiskerLeft_comp, r.retract,
    MonoidalCategory.whiskerLeft_id]

/-- The projection is right adjoint to the inclusion. -/
def inclusionAdj : (absorbing r.r).ι ⊣ column r :=
  .mkOfUnitCounit
    { unit :=
        { app := fun x => ObjectProperty.homMk ((ρ_ x.obj).inv ≫ x.obj ◁ r.r)
          naturality := fun _ _ f => ObjectProperty.hom_ext _ (comp_whiskerLeft_r r f.hom) }
      counit :=
        { app := fun x => x ◁ r.i ≫ (ρ_ x).hom
          naturality := fun _ _ f => whiskerRight_comp_whiskerLeft_i r f }
      left_triangle := NatTrans.ext <| funext fun x =>
        (congrArg _ (Category.id_comp _)).trans (comp_eq_id_of_absorbing r x.property)
      right_triangle := NatTrans.ext <| funext fun x => ObjectProperty.hom_ext _ <|
        (congrArg _ (Category.id_comp _)).trans
          ((comp_whiskerLeft_r r (x ◁ r.i ≫ (ρ_ x).hom)).symm.trans (comp_eq_id r x)) }

/-- The projection is left adjoint to the inclusion. -/
def columnAdj : column r ⊣ (absorbing r.r).ι :=
  .mkOfUnitCounit
    { unit :=
        { app := fun x => (ρ_ x).inv ≫ x ◁ r.r
          naturality := fun _ _ f => comp_whiskerLeft_r r f }
      counit :=
        { app := fun x => ObjectProperty.homMk (x.obj ◁ r.i ≫ (ρ_ x.obj).hom)
          naturality := fun _ _ f =>
            ObjectProperty.hom_ext _ (whiskerRight_comp_whiskerLeft_i r f.hom) }
      left_triangle := NatTrans.ext <| funext fun x => ObjectProperty.hom_ext _ <|
        (congrArg _ (Category.id_comp _)).trans
          ((whiskerRight_comp_whiskerLeft_i r ((ρ_ x).inv ≫ x ◁ r.r)).trans (comp_eq_id r x))
      right_triangle := NatTrans.ext <| funext fun x =>
        (congrArg _ (Category.id_comp _)).trans (comp_eq_id_of_absorbing r x.property) }

/-- The inclusion of the absorbing objects is cocontinuous. -/
theorem preservesColimits_ι_absorbing : PreservesColimitsOfSize.{u, u} (absorbing r.r).ι :=
  (inclusionAdj r).leftAdjoint_preservesColimits

end Retract

variable {k : Type u} [Field k] {C : Type (u + 1)} [Category.{u} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [Canon.IsIndMultifusionCategory k C] {U : C} (r : Retract U (𝟙_ C))

/-- The objects that absorb a direct summand of the unit form a finite semisimple category. -/
theorem exists_isIndFiniteSemisimple_absorbing :
    ∃ h : Canon.IsAbelianCategory (absorbing r.r).FullSubcategory,
      letI := h.abelian
      Canon.IsIndFiniteSemisimple k (absorbing r.r).FullSubcategory := by
  have := Canon.IsIndFiniteSemisimple.hasColimits k (M := C)
  have := (columnAdj r).leftAdjoint_preservesColimits
  have : Reflective (absorbing r.r).ι := { L := column r, adj := columnAdj r }
  have : HasColimitsOfSize.{u, u} (absorbing r.r).FullSubcategory :=
    hasColimits_of_reflective (absorbing r.r).ι
  have : (column r).Additive :=
    ⟨ObjectProperty.hom_ext _ (MonoidalPreadditive.add_whiskerRight _ _)⟩
  have : (column r).Linear k :=
    ⟨fun f a => ObjectProperty.hom_ext _ (MonoidalLinear.smul_whiskerRight a f _)⟩
  refine BraidedDualizability.Closure.exists_isIndFiniteSemisimple
    (BraidedDualizability.FFT.isFiniteSemisimple_of_splitting k (ι := Unit)
      (fun _ => (absorbing r.r).ι) (fun _ => column r) (fun _ => (inclusionAdj r).unit)
      (fun _ => (columnAdj r).counit) (fun x => ?_) fun _ x hx => ?_)
  · rw [Finset.univ_unique, Finset.sum_singleton]
    exact ObjectProperty.hom_ext _ (comp_eq_id_of_absorbing r x.property)
  · have := Cardinal.fact_isRegular_aleph0
    have := preservesColimits_ι_absorbing.{u} r
    exact (columnAdj r).isCardinalPresentable_leftAdjoint_obj _ x

include k in
/-- The objects that absorb a direct summand of the unit form a locally presentable category. -/
theorem isLocallyPresentable_absorbing :
    IsLocallyPresentable.{u} (absorbing r.r).FullSubcategory := by
  obtain ⟨h, h'⟩ := exists_isIndFiniteSemisimple_absorbing (k := k) r
  let := h.abelian
  exact Canon.IsIndFiniteSemisimple.isLocallyPresentable k

end FurtherProofs.WittPowers
