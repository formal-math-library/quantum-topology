import Canon.CategoryTheory.Monoidal.TensorCategory.Component
import Canon.Lemmas.TensorCat.Component
import Canon.Other.Proofs.Category.Fusion.Component.Basic
import Canon.TensorCat.UnitComponent
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Components of the unit object and the component subcategories

Let `𝟙_i` and `𝟙_j` be indecomposable direct summands of the unit object of an abelian monoidal
category.  The component subcategory `C_ij` is described in two ways: as the class of the objects
`X` with `𝟙_i ⊗ X ≅ X ≅ X ⊗ 𝟙_j` by the inclusions in the unit, and as the class of the objects
isomorphic to `𝟙_i ⊗ Y ⊗ 𝟙_j` for some `Y`.  The summands themselves are described by their
inclusions, or as the images of the primitive idempotents of the endomorphisms of the unit.

## Main results

* `toOfficial`, `ofOfficial`: an indecomposable summand of the unit (`Canon.UnitComponent`) is the
  same as a primitive idempotent with its image (`TensorCat.UnitComponent`).
* `component_eq`: the class `Canon.UnitComponent.component` of two summands is the official
  `MonoidalCategory.componentSubcategory` of their idempotents.
* `component_ofOfficial`: so it is for any two primitive idempotents.
-/

open CategoryTheory Limits MonoidalCategory

namespace Published2.Links.UnitComponent

universe v u

variable {C : Type u} [Category.{v} C]

/-- A direct summand of an object of an abelian category is indecomposable exactly when its
idempotent is primitive: not zero, and not the sum of two orthogonal idempotents that are not
zero. -/
theorem indecomposable_iff [Abelian C] {A B : C} {i : A ⟶ B} {r : B ⟶ A} (h : i ≫ r = 𝟙 A) :
    Indecomposable A ↔ r ≫ i ≠ 0 ∧ ∀ e f : B ⟶ B, e ≫ e = e → f ≫ f = f → e ≫ f = 0 → f ≫ e = 0 →
      e + f = r ≫ i → e = 0 ∨ f = 0 := by
  constructor
  · rintro ⟨h₀, hA⟩
    refine ⟨fun h' => h₀ ((IsZero.iff_id_eq_zero A).2 ?_), fun e f he hf hef hfe hs => ?_⟩
    · rw [← Category.comp_id (𝟙 A), ← h, Category.assoc, reassoc_of% h', zero_comp, comp_zero]
    have hpe : r ≫ i ≫ e = e := by
      rw [← Category.assoc, ← hs, Preadditive.add_comp, he, hfe, add_zero]
    have hep : e ≫ r ≫ i = e := by rw [← hs, Preadditive.comp_add, he, hef, add_zero]
    have hpf : r ≫ i ≫ f = f := by
      rw [← Category.assoc, ← hs, Preadditive.add_comp, hf, hef, zero_add]
    have hfp : f ≫ r ≫ i = f := by rw [← hs, Preadditive.comp_add, hf, hfe, zero_add]
    obtain ⟨Y, y, y', hy, hy'⟩ := IsIdempotentComplete.idempotents_split A (i ≫ e ≫ r) (by
      simp [reassoc_of% hpe, reassoc_of% he])
    obtain ⟨Z, z, z', hz, hz'⟩ := IsIdempotentComplete.idempotents_split A (i ≫ f ≫ r) (by
      simp [reassoc_of% hpf, reassoc_of% hf])
    have hyz : y ≫ z' = 0 := by
      have h' : y ≫ (y' ≫ y) ≫ (z' ≫ z) ≫ z' = 0 := by
        rw [hy', hz']
        simp [reassoc_of% hpf, reassoc_of% hef]
      simpa [hz, reassoc_of% hy] using h'
    have hzy : z ≫ y' = 0 := by
      have h' : z ≫ (z' ≫ z) ≫ (y' ≫ y) ≫ y' = 0 := by
        rw [hy', hz']
        simp [reassoc_of% hpe, reassoc_of% hfe]
      simpa [hy, reassoc_of% hz] using h'
    have hsum : y' ≫ y + z' ≫ z = 𝟙 A := by
      rw [hy', hz', ← Preadditive.comp_add, ← Preadditive.add_comp, hs, Category.assoc, h,
        Category.comp_id, h]
    refine (hA Y Z ⟨biprod.lift y' z', biprod.desc y z, by rw [biprod.lift_desc, hsum], ?_⟩).imp
      (fun h' => ?_) fun h' => ?_
    · ext <;> simp [hy, hz, hyz, hzy]
    · rw [show e = r ≫ (i ≫ e ≫ r) ≫ i by simp [hep, hpe], ← hy', h'.eq_zero_of_tgt y']
      simp
    · rw [show f = r ≫ (i ≫ f ≫ r) ≫ i by simp [hfp, hpf], ← hz', h'.eq_zero_of_tgt z']
      simp
  · rintro ⟨h₀, hB⟩
    refine ⟨fun h' => h₀ ?_, fun Y Z φ => ?_⟩
    · rw [h'.eq_zero_of_src i, comp_zero]
    have key := hB (r ≫ φ.hom ≫ biprod.fst ≫ biprod.inl ≫ φ.inv ≫ i)
      (r ≫ φ.hom ≫ biprod.snd ≫ biprod.inr ≫ φ.inv ≫ i) (by simp [reassoc_of% h])
      (by simp [reassoc_of% h]) (by simp [reassoc_of% h]) (by simp [reassoc_of% h]) ?_
    · refine key.imp (fun h' => (IsZero.iff_id_eq_zero Y).2 ?_)
        fun h' => (IsZero.iff_id_eq_zero Z).2 ?_
      · simpa [reassoc_of% h, h] using congr(biprod.inl ≫ φ.inv ≫ i ≫ $h' ≫ r ≫ φ.hom ≫ biprod.fst)
      · simpa [reassoc_of% h, h] using congr(biprod.inr ≫ φ.inv ≫ i ≫ $h' ≫ r ≫ φ.hom ≫ biprod.snd)
    · have h' := congr(r ≫ φ.hom ≫ $(biprod.total (X := Y) (Y := Z)) ≫ φ.inv ≫ i)
      simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Category.id_comp,
        Iso.hom_inv_id_assoc] at h'
      exact h'

variable [MonoidalCategory C]

/-- The endomorphisms of the unit object commute. -/
theorem unit_comm (f g : 𝟙_ C ⟶ 𝟙_ C) : f ≫ g = g ≫ f := by
  have h := whisker_exchange f g
  rw [id_whiskerLeft, whiskerRight_id, unitors_equal, unitors_inv_equal] at h
  simpa using h.symm

/-- The idempotent of a direct summand of the unit object does not depend on the retraction. -/
theorem retraction_comp_eq {A : C} {i : A ⟶ 𝟙_ C} {r r' : 𝟙_ C ⟶ A} (h : i ≫ r = 𝟙 A)
    (h' : i ≫ r' = 𝟙 A) : r ≫ i = r' ≫ i :=
  calc r ≫ i = (r ≫ i) ≫ r' ≫ i := by simp [reassoc_of% h']
    _ = (r' ≫ i) ≫ r ≫ i := unit_comm _ _
    _ = r' ≫ i := by simp [reassoc_of% h]

/-- For direct summands `U` and `V` of the unit object, the objects isomorphic to `U ⊗ Y ⊗ V` for
some `Y` are those on which the idempotents of `U` and `V` act as the identity. -/
theorem exists_iso_iff {U V : C} (R : Retract U (𝟙_ C)) (S : Retract V (𝟙_ C)) (X : C) :
    (∃ Y : C, Nonempty ((U ⊗ Y) ⊗ V ≅ X)) ↔
      TensorCat.componentSubcategory (R.r ≫ R.i) (S.r ≫ S.i) X := by
  constructor
  · rintro ⟨Y, ⟨e⟩⟩
    exact ObjectProperty.prop_of_iso _ e (TensorCat.componentSubcategory_tensor
      (TensorCat.componentSubcategory_tensor (TensorCat.componentSubcategory_retract R)
        (⟨id_whiskerRight _ _, whiskerLeft_id _ _⟩ :
          TensorCat.componentSubcategory (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)) Y))
      (TensorCat.componentSubcategory_retract S))
  · intro h
    let el : U ⊗ X ≅ X := ⟨R.i ▷ X ≫ (λ_ X).hom, (λ_ X).inv ≫ R.r ▷ X,
      TensorCat.componentSubcategory_leftUnitor_hom_inv R X,
      TensorCat.componentSubcategory_leftUnitor_inv_hom R h⟩
    let er : X ⊗ V ≅ X := ⟨X ◁ S.i ≫ (ρ_ X).hom, (ρ_ X).inv ≫ X ◁ S.r,
      TensorCat.componentSubcategory_rightUnitor_hom_inv S X,
      TensorCat.componentSubcategory_rightUnitor_inv_hom S h⟩
    exact ⟨X, ⟨whiskerRightIso el V ≪≫ er⟩⟩

variable [Abelian C]

/-- The idempotent endomorphism of the unit object whose image is a given direct summand. -/
noncomputable def idem (U : Canon.UnitComponent C) : 𝟙_ C ⟶ 𝟙_ C :=
  U.retraction ≫ U.ι

/-- The class of objects `C_ij` of two summands of the unit consists of the objects on which their
idempotents act as the identity. -/
theorem component_eq_componentSubcategory (U V : Canon.UnitComponent C) :
    U.component V = TensorCat.componentSubcategory (idem U) (idem V) :=
  funext fun X => propext (U.component_iff V X)

/-- The image of the idempotent of a direct summand of the unit is the summand. -/
noncomputable def imageIso (U : Canon.UnitComponent C) : image (idem U) ≅ U.obj :=
  have : IsSplitEpi U.retraction := inferInstanceAs (IsSplitEpi (CategoryTheory.retraction U.ι))
  (image.isoStrongEpiMono U.retraction U.ι rfl).symm

/-- The class of objects `C_ij` of two summands of the unit is the official component
subcategory of their idempotents. -/
theorem component_eq (U V : Canon.UnitComponent C) :
    U.component V = MonoidalCategory.componentSubcategory (idem U) (idem V) := by
  rw [component_eq_componentSubcategory]
  refine funext fun X => propext ((exists_iso_iff ⟨U.ι, U.retraction, U.ι_retraction⟩
    ⟨V.ι, V.retraction, V.ι_retraction⟩ X).symm.trans (exists_congr fun Y => ?_))
  let e : (image (idem U) ⊗ Y) ⊗ image (idem V) ≅ (U.obj ⊗ Y) ⊗ V.obj :=
    tensorIso (whiskerRightIso (imageIso U) Y) (imageIso V)
  exact ⟨fun ⟨f⟩ => ⟨e ≪≫ f⟩, fun ⟨f⟩ => ⟨e.symm ≪≫ f⟩⟩

/-- An indecomposable direct summand of the unit object is the image of a primitive idempotent. -/
noncomputable def toOfficial (U : Canon.UnitComponent C) : TensorCat.UnitComponent C where
  idem := idem U
  idem_comp_idem := by simp [idem, reassoc_of% U.ι_retraction]
  idem_ne_zero := ((indecomposable_iff U.ι_retraction).1 U.indecomposable).1
  eq_zero_or_eq_zero := ((indecomposable_iff U.ι_retraction).1 U.indecomposable).2
  obj := U.obj
  π := U.retraction
  ι := U.ι
  epi_π := inferInstanceAs (Epi (CategoryTheory.retraction U.ι))
  mono_ι := inferInstance
  π_comp_ι := rfl

omit [Abelian C] in
/-- The image of an idempotent is a direct summand. -/
theorem ι_comp_π [Preadditive C] (c : TensorCat.UnitComponent C) : c.ι ≫ c.π = 𝟙 c.obj := by
  have := c.epi_π
  have := c.mono_ι
  rw [← cancel_epi c.π, ← cancel_mono c.ι]
  simpa [← c.π_comp_ι] using c.idem_comp_idem

/-- The image of a primitive idempotent is an indecomposable direct summand of the unit object. -/
def ofOfficial (c : TensorCat.UnitComponent C) : Canon.UnitComponent C where
  obj := c.obj
  ι := c.ι
  indecomposable := (indecomposable_iff (ι_comp_π c)).2 (by
    rw [c.π_comp_ι]
    exact ⟨c.idem_ne_zero, c.eq_zero_or_eq_zero⟩)
  split := ⟨⟨c.π, ι_comp_π c⟩⟩

/-- The idempotent of the image of a primitive idempotent is this idempotent, whichever projection
onto the image is chosen. -/
theorem idem_ofOfficial (c : TensorCat.UnitComponent C) : idem (ofOfficial c) = c.idem :=
  (retraction_comp_eq (ofOfficial c).ι_retraction (ι_comp_π c)).trans c.π_comp_ι

/-- For two primitive idempotents of the endomorphisms of the unit the official component
subcategory is the class of objects of the summands that they cut out. -/
theorem component_ofOfficial (c d : TensorCat.UnitComponent C) :
    (ofOfficial c).component (ofOfficial d) =
      MonoidalCategory.componentSubcategory c.idem d.idem := by
  rw [component_eq, idem_ofOfficial, idem_ofOfficial]

end Published2.Links.UnitComponent
