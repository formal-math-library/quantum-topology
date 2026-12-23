import Canon.Lemmas.CategoryTheory.RetractFamily.Braided
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Extension of braided functors along dense braided functors

Let `π : E ⥤ F` and `ω : E ⥤ D` be braided linear functors such that every object of `F` is a
retract of a finite direct sum of values of `π`. A linear functor from the full subcategory of `F`
on the values of `π` to `D` that extends `ω` and respects tensor products extends to a braided
linear functor `G : F ⥤ D`, with a monoidal isomorphism `π ⋙ G ≅ ω`.

* `valueFamily F`: the values of a monoidal functor, as a family closed under tensor products.
* `exists_braided_extension`: the extension.
-/

universe w v u v₁ u₁ v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace FurtherProofs.MultifusionClassification

section Family

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] {F : Type u₁} [Category.{v₁} F]
  [MonoidalCategory F] (π : E ⥤ F) [π.Monoidal]

/-- The values of a monoidal functor, as a family of objects closed under the tensor product. -/
def valueFamily : MonoidalFamily F (fun a b : E => a ⊗ b) (𝟙_ E) where
  obj := π.obj
  μ := Functor.Monoidal.μIso π
  ε := Functor.Monoidal.εIso π

/-- The associator of three values is the image of the associator. -/
theorem valueFamily_assoc (a b c : E) :
    (valueFamily π).assoc a b c = π.map (α_ a b c).hom :=
  (Functor.Monoidal.map_associator π a b c).symm

/-- The left unitor of a value is the image of the left unitor. -/
theorem valueFamily_leftUnit (a : E) : (valueFamily π).leftUnit a = π.map (λ_ a).hom :=
  (Functor.Monoidal.map_leftUnitor π a).symm

/-- The right unitor of a value is the image of the right unitor. -/
theorem valueFamily_rightUnit (a : E) : (valueFamily π).rightUnit a = π.map (ρ_ a).hom :=
  (Functor.Monoidal.map_rightUnitor π a).symm

variable [Preadditive F]

/-- The unit comparison has the identity as its matrix. -/
theorem entry_unit_ε (i j : Unit) : (RetractPres.unit (valueFamily π)).entry
    (RetractPres.single π.obj (𝟙_ E)) (Functor.LaxMonoidal.ε π) i j = 𝟙 (π.obj (𝟙_ E)) := by
  change Functor.OplaxMonoidal.η π ≫ Functor.LaxMonoidal.ε π ≫ 𝟙 (π.obj (𝟙_ E)) = _
  rw [Category.comp_id, Functor.Monoidal.η_ε]

/-- The tensor comparisons have identities as their matrices. -/
theorem entry_tensor_μ [MonoidalPreadditive F] (a b : E) (i : Unit × Unit) (j : Unit) :
    ((RetractPres.single π.obj a).tensor (valueFamily π) (RetractPres.single π.obj b)).entry
      (RetractPres.single π.obj (a ⊗ b)) (Functor.LaxMonoidal.μ π a b) i j =
        𝟙 (π.obj (a ⊗ b)) := by
  change (Functor.OplaxMonoidal.δ π a b ≫ (𝟙 (π.obj a) ⊗ₘ 𝟙 (π.obj b))) ≫
    Functor.LaxMonoidal.μ π a b ≫ 𝟙 (π.obj (a ⊗ b)) = _
  rw [Category.comp_id, id_tensorHom_id, Category.comp_id, Functor.Monoidal.δ_μ]

end Family

section Braid

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E] {F : Type u₁}
  [Category.{v₁} F] [MonoidalCategory F] [BraidedCategory F] (π : E ⥤ F) [π.Braided]

/-- The braiding of two values is the image of the braiding. -/
theorem valueFamily_braid (a b : E) : (valueFamily π).braid a b = π.map (β_ a b).hom :=
  (Functor.map_braiding π a b).symm

end Braid

section Extension

variable {k : Type w} [Field k] {E : Type u} [Category.{v} E] [MonoidalCategory E]
  [BraidedCategory E] {F : Type u₁} [Category.{v₁} F] [Preadditive F] [Linear k F]
  [MonoidalCategory F] [BraidedCategory F] [MonoidalPreadditive F] {D : Type u₂} [Category.{v₂} D]
  [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D] [MonoidalPreadditive D]
  {π : E ⥤ F} [π.Braided] {ω : E ⥤ D} [ω.Braided]

/-- A linear functor from the values of a braided functor `π` to a category with finite direct sums
and split idempotents that extends a braided functor `ω` and respects tensor products extends to a
braided linear functor, if every object is a retract of a direct sum of values of `π`. -/
theorem exists_braided_extension [HasFiniteBiproducts D] [IsIdempotentComplete D]
    (Φ : FamilyHom k π.obj ω.obj) (hmap : ∀ {a b : E} (f : a ⟶ b), Φ.hom a b (π.map f) = ω.map f)
    (htensor : ∀ {a a' b b' : E} (f : π.obj a ⟶ π.obj a') (g : π.obj b ⟶ π.obj b'),
      Φ.hom (a ⊗ b) (a' ⊗ b') ((valueFamily π).tensorHom f g) =
        (valueFamily ω).tensorHom (Φ.hom _ _ f) (Φ.hom _ _ g))
    (g : RetractPres.Generates π.obj) :
    ∃ (G : F ⥤ D) (_ : G.Braided), G.Additive ∧ G.Linear k ∧
      ((∀ a b, Function.Bijective (Φ.hom a b)) → G.Full ∧ G.Faithful) ∧
      ∃ i : π ⋙ G ≅ ω, NatTrans.IsMonoidal i.hom ∧ ∀ {a b : E} (f : π.obj a ⟶ π.obj b),
        G.map f ≫ i.hom.app b = i.hom.app a ≫ Φ.hom a b f := by
  let Ψ : MonoidalFamilyHom k (valueFamily π) (valueFamily ω) :=
    { toFamilyHom := Φ
      map_tensorHom := htensor
      map_assoc := fun a b c => by
        rw [valueFamily_assoc, valueFamily_assoc]
        exact hmap _
      map_leftUnit := fun a => by
        rw [valueFamily_leftUnit, valueFamily_leftUnit]
        exact hmap _
      map_rightUnit := fun a => by
        rw [valueFamily_rightUnit, valueFamily_rightUnit]
        exact hmap _ }
  have hβ : ∀ a b : E, Ψ.hom _ _ ((valueFamily π).braid a b) = (valueFamily ω).braid a b :=
    fun a b => by
      rw [valueFamily_braid, valueFamily_braid]
      exact hmap _
  let G := Ψ.transferFunctor g
  let mG : G.Monoidal := (Ψ.transferFunctorCoreMonoidal g).toMonoidal
  have hb : ∀ Y Z : F, (Ψ.transferFunctorμ g Y Z).hom ≫ G.map (β_ Y Z).hom =
      (β_ _ _).hom ≫ (Ψ.transferFunctorμ g Z Y).hom := by
    intro Y Z
    have h1 := (Ψ.rel_transferFunctorμ g Y Z).comp
      (Ψ.toFamilyHom.rel_transferFunctor_map g (β_ Y Z).hom)
    have h2 := (Ψ.rel_braiding hβ (Ψ.toFamilyHom.rel_id g Y)
      (Ψ.toFamilyHom.rel_id g Z)).comp (Ψ.rel_transferFunctorμ g Z Y)
    rw [Category.id_comp] at h1
    rw [Category.comp_id] at h2
    exact h1.unique h2
  let bG : G.Braided := { toMonoidal := mG, braided := hb }
  -- the presentations of the values by themselves
  let p : ∀ a : E, RetractPres π.obj (fun _ : Unit => a) (π.obj a) := RetractPres.single π.obj
  let q : ∀ a : E, RetractPres ω.obj (fun _ : Unit => a) (ω.obj a) := RetractPres.single ω.obj
  have hpq : ∀ {a b : E} (f : π.obj a ⟶ π.obj b),
      Φ.Rel (p a) (p b) (q a) (q b) f (Φ.hom a b f) := fun f _ _ => by
    rw [RetractPres.entry_single, RetractPres.entry_single]
  have hid : ∀ a : E, Φ.Rel (p a) (p a) (q a) (q a) (𝟙 _) (𝟙 _) := fun a => by
    have h := hpq (𝟙 (π.obj a))
    rwa [Φ.map_id] at h
  let i : ∀ a : E, G.obj (π.obj a) ≅ ω.obj a := fun a =>
    Φ.transferFunctorObjIso g (p a) (q a) (hid a)
  have hi : ∀ a : E, Φ.Rel (g.pres (π.obj a)) (p a) (Φ.transferPres g (π.obj a)) (q a) (𝟙 _)
      (i a).hom := fun a =>
    FamilyHom.rel_transferIso_hom (Φ.rel_id g (π.obj a)) (hid a) (Iso.refl (π.obj a))
  have hnat : ∀ {a b : E} (f : π.obj a ⟶ π.obj b), G.map f ≫ (i b).hom =
      (i a).hom ≫ Φ.hom a b f := fun {a b} f => by
    have h1 := (Φ.rel_transferFunctor_map g f).comp (hi b)
    have h2 := (hi a).comp (hpq f)
    rw [Category.comp_id] at h1
    rw [Category.id_comp] at h2
    exact h1.unique h2
  refine ⟨G, bG, Φ.transferFunctor_additive g, Φ.transferFunctor_linear g,
    fun h => ⟨Φ.transferFunctor_full g h, Φ.transferFunctor_faithful g fun a b => (h a b).1⟩,
    NatIso.ofComponents i fun {a b} f => (hnat (π.map f)).trans (congrArg _ (hmap f)),
    ⟨?_, fun a b => ?_⟩, hnat⟩
  · have h1 := (Ψ.rel_transferFunctorε g).comp
      ((Φ.rel_transferFunctor_map g (Functor.LaxMonoidal.ε π)).comp (hi (𝟙_ E)))
    have h2 : Φ.Rel (RetractPres.unit (valueFamily π)) (p (𝟙_ E))
        (RetractPres.unit (valueFamily ω)) (q (𝟙_ E)) (Functor.LaxMonoidal.ε π)
        (Functor.LaxMonoidal.ε ω) := fun i j => by
      exact (congrArg _ (entry_unit_ε π i j)).trans
        ((Φ.map_id _).trans (entry_unit_ε ω i j).symm)
    rw [Category.comp_id, Category.id_comp] at h1
    rw [Functor.LaxMonoidal.comp_ε]
    exact (Category.assoc _ _ _).trans (h1.unique h2)
  · have h1 := (Ψ.rel_transferFunctorμ g (π.obj a) (π.obj b)).comp
      ((Φ.rel_transferFunctor_map g (Functor.LaxMonoidal.μ π a b)).comp (hi (a ⊗ b)))
    have h2 : Φ.Rel ((p a).tensor (valueFamily π) (p b)) (p (a ⊗ b))
        ((q a).tensor (valueFamily ω) (q b)) (q (a ⊗ b)) (Functor.LaxMonoidal.μ π a b)
        (Functor.LaxMonoidal.μ ω a b) := fun i j => by
      exact (congrArg _ (entry_tensor_μ π a b i j)).trans
        ((Φ.map_id _).trans (entry_tensor_μ ω a b i j).symm)
    have h3 := (Ψ.rel_tensor (hi a) (hi b)).comp h2
    rw [Category.comp_id, Category.id_comp] at h1
    rw [id_tensorHom_id, Category.id_comp] at h3
    rw [Functor.LaxMonoidal.comp_μ]
    exact (Category.assoc _ _ _).trans (h1.unique h3)

end Extension

end FurtherProofs.MultifusionClassification
