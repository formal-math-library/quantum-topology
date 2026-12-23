import Canon.Lemmas.FurtherTheory.PointDefects.ExtendFunctor
import Canon.Lemmas.FurtherTheory.PointDefects.Values

/-!
# Extending symmetric monoidal functors by states

Let `F : C ⥤ C'` be a symmetric monoidal functor that is essentially surjective, and let the
morphisms of `C'` be built from those of `C` and a family of states.  Symmetric monoidal functors on
`C'` are then the same as functors on `C` with values for these states.

* `FurtherTheory.exists_extension`: a functor with values for the states extends.
* `FurtherTheory.exists_iso_of_states`: the extension is unique.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ v₃ u₁ u₂ u₃ w

namespace FurtherTheory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {C' : Type u₂} [Category.{v₂} C'] [MonoidalCategory C']
  {V : Type u₃} [Category.{v₃} V] [MonoidalCategory V]
  {F : C ⥤ C'} {Z : C ⥤ V} {J : Type w} {S : J → C}

/-- The exchange of two factors on the image of a symmetric monoidal functor. -/
theorem map_exchange [BraidedCategory C] [BraidedCategory C'] (F : C ⥤ C') [F.Braided]
    (M S L : C) : μ F (M ⊗ L) S ≫ F.map ((α_ M L S).hom ≫ M ◁ (β_ L S).hom ≫ (α_ M S L).inv) ≫
      δ F (M ⊗ S) L ≫ δ F M S ▷ F.obj L =
    δ F M L ▷ F.obj S ≫ (α_ _ _ _).hom ≫ F.obj M ◁ (β_ _ _).hom ≫ (α_ _ _ _).inv := by
  simp only [Functor.map_comp, Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_whiskerLeft, Functor.map_braiding, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, whiskerLeft_comp, Functor.Monoidal.whiskerLeft_μ_δ_assoc,
    Functor.Monoidal.whiskerRight_μ_δ, Category.comp_id]

/-- A state fills the only factor of the source of the identity. -/
theorem fillWith_map_leftUnitor (F : C ⥤ C') [F.Monoidal] {S : C} (β : 𝟙_ C' ⟶ F.obj S) :
    fillWith F β (F.map (λ_ S).hom) = η F ≫ β := by
  have h : μ F (𝟙_ C) S ≫ F.map (λ_ S).hom = η F ▷ F.obj S ≫ (λ_ (F.obj S)).hom := by
    rw [Functor.LaxMonoidal.left_unitality, ← comp_whiskerRight_assoc,
      Functor.Monoidal.η_ε, id_whiskerRight, Category.id_comp]
  rw [fillWith, h, whisker_exchange_assoc, leftUnitor_naturality, unitors_equal]
  simp

/-- A symmetric monoidal functor `Z` extends along `F` with given values of the states `b j` when
every morphism has exactly one value. -/
theorem exists_extension [BraidedCategory C] [BraidedCategory C'] [BraidedCategory V]
    [F.Braided] [F.EssSurj] [Z.Braided] {b : ∀ j, 𝟙_ C' ⟶ F.obj (S j)}
    {ψ : ∀ j, 𝟙_ V ⟶ Z.obj (S j)}
    (hex : ∀ {M N : C} (φ : F.obj M ⟶ F.obj N), ∃ d f, IsValue b ψ d φ f)
    (hun : ∀ {M N : C} {d d' : ℕ} {φ : F.obj M ⟶ F.obj N} {f f' : Z.obj M ⟶ Z.obj N},
      IsValue b ψ d φ f → IsValue b ψ d' φ f' → f = f') :
    ∃ (Z' : C' ⥤ V) (_ : Z'.Braided) (e : F ⋙ Z' ≅ Z), NatTrans.IsMonoidal e.hom ∧
      ∀ j, (ε Z' ≫ Z'.map (b j)) ≫ e.hom.app (S j) = ψ j := by
  choose d f hf using @hex
  let A : Values F Z := {
    val := f
    val_map g := hun (hf _) (.map g)
    val_comp φ φ' := hun (hf _) ((hf φ).comp (hf φ'))
    val_whiskerLeft X _ _ φ := hun (hf _) ((hf φ).whiskerLeft X) }
  refine ⟨A.functor, inferInstance, A.compIso, inferInstance, fun j => ?_⟩
  have h₁ : A.val (η F ≫ b j) = η Z ≫ ψ j := hun (hf _) (by
    rw [← fillWith_map_leftUnitor, ← fillWith_map_leftUnitor]
    exact .fill j (.map _))
  have h₂ := A.functor_map_comp_compIso (η F ≫ b j)
  have h₃ := NatTrans.IsMonoidal.unit (τ := A.compIso.hom)
  rw [comp_ε, Category.assoc] at h₃
  calc (ε A.functor ≫ A.functor.map (b j)) ≫ A.compIso.hom.app (S j)
      = ε A.functor ≫ A.functor.map (ε F) ≫ A.functor.map (η F ≫ b j) ≫
          A.compIso.hom.app (S j) := by
        rw [← A.functor.map_comp_assoc, Functor.Monoidal.ε_η_assoc, Category.assoc]
    _ = ψ j := by
        rw [h₂, h₁, reassoc_of% h₃, Functor.Monoidal.ε_η_assoc]

/-- Two symmetric monoidal functors on `C'` are isomorphic when they are so on `C`, by an
isomorphism that respects the values of the states from which the morphisms of `C'` are built. -/
theorem exists_iso_of_states [F.Monoidal] [F.EssSurj] {Z Z' : C' ⥤ V} [Z.LaxMonoidal]
    [Z'.LaxMonoidal] (e : F ⋙ Z ≅ F ⋙ Z') [NatTrans.IsMonoidal e.hom]
    {b : ∀ j, 𝟙_ C' ⟶ F.obj (S j)}
    (hb : ∀ j, (ε Z ≫ Z.map (b j)) ≫ e.hom.app (S j) = ε Z' ≫ Z'.map (b j))
    (hex : ∀ {M N : C} (φ : F.obj M ⟶ F.obj N), ∃ d f,
      IsValue (Z := F ⋙ Z) b (fun j => ε Z ≫ Z.map (b j)) d φ f) :
    ∃ i : Z ≅ Z', NatTrans.IsMonoidal i.hom ∧ ∀ M, i.hom.app (F.obj M) = e.hom.app M := by
  refine exists_iso_of_natural e fun φ => ?_
  obtain ⟨d, f, h⟩ := hex φ
  induction h with
  | map g => exact e.hom.naturality g
  | fill j h ih => exact map_fillWith_comp_app e.hom (hb j) ih

end FurtherTheory
