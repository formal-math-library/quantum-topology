import Canon.FoamCategories.Kirby.ColouredExtension
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# A colour at one component

Let a functor `Φ` of tuples of tensor powers be extended to colours by `Ψ`.  With a colour at the
place `i` it is a functor of that colour with values in functors of the powers at the other
places, it restricts to the one of `Φ` on tensor powers, and it preserves filtered colimits and
sums.

## Main definitions

* `FoamCat.insertPowers`: a functor of tuples as a functor of one variable with values in
  functors of the others.
* `FoamCat.insertColour`: the extension as a functor of the colour at one place.
-/

noncomputable section

namespace FoamCat

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents

variable {k : Type} [CommRing k] {r : ℕ} (i : Fin r)

/-- Putting a power at the place `i` and reading it as a colour is reading both as colours and
putting the colour there. -/
def colourInsertEmbedding :
    colourInsert (C := ShiftedDottedTL k) i ⋙ Functor.pi (fun _ : Fin r => colourEmbedding k) ≅
      Functor.prod (Functor.pi fun _ : {j : Fin r // j ≠ i} => colourEmbedding k)
        (colourEmbedding k) ⋙ colourInsert i :=
  NatIso.pi' fun j => show
      (if h : j = i then CategoryTheory.Prod.snd _ _
        else CategoryTheory.Prod.fst _ _ ⋙ CategoryTheory.Pi.eval (fun _ => _) ⟨j, h⟩) ⋙
          colourEmbedding k ≅
        Functor.prod (Functor.pi fun _ : {j : Fin r // j ≠ i} => colourEmbedding k)
            (colourEmbedding k) ⋙
          if h : j = i then CategoryTheory.Prod.snd _ _
          else CategoryTheory.Prod.fst _ _ ⋙ CategoryTheory.Pi.eval (fun _ => _) ⟨j, h⟩ from
    if h : j = i then eqToIso (by rw [dif_pos h, dif_pos h]; rfl)
    else eqToIso (by rw [dif_neg h, dif_neg h]; rfl)

/-- A functor of tuples as a functor of the variable at `i`, with values in functors of the
other variables. -/
def insertPowers {D : Type*} [Category D] (Φ : (Fin r → ShiftedDottedTL k) ⥤ D) :
    ShiftedDottedTL k ⥤ ({j : Fin r // j ≠ i} → ShiftedDottedTL k) ⥤ D :=
  Functor.curry.obj (CategoryTheory.Prod.swap _ _ ⋙ colourInsert i ⋙ Φ)

/-- The extension to colours as a functor of the colour at `i`, with values in functors of the
tensor powers that colour the other components. -/
def insertColour {D : Type 1} [Category.{0} D] (Ψ : (Fin r → AnnularColour k) ⥤ Ind D) :
    AnnularColour k ⥤ ({j : Fin r // j ≠ i} → ShiftedDottedTL k) ⥤ Ind D :=
  Functor.curry.obj (CategoryTheory.Prod.swap _ _ ⋙
    Functor.prod (Functor.pi fun _ : {j : Fin r // j ≠ i} => colourEmbedding k) (𝟭 _) ⋙
      colourInsert i ⋙ Ψ)

variable {D : Type 1} [Category.{0} D] {Φ : (Fin r → ShiftedDottedTL k) ⥤ D}
  {Ψ : (Fin r → AnnularColour k) ⥤ Ind D}

/-- The comparison of the extension with the given functor commutes with all maps of tuples. -/
theorem colourInsertRestriction_naturality
    (β : Functor.pi (fun _ : Fin r => colourEmbedding k) ⋙ Ψ ≅ Φ ⋙ Ind.yoneda)
    {X Y : ({j : Fin r // j ≠ i} → ShiftedDottedTL k) × ShiftedDottedTL k} (f f' : X ⟶ Y)
    (hf : f = f') :
    (colourInsert i ⋙ Ψ).map ((Functor.prod (Functor.pi fun _ : {j : Fin r // j ≠ i} =>
        colourEmbedding k) (colourEmbedding k)).map f) ≫
        Ψ.map ((colourInsertEmbedding i).inv.app Y) ≫ β.hom.app _ =
      (Ψ.map ((colourInsertEmbedding i).inv.app X) ≫ β.hom.app _) ≫
        Ind.yoneda.map (Φ.map ((colourInsert i).map f')) := by
  subst hf
  have h₁ := (colourInsertEmbedding (k := k) i).inv.naturality f
  simp only [Functor.comp_map] at h₁
  simp only [Functor.comp_map, Category.assoc, ← Ψ.map_comp_assoc, h₁]
  rw [Ψ.map_comp, Category.assoc]
  exact congrArg _ (β.hom.naturality ((colourInsert i).map f))

/-- On tensor powers the extension is the given functor. -/
def insertColourRestriction
    (β : Functor.pi (fun _ : Fin r => colourEmbedding k) ⋙ Ψ ≅ Φ ⋙ Ind.yoneda) :
    colourEmbedding k ⋙ insertColour i Ψ ≅
      insertPowers i Φ ⋙ (Functor.whiskeringRight _ _ _).obj Ind.yoneda :=
  NatIso.ofComponents (fun c => NatIso.ofComponents
    (fun x => Ψ.mapIso ((colourInsertEmbedding i).app (x, c)).symm ≪≫ β.app _)
    (fun {x y} g => by
      simpa [insertColour, insertPowers] using
        colourInsertRestriction_naturality i β (X := (x, c)) (Y := (y, c)) (g, 𝟙 c) _ rfl))
    fun {c d} g => by
      ext x
      simpa [insertColour, insertPowers] using
        colourInsertRestriction_naturality i β (X := (x, c)) (Y := (x, d)) (𝟙 x, g) _ rfl

/-- At given powers for the other components it is the extension in the variable at `i`. -/
def insertColourEval (x : {j : Fin r // j ≠ i} → ShiftedDottedTL k) :
    CategoryTheory.Prod.sectR
        ((Functor.pi fun _ : {j : Fin r // j ≠ i} => colourEmbedding k).obj x) (AnnularColour k) ⋙
      colourInsert i ⋙ Ψ ≅ insertColour i Ψ ⋙ (evaluation _ _).obj x :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun g => by
    dsimp [insertColour]
    erw [Category.comp_id, Category.id_comp, CategoryTheory.Functor.map_id]
    rfl

/-- The extension to colours at `i` preserves filtered colimits. -/
theorem preservesColimitsOfShape_insertColour (hΨ : IsColourExtension (Φ ⋙ Ind.yoneda) Ψ) (J : Type)
    [SmallCategory J] [IsFiltered J] :
    PreservesColimitsOfShape J (insertColour i Ψ) :=
  preservesColimitsOfShape_of_evaluation _ _ fun x =>
    have := (hΨ.preservesFilteredColimits i
      ((Functor.pi fun _ : {j : Fin r // j ≠ i} => colourEmbedding k).obj x)
        ).preserves_filtered_colimits J
    preservesColimitsOfShape_of_natIso (F := CategoryTheory.Prod.sectR
        ((Functor.pi fun _ : {j : Fin r // j ≠ i} => colourEmbedding k).obj x) (AnnularColour k) ⋙
      colourInsert i ⋙ Ψ) (insertColourEval i x)

/-- The extension to colours at `i` preserves binary sums. -/
theorem preservesBinaryCoproducts_insertColour (hΨ : IsColourExtension (Φ ⋙ Ind.yoneda) Ψ) :
    PreservesColimitsOfShape (Discrete WalkingPair) (insertColour i Ψ) :=
  preservesColimitsOfShape_of_evaluation _ _ fun x =>
    have := hΨ.preservesFiniteCoproducts i
      ((Functor.pi fun _ : {j : Fin r // j ≠ i} => colourEmbedding k).obj x)
    preservesColimitsOfShape_of_natIso (F := CategoryTheory.Prod.sectR
        ((Functor.pi fun _ : {j : Fin r // j ≠ i} => colourEmbedding k).obj x) (AnnularColour k) ⋙
      colourInsert i ⋙ Ψ) (insertColourEval i x)

end FoamCat
