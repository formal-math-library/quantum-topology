/-
Classes of maps to superspaces that are joined by weak equivalences.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Kan.StrictModels

/-!
# Classes of maps along zigzags of weak equivalences

Two superspaces that are Kan complexes and are joined by weak equivalences, in either direction and
through any superspaces, have the same classes of maps to them.

## Main results

* `FurtherProofs.nonempty_mapClasses_iso`
* `FurtherProofs.exists_equiv_mapSpace_of_eqvGen`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherFusion

universe u

namespace FurtherProofs

/-- The functor of homotopy classes of maps of superspaces to `Y`. -/
noncomputable def mapClasses (Y : Superspace.{u}) [SSet.KanComplex Y.X] :
    Superspace.{u}ᵒᵖ ⥤ Type u where
  obj X := SSet.π₀ (Superspace.mapSpace X.unop Y)
  map f := ↾(SSet.mapπ₀ (Superspace.mapSpacePre f.unop Y))
  map_id X := by
    ext x
    induction x with | mk a
    rfl
  map_comp f g := by
    ext x
    induction x with | mk a
    rfl

/-- A weak equivalence of Kan complexes gives the same classes. -/
theorem nonempty_mapClasses_iso_of_hom {Y Z : Superspace.{u}} [SSet.KanComplex Y.X]
    [SSet.KanComplex Z.X] {g : Y ⟶ Z} (hg : IsEquivariantWeakEquivalence g) :
    Nonempty (mapClasses Y ≅ mapClasses Z) :=
  ⟨NatIso.ofComponents (fun X => (Equiv.ofBijective _
    (isWeakEquivalence_mapSpacePost X.unop g hg).bijective_mapπ₀).toIso) fun f => by
      ext x
      obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective x
      rfl⟩

/-- **Classes of maps along a zigzag**, as functors of the source. -/
theorem nonempty_mapClasses_iso {Y Z : Superspace.{u}} [SSet.KanComplex Y.X] [SSet.KanComplex Z.X]
    (h : Relation.EqvGen (fun A B : Superspace.{u} =>
      ∃ f : A ⟶ B, IsEquivariantWeakEquivalence f) Y Z) :
    Nonempty (mapClasses Y ≅ mapClasses Z) := by
  obtain ⟨R, η, hR, hη'⟩ := ActionSimplex.exists_functor_mod_anodyneExtensions BZTwo.{u}.X
  have hη (X) : IsEquivariantWeakEquivalence (η.app X) := .of_anodyneExtensions (hη' X)
  have key {A B : Superspace.{u}} (h : Relation.EqvGen (fun A B : Superspace.{u} =>
      ∃ f : A ⟶ B, IsEquivariantWeakEquivalence f) A B) :
      Nonempty (mapClasses (R.obj A) ≅ mapClasses (R.obj B)) := by
    induction h with
    | rel A B h =>
      exact nonempty_mapClasses_iso_of_hom
        (MultifusionClassification.isEquivariantWeakEquivalence_map hη h.choose_spec)
    | refl A => exact ⟨Iso.refl _⟩
    | symm A B _ h => exact h.map Iso.symm
    | trans A B C _ _ h h' => exact h.elim fun i => h'.map i.trans
  have := hR Y
  have := hR Z
  obtain ⟨i⟩ := key h
  obtain ⟨j⟩ := nonempty_mapClasses_iso_of_hom (Y := Y) (hη Y)
  obtain ⟨l⟩ := nonempty_mapClasses_iso_of_hom (Y := Z) (hη Z)
  exact ⟨j ≪≫ i ≪≫ l.symm⟩

/-- **Classes of maps along a zigzag.**  Two superspaces that are Kan complexes and are joined by
weak equivalences, in either direction and through any superspaces, have the same classes of maps
to them, naturally in the source. -/
theorem exists_equiv_mapSpace_of_eqvGen {Y Z : Superspace.{u}} [SSet.KanComplex Y.X]
    [SSet.KanComplex Z.X] (h : Relation.EqvGen (fun A B : Superspace.{u} =>
      ∃ f : A ⟶ B, IsEquivariantWeakEquivalence f) Y Z) :
    ∃ e : ∀ X : Superspace.{u},
        SSet.π₀ (Superspace.mapSpace X Y) ≃ SSet.π₀ (Superspace.mapSpace X Z),
      ∀ {X X' : Superspace.{u}} (f : X ⟶ X') (x : SSet.π₀ (Superspace.mapSpace X' Y)),
        e X (SSet.mapπ₀ (Superspace.mapSpacePre f Y) x) =
          SSet.mapπ₀ (Superspace.mapSpacePre f Z) (e X' x) := by
  obtain ⟨i⟩ := nonempty_mapClasses_iso h
  exact ⟨fun X => (i.app (op X)).toEquiv, fun f x =>
    congrArg (fun m => m x) (i.hom.naturality f.op)⟩

end FurtherProofs
