import Canon.Lemmas.InfinityCat.SpanDiagram.TupleInsertion

/-!
# Transformations of pushed diagrams of tuples

A transformation of diagrams of tuples gives one between the diagrams that are pushed along
semi-inert maps of positions.  Its maps of entries are in every class of maps with identities that
contains those of the transformation.

## Main definitions and results

* `InfinityCat.PointedTuple.insertTransformation`
* `InfinityCat.PointedTuple.insertTransformation_entries`
-/

universe v w t t'

open CategoryTheory Limits

noncomputable section

namespace InfinityCat.PointedTuple

variable {C : Type w} [Category.{v} C] {one : C} (hone : IsTerminal one)
  {J : Type t} [Category.{t'} J] {D D' : J ⥤ PointedTuple C} (α : D ⟶ D') {a : J ⥤ FinPtd.{w}}
  {σ : ∀ x, (D.obj x).index ⟶ a.obj x} {σ' : ∀ x, (D'.obj x).index ⟶ a.obj x}
  (hσ : ∀ x, FinPtd.IsSemiInert (σ x)) (hσ' : ∀ x, FinPtd.IsSemiInert (σ' x))
  (hnat : ∀ {x y : J} (φ : x ⟶ y), σ x ≫ a.map φ = (D.map φ).index ≫ σ y)
  (hnat' : ∀ {x y : J} (φ : x ⟶ y), σ' x ≫ a.map φ = (D'.map φ).index ≫ σ' y)
  (hα : ∀ x, σ x = (α.app x).index ≫ σ' x)

include hα in
/-- The maps of positions are compatible. -/
theorem insertTransformation_w (x : J) : σ x ≫ 𝟙 (a.obj x) = (α.app x).index ≫ σ' x :=
  (Category.comp_id _).trans (hα x)

/-- **A transformation of diagrams of tuples, pushed along semi-inert maps.** -/
def insertTransformation :
    insertDiagram hone D a σ hσ hnat ⟶ insertDiagram hone D' a σ' hσ' hnat' where
  app x := insertMap hone (α.app x) (hσ x) (hσ' x) (𝟙 (a.obj x)) (insertTransformation_w α hα x)
  naturality x y φ := by
    have key : ∀ (f f' : D.obj x ⟶ D'.obj y) (g g' : a.obj x ⟶ a.obj y)
        (h : σ x ≫ g = f.index ≫ σ' y) (h' : σ x ≫ g' = f'.index ≫ σ' y), f = f' → g = g' →
        insertMap hone f (hσ x) (hσ' y) g h = insertMap hone f' (hσ x) (hσ' y) g' h' := by
      rintro f _ g _ _ _ rfl rfl
      rfl
    have w : σ x ≫ a.map φ ≫ 𝟙 (a.obj y) = (D.map φ ≫ α.app y).index ≫ σ' y := by
      rw [Category.comp_id, hnat, hα, ← Category.assoc]
      rfl
    have w' : σ x ≫ 𝟙 (a.obj x) ≫ a.map φ = (α.app x ≫ D'.map φ).index ≫ σ' y := by
      rw [← α.naturality, ← w, Category.id_comp, Category.comp_id]
    exact (insertMap_comp hone (D.map φ) (hσ x) (hσ y) (a.map φ) (hnat φ) (α.app y) (hσ' y)
      (𝟙 (a.obj y)) (insertTransformation_w α hα y) w).symm.trans ((key _ _ _ _ _ _ (α.naturality φ)
      ((Category.comp_id _).trans (Category.id_comp _).symm)).trans (insertMap_comp hone (α.app x)
        (hσ x) (hσ' x) (𝟙 (a.obj x)) (insertTransformation_w α hα x) (D'.map φ) (hσ' y) (a.map φ)
        (hnat' φ) w'))

/-- **The maps of entries of a pushed transformation** are in every class with identities that
contains those of the transformation. -/
theorem insertTransformation_entries (W : MorphismProperty C) [W.ContainsIdentities] (x : J)
    (hsurj : ∀ i', ∃ i, (α.app x).index i = some i')
    (hW : ∀ i i' (h : (α.app x).index i = some i'), W ((α.app x).map i i' h)) (j j')
    (h : ((insertTransformation hone α hσ hσ' hnat hnat' hα).app x).index j = some j') :
    W (((insertTransformation hone α hσ hσ' hnat hnat' hα).app x).map j j' h) := by
  have hconj : ∀ {X X' Y Y' : C} (e : X' = X) (g : X ⟶ Y) (e' : Y = Y'), W g →
      W (eqToHom e ≫ g ≫ eqToHom e') := by
    rintro X _ Y _ rfl g rfl hg
    rwa [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  have hw := insertTransformation_w α hα x
  by_cases hj : ∃ i, σ x i = some j
  · obtain ⟨i, hi⟩ := hj
    obtain ⟨i', hf, hi'⟩ := exists_preimage (α.app x) (𝟙 (a.obj x)) hw hi h
    exact (congrArg (fun g => W g)
        (insertMapEntry_eq hone (α.app x) (hσ x) (hσ' x) _ hw hi hf hi' h)).mpr
      (hconj _ _ _ (hW i i' hf))
  · obtain rfl : j = j' := Option.some.inj h
    have h₁ : insertEntry one (D.obj x) (σ x) j = one :=
      insertEntry_eq_one one fun i hi => hj ⟨i, hi⟩
    have h₂ : insertEntry one (D'.obj x) (σ' x) j = one := insertEntry_eq_one one fun i' hi' => by
      obtain ⟨i, hi⟩ := hsurj i'
      exact hj ⟨i, (congrFun (hα x) i).trans ((congrArg (Option.bind · (σ' x)) hi).trans hi')⟩
    refine (congrArg (fun g => W g)
        (hom_insertEntry_ext hone h₁ _ (eqToHom h₂ ≫ 𝟙 one ≫ eqToHom h₁.symm))).mpr
      (hconj _ _ _ (W.id_mem one))

end InfinityCat.PointedTuple

end
