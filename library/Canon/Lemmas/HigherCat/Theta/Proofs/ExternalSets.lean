import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.Bridge.Proofs.HigherCat.Theta.ExternalProduct
import Canon.Lemmas.HigherCat.CoherentExhaust

/-!
# Coherent transformations out of products of diagrams of sets

Let `G` be a diagram of spaces in two variables. If all rows of `G` see a map of diagrams of sets as
an equivalence, then `G` sees the product of this map with every diagram of sets as an equivalence,
and likewise for the columns.

## Main definitions and results

* `HigherCat.external S A`: the product of two diagrams of sets in different variables.
* `HigherCat.isWeakEquivalence_res_external`, `HigherCat.isWeakEquivalence_res_external'`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace HigherCat

open Canon (mapSpace)

variable {E : Type} [SmallCategory E] {G : SimplexCategoryᵒᵖ × E ⥤ SSet.{u}}

/-- The product of diagrams of sets in two variables. -/
abbrev external (S : SimplexCategoryᵒᵖ ⥤ Type u) (A : E ⥤ Type u) :
    SimplexCategoryᵒᵖ × E ⥤ Type u where
  obj p := S.obj p.1 × A.obj p.2
  map f := ↾fun x => (S.map f.1 x.1, A.map f.2 x.2)

namespace external

/-- The product is functorial in the first factor. -/
def map {S T : SimplexCategoryᵒᵖ ⥤ Type u} (c : S ⟶ T) (A : E ⥤ Type u) :
    external S A ⟶ external T A where
  app p := ↾fun x => (c.app p.1 x.1, x.2)
  naturality p q f := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact congrArg (fun t => (t, A.map f.2 x.2)) (NatTrans.naturality_apply c f.1 x.1)

/-- The diagram of discrete spaces is the product of the two. -/
def iso (S : SimplexCategoryᵒᵖ ⥤ Type u) (A : E ⥤ Type u) :
    external S A ⋙ discrete ≅ mapSpace.external (S ⋙ discrete) (A ⋙ discrete) where
  hom := { app := fun p => { app := fun l => ↾fun x => (x.1, x.2) } }
  inv := { app := fun p => { app := fun l => ↾fun x => (x.1, x.2) } }

theorem map_iso {S T : SimplexCategoryᵒᵖ ⥤ Type u} (c : S ⟶ T) (A : E ⥤ Type u) :
    Functor.whiskerRight (map c A) discrete ≫ (iso T A).hom = (iso S A).hom ≫
      Functor.whiskerLeft (CategoryTheory.Prod.fst _ E) (Functor.whiskerRight c discrete) ▷ _ :=
  rfl

/-- The product is functorial in the second factor. -/
def map' (S : SimplexCategoryᵒᵖ ⥤ Type u) {A B : E ⥤ Type u} (t : A ⟶ B) :
    external S A ⟶ external S B where
  app p := ↾fun x => (x.1, t.app p.2 x.2)
  naturality p q f := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact congrArg (fun y => (S.map f.1 x.1, y)) (NatTrans.naturality_apply t f.2 x.2)

/-- The diagram of discrete spaces is the product of the two in the other order. -/
def iso' (S : SimplexCategoryᵒᵖ ⥤ Type u) (A : E ⥤ Type u) :
    external S A ⋙ discrete ≅ (CategoryTheory.Prod.snd _ E ⋙ A ⋙ discrete) ⊗
      (CategoryTheory.Prod.fst _ E ⋙ S ⋙ discrete) where
  hom := { app := fun p => { app := fun l => ↾fun x => (x.2, x.1) } }
  inv := { app := fun p => { app := fun l => ↾fun x => (x.2, x.1) } }

theorem map_iso' (S : SimplexCategoryᵒᵖ ⥤ Type u) {A B : E ⥤ Type u} (t : A ⟶ B) :
    Functor.whiskerRight (map' S t) discrete ≫ (iso' S B).hom = (iso' S A).hom ≫
      Functor.whiskerLeft (CategoryTheory.Prod.snd _ E) (Functor.whiskerRight t discrete) ▷ _ :=
  rfl

end external

/-- Restriction of mapping spaces does not see levelwise weak equivalences of targets. -/
theorem isWeakEquivalence_precomp_congr {D : Type} [SmallCategory D] {A B Y Z : D ⥤ SSet.{u}}
    (f : A ⟶ B) (hY : Canon.IsInjectivelyFibrant Y) (hZ : Canon.IsInjectivelyFibrant Z) {η : Y ⟶ Z}
    (hη : Canon.IsLevelwiseWeakEquivalence η) :
    Canon.IsWeakEquivalence (mapSpace.precomp f Y) ↔
      Canon.IsWeakEquivalence (mapSpace.precomp f Z) := by
  have h := mapSpace.isWeakEquivalence_postcomp_of_levelwise hη hY hZ
  have e : mapSpace.precomp f Y ≫ mapSpace.postcomp A η =
      mapSpace.postcomp B η ≫ mapSpace.precomp f Z := by
    refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun φ => ?_
    exact Category.assoc (Functor.whiskerRight f (tensorRight (SSet.stdSimplex.obj l.unop))) φ η
  rw [← Canon.IsWeakEquivalence.comp_iff_left (h A), e,
    Canon.IsWeakEquivalence.comp_iff_right (h B)]

/-- Coherent transformations into a diagram are the maps into an injectively fibrant replacement. -/
theorem isWeakEquivalence_precomp_iff {D : Type} [SmallCategory D] {A B H Z : D ⥤ SSet.{u}}
    (f : A ⟶ B) (hH : ∀ d, SSet.KanComplex (H.obj d)) (hZ : Canon.IsInjectivelyFibrant Z)
    {η : H ⟶ Z} (hη : Canon.IsLevelwiseWeakEquivalence η) :
    Canon.IsWeakEquivalence (mapSpace.precomp f Z) ↔
      IsWeakEquivalence (coherentNat.precomp f H) := by
  have hH' := Canon.InjectiveReplacement.isInjectivelyFibrant hH
  have hZ' := Canon.InjectiveReplacement.isInjectivelyFibrant hZ.kanComplex_obj
  rw [isWeakEquivalence_precomp_congr f hZ hZ'
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit Z),
    ← isWeakEquivalence_precomp_congr f hH' hZ'
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_map hη),
    ← Bridge.isWeakEquivalence_iff, Bridge.precomp_eq, Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso _),
    Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso _)]

/-- Restriction may be computed along an isomorphic map into an injectively fibrant replacement. -/
theorem isWeakEquivalence_res_of_iso {D : Type} [SmallCategory D] {H : D ⥤ SSet.{u}}
    (hH : ∀ d, SSet.KanComplex (H.obj d)) {P Q : D ⥤ Type u} (α : P ⟶ Q) {A B : D ⥤ SSet.{u}}
    (eP : P ⋙ discrete ≅ A) (eQ : Q ⋙ discrete ≅ B) (f : A ⟶ B)
    (w : Functor.whiskerRight α discrete ≫ eQ.hom = eP.hom ≫ f)
    (h : Canon.IsWeakEquivalence (mapSpace.precomp f (Canon.InjectiveReplacement.obj H))) :
    IsWeakEquivalence (coherentNat.res α H) := by
  let Z := Canon.InjectiveReplacement.obj H
  have hi : ∀ {A B : D ⥤ SSet.{u}} (e : A ≅ B), IsIso (mapSpace.precomp e.hom Z) := fun e =>
    ⟨mapSpace.precomp e.inv Z, by rw [← mapSpace.precomp_comp, Iso.inv_hom_id, mapSpace.precomp_id],
      by rw [← mapSpace.precomp_comp, Iso.hom_inv_id, mapSpace.precomp_id]⟩
  refine (isWeakEquivalence_precomp_iff _ hH (Canon.InjectiveReplacement.isInjectivelyFibrant hH)
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit H)).1 ?_
  have := hi eP
  have := hi eQ
  rw [← Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso
    (mapSpace.precomp eQ.hom Z)), ← mapSpace.precomp_comp, w, mapSpace.precomp_comp,
    Canon.IsWeakEquivalence.comp_iff_left]
  · exact h
  · exact Canon.IsWeakEquivalence.of_isIso _

/-- A map of diagrams of sets on the first factor that all rows see as an equivalence gives one
after taking the product with any diagram on the second factor. -/
theorem isWeakEquivalence_res_external (hK : ∀ p, SSet.KanComplex (G.obj p))
    {S T : SimplexCategoryᵒᵖ ⥤ Type u} (c : S ⟶ T) (A : E ⥤ Type u)
    (h : ∀ e, Canon.IsWeakEquivalence (mapSpace.precomp (Functor.whiskerRight c discrete)
      (CategoryTheory.Prod.sectL _ e ⋙ Canon.InjectiveReplacement.obj G))) :
    IsWeakEquivalence (coherentNat.res (external.map c A) G) :=
  isWeakEquivalence_res_of_iso hK _ (external.iso S A) (external.iso T A) _ (external.map_iso c A)
    (mapSpace.isWeakEquivalence_precomp_external (Functor.whiskerRight c discrete)
      (Canon.InjectiveReplacement.isInjectivelyFibrant hK) h (A ⋙ discrete))

/-- A map of diagrams of sets on the second factor that all columns see as an equivalence gives one
after taking the product with any diagram on the first factor. -/
theorem isWeakEquivalence_res_external' (hK : ∀ p, SSet.KanComplex (G.obj p))
    (S : SimplexCategoryᵒᵖ ⥤ Type u) {A B : E ⥤ Type u} (t : A ⟶ B)
    (h : ∀ k, IsWeakEquivalence (coherentNat.res t (CategoryTheory.Prod.sectR k E ⋙ G))) :
    IsWeakEquivalence (coherentNat.res (external.map' S t) G) := by
  have hZ := Canon.InjectiveReplacement.isInjectivelyFibrant hK
  have h' (k : SimplexCategoryᵒᵖ) : Canon.IsWeakEquivalence (mapSpace.precomp
      (Functor.whiskerRight t discrete)
        (CategoryTheory.Prod.sectR k E ⋙ Canon.InjectiveReplacement.obj G)) := by
    let η := Functor.whiskerLeft (CategoryTheory.Prod.sectR k E) (Canon.InjectiveReplacement.unit G)
    have hη : Canon.IsLevelwiseWeakEquivalence η := fun _ =>
      Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit G _
    exact (isWeakEquivalence_precomp_iff _ (fun e => hK (k, e))
      (mapSpace.isInjectivelyFibrant_column hZ k) hη).2 (h k)
  have := mapSpace.isWeakEquivalence_precomp_external' (Functor.whiskerRight t discrete) hZ h'
    (S ⋙ discrete)
  exact isWeakEquivalence_res_of_iso hK _ (external.iso' S A) (external.iso' S B) _
    (external.map_iso' S t) this

end HigherCat
