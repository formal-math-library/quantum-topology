/-
Right exact functors with values in functor categories.
-/
import Canon.Lemmas.FurtherProofs.CatC.Kelly
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Right exact functors with values in functor categories

Right exactness, in one or in several variables, is inherited by composites, detected by fully
faithful functors and by the values of functors into a functor category, and stable under finite
colimits.  So functors of several variables extend along a Kelly product in families.

## Main results

* `FurtherProofs.CatC.isMultiRex_of_evaluation`: functors into functor categories.
* `FurtherProofs.CatC.IsKelly.exists_extension_family`: the extension of families.
-/

open CategoryTheory CategoryTheory.Limits

namespace FurtherProofs.CatC

variable {C D E : Type*} [Category.{0} C] [Preadditive C] [Linear ℂ C] [Category.{0} D]
  [Preadditive D] [Linear ℂ D] [Category.{0} E] [Preadditive E] [Linear ℂ E]

/-- A functor isomorphic to a right exact one is right exact. -/
theorem IsRex.of_iso {F G : C ⥤ D} (e : F ≅ G) (hF : IsRex F) : IsRex G := by
  obtain ⟨_, _, _⟩ := hF
  have := Functor.additive_of_iso e
  exact ⟨this, Functor.linear_of_iso ℂ e, preservesFiniteColimits_of_natIso e⟩

/-- A composite of right exact functors is right exact. -/
theorem IsRex.comp {F : C ⥤ D} {G : D ⥤ E} (hF : IsRex F) (hG : IsRex G) : IsRex (F ⋙ G) := by
  obtain ⟨_, _, _⟩ := hF
  obtain ⟨_, _, _⟩ := hG
  exact ⟨inferInstance, inferInstance, comp_preservesFiniteColimits F G⟩

/-- A functor is right exact when it is so followed by a fully faithful linear functor. -/
theorem IsRex.of_comp {F : C ⥤ D} {J : D ⥤ E} [J.Full] [J.Faithful] [J.Additive] [J.Linear ℂ]
    (h : IsRex (F ⋙ J)) : IsRex F := by
  obtain ⟨_, _, _⟩ := h
  have : F.Additive := Functor.additive_of_comp_faithful F J
  refine ⟨this, ⟨fun f r => J.map_injective ?_⟩, ⟨fun K _ _ => ?_⟩⟩
  · simpa using (F ⋙ J).map_smul r f
  · exact preservesColimitsOfShape_of_reflects_of_preserves F J

/-- A functor into a functor category is right exact when its values are. -/
theorem isRex_of_evaluation {X : Type} [SmallCategory X] {F : C ⥤ X ⥤ E}
    (h : ∀ x, IsRex (F ⋙ (evaluation X E).obj x)) : IsRex F where
  additive := ⟨fun {_ _ _ _} => NatTrans.ext (funext fun x => (h x).additive.map_add)⟩
  linear := ⟨fun {_ _} f r => NatTrans.ext (funext fun x => (h x).linear.map_smul f r)⟩
  preservesFiniteColimits :=
    preservesFiniteColimits_of_evaluation _ fun x => (h x).preservesFiniteColimits

/-- The colimit of finite diagrams is a right exact functor. -/
theorem isRex_colim [HasFiniteColimits E] (J : Type) [SmallCategory J] [FinCategory J] :
    IsRex (colim : (J ⥤ E) ⥤ E) where
  additive := ⟨fun {_ _ _ _} => colimit.hom_ext fun _ => by simp⟩
  linear := ⟨fun _ _ => colimit.hom_ext fun _ => by simp⟩
  preservesFiniteColimits := inferInstance

/-- A finite colimit of right exact functors is right exact. -/
instance isClosedUnderColimitsOfShape_isRex [HasFiniteColimits E] (J : Type) [SmallCategory J]
    [FinCategory J] :
    ObjectProperty.IsClosedUnderColimitsOfShape (IsRex : ObjectProperty (C ⥤ E)) J where
  colimitsOfShape_le := by
    rintro G ⟨h⟩
    have := isRex_of_evaluation (F := h.diag.flip) h.prop_diag_obj
    exact (this.comp (isRex_colim J)).of_iso ((colimitIsoFlipCompColim h.diag).symm ≪≫
      (colimit.isColimit h.diag).coconePointUniqueUpToIso h.isColimit)

variable {ι : Type} {A : ι → Type} [∀ i, SmallCategory (A i)] [∀ i, Preadditive (A i)]
  [∀ i, Linear ℂ (A i)] {S : Set ι} {T T' : (∀ i, A i) ⥤ D}

/-- A functor isomorphic to a right exact one of several variables is right exact. -/
theorem IsMultiRex.of_iso (e : T ≅ T') (h : IsMultiRex S T) : IsMultiRex S T' where
  isRex i hi φ hφ := (h.isRex i hi φ hφ).of_iso (Functor.isoWhiskerLeft φ e)
  isIso_map f hf := by
    have := h.isIso_map f hf
    exact (NatIso.isIso_map_iff e f).1 this

/-- A right exact functor of several variables followed by a right exact functor is right exact. -/
theorem IsMultiRex.comp (h : IsMultiRex S T) {G : D ⥤ E} (hG : IsRex G) :
    IsMultiRex S (T ⋙ G) where
  isRex i hi φ hφ := IsRex.comp (F := φ ⋙ T) (h.isRex i hi φ hφ) hG
  isIso_map f hf := by
    have := h.isIso_map f hf
    exact inferInstanceAs (IsIso (G.map (T.map f)))

/-- A functor of several variables is right exact when it is so followed by a fully faithful linear
functor. -/
theorem IsMultiRex.of_comp {J : D ⥤ E} [J.Full] [J.Faithful] [J.Additive] [J.Linear ℂ]
    (h : IsMultiRex S (T ⋙ J)) : IsMultiRex S T where
  isRex i hi φ hφ := IsRex.of_comp (F := φ ⋙ T) (h.isRex i hi φ hφ)
  isIso_map f hf := by
    have : IsIso (J.map (T.map f)) := h.isIso_map f hf
    exact isIso_of_reflects_iso _ J

/-- A functor of several variables into a functor category is right exact when its values are. -/
theorem isMultiRex_of_evaluation {X : Type} [SmallCategory X] {T : (∀ i, A i) ⥤ X ⥤ E}
    (h : ∀ x, IsMultiRex S (T ⋙ (evaluation X E).obj x)) : IsMultiRex S T where
  isRex i hi φ hφ := isRex_of_evaluation fun x => (h x).isRex i hi φ hφ
  isIso_map f hf := (NatTrans.isIso_iff_isIso_app _).2 fun x => (h x).isIso_map f hf

/-- A finite colimit of right exact functors of several variables is right exact. -/
instance isClosedUnderColimitsOfShape_isMultiRex [HasFiniteColimits E] (J : Type) [SmallCategory J]
    [FinCategory J] : ObjectProperty.IsClosedUnderColimitsOfShape
      (IsMultiRex S : ObjectProperty ((∀ i, A i) ⥤ E)) J where
  colimitsOfShape_le := by
    rintro G ⟨h⟩
    have := isMultiRex_of_evaluation (T := h.diag.flip) h.prop_diag_obj
    exact (this.comp (isRex_colim J)).of_iso ((colimitIsoFlipCompColim h.diag).symm ≪≫
      (colimit.isColimit h.diag).coconePointUniqueUpToIso h.isColimit)

/-- Restriction along a Kelly product is bijective on transformations. -/
theorem IsKelly.bijective_whiskerLeft {q : (∀ i, A i) ⥤ D} (hq : IsKelly S q) {F : Type 1}
    [Category.{0} F] [Preadditive F] [Linear ℂ F] {G G' : D ⥤ F} (hG : IsRex G) (hG' : IsRex G') :
    Function.Bijective (Functor.whiskerLeft q : (G ⟶ G') → _) :=
  (Function.bijective_iff_existsUnique _).2 (hq.existsUnique hG hG')

/-- Right exact functors of several variables extend along a Kelly product in families, within any
class of families that is closed under finite colimits. -/
theorem IsKelly.exists_extension_family {q : (∀ i, A i) ⥤ D} (hq : IsKelly S q) {X : Type}
    [SmallCategory X] {F : Type 1} [Category.{0} F] [Preadditive F] [Linear ℂ F]
    [HasFiniteColimits F] {𝓒 : ObjectProperty (X ⥤ F)}
    (h𝓒 : ∀ (J : Type) [SmallCategory J] [FinCategory J], 𝓒.IsClosedUnderColimitsOfShape J)
    {B : (∀ i, A i) ⥤ X ⥤ F} (hB : ∀ x, IsMultiRex S (B ⋙ (evaluation X F).obj x))
    (hB' : ∀ a, 𝓒 (B.obj a)) :
    ∃ G : D ⥤ X ⥤ F, (∀ x, IsRex (G ⋙ (evaluation X F).obj x)) ∧ (∀ k, 𝓒 (G.obj k)) ∧
      Nonempty (q ⋙ G ≅ B) := by
  have : HasFiniteColimits 𝓒.FullSubcategory := ⟨fun J _ _ => inferInstance⟩
  have hT : IsMultiRex S (𝓒.lift B hB') :=
    IsMultiRex.of_comp (J := 𝓒.ι) (isMultiRex_of_evaluation hB)
  obtain ⟨G, hG, ⟨e⟩⟩ := hq.exists_extension hT
  refine ⟨G ⋙ 𝓒.ι, fun x => IsRex.comp (G := 𝓒.ι ⋙ (evaluation X F).obj x) hG ?_,
    fun k => (G.obj k).property, ⟨Functor.isoWhiskerRight e 𝓒.ι⟩⟩
  exact ⟨inferInstance, ⟨fun _ _ => rfl⟩, ⟨fun J _ _ => inferInstance⟩⟩

end FurtherProofs.CatC
