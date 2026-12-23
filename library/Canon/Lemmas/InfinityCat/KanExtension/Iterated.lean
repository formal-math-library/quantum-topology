import Canon.Lemmas.InfinityCat.KanExtension.BelowMap
import Canon.Lemmas.InfinityCat.KanExtension.SectionsRestriction
import Canon.Lemmas.InfinityCat.KanExtension.Transitivity
import Canon.Lemmas.InfinityCat.MapsOver

/-!
# Iterated left Kan extensions

Let a map on the nerve of a category be, at the objects of a full subcategory `P`, a left Kan
extension from a smaller full subcategory `Y`.  At every object, it is then a left Kan extension
from `Y` if and only if it is one from `P` (Lurie, *Higher topos theory*, 4.3.2.8).

## Main results

* `InfinityCat.KanExtension.isColimitOver_cone_iff`
* `InfinityCat.KanExtension.isEquivalence_mapsOverMap_of_isColimitOver`: left Kan extensions are
  determined by their restriction to every larger full subcategory.
-/

universe u

open CategoryTheory Simplicial SSet Opposite InfinityCat.NerveCone InfinityCat.JoinChains

noncomputable section

namespace InfinityCat.KanExtension

variable {Q : Type u} [Category.{0} Q] {Y P : ObjectProperty Q} {X S : SSet.{u}} {q : X ⟶ S}

/-- The objects of `Y` over `b`, among those of a larger class `P`. -/
def belowPart (h : Y ≤ P) (b : Q) :
    Below Y b ⥤ ObjectProperty.FullSubcategory fun a : Below P b ↦ Y a.left.obj where
  obj a := ⟨CostructuredArrow.mk (S := P.ι)
    (Y := (⟨a.left.obj, h _ a.left.property⟩ : P.FullSubcategory)) a.hom, a.left.property⟩
  map f := ObjectProperty.homMk (CostructuredArrow.homMk (ObjectProperty.homMk f.left.hom)
    (CostructuredArrow.w f))

instance (h : Y ≤ P) (b : Q) : (belowPart h b).Full :=
  ⟨fun f ↦ ⟨CostructuredArrow.homMk (ObjectProperty.homMk f.hom.left.hom)
    (CostructuredArrow.w f.hom), rfl⟩⟩

instance (h : Y ≤ P) (b : Q) : (belowPart h b).Faithful :=
  ⟨fun h' ↦ CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _
    (congrArg (fun f ↦ f.hom.left.hom) h'))⟩

theorem belowPart_bijective (h : Y ≤ P) (b : Q) : Function.Bijective (belowPart h b).obj := by
  constructor
  · intro a a' e
    obtain ⟨⟨c, hc⟩, f, rfl⟩ := a.mk_surjective
    obtain ⟨⟨c', hc'⟩, f', rfl⟩ := a'.mk_surjective
    obtain rfl : c = c' := congrArg (fun z ↦ z.obj.left.obj) e
    obtain rfl : f = f' := eq_of_heq (congr_arg_heq (fun z ↦ Comma.hom z.obj) e)
    rfl
  · rintro ⟨a, ha⟩
    obtain ⟨⟨c, hc⟩, f, rfl⟩ := a.mk_surjective
    exact ⟨CostructuredArrow.mk (S := Y.ι) (Y := (⟨c, ha⟩ : Y.FullSubcategory)) f, rfl⟩

/-- **Iterated left Kan extensions.** If a map is a left Kan extension from `Y` at the objects of
`P`, then it is one from `Y` exactly where it is one from `P`. -/
theorem isColimitOver_cone_iff [InnerFibration q] [Quasicategory S] (h : Y ≤ P) (F : nerve Q ⟶ X)
    (hF : ∀ w, P w → ¬ Y w → IsColimitOver q (nerveMap (cone Y (ComposableArrows.mk₀ w)) ≫ F))
    (b : Q) : IsColimitOver q (nerveMap (cone Y (ComposableArrows.mk₀ b)) ≫ F) ↔
      IsColimitOver q (nerveMap (cone P (ComposableArrows.mk₀ b)) ≫ F) := by
  let Z : Below P b → Prop := fun a ↦ Y a.left.obj
  let C : nerve (Join (Below P b) (Fin 1)) ⟶ X := nerveMap (cone P (ComposableArrows.mk₀ b)) ≫ F
  have e : Join.mapPair (belowPart h b) (𝟭 (Fin 1)) ⋙ part 0 Z ⋙ cone P (ComposableArrows.mk₀ b) =
      cone Y (ComposableArrows.mk₀ b) := by
    refine CategoryTheory.Functor.hext (fun z ↦ ?_) fun z z' φ ↦ ?_
    · cases z <;> rfl
    · cases φ <;> rfl
  have h₁ : IsColimitOver q (nerveMap (cone Y (ComposableArrows.mk₀ b)) ≫ F) ↔
      IsColimitOver q (nerveMap (part 0 Z) ≫ C) :=
    (congrArg (fun Φ ↦ IsColimitOver q (nerveMap Φ ≫ F)) e.symm).to_iff.trans
      (isColimitOver_comp_iff (F := nerveMap (part 0 Z) ≫ C) (belowPart h b)
        (belowPart_bijective h b))
  refine h₁.trans (isColimitOver_restriction_iff C fun w hw ↦ ?_)
  have e' : Join.mapPair (belowOverBelow Y w) (𝟭 (Fin 1)) ⋙
      cone Y (ComposableArrows.mk₀ w.left.obj) = cone Z (ComposableArrows.mk₀ w) ⋙
        Join.inclLeft _ (Fin 1) ⋙ cone P (ComposableArrows.mk₀ b) :=
    (mapPair_belowOverBelow_comp_cone Y w).trans
      (congrArg (cone Z (ComposableArrows.mk₀ w) ⋙ ·)
        (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl))
  exact (congrArg (fun Φ ↦ IsColimitOver q (nerveMap Φ ≫ F)) e').mp
    ((isColimitOver_comp_iff _ (belowOverBelow_bijective Y w h)).2
      (hF w.left.obj w.left.property hw))

/-- **Left Kan extensions from `Y` are determined by their restriction to a larger full subcategory
`P`**: restriction to `P` is an equivalence from the infinity-category of the left Kan extensions in
`A` to that of the maps that are equivalent to their restrictions. -/
theorem isEquivalence_mapsOverMap_of_isColimitOver {D : Type u} [Category.{0} D] {q : X ⟶ nerve D}
    [InnerFibration q] (hYP : Y ≤ P) {v : nerve Q ⟶ nerve D}
    {v' : nerve P.FullSubcategory ⟶ nerve D} (hv : nerveMap P.ι ≫ v = v') {A : Set (nerve Q ⟶ X)}
    {A' : Set (nerve P.FullSubcategory ⟶ X)}
    {h : ∀ a ∈ A, nerveMap P.ι ≫ a ≫ 𝟙 X ∈ A'}
    (hA : ∀ a ∈ A, a ≫ q = v → ∀ b, ¬ Y b →
      IsColimitOver q (nerveMap (cone Y (ComposableArrows.mk₀ b)) ≫ a))
    (ess : ∀ a' ∈ A', a' ≫ q = v' →
      ∃ a ∈ A, a ≫ q = v ∧ AreNaturallyEquivalentOver q (nerveMap P.ι ≫ a) a') :
    IsEquivalence (mapsOverMap (nerveMap P.ι) (𝟙 X) hv (Category.id_comp q) h) := by
  subst hv
  have := isEquivalence_sectionsPrecomposition_of_isColimitOver (R := (· ∈ A)) (R' := (· ∈ A'))
    (v := v) (π := q) (Y := P) (fun a _ ha ↦ h a ha) (fun a hav ha b hb ↦
      (isColimitOver_cone_iff hYP a (fun w _ hw ↦ hA a ha hav w hw) b).1
        (hA a ha hav b fun hY ↦ hb (hYP _ hY))) fun a' ha' h' ↦ by
      obtain ⟨a, ha, hav, haa'⟩ := ess a' h' ha'
      exact ⟨a, hav, ha, haa'⟩
  exact this

end InfinityCat.KanExtension
