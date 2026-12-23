import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.TheoremA
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.FiniteTransformations
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.FreeModel
import Mathlib.CategoryTheory.Elements

/-!
# A contractible finite covering of a free model

The isomorphisms of a super fibre functor with the values of a free model of the spectrum form a
covering of the model, which is finite and contractible.

## Main definitions

* `FurtherProofs.MultifusionClassification.sheets G t`: the morphisms from an object `t` to the
  values of a functor `G`.

## Main results

* `FurtherProofs.MultifusionClassification.FreeModel.exists_sheets`
-/

universe u v w

open CategoryTheory MonoidalCategory HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification

section

variable {P : Type u} [SmallCategory P] {S : Type w} [Groupoid.{v} S] (G : P ⥤ S) (t : S)
  [∀ q, Small.{u} (t ⟶ G.obj q)]

/-- The morphisms from an object to the values of a functor. -/
noncomputable def sheets : P ⥤ Type u where
  obj q := Shrink.{u} (t ⟶ G.obj q)
  map f := ↾fun x => equivShrink _ ((equivShrink _).symm x ≫ G.map f)
  map_id q := by
    ext x
    simp
  map_comp f g := by
    ext x
    simp

theorem sheets_map_iff {q q' : P} (f : q ⟶ q') (h : t ⟶ G.obj q) (h' : t ⟶ G.obj q') :
    (sheets G t).map f (equivShrink _ h) = equivShrink _ h' ↔ h ≫ G.map f = h' := by
  change equivShrink _ ((equivShrink _).symm (equivShrink _ h) ≫ G.map f) = _ ↔ _
  rw [Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq]

/-- The morphisms to the values in a groupoid are permuted. -/
theorem isIso_sheets {q q' : P} (f : q ⟶ q') : IsIso ((sheets G t).map f) :=
  (isIso_iff_bijective _).2 ⟨fun x y h => (equivShrink _).symm.injective
    ((cancel_mono (G.map f)).1 ((equivShrink _).injective h)), fun x =>
      ⟨equivShrink _ ((equivShrink _).symm x ≫ Groupoid.inv (G.map f)), by
        obtain ⟨x, rfl⟩ := (equivShrink _).surjective x
        rw [sheets_map_iff, Equiv.symm_apply_apply, Category.assoc, Groupoid.inv_comp,
          Category.comp_id]⟩⟩

/-- The morphisms to an object and the inverse morphisms from it. -/
noncomputable def toSheets : CostructuredArrow G t ⥤ (sheets G t).Elements where
  obj x := ⟨x.left, equivShrink _ (Groupoid.inv x.hom)⟩
  map {x y} f := ⟨f.left, (sheets_map_iff _ _ _ _ _).2 (by
    rw [← CostructuredArrow.w f, Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, IsIso.inv_comp,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id])⟩

/-- Taking inverses is an equivalence. -/
theorem isEquivalence_toSheets : (toSheets G t).IsEquivalence where
  faithful := ⟨fun h => CostructuredArrow.hom_ext _ _ (congrArg Subtype.val h)⟩
  full := ⟨fun {x y} f => by
    obtain ⟨f, hf⟩ := f
    change x.left ⟶ y.left at f
    have h := (sheets_map_iff G t f (Groupoid.inv x.hom) (Groupoid.inv y.hom)).1 hf
    refine ⟨CostructuredArrow.homMk f ?_, Subtype.ext rfl⟩
    rw [← cancel_epi (Groupoid.inv x.hom), reassoc_of% h, Groupoid.inv_comp, Groupoid.inv_comp]⟩
  essSurj := ⟨fun x => by
    obtain ⟨q, x⟩ := x
    obtain ⟨x, rfl⟩ := (equivShrink _).surjective x
    exact ⟨CostructuredArrow.mk (Groupoid.inv x), ⟨eqToIso (Sigma.ext rfl (heq_of_eq
      (congrArg (equivShrink _) (by simp))))⟩⟩⟩

end

variable {k : Type u} [Field k] [IsAlgClosed k] {E : Type (u + 1)} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [SymmetricCategory E] [IsMultifusion k E]

/-- **The finite covering** of a free model by the isomorphisms with a super fibre functor is
contractible. -/
theorem FreeModel.exists_sheets (P : FreeModel k E) (p : P.Obj) :
    ∃ (Φ : P.Obj ⥤ Type u) (_ : ∀ q, Finite (Φ.obj q)) (_ : ∀ {q q' : P.Obj} (u : q ⟶ q'),
      IsIso (Φ.map u)) (_ : Φ.obj p), Contracts Φ.Elements := by
  have := finite_superFiberFunctor_hom k (P.fiber.obj p)
  have := isEquivalence_toSheets P.fiber (P.fiber.obj p)
  exact ⟨sheets P.fiber (P.fiber.obj p), fun q =>
    Finite.of_equiv _ (equivShrink.{u} (P.fiber.obj p ⟶ P.fiber.obj q)), isIso_sheets _ _,
    equivShrink _ (𝟙 _), (P.contracts (P.fiber.obj p)).of_equivalence (toSheets _ _).asEquivalence⟩

end FurtherProofs.MultifusionClassification
