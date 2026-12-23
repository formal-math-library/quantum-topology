import Canon.InfinityCat.LeftOrthogonal
import Canon.Lemmas.FurtherTheory.InfinityCat.AdjointGeneration
import Mathlib.CategoryTheory.Simple

/-!
# Simple objects of a class that is an abelian category

If the objects of a class in a stable infinity-category are, up to isomorphism, the values of a
fully faithful functor on a category, the simple objects of the class are those of the category.

## Main results

* `InfinityCat.isSimpleIn_iff_simple`
-/

universe u

open CategoryTheory SSet Simplicial Limits

namespace CategoryTheory

variable {H D : Type*} [Category* H] [Category* D] [HasZeroMorphisms D]

/-- For a fully faithful functor onto a class `S` of objects, an object is simple in the source
exactly when a morphism to it in `S`, injective on the morphisms from `S`, is an isomorphism exactly
for a source that is not zero. -/
theorem simple_iff_of_fullyFaithful (G : D ⥤ H) [G.Full] [G.Faithful] {S : Set H}
    (hG : ∀ a X, Nonempty (X ≅ G.obj a) → X ∈ S) (hS : ∀ X ∈ S, ∃ a, Nonempty (X ≅ G.obj a))
    (h0 : ∀ a, IsZero a → IsZero (G.obj a)) {X : H} {a : D} (i : X ≅ G.obj a) :
    Simple a ↔ ∀ M ∈ S, ∀ f : M ⟶ X, (∀ W ∈ S, Function.Injective fun g : W ⟶ M => g ≫ f) →
      (IsIso f ↔ ¬ IsZero M) := by
  have zero : ∀ {V : H} {m : D} (_ : V ≅ G.obj m) (f : m ⟶ a), Mono f →
      (f ≠ 0 ↔ ¬ IsZero V) := fun {V m} j f _ => by
    rw [ne_eq, not_iff_not]
    refine ⟨fun h => (h0 m ((IsZero.iff_id_eq_zero m).2
      ((cancel_mono f).1 (by simp [h])))).of_iso j, fun h => ?_⟩
    have h := h.of_iso j.symm
    rw [← Category.id_comp f, G.map_injective (h.eq_of_src (G.map (𝟙 m)) (G.map 0)), zero_comp]
  have mono : ∀ {V : H} {m : D} (j : V ≅ G.obj m) (f : m ⟶ a),
      (∀ W ∈ S, Function.Injective fun g : W ⟶ V => g ≫ j.hom ≫ G.map f ≫ i.inv) ↔
        Mono f := fun {V m} j f => by
    refine ⟨fun h => ⟨fun {b} g g' e => G.map_injective ?_⟩, fun _ W hW g g' e => ?_⟩
    · have := @h (G.obj b) (hG b _ ⟨Iso.refl _⟩) (G.map g ≫ j.inv) (G.map g' ≫ j.inv) (by
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [← G.map_comp_assoc, e, G.map_comp_assoc])
      exact (cancel_mono j.inv).1 this
    · obtain ⟨b, ⟨l⟩⟩ := hS W hW
      obtain ⟨p, hp⟩ := G.map_surjective (l.inv ≫ g ≫ j.hom)
      obtain ⟨p', hp'⟩ := G.map_surjective (l.inv ≫ g' ≫ j.hom)
      have e' : (g ≫ j.hom ≫ G.map f) ≫ i.inv = (g' ≫ j.hom ≫ G.map f) ≫ i.inv := by simpa using e
      have : p = p' := (cancel_mono f).1 (G.map_injective (by
        simp only [G.map_comp, hp, hp', Category.assoc, (cancel_mono i.inv).1 e']))
      exact (cancel_mono j.hom).1 ((cancel_epi l.inv).1 (by rw [← hp, ← hp', this]))
  have iso : ∀ {V : H} {m : D} (j : V ≅ G.obj m) (f : m ⟶ a),
      IsIso (j.hom ≫ G.map f ≫ i.inv) ↔ IsIso f := fun {V m} j f => by
    rw [← isIso_iff_of_reflects_iso f G]
    refine ⟨fun h => ?_, fun _ => inferInstance⟩
    rw [show G.map f = j.inv ≫ (j.hom ≫ G.map f ≫ i.inv) ≫ i.hom by simp]
    infer_instance
  refine ⟨fun h M hM g hg => ?_, fun h => ⟨fun {m} f hf => ?_⟩⟩
  · obtain ⟨m, ⟨j⟩⟩ := hS M hM
    obtain ⟨f, hf⟩ := G.map_surjective (j.inv ≫ g ≫ i.hom)
    obtain rfl : g = j.hom ≫ G.map f ≫ i.inv := by simp [hf]
    have := (mono j f).1 hg
    rw [iso, ← zero j f this, Simple.mono_isIso_iff_nonzero f]
  · rw [zero (Iso.refl _) f hf, ← iso (Iso.refl _) f]
    exact h _ (hG m _ ⟨Iso.refl _⟩) _ ((mono (Iso.refl _) f).2 hf)

end CategoryTheory

namespace InfinityCat

/-- **The simple objects of a class equivalent to a category are those of the category.** -/
theorem isSimpleIn_iff_simple {C : SSet.{u}} (hC : IsStableCategory C) {S : Set (C _⦋0⦌)}
    {D : Type*} [Category* D] [HasZeroMorphisms D] (G : D ⥤ hoFunctor.obj C) [G.Full] [G.Faithful]
    (hG : ∀ a x, Nonempty (hoObj x ≅ G.obj a) → x ∈ S)
    (hS : ∀ x ∈ S, ∃ a, Nonempty (hoObj x ≅ G.obj a)) (h0 : ∀ a, IsZero a → IsZero (G.obj a))
    {x : C _⦋0⦌} {a : D} (i : hoObj x ≅ G.obj a) : IsSimpleIn C S x ↔ Simple a := by
  rw [simple_iff_of_fullyFaithful G (S := {X | X.as.as ∈ S}) (fun a X => hG a X.as.as)
    (fun X => hS X.as.as) h0 i]
  refine (and_iff_right (hG a x ⟨i⟩)).trans ⟨fun h M hM f hf => ?_, fun h m hm f hf => ?_⟩
  · exact (h M.as.as hM f fun w hw => hf (hoObj w) hw).trans
      (not_congr (FurtherTheory.isZeroVertex_iff_isZero hC))
  · exact (h (hoObj m) hm f fun W hW => hf W.as.as hW).trans
      (not_congr (FurtherTheory.isZeroVertex_iff_isZero hC)).symm

end InfinityCat
