import Canon.Lemmas.HigherCat.VertexPower
import Canon.Lemmas.FurtherProofs.SimplicialSpaces.Proofs.SharpPullback
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.Covering
import Mathlib.CategoryTheory.Elements

/-!
# Coverings of categories

If a functor `L` to types inverts all morphisms, the projection of its category of elements is a
covering on nerves, so a Kan fibration. Base change along Kan fibrations preserves weak
equivalences.

## Main results

* `FurtherProofs.MultifusionClassification.isCovering_nerveMap_π`
* `FurtherProofs.MultifusionClassification.isWeakEquivalence_nerveMap_precomp`: coverings are
  pulled back along weak equivalences.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HomotopicalAlgebra Limits
open BraidedDualizability.FramedPart (IsCovering)
open scoped SSet.modelCategoryQuillen

namespace FurtherProofs.MultifusionClassification

/-- A side of a homotopy pullback square is a weak equivalence if the opposite side is one. -/
theorem isWeakEquivalence_of_isHomotopyPullback {W X Y Z : SSet.{u}} {a : W ⟶ X} {b : W ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsHomotopyPullback a b f g) (hg : IsWeakEquivalence g) :
    IsWeakEquivalence a := by
  obtain ⟨-, X', Y', Z', α, β, γ, f', g', w, _, _, _, hα, hβ, hγ, -, hg', h⟩ := h
  have hg₁ : IsWeakEquivalence g' := .of_comp_left hβ (hg' ▸ hg.comp hγ)
  refine hα.of_comp_right ?_
  rw [← hoPullback.lift_fst w]
  exact h.comp (isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence f' hg₁)

section Elements

variable {D : Type (u + 1)} [Category.{u + 1} D] (L : D ⥤ Type u) {J : Type*} [Category* J]

/-- A functor to a category of elements. -/
def liftElements (z : J ⥤ D) (σ : ∀ j, L.obj (z.obj j))
    (h : ∀ ⦃i j⦄ (f : i ⟶ j), L.map (z.map f) (σ i) = σ j) : J ⥤ L.Elements where
  obj j := ⟨z.obj j, σ j⟩
  map f := ⟨z.map f, h f⟩

variable {L}

/-- Every functor to a category of elements is given by its elements. -/
theorem exists_eq_liftElements {x : J ⥤ L.Elements} {z : J ⥤ D}
    (h : x ⋙ CategoryOfElements.π L = z) : ∃ σ hσ, x = liftElements L z σ hσ := by
  subst h
  exact ⟨fun j => (x.obj j).2, fun _ _ f => (x.map f).2, rfl⟩

/-- Functors to a category of elements are equal if their elements are. -/
theorem liftElements_eq_iff {z : J ⥤ D} {σ τ : ∀ j, L.obj (z.obj j)} {hσ hτ} :
    liftElements L z σ hσ = liftElements L z τ hτ ↔ σ = τ := by
  refine ⟨fun h => funext fun j => ?_, fun h => by subst h; rfl⟩
  exact eq_of_heq (Sigma.mk.inj (Functor.congr_obj h j)).2

/-- The projection of a category of elements is a covering if the functor inverts all morphisms. -/
theorem isCovering_nerveMap_π (hL : ∀ ⦃a b : D⦄ (f : a ⟶ b), IsIso (L.map f)) :
    IsCovering (nerveMap (CategoryOfElements.π L)) := by
  intro d d' θ (z : Fin (d.unop.len + 1) ⥤ D) (x : Fin (d'.unop.len + 1) ⥤ L.Elements) hx
  let r := θ.unop.toOrderHom
  obtain ⟨σ, hσ, rfl⟩ := exists_eq_liftElements (x := x) (z := r.monotone.functor ⋙ z) hx
  let e (i : Fin (d.unop.len + 1)) : L.obj (z.obj 0) → L.obj (z.obj i) :=
    L.map (z.map (homOfLE (Fin.zero_le i)))
  have hb (i) : Function.Bijective (e i) := (isIso_iff_bijective _).1 (hL _)
  have he {i j} (f : i ⟶ j) (η : L.obj (z.obj 0)) : L.map (z.map f) (e i η) = e j η := by
    change L.map (z.map f) (L.map (z.map (homOfLE (Fin.zero_le i))) η) = _
    rw [← Functor.map_comp_apply, ← Functor.map_comp]
    rfl
  have hσ' (j) : σ j = L.map (z.map (r.monotone.functor.map (homOfLE (Fin.zero_le j)))) (σ 0) :=
    (hσ (homOfLE (Fin.zero_le j))).symm
  obtain ⟨η, hη⟩ := (hb (r 0)).2 (σ 0)
  refine ⟨liftElements L z (fun i => e i η) fun i j f => he f η, ⟨rfl, ?_⟩, ?_⟩
  · refine (liftElements_eq_iff (L := L) (z := r.monotone.functor ⋙ z)).2 (funext fun j => ?_)
    rw [hσ', ← hη]
    exact (he _ η).symm
  · rintro s ⟨hs, hs'⟩
    obtain ⟨τ, hτ, rfl⟩ := exists_eq_liftElements (x := s) (z := z) hs
    have h := (liftElements_eq_iff (L := L) (z := r.monotone.functor ⋙ z)).1 hs'
    refine (liftElements_eq_iff (L := L) (z := z)).2 (funext fun j => ?_)
    have h₀ : τ 0 = η := (hb (r 0)).1 ((hτ _).trans ((congrFun h 0).trans hη.symm))
    exact h₀ ▸ (hτ _).symm

end Elements

/-- **Coverings are pulled back along weak equivalences.** Let all maps of a functor `L` to types be
bijective. A functor that is a weak equivalence on nerves lifts to one of the categories of elements
that is a weak equivalence on nerves. -/
theorem isWeakEquivalence_nerveMap_precomp {C D : Type (u + 1)} [Category.{u + 1} C]
    [Category.{u + 1} D] (G : C ⥤ D) (hG : IsWeakEquivalence (nerveMap G)) (L : D ⥤ Type u)
    (hL : ∀ ⦃a b : D⦄ (f : a ⟶ b), IsIso (L.map f)) :
    IsWeakEquivalence (nerveMap (Functor.Elements.precomp G L)) := by
  have hq := isCovering_nerveMap_π hL
  have := hq.fibration
  have h := (isCovering_nerveMap_π (L := G ⋙ L) fun _ _ f => hL (G.map f)).isPullback hq
    (φ := nerveMap (Functor.Elements.precomp G L)) (f := nerveMap G) rfl fun z x hx => by
      obtain ⟨σ, hσ, rfl⟩ := exists_eq_liftElements (x := x) (z := z ⋙ G) hx
      refine ⟨liftElements (G ⋙ L) z σ hσ, ⟨rfl, rfl⟩, ?_⟩
      rintro s ⟨hs, hs'⟩
      obtain ⟨τ, hτ, rfl⟩ := exists_eq_liftElements (x := s) (z := z) hs
      exact (liftElements_eq_iff (L := G ⋙ L) (z := z)).2
        ((liftElements_eq_iff (L := L) (z := z ⋙ G)).1 hs')
  exact isWeakEquivalence_of_isHomotopyPullback
    ((CobordismProgram.Descent.isSharp_of_fibration _).isHomotopyPullback h) hG

end FurtherProofs.MultifusionClassification
