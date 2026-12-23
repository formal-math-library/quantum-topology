/-
The foam complex of a diagram does not depend on the foamation.
-/
import Canon.FoamCategories.FoamComplex
import Canon.Lemmas.FurtherTheory.FoamCategories.FoamBaseChange
import Canon.Lemmas.FurtherTheory.Foamation.Graded
import Canon.Lemmas.FoamCategories.Complexes.InvertibleComplex
import Canon.Lemmas.FoamCategories.Foamation.Uniqueness
import Canon.Lemmas.FoamCategories.Invariance.MoveReduction

/-!
# The complex of a diagram and the choice of the foamation

The complexes of webs of tangle diagrams are formed with a foamation.  Over every commutative ring
and at every stage there is one, and all of them give a diagram isomorphic complexes.

* `FoamCat.exists_isFoamation`: foamations exist.
* `FoamCat.nonempty_ladderComplex_iso`: the complexes of tangles.
* `FoamCat.exists_foamComplex_iso`: the complexes of links.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory Diagram.Layered.Piece

noncomputable section

namespace FoamCat

section Composites

variable {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Limits.HasFiniteBiproducts (a ⟶ b)] [LocallyPreadditive B]

/-- Isomorphic factors have isomorphic composites. -/
private def hcompComplexIso {a b c : B} {K K' : BoundedHomComplex a b}
    {L L' : BoundedHomComplex b c} (e : K.1 ≅ K'.1) (e' : L.1 ≅ L'.1) :
    (hcompComplex K L).1 ≅ (hcompComplex K' L').1 where
  hom := hcompComplexMap e.hom e'.hom
  inv := hcompComplexMap e.inv e'.inv
  hom_inv_id := by
    rw [← hcompComplexMap_comp, e.hom_inv_id, e'.hom_inv_id, hcompComplexMap_id]
  inv_hom_id := by
    rw [← hcompComplexMap_comp, e.inv_hom_id, e'.inv_hom_id, hcompComplexMap_id]

/-- Isomorphic complexes of the layers give isomorphic composites. -/
private theorem nonempty_pathComplex_iso {n : ℕ} {o o' : List (Strand n) → B}
    (ho : ∀ u, o u = o' u)
    (piece : ∀ l : LinkLayer n, BoundedHomComplex (o (l.dom Strand.reverse PEmpty.elim))
      (o (l.cod Strand.reverse PEmpty.elim)))
    (piece' : ∀ l : LinkLayer n, BoundedHomComplex (o' (l.dom Strand.reverse PEmpty.elim))
      (o' (l.cod Strand.reverse PEmpty.elim)))
    (hp : ∀ l, Nonempty ((castHomComplex (ho _) (ho _) (piece l)).1 ≅ (piece' l).1)) :
    ∀ (ls : List (LinkLayer n)) (u v : List (Strand n)) (h : IsTanglePath u ls v),
      Nonempty ((castHomComplex (ho u) (ho v) (pathComplex o piece ls u v h)).1 ≅
        (pathComplex o' piece' ls u v h).1) := by
  obtain rfl : o = o' := funext ho
  intro ls
  induction ls with
  | nil =>
    intro u v h
    obtain rfl : u = v := h
    exact ⟨.refl _⟩
  | cons l ls ih =>
    intro u v h
    obtain ⟨rfl, h₂⟩ := h
    obtain ⟨e⟩ := hp l
    obtain ⟨e'⟩ := ih _ v h₂
    exact ⟨hcompComplexIso e e'⟩

end Composites

/-- **A foamation exists**, over every commutative ring and for all `n` and `m`. -/
theorem exists_isFoamation (k : Type u) [CommRing k] (n m : ℕ) :
    ∃ Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n), IsFoamation n Φ :=
  ⟨_, (FurtherTheory.FoamBaseChange.respectsRelations k).isFoamation⟩

variable {k : Type u} [CommRing k] {n s : ℕ}
  {Φ Ψ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)}

/-- **Two foamations give a tangle diagram isomorphic complexes.** -/
theorem nonempty_ladderComplex_iso (hΦ : IsFoamation n Φ) (hΨ : IsFoamation n Ψ)
    {u v : List (Strand n)} (ls : List (LinkLayer n)) (h : IsTanglePath u ls v) :
    Nonempty ((castHomComplex (hΦ.obj_eq hΨ _) (hΦ.obj_eq hΨ _) (ladderComplex hΦ ls h)).1 ≅
      (ladderComplex hΨ ls h).1) := by
  have hl (l : LinkLayer n) : Nonempty ((castHomComplex (hΦ.obj_eq hΨ _) (hΦ.obj_eq hΨ _)
        (layerComplex Φ hΦ.additive hΦ.rickardBounded l)).1 ≅
      (layerComplex Ψ hΨ.additive hΨ.rickardBounded l).1) :=
    hΦ.nonempty_image_iso hΨ (glLayerComplex s l) _ _ rfl rfl
  refine nonempty_pathComplex_iso (fun w => hΦ.obj_eq hΨ (stageWeight s w))
    (layerUdotComplex hΦ) (layerUdotComplex hΨ) (fun l => ?_) ls u v h
  obtain ⟨p, f | x | x | ⟨x, y, over⟩, q⟩ := l
  · exact f.elim
  · exact hl _
  · exact hl _
  · by_cases hxy : (x.forward && y.forward) = true
    · simp only [layerUdotComplex, if_pos hxy]
      exact hl _
    · simp only [layerUdotComplex, if_neg hxy]
      exact nonempty_pathComplex_iso (fun u => hΦ.obj_eq hΨ (stageWeight s u)) _ _ hl _ _ _ _

variable (k) in
/-- **The complex of a link diagram belongs to the diagram and the stage**: at every large stage the
diagram fits, there is a foamation, and every foamation gives the diagram the same complex up to
isomorphism. -/
theorem exists_foamComplex_iso (D : LinkDiagram n) : ∃ s₀, ∀ s, s₀ ≤ s → FitsStage s D.1 ∧
    ∃ (Φ₀ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)) (h₀ : IsFoamation n Φ₀),
      ∀ (Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)) (hΦ : IsFoamation n Φ),
        Nonempty ((castHomComplex (h₀.obj_eq hΦ _) (h₀.obj_eq hΦ _)
          (ladderComplex h₀ D.1 D.2)).1 ≅ foamComplex hΦ D) := by
  obtain ⟨s₀, h⟩ := exists_stage_fitsStage D.1
  have hR (s : ℕ) := (FurtherTheory.FoamBaseChange.respectsRelations k (n := n)
    (m := 2 * s)).isFoamation
  exact ⟨s₀, fun s hs => ⟨h s hs, _, hR s, fun Φ hΦ =>
    nonempty_ladderComplex_iso (hR s) hΦ D.1 D.2⟩⟩

end FoamCat
