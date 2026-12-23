/-
The curve of a nodal Riemann surface is unique.
-/
import Canon.Lemmas.GromovWitten.PointSurface.Morphisms

/-!
# The curve is determined by the surface

Two curves with the same surface of complex points are isomorphic.

## Main results

* `GromovWitten.IsPointSurface.exists_iso`.
-/

open CategoryTheory AlgebraicGeometry StableMappingClass.Moduli FurtherNotions.StableMap
open StatementNotions.SchemePoints (toHom toHom_injective)
open FurtherTheory.AnalyticPoints (map)

namespace GromovWitten.IsPointSurface

variable {n : ℕ} {N : NodalCurve n} {X X' : Over (Spec (CommRingCat.of ℂ))}
  {q : N.carrier → analyticPoints X} {q' : N.carrier → analyticPoints X'}

/-- **The curve is determined by the surface.** -/
theorem exists_iso [IsProper X.hom] [IsProper X'.hom] (hX : ∀ x, HasAxesChart X.hom x)
    (hX' : ∀ x, HasAxesChart X'.hom x) (h : IsPointSurface N q) (h' : IsPointSurface N q') :
    ∃ e : X ≅ X', ∀ x, toHom (q x) ≫ e.hom.left = toHom (q' x) := by
  have := isReduced_of_hasAxesChart hX
  have := isReduced_of_hasAxesChart hX'
  have hqq {x y} : q x = q y ↔ q' x = q' y := h.apply_eq_iff.trans h'.apply_eq_iff.symm
  obtain ⟨e, he⟩ := h.exists_hom hX (fun x y => hqq.1)
    (fun V => (h'.isOpen_preimage_and_finite hX' V).2) fun V => h'.exists_function
  obtain ⟨e', he'⟩ := h'.exists_hom hX' (fun x y => hqq.2)
    (fun V => (h.isOpen_preimage_and_finite hX V).2) fun V => h.exists_function
  have hmap {X Y Z : Over (Spec (CommRingCat.of ℂ))} (f : X ⟶ Y) (g : Y ⟶ Z) (p) :
      map (f ≫ g) p = map g (map f p) := toHom_injective (Category.assoc _ _ _).symm
  have hid {X : Over (Spec (CommRingCat.of ℂ))} (p) : map (𝟙 X) p = p :=
    toHom_injective (Category.comp_id _)
  refine ⟨⟨e, e', FurtherNotions.ComplexVariety.map_injective (funext fun p => ?_),
    FurtherNotions.ComplexVariety.map_injective (funext fun p => ?_)⟩, fun x => congrArg toHom (he x)⟩
  · obtain ⟨x, rfl⟩ := h.surjective p
    exact (hmap e e' (q x)).trans ((by rw [he, he'] : _ = q x).trans (hid _).symm)
  · obtain ⟨x, rfl⟩ := h'.surjective p
    exact (hmap e' e (q' x)).trans ((by rw [he', he] : _ = q' x).trans (hid _).symm)

end GromovWitten.IsPointSurface
