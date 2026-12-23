import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.NatIso

/-!
# Units among the maps between the kernels at generators

When two fully faithful functors `M`, `M'` have isomorphic values at `X` and at the members of a
family, naturally or not, a map `M X ⟶ M' X` is an endomorphism `u` of `X`.  It is invertible as soon as it stays non-zero on the non-zero maps to a family of
objects, provided the family tells the invertible endomorphisms of `X` from the others.  A family
of pushforwards `G` does so if every non-invertible `u` is killed by some pullback `F` with
`F X ≠ 0`: the unit `X ⟶ G (F X)` is then non-zero and killed by `u`.

## Main results

* `CategoryTheory.exists_ne_zero_comp_eq_zero_of_adjunction`: the unit at a point killing `u`.
* `CategoryTheory.isIso_of_forall_comp_map_ne_zero`: maps between values of functors.
-/

namespace CategoryTheory

open Limits

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {D : Type*} [Category* D]
  [HasZeroMorphisms D]

/-- An endomorphism killed by a left adjoint that does not kill the object has a non-zero map out
of that object, to the image of the right adjoint, that it kills. -/
theorem exists_ne_zero_comp_eq_zero_of_adjunction {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] {X : C} {u : X ⟶ X}
    (hu : F.map u = 0) (hX : ¬IsZero (F.obj X)) :
    ∃ φ : X ⟶ G.obj (F.obj X), φ ≠ 0 ∧ u ≫ φ = 0 := by
  refine ⟨adj.unit.app X, fun h => hX ?_, ?_⟩
  · rw [IsZero.iff_id_eq_zero, ← adj.left_triangle_components X, h, F.map_zero, zero_comp]
  · have := adj.unit.naturality u
    rw [Functor.id_map] at this
    rw [this, Functor.comp_map, hu, G.map_zero, comp_zero]

/-- A map between the values of two fully faithful functors, isomorphic at `X` and at each member
of a family, is invertible if it stays non-zero on the non-zero maps to that family and the family
tells invertible endomorphisms. -/
theorem isIso_of_forall_comp_map_ne_zero {M M' : C ⥤ D} [M.Full] [M.Faithful] [M'.Faithful]
    [M.PreservesZeroMorphisms] [M'.PreservesZeroMorphisms] {X : C} (θ : M'.obj X ≅ M.obj X)
    {ι : Type*} {Y : ι → C} (θY : ∀ i, Nonempty (M'.obj (Y i) ≅ M.obj (Y i)))
    (h : ∀ u : X ⟶ X, (∀ i (φ : X ⟶ Y i), φ ≠ 0 → ∃ ψ : X ⟶ Y i, u ≫ ψ ≠ 0) → IsIso u)
    (a : M.obj X ⟶ M'.obj X)
    (ha : ∀ i (φ : X ⟶ Y i), M.map φ ≠ 0 → a ≫ M'.map φ ≠ 0) : IsIso a := by
  obtain ⟨u, hu⟩ := M.map_surjective (a ≫ θ.hom)
  have : IsIso u := h u fun i φ hφ => by
    obtain ⟨e⟩ := θY i
    obtain ⟨ψ, hψ⟩ := M.map_surjective (θ.inv ≫ M'.map φ ≫ e.hom)
    refine ⟨ψ, fun hc => ha i φ (fun h₀ => hφ (M.map_injective (h₀.trans (M.map_zero _ _).symm)))
      ?_⟩
    rw [← cancel_mono e.hom, zero_comp, Category.assoc, ← M.map_zero X (Y i), ← hc, M.map_comp,
      hu, hψ, Category.assoc, θ.hom_inv_id_assoc]
  rw [show a = M.map u ≫ θ.inv by rw [hu, Category.assoc, θ.hom_inv_id, Category.comp_id]]
  infer_instance

end CategoryTheory
