import Canon.Lemmas.InfinityCat.NerveElements

/-!
# Maps to a product of simplicial sets that are isomorphisms

A map from a simplicial set to a product of simplicial sets is an isomorphism as soon as, in
every dimension, a simplex of the source is determined by its components and every family of
simplices of the factors is the family of components of a simplex.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat

/-- A map to a product of simplicial sets is an isomorphism if in every dimension the map from
the simplices of the source to the families of simplices of the factors is injective and
surjective. -/
theorem isIso_pi_lift_of_bijective {I : Type*} {K : SSet.{u}} (L : I → SSet.{u}) [HasProduct L]
    (F : ∀ i, K ⟶ L i)
    (hinj : ∀ (Δ : SimplexCategoryᵒᵖ) (x y : K.obj Δ),
      (∀ i, (F i).app Δ x = (F i).app Δ y) → x = y)
    (hsurj : ∀ (Δ : SimplexCategoryᵒᵖ) (z : ∀ i, (L i).obj Δ),
      ∃ x : K.obj Δ, ∀ i, (F i).app Δ x = z i) :
    IsIso (Pi.lift F) := by
  have hπ : ∀ (Δ : SimplexCategoryᵒᵖ) (i : I) (x : K.obj Δ),
      (Pi.π L i).app Δ ((Pi.lift F).app Δ x) = (F i).app Δ x := fun Δ i x =>
    congrArg (fun φ => φ.app Δ x) (Pi.lift_π F i)
  rw [NatTrans.isIso_iff_isIso_app]
  intro Δ
  refine (isIso_iff_bijective _).2 ⟨fun x y h => hinj Δ x y fun i => ?_, fun y => ?_⟩
  · rw [← hπ, ← hπ, h]
  · obtain ⟨x, hx⟩ := hsurj Δ fun i => (Pi.π L i).app Δ y
    exact ⟨x, pi_obj_ext _ _ _ fun i => (hπ Δ i x).trans (hx i)⟩

end InfinityCat
