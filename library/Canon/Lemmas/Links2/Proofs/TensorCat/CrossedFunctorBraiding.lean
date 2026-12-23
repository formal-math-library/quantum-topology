import Canon.Lemmas.TensorCat.Picard.CrossedGlue.CrossedFunctor
import Canon.Lemmas.TensorCat.GCentre.FusionAnchor

/-!
# Functors that carry the crossed braiding: the proofs' condition and the official functors

An official functor of braided `G`-crossed categories (`TensorCat.BraidedGCrossed.Hom`) is a tensor
functor `F` with isomorphisms `F T_g ≅ T'_g F` that obeys several laws. The proofs have the law
about the crossed braidings as a condition of its own (`Tensorator.MapsBraiding`), for an
equivalence `F` with a tensorator `F X ⊗ F Y ≅ F (X ⊗ Y)`. For the tensor equivalences between
crossed categories with enough homogeneous objects, such as fusion categories with a faithful
grading, this condition holds exactly when the data are an official functor; the other laws follow
from it.

## Main results

* `Published2.Links.CrossedFunctorBraiding.mapsBraiding_iff`
* `Published2.Links.CrossedFunctorBraiding.mapsBraiding_iff_of_isFusion`
-/

universe w w' v v' u u'

open CategoryTheory MonoidalCategory

namespace Published2.Links.CrossedFunctorBraiding

open TensorCat TensorCat.BraidedGCrossed

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {S : BraidedGCrossed k G C} {S' : BraidedGCrossed k G D}

/-- An equivalence with a tensorator, and isomorphisms with the translations by the elements
of `G`: the data of an equivalence of braided `G`-crossed categories, without the unit and without
the law about the braidings. -/
abbrev Data (S : BraidedGCrossed k G C) (S' : BraidedGCrossed k G D) :=
  Σ t : Tensorator (fun _ _ _ => (1 : kˣ)) S S',
    ∀ g : G, S.action.F g ⋙ t.functor ≅ t.functor ⋙ S'.action.F g

/-- The data of an official functor that is an equivalence. -/
def data (F : Hom S S') [F.functor.IsEquivalence] : Data S S' :=
  ⟨F.toTensorator, F.η⟩

/-- **A tensor equivalence with isomorphisms with the translations carries the crossed braiding to
the crossed braiding exactly when it is an official functor of braided `G`-crossed categories**, if
the target has in every degree an object with a two-sided dual and an invertible loop. The
isomorphism `u` is the unit isomorphism of the tensor structure. -/
theorem mapsBraiding_iff [MonoidalPreadditive D] [MonoidalLinear k D]
    (a : ∀ g, Grading.Anchor k S'.grading g) (t : Data S S') (u : 𝟙_ D ≅ t.1.functor.obj (𝟙_ C))
    (hu : (u.hom ⊗ₘ u.hom) ≫ (t.1.tensorIso (𝟙_ C) (𝟙_ C)).hom =
      (λ_ (𝟙_ D)).hom ≫ u.hom ≫ t.1.functor.map (λ_ (𝟙_ C)).inv) :
    t.1.MapsBraiding t.2 ↔
      ∃ (F : Hom S S') (_ : F.functor.IsEquivalence), data F = t := by
  constructor
  · intro h
    exact ⟨t.1.toHom (fun _ _ _ => rfl) u hu a h, t.1.isEquivalence, rfl⟩
  · rintro ⟨F, hF, rfl⟩
    exact F.mapsBraiding

/-- **The same for every fusion category with a faithful grading as target**, over an algebraically
closed field. -/
theorem mapsBraiding_iff_of_isFusion [IsAlgClosed k] [IsFusion k D] (hS' : S'.grading.IsFaithful)
    (t : Data S S') (u : 𝟙_ D ≅ t.1.functor.obj (𝟙_ C))
    (hu : (u.hom ⊗ₘ u.hom) ≫ (t.1.tensorIso (𝟙_ C) (𝟙_ C)).hom =
      (λ_ (𝟙_ D)).hom ≫ u.hom ≫ t.1.functor.map (λ_ (𝟙_ C)).inv) :
    t.1.MapsBraiding t.2 ↔
      ∃ (F : Hom S S') (_ : F.functor.IsEquivalence), data F = t := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsMultitensor.monoidalLinear (k := k) (C := D)
  obtain ⟨a⟩ := S'.grading.nonempty_anchor_of_isFaithful (k := k) hS'
  exact mapsBraiding_iff a t u hu

end Published2.Links.CrossedFunctorBraiding
