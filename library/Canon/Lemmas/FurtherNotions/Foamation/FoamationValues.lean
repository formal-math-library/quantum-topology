/-
The values of the foamation 2-functor.
-/
import Canon.FoamCategories.Sl2.SkewHoweRepresentation.Foamation
import Canon.Lemmas.FurtherNotions.Foamation.ValuesSuffice

/-!
# The values of the foamation 2-functor

* `FurtherNotions.Foamation.categorifiedSl_foamation_eq`: before the idempotents the foamation is the
  2-functor of the translation of diagrams into foams.
* `FurtherNotions.Foamation.map₂_eq`: every combination of diagrams of a 2-morphism gives its image.
* `FurtherNotions.Foamation.hasFoamationValues`: the foamation has the values that the source gives it.
* `FurtherNotions.Foamation.imageIso`: without idempotents it is the foamation on `U_Q(sl_m)`.
* `FoamCat.Sl2.isSkewHowe_foamation`: the foamation is a 2-representation of skew Howe type.
-/

open CategoryTheory Bicategory FoamCat FoamCat.Sl2 FurtherTheory

noncomputable section

namespace FurtherNotions.Foamation

/-- Pseudofunctors with the same values are equal. -/
theorem pseudofunctor_ext {B C : Type*} [Bicategory B] [Bicategory C] {F G : Pseudofunctor B C}
    (h₀ : F.toPrefunctor = G.toPrefunctor)
    (h₂ : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), F.map₂ η ≍ G.map₂ η)
    (hu : ∀ a, F.mapId a ≍ G.mapId a)
    (hc : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), F.mapComp f g ≍ G.mapComp f g) : F = G := by
  obtain ⟨⟨⟨P, m₂⟩, _, _⟩, u, c, _, _, _, _, _⟩ := F
  obtain ⟨⟨⟨P', m₂'⟩, _, _⟩, u', c', _, _, _, _, _⟩ := G
  obtain rfl : P = P' := h₀
  obtain rfl : @m₂ = @m₂' := by
    funext a b f g η
    exact eq_of_heq (h₂ η)
  obtain rfl : u = u' := funext fun a => eq_of_heq (hu a)
  obtain rfl : @c = @c' := by
    funext a b d f g
    exact eq_of_heq (hc f g)
  rfl

variable {m : ℕ} (N : ℕ)

/-- Before the idempotents the foamation is the 2-functor of the translation of diagrams. -/
theorem categorifiedSl_foamation_eq :
    (CategorifiedSl.foamation (m := m) N).1 = (translation true N).toPseudofunctor :=
  pseudofunctor_ext rfl (fun η => heq_of_eq (foams_eq N η))
    (fun a => heq_of_eq (laddersId_eq N a)) fun F G => heq_of_eq (laddersComp_eq N F G)

/-- **Every combination of diagrams of a 2-morphism gives its image.** -/
theorem map₂_eq {a b : CategorifiedSl ℤ m} {F G : a ⟶ b} {φ : F ⟶ G} {ρ : F.ι → G.ι → SlCell m}
    (h : Rep φ ρ) :
    (CategorifiedSl.foamation N).1.map₂ φ = fun p q =>
      Foam.matrix (diagramFoam true (regionLabels N a) (ρ p.1 q.1)) (ladders N F) (ladders N G) p
        q :=
  (foams_eq N φ).trans (sumMap₂_eq_matrix (translation true N) h)

/-- The foamation before the idempotents is additive. -/
theorem categorifiedSl_map₂_add {a b : CategorifiedSl ℤ m} {F G : a ⟶ b} (η θ : F ⟶ G) :
    (CategorifiedSl.foamation N).1.map₂ (η + θ) =
      (CategorifiedSl.foamation N).1.map₂ η + (CategorifiedSl.foamation N).1.map₂ θ :=
  ((CategorifiedSl.foamation N).2.additive a b).map_add

/-- **The foamation has the values that the source gives it.** -/
theorem hasFoamationValues : @HasFoamationValues m true N (foamation N).1 :=
  hasFoamationValues_imageLift true N (categorifiedSl_foamation_eq N) (splitting N)

variable {a b : UdotSl ℤ m}

/-- On 1-morphisms with the identity as idempotent the foamation is that on `U_Q(sl_m)`. -/
def imageIso {P : a ⟶ b} (h : P.p = 𝟙 P.X) :
    (foamation N).1.map P ≅ (CategorifiedSl.foamation N).1.map P.X :=
  (splitting N P).isoMap ((congrArg _ h).trans (PrelaxFunctor.map₂_id _ _))

/-- These isomorphisms are natural. -/
theorem imageIso_naturality {P Q : a ⟶ b} (hP : P.p = 𝟙 P.X) (hQ : Q.p = 𝟙 Q.X) (φ : P ⟶ Q) :
    (foamation N).1.map₂ φ ≫ (imageIso N hQ).hom =
      (imageIso N hP).hom ≫ (CategorifiedSl.foamation N).1.map₂ φ.f :=
  (splitting N P).mapHom_comp_isoMap (splitting N Q) φ.f _ _

end FurtherNotions.Foamation

/-- **The foamation is a 2-representation of skew Howe type.** -/
theorem FoamCat.Sl2.isSkewHowe_foamation {m : ℕ} (N : ℕ) :
    @IsSkewHowe m true N (foamation N).1 :=
  FurtherNotions.Foamation.isSkewHowe (FurtherNotions.Foamation.hasFoamationValues N)
