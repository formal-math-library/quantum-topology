/-
Morphisms between images of idempotents on single shifted 1-morphisms.
-/
import Canon.Lemmas.FoamCategories.Rickard.Terms

/-!
# The entry of a morphism between images of idempotents

A morphism between the images of idempotents on two shifted 1-morphisms is a matrix with one
entry, a 2-morphism fixed by the two idempotents (`FoamCat.singleEntry`).  Identities between
such morphisms are identities between their entries (`FoamCat.singleEntry_injective`).

## Main results

* `FoamCat.singleEntry`, `FoamCat.singleEntry_comp`, `FoamCat.singleEntry_id`,
  `FoamCat.singleEntry_injective`.
-/

universe w₁ v₁ u₁

open CategoryTheory CategoryTheory.Bicategory

noncomputable section

namespace FoamCat

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  {a b : B} {f g l : a ⟶ b} {t t' t'' : ℤ} {e : f ⟶ f} {e' : g ⟶ g} {e'' : l ⟶ l}
  {he : e ≫ e = e} {hd : e ∈ Grading.deg f f 0} {he' : e' ≫ e' = e'}
  {hd' : e' ∈ Grading.deg g g 0} {he'' : e'' ≫ e'' = e''} {hd'' : e'' ∈ Grading.deg l l 0}

/-- The 2-morphism of a morphism between the images of idempotents on two shifted
1-morphisms. -/
def singleEntry (φ : Shifted.idemObj f t e he hd ⟶ Shifted.idemObj g t' e' he' hd') : f ⟶ g :=
  (φ.f ⟨⟩ ⟨⟩).1

/-- The entry of a composite is the composite of the entries. -/
theorem singleEntry_comp (φ : Shifted.idemObj f t e he hd ⟶ Shifted.idemObj g t' e' he' hd')
    (ψ : Shifted.idemObj g t' e' he' hd' ⟶ Shifted.idemObj l t'' e'' he'' hd'') :
    singleEntry (φ ≫ ψ) = singleEntry φ ≫ singleEntry ψ := by
  change (∑ z : PUnit, φ.f ⟨⟩ z ≫ ψ.f z ⟨⟩).1 = _
  rw [Fintype.sum_unique]
  rfl

/-- The entry of an identity is the idempotent. -/
theorem singleEntry_id : singleEntry (𝟙 (Shifted.idemObj f t e he hd)) = e :=
  rfl

/-- The entry of a sum is the sum of the entries. -/
theorem singleEntry_add (φ ψ : Shifted.idemObj f t e he hd ⟶ Shifted.idemObj g t' e' he' hd') :
    singleEntry (φ + ψ) = singleEntry φ + singleEntry ψ :=
  rfl

/-- The entry of zero is zero. -/
theorem singleEntry_zero :
    singleEntry (0 : Shifted.idemObj f t e he hd ⟶ Shifted.idemObj g t' e' he' hd') = 0 :=
  rfl

/-- A morphism is determined by its entry. -/
theorem singleEntry_injective :
    Function.Injective
      (singleEntry : (Shifted.idemObj f t e he hd ⟶ Shifted.idemObj g t' e' he' hd') → (f ⟶ g)) :=
  fun _ _ h => Idempotents.Karoubi.hom_ext _ _ (funext fun _ => funext fun _ => Subtype.ext h)

end FoamCat

end
