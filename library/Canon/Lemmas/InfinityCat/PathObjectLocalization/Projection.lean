import Canon.Lemmas.InfinityCat.LocalizationDeformation
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.PathObjectLocalization.Frame
import Canon.Lemmas.Quasicategory.ChainColimit

/-!
# The simplex as a localisation of its frames

A map of quasicategories that inverts a class is a localisation at it when maps inverting the
class factor through it, uniquely up to natural equivalence.  The projection of the nerve of
frames is such a map, by its section and the transformations that fix the vertices.

## Main results

* `InfinityCat.isLocalizationAt_of_extension`
* `InfinityCat.Frame.isLocalizationAt_toSimplex`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat

open LocalizationExistence CobordismGeneral.Localisation

/-- A map of quasicategories that inverts a class is a localisation at it when maps that invert
the class extend along it and natural equivalence is detected after it. -/
theorem isLocalizationAt_of_extension {X L : SSet.{u}} [Quasicategory X] [Quasicategory L]
    {S : X _⦋1⦌ → Prop} {i : X ⟶ L} (hS : InvertsEdges S i)
    (hext : ∀ (E : SSet.{u}) [Quasicategory E] (f : X ⟶ E), InvertsEdges S f →
      ∃ g : L ⟶ E, NatEquiv (i ≫ g) f)
    (hinj : ∀ (E : SSet.{u}) [Quasicategory E] (f g : L ⟶ E),
      NatEquiv (i ≫ f) (i ≫ g) → NatEquiv f g) : IsLocalizationAt S i := by
  obtain ⟨L₀, i₀, hL₀, hi₀⟩ := InfinityCat.exists_isLocalizationAt S
  obtain ⟨e, he⟩ := exists_extension hi₀ ‹Quasicategory L› i hS
  obtain ⟨g, hg⟩ := hext L₀ i₀ hi₀.1
  have h₁ : NatEquiv (e ≫ g) (𝟙 L₀) := natEquiv_of_comp hi₀ hL₀ (by
    rw [Category.comp_id, ← Category.assoc]
    exact natEquiv_trans (natEquiv_comp_right he g) hg)
  have h₂ : NatEquiv (g ≫ e) (𝟙 L) := hinj L _ _ (by
    rw [Category.comp_id, ← Category.assoc]
    exact natEquiv_trans (natEquiv_comp_right hg e) he)
  exact isLocalizationAt_of_natEquiv ‹Quasicategory X› ‹Quasicategory L›
    (isLocalizationAt_comp_of_isEquivalence hi₀ ⟨hL₀, ‹Quasicategory L›, g,
      areNaturallyEquivalent_of_natEquiv (natEquiv_symm h₁),
      areNaturallyEquivalent_of_natEquiv h₂⟩) he

namespace Frame

variable (n : ℕ)

/-- The edges of the nerve that fix the vertex. -/
def fixedEdges : (nerve (Frame.{u} n)) _⦋1⦌ → Prop :=
  nerveEdges (fixesIndex n)

/-- The projection inverts the edges that fix the vertex. -/
theorem invertsEdges_toSimplex :
    InvertsEdges (fixedEdges.{u} n) (toSimplex.{u} n) := fun e he => by
  have h : (toSimplex.{u} n).app _ e =
      (Δ[n] : SSet.{u}).σ 0 ((toSimplex.{u} n).app _ ((nerve (Frame.{u} n)).δ 1 e)) := by
    refine stdSimplex.objEquiv.injective ?_
    ext a : 3
    fin_cases a
    · rfl
    · exact (show ((e : ComposableArrows (Frame.{u} n) 1).obj 1).index = _ from he.symm)
  rw [h]
  exact ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩

/-- The projection of the nerve of frames is a localisation at the edges that fix the vertex. -/
theorem isLocalizationAt_toSimplex : IsLocalizationAt (fixedEdges.{u} n) (toSimplex.{u} n) := by
  have : Quasicategory (Δ[n] : SSet.{u}) := SSet.ChainColimit.quasicategory_stdSimplex n
  refine isLocalizationAt_of_extension (invertsEdges_toSimplex n)
    (fun E _ f hf => ⟨fromSimplex n ≫ f, ?_⟩) fun E _ f g h => ?_
  · rw [← Category.assoc, toSimplex_fromSimplex]
    have h₁ := natEquiv_nerveMap_comp_of_app (T := fixesIndex n) hf (extendToId.{u} n)
      fun _ => rfl
    have h₂ := natEquiv_nerveMap_comp_of_app (T := fixesIndex n) hf (extendToCollapse.{u} n)
      fun _ => rfl
    exact natEquiv_trans (natEquiv_symm h₂) h₁
  · have h' := natEquiv_comp_left (fromSimplex n) h
    simpa [← Category.assoc, fromSimplex_toSimplex] using h'

end Frame

end InfinityCat
