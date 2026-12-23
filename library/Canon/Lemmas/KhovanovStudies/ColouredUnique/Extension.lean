/-
Functors of colours are determined by their values at tensor powers, whatever the target.
-/
import Canon.Lemmas.FoamCategories.Kirby.ColourExtension.Evaluated

/-!
# Extensions to colours are unique in every target with filtered colimits

Two functors of tuples of colours, with values in an additive category with filtered colimits,
that preserve finite sums and filtered colimits in each variable and have isomorphic restrictions
to tuples of shifted tensor powers are isomorphic.  For ind-objects as the target this is
`FoamCat.IsColourExtension.nonempty_iso`; bigraded vector spaces are covered here.

## Main results

* `KhovanovStudies.whiskerLeft_colourEmbedding_bijective`: transformations of extensions are those of
  their restrictions.
* `KhovanovStudies.nonempty_iso_of_isColourExtension`: extensions of isomorphic functors are
  isomorphic.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents FoamCat

attribute [local instance] FoamCat.Indization.preadditive

namespace KhovanovStudies

variable {k : Type} [CommRing k] {r : ℕ} {E : Type 1} [Category.{0} E] [Preadditive E]
  [HasFiniteBiproducts E] [HasFilteredColimitsOfSize.{0, 0} E]

omit [HasFilteredColimitsOfSize.{0, 0} E] in
/-- On tuples of direct summands of formal sums of tensor powers a functor of colours that
preserves finite sums in each variable is additive in each variable. -/
theorem additiveInEach_formalSums {Ψ : (Fin r → AnnularColour k) ⥤ E}
    (hΨ : ∀ i X, PreservesFiniteCoproducts
      (Prod.sectR X (AnnularColour k) ⋙ colourInsert i ⋙ Ψ)) :
    AdditiveInEach ((Functor.pi fun _ : Fin r => toKaroubi (AnnularBarNatan k)) ⋙
      Indization.piYoneda (Fin r) (Karoubi (AnnularBarNatan k)) ⋙ Ψ) := by
  have := Indization.yoneda_additive (A := Karoubi (AnnularBarNatan k))
  have : HasFiniteCoproducts (AnnularColour k) := hasFiniteCoproducts_of_hasCoproducts.{0} _
  have : HasFiniteBiproducts (AnnularColour k) := HasFiniteBiproducts.of_hasFiniteCoproducts
  have h := additiveInEach_of_preservesFiniteCoproducts hΨ
  intro A B f i g g'
  have key : ∀ x : A i ⟶ B i,
      (Indization.piYoneda (Fin r) (Karoubi (AnnularBarNatan k))).map
          ((Functor.pi fun _ : Fin r => toKaroubi (AnnularBarNatan k)).map
            (Function.update f i x)) =
        Function.update ((Indization.piYoneda (Fin r) (Karoubi (AnnularBarNatan k))).map
          ((Functor.pi fun _ : Fin r => toKaroubi (AnnularBarNatan k)).map f)) i
          (Ind.yoneda.map ((toKaroubi (AnnularBarNatan k)).map x)) := fun x => funext fun j => by
    exact Function.apply_update (fun _ => fun y => Ind.yoneda.map ((toKaroubi _).map y)) f i x j
  simp only [Functor.comp_map, key, Functor.map_add]
  erw [Functor.map_add]
  exact h _ i _ _

/-- Natural transformations between functors of colours that preserve finite sums and filtered
colimits in each variable are the transformations between their restrictions to tensor powers. -/
theorem whiskerLeft_colourEmbedding_bijective {Ψ Ψ' : (Fin r → AnnularColour k) ⥤ E}
    (hs : ∀ i X, PreservesFiniteCoproducts (Prod.sectR X (AnnularColour k) ⋙ colourInsert i ⋙ Ψ))
    (hf : ∀ i X, PreservesFilteredColimitsOfSize.{0, 0}
      (Prod.sectR X (AnnularColour k) ⋙ colourInsert i ⋙ Ψ))
    (hs' : ∀ i X,
      PreservesFiniteCoproducts (Prod.sectR X (AnnularColour k) ⋙ colourInsert i ⋙ Ψ')) :
    Function.Bijective fun β : Ψ ⟶ Ψ' =>
      Functor.whiskerLeft (Functor.pi fun _ : Fin r => colourEmbedding k) β := by
  let K := Indization.piYoneda (Fin r) (Karoubi (AnnularBarNatan k))
  have hK : Function.Bijective fun β : Ψ ⟶ Ψ' => Functor.whiskerLeft K β := by
    have : Ψ.IsLeftKanExtension (L := K) (F := K ⋙ Ψ) (𝟙 _) :=
      (isPointwiseLeftKanExtensionOfPreserves Ψ hf).isLeftKanExtension
    convert (Functor.homEquivOfIsLeftKanExtension Ψ (L := K) (F := K ⋙ Ψ) (𝟙 _) Ψ').bijective
      using 1
    exact funext fun β => (Category.id_comp (Functor.whiskerLeft K β)).symm
  exact ((additiveInEach_formalSums hs).whiskerLeft_mat_bijective
    (additiveInEach_formalSums hs')).comp
      ((whiskerLeft_karoubi_bijective (K ⋙ Ψ) (K ⋙ Ψ')).comp hK)

/-- **An extension to colours is determined up to isomorphism** by the functor it extends. -/
theorem nonempty_iso_of_isColourExtension {Φ Φ' : (Fin r → ShiftedDottedTL k) ⥤ E}
    {Ψ Ψ' : (Fin r → AnnularColour k) ⥤ E} (hΨ : IsColourExtension Φ Ψ)
    (hΨ' : IsColourExtension Φ' Ψ') (e : Φ ≅ Φ') : Nonempty (Ψ ≅ Ψ') := by
  obtain ⟨a⟩ := hΨ.restriction
  obtain ⟨a'⟩ := hΨ'.restriction
  let t := a ≪≫ e ≪≫ a'.symm
  have h := whiskerLeft_colourEmbedding_bijective hΨ.preservesFiniteCoproducts
    hΨ.preservesFilteredColimits hΨ'.preservesFiniteCoproducts
  have h' := whiskerLeft_colourEmbedding_bijective hΨ'.preservesFiniteCoproducts
    hΨ'.preservesFilteredColimits hΨ.preservesFiniteCoproducts
  obtain ⟨β, hβ⟩ := h.2 t.hom
  obtain ⟨γ, hγ⟩ := h'.2 t.inv
  refine ⟨⟨β, γ,
    (whiskerLeft_colourEmbedding_bijective hΨ.preservesFiniteCoproducts
      hΨ.preservesFilteredColimits hΨ.preservesFiniteCoproducts).1 ?_,
    (whiskerLeft_colourEmbedding_bijective hΨ'.preservesFiniteCoproducts
      hΨ'.preservesFilteredColimits hΨ'.preservesFiniteCoproducts).1 ?_⟩⟩
  · exact (Functor.whiskerLeft_comp _ _ _).trans ((congrArg₂ (· ≫ ·) hβ hγ).trans t.hom_inv_id)
  · exact (Functor.whiskerLeft_comp _ _ _).trans ((congrArg₂ (· ≫ ·) hγ hβ).trans t.inv_hom_id)

end KhovanovStudies

end
