import Canon.Lemmas.FoamCategories.Indization.Idempotents
import Canon.Lemmas.FoamCategories.Kirby.ColourExtension.IndStage

/-!
# Extensions to colours exist and are unique

A functor of tuples of shifted tensor powers that is additive in each variable has an extension
to colours, and natural transformations between two extensions are those between their
restrictions. In particular the extension is unique up to isomorphism.

## Main results

* `FoamCat.exists_isColourExtension`: existence.
* `FoamCat.whiskerLeft_powers_bijective`: transformations are those of restrictions.
* `FoamCat.nonempty_iso_of_restrictPowers`: isomorphisms are those of restrictions.
* `FoamCat.IsColourExtension.nonempty_iso`: uniqueness.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents

attribute [local instance] FoamCat.Indization.preadditive

namespace FoamCat

variable {k : Type} [CommRing k] {r : ℕ} {D : Type 1} [Category.{0} D] [Preadditive D]
  [HasFiniteBiproducts D]

/-- The restriction of an extension to tuples of tensor powers. -/
abbrev restrictPowers (Ψ : (Fin r → AnnularColour k) ⥤ Ind D) :
    (Fin r → ShiftedDottedTL k) ⥤ Ind D :=
  Functor.pi (fun _ : Fin r => colourEmbedding k) ⋙ Ψ

/-- The restriction of an extension to tuples of direct summands of formal sums is additive in
each variable. -/
theorem additiveInEach_restrict {Ψ : (Fin r → AnnularColour k) ⥤ Ind D}
    (hΨ : ∀ i X, PreservesFiniteCoproducts
      (Prod.sectR X (AnnularColour k) ⋙ colourInsert i ⋙ Ψ)) :
    AdditiveInEach (Indization.piYoneda (Fin r) (Karoubi (AnnularBarNatan k)) ⋙ Ψ) := by
  have := Indization.yoneda_additive (A := Karoubi (AnnularBarNatan k))
  have : HasFiniteCoproducts (AnnularColour k) := hasFiniteCoproducts_of_hasCoproducts.{0} _
  have : HasFiniteBiproducts (AnnularColour k) := HasFiniteBiproducts.of_hasFiniteCoproducts
  have : HasFiniteCoproducts (Ind D) := hasFiniteCoproducts_of_hasCoproducts.{0} _
  have : HasFiniteBiproducts (Ind D) := HasFiniteBiproducts.of_hasFiniteCoproducts
  have h := additiveInEach_of_preservesFiniteCoproducts hΨ
  intro A B f i g g'
  have key : ∀ x : A i ⟶ B i,
      (Indization.piYoneda (Fin r) (Karoubi (AnnularBarNatan k))).map (Function.update f i x) =
        Function.update ((Indization.piYoneda (Fin r) (Karoubi (AnnularBarNatan k))).map f) i
          (Ind.yoneda.map x) := fun x => funext fun j => by
    exact Function.apply_update (fun _ => fun y => Ind.yoneda.map y) f i x j
  simp only [Functor.comp_map, key, Functor.map_add]
  exact h _ i _ _

/-- Natural transformations between functors of colours that preserve finite sums and filtered
colimits in each variable are those between their restrictions to tuples of tensor powers. -/
theorem whiskerLeft_powers_bijective {Ψ Ψ' : (Fin r → AnnularColour k) ⥤ Ind D}
    (hs : ∀ i X, PreservesFiniteCoproducts (Prod.sectR X (AnnularColour k) ⋙ colourInsert i ⋙ Ψ))
    (hf : ∀ i X, PreservesFilteredColimitsOfSize.{0, 0}
      (Prod.sectR X (AnnularColour k) ⋙ colourInsert i ⋙ Ψ))
    (hs' : ∀ i X,
      PreservesFiniteCoproducts (Prod.sectR X (AnnularColour k) ⋙ colourInsert i ⋙ Ψ')) :
    Function.Bijective fun β : Ψ ⟶ Ψ' =>
      Functor.whiskerLeft (Functor.pi fun _ : Fin r => colourEmbedding k) β := by
  let K₁ := Functor.pi fun _ : Fin r => Mat_.embedding (ShiftedDottedTL k)
  let K₂ := Functor.pi fun _ : Fin r => toKaroubi (AnnularBarNatan k)
  let K₃ := Indization.piYoneda (Fin r) (Karoubi (AnnularBarNatan k))
  have h₃ : Function.Bijective fun β : Ψ ⟶ Ψ' => Functor.whiskerLeft K₃ β := by
    have : Ψ.IsLeftKanExtension (L := K₃) (F := K₃ ⋙ Ψ) (𝟙 _) :=
      (isPointwiseLeftKanExtensionOfPreserves Ψ hf).isLeftKanExtension
    convert (Functor.homEquivOfIsLeftKanExtension Ψ (L := K₃) (F := K₃ ⋙ Ψ) (𝟙 _) Ψ').bijective
      using 1
    exact funext fun β => (Category.id_comp (Functor.whiskerLeft K₃ β)).symm
  have hmat : ∀ {Ψ : (Fin r → AnnularColour k) ⥤ Ind D}, (∀ i X, PreservesFiniteCoproducts
      (Prod.sectR X (AnnularColour k) ⋙ colourInsert i ⋙ Ψ)) →
      AdditiveInEach (K₂ ⋙ K₃ ⋙ Ψ) := by
    intro Ψ h A B f i g g'
    have h' := additiveInEach_restrict h (K₂.map f) i ((toKaroubi _).map g) ((toKaroubi _).map g')
    have key : ∀ x : A i ⟶ B i, K₂.map (Function.update f i x) =
        Function.update (K₂.map f) i ((toKaroubi (AnnularBarNatan k)).map x) :=
      fun x => funext fun j => Function.apply_update (fun _ => fun y => (toKaroubi _).map y) f i x j
    simp only [Functor.comp_map, key, Functor.map_add]
    exact h'
  exact ((hmat hs).whiskerLeft_mat_bijective (hmat hs')).comp
    ((whiskerLeft_karoubi_bijective (K₃ ⋙ Ψ) (K₃ ⋙ Ψ')).comp h₃)

/-- Functors of colours that preserve finite sums and filtered colimits in each variable are
isomorphic if their restrictions to tuples of tensor powers are. -/
theorem nonempty_iso_of_restrictPowers {Ψ Ψ' : (Fin r → AnnularColour k) ⥤ Ind D}
    (hs : ∀ i X, PreservesFiniteCoproducts (Prod.sectR X (AnnularColour k) ⋙ colourInsert i ⋙ Ψ))
    (hf : ∀ i X, PreservesFilteredColimitsOfSize.{0, 0}
      (Prod.sectR X (AnnularColour k) ⋙ colourInsert i ⋙ Ψ))
    (hs' : ∀ i X,
      PreservesFiniteCoproducts (Prod.sectR X (AnnularColour k) ⋙ colourInsert i ⋙ Ψ'))
    (hf' : ∀ i X, PreservesFilteredColimitsOfSize.{0, 0}
      (Prod.sectR X (AnnularColour k) ⋙ colourInsert i ⋙ Ψ'))
    (t : restrictPowers Ψ ≅ restrictPowers Ψ') : Nonempty (Ψ ≅ Ψ') := by
  obtain ⟨β, hβ⟩ := (whiskerLeft_powers_bijective hs hf hs').2 t.hom
  obtain ⟨γ, hγ⟩ := (whiskerLeft_powers_bijective hs' hf' hs).2 t.inv
  refine ⟨⟨β, γ, (whiskerLeft_powers_bijective hs hf hs).1 ?_,
    (whiskerLeft_powers_bijective hs' hf' hs').1 ?_⟩⟩
  · exact (Functor.whiskerLeft_comp _ _ _).trans ((congrArg₂ (· ≫ ·) hβ hγ).trans t.hom_inv_id)
  · exact (Functor.whiskerLeft_comp _ _ _).trans ((congrArg₂ (· ≫ ·) hγ hβ).trans t.inv_hom_id)

/-- An extension is determined up to isomorphism. -/
theorem IsColourExtension.nonempty_iso {Φ Φ' : (Fin r → ShiftedDottedTL k) ⥤ D}
    {Ψ Ψ' : (Fin r → AnnularColour k) ⥤ Ind D} (hΨ : IsColourExtension (Φ ⋙ Ind.yoneda) Ψ)
    (hΨ' : IsColourExtension (Φ' ⋙ Ind.yoneda) Ψ') (e : Φ ≅ Φ') : Nonempty (Ψ ≅ Ψ') := by
  obtain ⟨a⟩ := hΨ.restriction
  obtain ⟨a'⟩ := hΨ'.restriction
  exact nonempty_iso_of_restrictPowers hΨ.preservesFiniteCoproducts hΨ.preservesFilteredColimits
    hΨ'.preservesFiniteCoproducts hΨ'.preservesFilteredColimits
    (a ≪≫ Functor.isoWhiskerRight e Ind.yoneda ≪≫ a'.symm)

/-- A functor additive in each variable has an extension to colours. -/
theorem exists_isColourExtension (Φ : (Fin r → ShiftedDottedTL k) ⥤ D)
    (hΦ : ∀ i X, (Prod.sectR X (ShiftedDottedTL k) ⋙ colourInsert i ⋙ Φ).Additive) :
    ∃ Ψ : (Fin r → AnnularColour k) ⥤ Ind D, IsColourExtension (Φ ⋙ Ind.yoneda) Ψ := by
  have := Indization.yoneda_additive (A := D)
  have : HasFiniteCoproducts (Ind D) := hasFiniteCoproducts_of_hasCoproducts.{0} _
  have : HasFiniteBiproducts (Ind D) := HasFiniteBiproducts.of_hasFiniteCoproducts
  have : HasFiniteCoproducts (AnnularColour k) := hasFiniteCoproducts_of_hasCoproducts.{0} _
  have : HasFiniteBiproducts (AnnularColour k) := HasFiniteBiproducts.of_hasFiniteCoproducts
  have : IsIdempotentComplete (Ind D) := Indization.isIdempotentComplete_of_hasFilteredColimits _
  have hΦ' : AdditiveInEach (Φ ⋙ Ind.yoneda) := by
    intro A B f i g h
    simp only [Functor.comp_map, additiveInEach_of_lines hΦ f i g h, Functor.map_add]
  obtain ⟨G₁, hG₁, ⟨e₁⟩⟩ := hΦ'.exists_matExtension
  obtain ⟨G₂, hG₂, ⟨e₂⟩⟩ := hG₁.exists_karoubiExtension
  let K₃ := Indization.piYoneda (Fin r) (Karoubi (AnnularBarNatan k))
  let Ψ := K₃.pointwiseLeftKanExtension G₂
  let hp := K₃.pointwiseLeftKanExtensionIsPointwiseLeftKanExtension G₂
  have hfilt := preservesFilteredColimits_colourInsert hp
  have : IsIso (K₃.pointwiseLeftKanExtensionUnit G₂) := hp.isIso_hom
  let e₃ : K₃ ⋙ Ψ ≅ G₂ := (asIso (K₃.pointwiseLeftKanExtensionUnit G₂)).symm
  have hadd := hG₂.of_piYoneda hfilt e₃
  refine ⟨Ψ, fun i X => ?_, hfilt, ⟨?_⟩⟩
  · have := hadd.lines i X
    exact Functor.preservesFiniteCoproductsOfAdditive _
  · exact Functor.isoWhiskerLeft (Functor.pi fun _ : Fin r => Mat_.embedding (ShiftedDottedTL k))
      (Functor.isoWhiskerLeft (Functor.pi fun _ : Fin r => toKaroubi (AnnularBarNatan k)) e₃ ≪≫
        e₂) ≪≫ e₁

end FoamCat
