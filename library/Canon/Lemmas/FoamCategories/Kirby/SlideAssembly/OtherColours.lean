/-
The colours of the other components when one colour is fixed.
-/
import Canon.Lemmas.FoamCategories.Kirby.ColourExtension.Extension
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# A fixed colour at one place and arbitrary colours at the others

With the colour at one place fixed, a functor of colours that preserves finite sums and filtered
colimits in each variable does so in each of the other variables.  So it is determined by the
tensor powers at the other places.

## Main results

* `FoamCat.nonempty_iso_otherColours`: isomorphisms on tensor powers at the other places extend
  to all colours there.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] FoamCat.Indization.preadditive

namespace FoamCat

section Tuples

variable {C : Type*} [Category C]

/-- A functor of one variable into tuples that varies in one place alone inserts that place. -/
theorem nonempty_iso_insertLine {r : ℕ} (l₀ : Fin r) (L : C ⥤ (Fin r → C))
    (hs : Nonempty (L ⋙ Pi.eval (fun _ => C) l₀ ≅ 𝟭 C))
    (ho : ∀ l, l ≠ l₀ → ∃ c, Nonempty (L ⋙ Pi.eval (fun _ => C) l ≅ (Functor.const C).obj c)) :
    ∃ Y, Nonempty (L ≅ Prod.sectR Y C ⋙ colourInsert l₀) := by
  choose c hc using ho
  refine ⟨fun l => c l.1 l.2, ⟨NatIso.pi' fun l => ?_⟩⟩
  by_cases h : l = l₀
  · subst h
    exact hs.some ≪≫ (colourInsertSelfIso l _).symm
  · exact (hc l h).some ≪≫ (colourInsertOtherIso l₀ (fun l => c l.1 l.2) l h).symm

variable (C) {n : ℕ} (i : Fin (n + 1))

/-- Tuples at the other places, read as tuples of `n` entries. -/
abbrev otherPlaces : (Fin n → C) ⥤ ({l : Fin (n + 1) // l ≠ i} → C) :=
  Pi.comap (fun _ : Fin n => C) (finSuccAboveEquiv i).symm

/-- Tuples of `n` entries, read as tuples at the other places. -/
abbrev fromOtherPlaces : ({l : Fin (n + 1) // l ≠ i} → C) ⥤ (Fin n → C) :=
  Pi.comap (fun _ : {l : Fin (n + 1) // l ≠ i} => C) (finSuccAboveEquiv i)

/-- Renumbering the other places and back changes nothing. -/
def otherPlacesIso : fromOtherPlaces C i ⋙ otherPlaces C i ≅ 𝟭 _ :=
  NatIso.pi' fun l => eqToIso (by
    change Pi.eval (fun _ : {l : Fin (n + 1) // l ≠ i} => C)
      (finSuccAboveEquiv i ((finSuccAboveEquiv i).symm l)) = _
    rw [Equiv.apply_symm_apply]
    rfl)

end Tuples

section Tuples

variable {C : Type*} [Category C] {n : ℕ} (i : Fin (n + 1)) (ω : C)

/-- With a fixed colour at `i`, varying one of the other entries is varying an entry. -/
theorem exists_otherLine (j : Fin n) (Y : {l : Fin n // l ≠ j} → C) :
    ∃ Y', Nonempty (Prod.sectR Y _ ⋙ colourInsert j ⋙ otherPlaces _ i ⋙ Prod.sectL _ ω ⋙
      colourInsert i ≅ Prod.sectR Y' _ ⋙ colourInsert (finSuccAboveEquiv i j).1) := by
  let A := Prod.sectR Y (C) ⋙ colourInsert j
  let P := A ⋙ otherPlaces _ i ⋙ Prod.sectL ({l : Fin (n + 1) // l ≠ i} → C) ω
  have other : ∀ l (h : l ≠ i), Nonempty ((P ⋙ colourInsert i) ⋙ Pi.eval (fun _ => _) l ≅
      A ⋙ Pi.eval (fun _ : Fin n => C) ((finSuccAboveEquiv i).symm ⟨l, h⟩)) :=
    fun l h => ⟨Functor.isoWhiskerLeft P (colourInsertEvalOther i l h) ≪≫
      NatIso.ofComponents (fun _ => Iso.refl _) fun _ => by
        erw [Category.comp_id, Category.id_comp]
        rfl⟩
  refine nonempty_iso_insertLine _ _ ?_ fun l hl => ?_
  · have h := (finSuccAboveEquiv i j).2
    obtain ⟨e⟩ := other _ h
    refine ⟨e ≪≫ ?_⟩
    rw [Subtype.coe_eta, Equiv.symm_apply_apply]
    exact colourInsertSelfIso j Y
  · by_cases h : l = i
    · subst h
      exact ⟨ω, ⟨Functor.isoWhiskerLeft P (colourInsertEvalSelf l) ≪≫
        NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
          (Category.comp_id _).trans (Category.id_comp _).symm⟩⟩
    · obtain ⟨e⟩ := other l h
      have hj : (finSuccAboveEquiv i).symm ⟨l, h⟩ ≠ j := fun e' => hl (by
        rw [← e', Equiv.apply_symm_apply])
      exact ⟨_, ⟨e ≪≫ colourInsertOtherIso j Y _ hj⟩⟩

end Tuples

variable {k : Type} [CommRing k] {n : ℕ} (i : Fin (n + 1)) (ω : AnnularColour k)

variable {D : Type 1} [Category.{0} D] {Φ Φ' : (Fin (n + 1) → ShiftedDottedTL k) ⥤ D}
  {Ψ Ψ' : (Fin (n + 1) → AnnularColour k) ⥤ Ind D}

/-- With a fixed colour at `i`, sums and filtered colimits are preserved in each other variable. -/
theorem preserves_otherColours (hΨ : IsColourExtension (Φ ⋙ Ind.yoneda) Ψ) (j : Fin n)
    (Y : {l : Fin n // l ≠ j} → AnnularColour k) :
    PreservesFiniteCoproducts (Prod.sectR Y _ ⋙ colourInsert j ⋙
        otherPlaces _ i ⋙ Prod.sectL _ ω ⋙ colourInsert i ⋙ Ψ) ∧
      PreservesFilteredColimitsOfSize.{0, 0} (Prod.sectR Y _ ⋙ colourInsert j ⋙
        otherPlaces _ i ⋙ Prod.sectL _ ω ⋙ colourInsert i ⋙ Ψ) := by
  obtain ⟨Y', ⟨e⟩⟩ := exists_otherLine i ω j Y
  refine ⟨⟨fun m => ?_⟩, ⟨fun J _ _ => ?_⟩⟩
  · have := (hΨ.preservesFiniteCoproducts _ Y').preserves m
    exact preservesColimitsOfShape_of_natIso
      (F := Prod.sectR Y' _ ⋙ colourInsert (finSuccAboveEquiv i j).1 ⋙ Ψ)
      (Functor.isoWhiskerRight e Ψ).symm
  · have := (hΨ.preservesFilteredColimits _ Y').preserves_filtered_colimits J
    exact preservesColimitsOfShape_of_natIso
      (F := Prod.sectR Y' _ ⋙ colourInsert (finSuccAboveEquiv i j).1 ⋙ Ψ)
      (Functor.isoWhiskerRight e Ψ).symm

variable [Preadditive D] [HasFiniteBiproducts D]

/-- With a fixed colour at `i` on either side, an isomorphism on tensor powers at the other places
extends to all colours there. -/
theorem nonempty_iso_otherColours (hΨ : IsColourExtension (Φ ⋙ Ind.yoneda) Ψ) (hΨ' : IsColourExtension (Φ' ⋙ Ind.yoneda) Ψ')
    (e : Functor.pi (fun _ : {l : Fin (n + 1) // l ≠ i} => colourEmbedding k) ⋙
        Prod.sectL _ ω ⋙ colourInsert i ⋙ Ψ ≅
      Functor.pi (fun _ : {l : Fin (n + 1) // l ≠ i} => colourEmbedding k) ⋙
        Prod.sectL _ ω ⋙ colourInsert i ⋙ Ψ') :
    Nonempty (Prod.sectL ({l : Fin (n + 1) // l ≠ i} → AnnularColour k) ω ⋙ colourInsert i ⋙ Ψ ≅
      Prod.sectL ({l : Fin (n + 1) // l ≠ i} → AnnularColour k) ω ⋙ colourInsert i ⋙ Ψ') := by
  let E (Ψ : (Fin (n + 1) → AnnularColour k) ⥤ Ind D) :=
    Prod.sectL ({l : Fin (n + 1) // l ≠ i} → AnnularColour k) ω ⋙ colourInsert i ⋙ Ψ
  have hp := preserves_otherColours i ω hΨ
  have hp' := preserves_otherColours i ω hΨ'
  obtain ⟨f⟩ := nonempty_iso_of_restrictPowers (fun j Y => (hp j Y).1) (fun j Y => (hp j Y).2)
    (fun j Y => (hp' j Y).1) (fun j Y => (hp' j Y).2)
    (Functor.isoWhiskerLeft (otherPlaces (ShiftedDottedTL k) i) e)
  exact ⟨(Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight (otherPlacesIso _ i).symm (E Ψ) ≪≫
    Functor.isoWhiskerLeft (fromOtherPlaces _ i) f ≪≫
    Functor.isoWhiskerRight (otherPlacesIso _ i) (E Ψ') ≪≫ Functor.leftUnitor _⟩

end FoamCat
