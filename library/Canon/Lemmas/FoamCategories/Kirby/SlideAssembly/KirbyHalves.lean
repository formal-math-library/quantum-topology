/-
The extensions with a half of the Kirby colour are linear in the other places.
-/
import Canon.Lemmas.FoamCategories.Kirby.ColouredSlide
import Canon.Lemmas.FoamCategories.Kirby.SatelliteUniqueness.Rigidity
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.ColouredStages
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.OtherColours

/-!
# Halves of the Kirby colour at one place

If a functor of tuples of tensor powers is linear in each place, its extension with a half of the
Kirby colour at the place `i` is linear in each of the other places.

## Main results

* `FoamCat.linearInEach_kirbyHalf`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] FoamCat.Indization.preadditive FoamCat.Indization.linear

namespace FoamCat

open ShiftedDottedTL

variable {k : Type} [Field k] [CharZero k] {n : ℕ} {i : Fin (n + 1)} {D : Type 1}
  [Category.{0} D] [Preadditive D] [Linear k D]

omit [CharZero k] in
/-- A functor linear in each place is so in the others when one place is filled. -/
theorem LinearInEach.other_line {Φ : (Fin (n + 1) → ShiftedDottedTL k) ⥤ D} (hΦ : LinearInEach Φ)
    (z : ShiftedDottedTL k) (j : Fin n) (rest : {l : Fin n // l ≠ j} → ShiftedDottedTL k) :
    (Prod.sectR rest _ ⋙ colourInsert j ⋙ otherPlaces _ i ⋙ (insertPowers i Φ).obj z).Additive ∧
      (Prod.sectR rest _ ⋙ colourInsert j ⋙ otherPlaces _ i ⋙
        (insertPowers i Φ).obj z).Linear k := by
  obtain ⟨Y, ⟨e⟩⟩ := exists_otherLine i z j rest
  have := (hΦ _ Y).1
  have := (hΦ _ Y).2
  let E := Prod.sectR Y _ ⋙ colourInsert (finSuccAboveEquiv i j).1 ⋙ Φ
  let F := Prod.sectR rest _ ⋙ colourInsert j ⋙ otherPlaces _ i ⋙ (insertPowers i Φ).obj z
  let f : E ≅ F := Functor.isoWhiskerRight e.symm Φ
  have : F.Additive := Functor.additive_of_iso f
  exact ⟨this, Functor.linear_of_iso k f⟩

variable {Φ : (Fin (n + 1) → ShiftedDottedTL k) ⥤ D}
  {Ψ : (Fin (n + 1) → AnnularColour k) ⥤ Ind D}

/-- With half of the Kirby colour at `i` the extension is linear in each other place. -/
theorem linearInEach_kirbyHalf (hΦ : LinearInEach Φ) (hΨ : IsColourExtension (Φ ⋙ Ind.yoneda) Ψ) (m : ℕ) :
    LinearInEach (otherPlaces (ShiftedDottedTL k) i ⋙
      (insertColour i Ψ).obj (kirbyColourPart k m)) := by
  have := preservesColimitsOfShape_insertColour i hΨ ℕ
  let α := insertColourRestriction i (Classical.choice hΨ.restriction)
  intro j rest
  let L := Prod.sectR rest (ShiftedDottedTL k) ⋙ colourInsert j ⋙ otherPlaces _ i
  have key : ∀ {x y : ShiftedDottedTL k} (c : k) (f g : x ⟶ y),
      ((insertColour i Ψ).obj (kirbyColourPart k m)).map (L.map (c • f + g)) =
        c • ((insertColour i Ψ).obj (kirbyColourPart k m)).map (L.map f) +
          ((insertColour i Ψ).obj (kirbyColourPart k m)).map (L.map g) := fun c f g => by
    refine kirby_map_eq_smul_add α _ _ _ c (fun z => ?_) m
    obtain ⟨h₁, h₂⟩ := hΦ.other_line (i := i) z j rest
    let F := L ⋙ (insertPowers i Φ).obj z
    have : F.Additive := h₁
    have : F.Linear k := h₂
    change F.map (c • f + g) = c • F.map f + F.map g
    rw [F.map_add, F.map_smul]
  have hadd : (L ⋙ (insertColour i Ψ).obj (kirbyColourPart k m)).Additive :=
    ⟨fun {x y f g} => by simpa using key 1 f g⟩
  exact ⟨hadd, ⟨fun {x y} f c => by
    have h0 := (L ⋙ (insertColour i Ψ).obj (kirbyColourPart k m)).map_zero x y
    simp only [Functor.comp_map] at h0
    have := key c f 0
    rw [add_zero, h0, add_zero] at this
    exact this⟩⟩

end FoamCat
