/-
The maps of annuli between parallels as maps that span the stage moves of their movies.
-/
import Canon.Lemmas.FoamCategories.Kirby.Moves.Existence
import Canon.Lemmas.FoamCategories.Kirby.Moves.SpanningMovies
import Canon.Lemmas.FoamCategories.Kirby.Moves.Units

/-!
# The maps of annuli over a field

Over a field the map of an annulus between two parallels is unique up to a unit, and the maps of
annuli are exactly the maps that span the composites of stage moves along their movies.

## Main results

* `FoamCat.isAnnulusBirth_iff`, `FoamCat.isAnnulusDeath_iff`: the maps of annuli.
* `FoamCat.isGeneratorMap_iff`: the maps of generators.
* `FoamCat.IsAnnulusBirth.exists_unit`, `FoamCat.IsAnnulusDeath.exists_unit`: they are unique up to
  a unit.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

open TangleMarking

variable {K : Type} [Field K] {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}
  {M : TangleMarking T} {t t' : Fin r → ℤ} {m m' : Fin r → ℕ} {i : Fin r} {a : ℕ}

/-- **The map of an annulus born is unique up to a unit.** -/
theorem IsAnnulusBirth.exists_unit {hX : towerAfter u.length (M.colourTower t m) = v.length}
    {hY : towerAfter u.length (M.colourTower t' m') = v.length}
    {f f' : towerObj K u.length (M.colourTower t m) hX ⟶
      towerObj K u.length (M.colourTower t' m') hY}
    (h : IsAnnulusBirth M t t' m m' i a hX hY f)
    (h' : IsAnnulusBirth M t t' m m' i a hX hY f') : ∃ c : Kˣ, f = (c : K) • f' := by
  have ha := h.1
  obtain ⟨-, rfl, rfl, -⟩ := id h
  exact M.exists_unit_of_isBirthMovie i ha (by simp) rfl (fun c hc => by simp [hc])
    h.isBirthMovie h'.isBirthMovie

/-- **The map of an annulus dying is unique up to a unit.** -/
theorem IsAnnulusDeath.exists_unit {hY : towerAfter u.length (M.colourTower t' m') = v.length}
    {hX : towerAfter u.length (M.colourTower t m) = v.length}
    {f f' : towerObj K u.length (M.colourTower t' m') hY ⟶
      towerObj K u.length (M.colourTower t m) hX}
    (h : IsAnnulusDeath M t' t m' m i a hY hX f)
    (h' : IsAnnulusDeath M t' t m' m i a hY hX f') : ∃ c : Kˣ, f = (c : K) • f' := by
  have ha := h.1
  obtain ⟨-, rfl, rfl, -⟩ := id h
  exact M.exists_unit_of_isDeathMovie i ha (by simp) rfl (fun c hc => by simp [hc])
    h.isDeathMovie h'.isDeathMovie

/-- **The maps of annuli born** are those that span the stage moves of their movie. -/
theorem isAnnulusBirth_iff {hX : towerAfter u.length (M.colourTower t m) = v.length}
    {hY : towerAfter u.length (M.colourTower t' m') = v.length}
    {f : towerObj K u.length (M.colourTower t m) hX ⟶
      towerObj K u.length (M.colourTower t' m') hY} :
    IsAnnulusBirth M t t' m m' i a hX hY f ↔ IsBirthMovie M t t' m m' i a hX hY f := by
  refine ⟨fun h => h.isBirthMovie, fun h => ?_⟩
  obtain ⟨ha, rfl, rfl, -⟩ := id h
  obtain ⟨g, hg⟩ := exists_isAnnulusBirth M t' m i K ha hX hY
  obtain ⟨c, rfl⟩ := M.exists_unit_of_isBirthMovie i ha (by simp) rfl
    (fun c hc => by simp [hc]) h hg.isBirthMovie
  exact isAnnulusBirth_smul hg c

/-- **The maps of annuli dying** are those that span the stage moves of their movie. -/
theorem isAnnulusDeath_iff {hY : towerAfter u.length (M.colourTower t' m') = v.length}
    {hX : towerAfter u.length (M.colourTower t m) = v.length}
    {f : towerObj K u.length (M.colourTower t' m') hY ⟶
      towerObj K u.length (M.colourTower t m) hX} :
    IsAnnulusDeath M t' t m' m i a hY hX f ↔ IsDeathMovie M t' t m' m i a hY hX f := by
  refine ⟨fun h => h.isDeathMovie, fun h => ?_⟩
  obtain ⟨ha, rfl, rfl, -⟩ := id h
  obtain ⟨g, hg⟩ := exists_isAnnulusDeath M t' m i K ha hY hX
  obtain ⟨c, rfl⟩ := M.exists_unit_of_isDeathMovie i ha (by simp) rfl
    (fun c hc => by simp [hc]) h hg.isDeathMovie
  exact isAnnulusDeath_smul hg c

/-- **The maps of a generator** are those of a dot or span the stage moves of a movie. -/
theorem isGeneratorMap_iff {g : DottedTLGen} {f : M.cableObj K t m ⟶ M.cableObj K t' m'} :
    M.IsGeneratorMap g t t' m m' i a _ _ f ↔ M.IsGenMap g i a t t' m m' f := by
  rcases g with ⟨⟩ | _ | _
  exacts [Iff.rfl, isAnnulusBirth_iff, isAnnulusDeath_iff]

end FoamCat

end
