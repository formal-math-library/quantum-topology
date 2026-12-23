/-
Movies of annuli between parallels by stage moves.
-/
import Canon.Lemmas.FoamCategories.Kirby.TurnbackTower
import Canon.Lemmas.FoamCategories.Kirby.StageMoves

/-!
# Movies of turnbacks

An annulus born between two neighbouring parallels is a composite of stage moves, one for each
segment of the component: the first makes a small circle in the first segment, the next ones carry
its two turnbacks apart, and the last joins them at the marked point.  Up to a unit there is one
map only of which all such composites are multiples, so these movies are a means to compute the
map of the annulus.

## Main definitions

* `FoamCat.IsBirthMovie`, `FoamCat.IsDeathMovie`: the maps that span the composites of stage moves
  along the movie of an annulus that is born, and of one that dies.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable {r : ℕ} {u v : List Bool} {k : Type} [CommRing k] {T : FramedTangle r u v}

/-- The towers of an annulus born between parallels, from the cable with the multiplicities `m`
to that with `m'`: the first `p` segments carry it after `p` steps. -/
def TangleMarking.birthTower (M : TangleMarking T) (t t' : Fin r → ℤ) (m m' : Fin r → ℕ)
    (i : Fin r) (a p : ℕ) : List TowerStage :=
  if p = 0 then M.colourTower t m else if (M.path i).length ≤ p then M.colourTower t' m'
  else M.turnbackTower t m i ((M.path i).take p) a (-1)

/-- The towers of an annulus dying between parallels, from the cable with the multiplicities `m'`
to that with `m`: the birth run backwards. -/
def TangleMarking.deathTower (M : TangleMarking T) (t' t : Fin r → ℤ) (m' m : Fin r → ℕ)
    (i : Fin r) (a p : ℕ) : List TowerStage :=
  if p = 0 then M.colourTower t' m' else if (M.path i).length ≤ p then M.colourTower t m
  else M.turnbackTower t m i ((M.path i).take ((M.path i).length - p)) a 1

/-- A map from the cable with the multiplicities `m` to that with `m'` that spans the composites of
stage moves along the movie of an annulus born between two parallels of the component `i`. -/
def IsBirthMovie (M : TangleMarking T) (t t' : Fin r → ℤ) (m m' : Fin r → ℕ) (i : Fin r) (a : ℕ)
    (hX : towerAfter u.length (M.colourTower t m) = v.length)
    (hY : towerAfter u.length (M.colourTower t' m') = v.length)
    (f : towerObj k u.length (M.colourTower t m) hX ⟶
      towerObj k u.length (M.colourTower t' m') hY) : Prop :=
  a ≤ m i ∧ t' = t ∧ m' = Function.update m i (m i + 2) ∧
    ∃ (h₀ : towerAfter u.length (M.birthTower t t' m m' i a 0) = v.length)
    (hL : towerAfter u.length (M.birthTower t t' m m' i a (M.path i).length) = v.length)
    (f' : towerObj k u.length _ h₀ ⟶ towerObj k u.length _ hL)
    (e₀ : towerObj k u.length (M.colourTower t m) hX = towerObj k u.length _ h₀)
    (eL : towerObj k u.length _ hL = towerObj k u.length (M.colourTower t' m') hY),
    IsSpanningMovie (fun q => junctionPosition (((M.path i)[q]?).getD (0, 0)).1)
        (M.birthTower t t' m m' i a) (M.path i).length h₀ hL f' ∧ f = eqToHom e₀ ≫ f' ≫ eqToHom eL

/-- A map from the cable with the multiplicities `m'` to that with `m` that spans the composites of
stage moves along the movie of an annulus dying between two parallels of the component `i`. -/
def IsDeathMovie (M : TangleMarking T) (t' t : Fin r → ℤ) (m' m : Fin r → ℕ) (i : Fin r) (a : ℕ)
    (hY : towerAfter u.length (M.colourTower t' m') = v.length)
    (hX : towerAfter u.length (M.colourTower t m) = v.length)
    (f : towerObj k u.length (M.colourTower t' m') hY ⟶
      towerObj k u.length (M.colourTower t m) hX) : Prop :=
  a ≤ m i ∧ t' = t ∧ m' = Function.update m i (m i + 2) ∧
    ∃ (h₀ : towerAfter u.length (M.deathTower t' t m' m i a 0) = v.length)
    (hL : towerAfter u.length (M.deathTower t' t m' m i a (M.path i).length) = v.length)
    (f' : towerObj k u.length _ h₀ ⟶ towerObj k u.length _ hL)
    (e₀ : towerObj k u.length (M.colourTower t' m') hY = towerObj k u.length _ h₀)
    (eL : towerObj k u.length _ hL = towerObj k u.length (M.colourTower t m) hX),
    IsSpanningMovie
        (fun q => junctionPosition (((M.path i)[(M.path i).length - 1 - q]?).getD (0, 0)).1)
        (M.deathTower t' t m' m i a) (M.path i).length h₀ hL f' ∧ f = eqToHom e₀ ≫ f' ≫ eqToHom eL

end FoamCat

end
