/-
Buildings as lists of letters at their places.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.LinkTrails

/-!
# Buildings as lists of letters

A building of discs on a link is a chord, or a disc with buildings at its punctures.  Its letters
have places, by the changes of a function of the coordinates along the arcs.

## Main definition

* `KnotContact.IsBuildingTrail`: the letters of a building at their places.

## Main result

* `KnotContact.IsBuildingWord.isBuildingTrail`: each word of a building comes from such a list.
-/

open Finset

noncomputable section

namespace KnotContact

variable {X : Type} {G : Type*} [AddCommGroup G]

/-- Some building with the top `c` has the letters `l`, at their places, and the whole change `g`
of `f`. -/
inductive IsBuildingTrail (f : (Fin 3 → ℝ) → G) (left right : X → Fin 3 → ℝ)
    (discs : X → ∀ k, (Fin k → X) → (Fin (k + 1) → Fin 3 → ℤ) → Prop) : X → List (G × X) → G → Prop
  | letter (c : X) : IsBuildingTrail f left right discs c [(0, c)] 0
  | disc {c : X} {k : ℕ} {e : Fin k → X} {A : Fin (k + 1) → Fin 3 → ℤ} {l : Fin k → List (G × X)}
      {g : Fin k → G} (mem : discs c k e A)
      (trail : ∀ i, IsBuildingTrail f left right discs (e i) (l i) (g i)) :
      IsBuildingTrail f left right discs c (List.ofFn fun i => (l i).map (Prod.map
        (∑ j ∈ Iic i.castSucc, arcChange f left right c e A j + ∑ j ∈ Iio i, g j + ·) id)).flatten
        (∑ j, arcChange f left right c e A j + ∑ i, g i)

/-- **The letters of a disc whose word is that of a building** are the letters of a building, at the
same places. -/
theorem IsBuildingWord.isBuildingTrail
    {discs : X → ∀ k, (Fin k → X) → (Fin (k + 1) → Fin 3 → ℤ) → Prop} {f : (Fin 3 → ℝ) → G}
    {φ : ℤ × ℤ →+ G} (hf : ∀ v n, f (v + turns n) = f v + φ (n 0, n 1))
    {left right : X → Fin 3 → ℝ} {c : X} {k : ℕ} {e : Fin k → X} {A : Fin (k + 1) → Fin 3 → ℤ}
    (h : IsBuildingWord (linkWordClass X) chordLetter discs c
      (arcWord (linkWordClass X) A fun i => chordLetter (e i))) :
    IsBuildingTrail f left right discs c
      (List.ofFn fun i => (∑ j ∈ Iic i.castSucc, arcChange f left right c e A j, e i))
      (∑ j, arcChange f left right c e A j) :=
  h.link_induction hf .letter fun _ _ _ _ mem _ _ hl => .disc mem hl

end KnotContact
