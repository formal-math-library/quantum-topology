/-
The sides of a coupon with vertical legs in a box.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.SplitBox

/-!
# The sides of a coupon in a box

In a box a coupon has vertical legs above and below, and parallel legs may be joined to one leg.
The picture consists of the coupon and of a row of split ribbons on each side of it.

## Main results

* `FurtherNotions.KirbyCable.splitBoxFigure_eq`: the three parts of the picture.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open FurtherNotions.KirbyValue

universe v u

noncomputable section

namespace FurtherNotions.KirbyCable

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- **The sides of a coupon with vertical legs** are rows of split ribbons. -/
theorem splitBoxFigure_eq {A A' B' B : Boundary V} {K L : List (ℝ × ℝ)} (hK : IsJoined A A' K)
    (hL : IsJoined B' B L) (lo hi : ℝ) (u : Arrow V) :
    splitBoxFigure A A' B' B K L lo hi (1 / 9) (2 / 9) (1 / 3) (2 / 3) (7 / 9) (8 / 9) u =
      (∅, {(unitSquare.domRestrict fun q =>
        ((1 / 2 : ℝ), lo + q.1 * (hi - lo), 1 / 3 + q.2 * (2 / 3 - 1 / 3)), u)}) ⊔
      (splitFigure A A' K (1 / 3) (2 / 3)).map (fun q => (q.1, q.2.1, q.2.2 / 3)) ⊔
        (splitFigure B' B L (1 / 3) (2 / 3)).map fun q => (q.1, q.2.1, (q.2.2 + 2) / 3) := by
  have h1 : (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1, q.2.2 / 3)) = heightMap fun z => 0 + 1 / 3 * z :=
    funext fun q => Prod.ext rfl <| Prod.ext rfl <| by
      show q.2.2 / 3 = 0 + 1 / 3 * q.2.2
      ring
  have h2 : (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1, (q.2.2 + 2) / 3)) =
      heightMap fun z => 2 / 3 + 1 / 3 * z :=
    funext fun q => Prod.ext rfl <| Prod.ext rfl <| by
      show (q.2.2 + 2) / 3 = 2 / 3 + 1 / 3 * q.2.2
      ring
  have h3 : splitFigure A A' K (1 / 3) (2 / 3) =
      splitFigure A A' K ((1 / 9 - 0) / (1 / 3)) ((2 / 9 - 0) / (1 / 3)) := by norm_num
  have h4 : splitFigure B' B L (1 / 3) (2 / 3) =
      splitFigure B' B L ((7 / 9 - 2 / 3) / (1 / 3)) ((8 / 9 - 2 / 3) / (1 / 3)) := by norm_num
  rw [h1, h2, h3, h4, splitFigure_map _ _ _ _ _ _ (by norm_num),
    splitFigure_map _ _ _ _ _ _ (by norm_num), sup_left_comm (∅, {_}), sup_sup_sup_comm,
    ← verticalFigure_union]
  refine congrArg₂ _ (congrArg _ (Set.ext fun p => ⟨?_, ?_⟩)) (Prod.ext (by simp) ?_)
  · rintro ((⟨h, -, hp⟩ | ⟨h, h', hp⟩) | ⟨h, h', hp⟩ | ⟨h, -, hp⟩)
    · exact Or.inl (Or.inl ⟨h, fun _ => hp.2, hp.1, by linarith [hp.2]⟩)
    · exact Or.inl (Or.inr ⟨h, h', hp.1, by linarith [hp.2]⟩)
    · exact Or.inr (Or.inl ⟨h, h', hp.1, by linarith [hp.2]⟩)
    · exact Or.inr (Or.inr ⟨h, fun _ => hp.1, by linarith [hp.1], by linarith [hp.2]⟩)
  · rintro ((⟨h, h', hp⟩ | ⟨h, h', hp⟩) | ⟨h, h', hp⟩ | ⟨h, h', hp⟩)
    · by_cases hK' : IsOver K p.1.1.2
      · exact Or.inl (Or.inl ⟨h, hK', hp.1, h' hK'⟩)
      · exact Or.inl (Or.inr
          ⟨(hK.2.2.1 _ hK').1 h, fun h => absurd h hK', hp.1, by linarith [hp.2]⟩)
    · exact Or.inl (Or.inr ⟨h, h', hp.1, by linarith [hp.2]⟩)
    · exact Or.inr (Or.inl ⟨h, h', hp.1, by linarith [hp.2]⟩)
    · by_cases hL' : IsOver L p.1.1.2
      · exact Or.inr (Or.inr ⟨h, hL', h' hL', by linarith [hp.2]⟩)
      · exact Or.inr (Or.inl
          ⟨(hL.2.2.1 _ hL').2 h, fun h => absurd h hL', hp.1, by linarith [hp.2]⟩)
  · simp only [Prod.snd_sup, sup_eq_union, union_comm, union_left_comm]

end FurtherNotions.KirbyCable

end
