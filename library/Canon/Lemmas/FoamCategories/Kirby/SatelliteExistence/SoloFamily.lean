/-
The family of the maps of turns alone.
-/
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.PairLaws
import Canon.Lemmas.FoamCategories.Kirby.Windows.SoloTurn

/-!
# The family of turns alone

For every component, number of strands and place one choice of the maps of a turn alone gives the
cups and caps at all shifts, so that a dot passes them exactly; the dots are those at the marked
points.

## Main definitions

* `FoamCat.TangleMarking.soloFamily`: the family.

## Main results

* `FoamCat.TangleMarking.soloFamily_cup`, `FoamCat.TangleMarking.soloFamily_cap`,
  `FoamCat.TangleMarking.isPointDot_soloFamily_dot`: its values.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T) (k : Type)
  [Field k] {i : Fin r} {a : ℕ} {t t' : Fin r → ℤ} {m m' : Fin r → ℕ}

/-- The chosen maps of a turn alone. -/
def soloChoice (m : Fin r → ℕ) (i : Fin r) (a : ℕ) (ha : a ≤ m i) : M.SoloMoves k m i a ha :=
  Classical.choice (M.nonempty_soloMoves k ha)

/-- The cup from the cable with the shifts `t`. -/
def soloCup (t : Fin r → ℤ) (ha : a ≤ m i) (hs : IsTurnStep i m m') :
    M.colourArrow k t m ⟶ M.colourArrow k t m' :=
  eqToHom (by rw [add_sub_cancel_right]) ≫
    (M.soloChoice k m i a ha).cupMap (t + Pi.single i 1) ≫
      eqToHom (by rw [add_sub_cancel_right, hs.eq_addTwo])

/-- The cap onto the cable with the shifts `t`. -/
def soloCap (t : Fin r → ℤ) (ha : a ≤ m i) (hs : IsTurnStep i m m') :
    M.colourArrow k t m' ⟶ M.colourArrow k t m :=
  eqToHom (by rw [sub_add_cancel, hs.eq_addTwo]) ≫
    (M.soloChoice k m i a ha).capMap (t - Pi.single i 1) ≫ eqToHom (by rw [sub_add_cancel])

/-- The dot at the marked point. -/
def soloDot (t t' : Fin r → ℤ) (m : Fin r → ℕ) (ha : a < m i) (hd : IsDotStep i t t') :
    M.colourArrow k t m ⟶ M.colourArrow k t' m :=
  Classical.choose (M.exists_isDotMap (k := k) t t' m i ha hd.self
    (fun j hj => (hd.other j hj).symm) (M.towerAfter_colourTower t m)
    (M.towerAfter_colourTower t' m))

theorem isDotMap_soloDot (ha : a < m i) (hd : IsDotStep i t t') :
    IsDotMap (k := k) (M.markedStrand m i a) (2 * (M.point i).1) (M.colourTower t m)
      (M.colourTower t' m) (M.towerAfter_colourTower t m) (M.towerAfter_colourTower t' m)
      (M.soloDot k t t' m ha hd) :=
  Classical.choose_spec (M.exists_isDotMap (k := k) t t' m i ha hd.self
    (fun j hj => (hd.other j hj).symm) (M.towerAfter_colourTower t m)
    (M.towerAfter_colourTower t' m))

/-- **The family of turns alone.** -/
abbrev soloFamily : GenFamily ((⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩) r where
  obj t m := M.colourArrow k t m
  gen i g a b {t t' m m'} hn hm hd ho :=
    match g with
    | .dot =>
      have h := GenFamily.dot_spec hn hm hd ho
      M.soloDot k t t' m h.1 h.2.1 ≫ eqToHom (by rw [h.2.2])
    | .cup =>
      have h := GenFamily.cup_spec hn hm hd ho
      M.soloCup k t h.1 h.2.1 ≫ eqToHom (by rw [h.2.2])
    | .cap =>
      have h := GenFamily.cap_spec hn hm hd ho
      M.soloCap k t h.1 h.2.1 ≫ eqToHom (by rw [h.2.2])

theorem soloFamily_cup (ha : a ≤ m i) (hs : IsTurnStep i m m') :
    (M.soloFamily k).cup t ha hs = M.soloCup k t ha hs :=
  Category.comp_id _

theorem soloFamily_cap (ha : a ≤ m i) (hs : IsTurnStep i m m') :
    (M.soloFamily k).cap t ha hs = M.soloCap k t ha hs :=
  Category.comp_id _

theorem soloFamily_dot (ha : a < m i) (hd : IsDotStep i t t') :
    (M.soloFamily k).dot m ha hd = M.soloDot k t t' m ha hd :=
  Category.comp_id _

/-- Its dots are the dots at the marked strands. -/
theorem isPointDot_soloFamily_dot (ha : a < m i) (hd : IsDotStep i t t') :
    IsPointDot (2 * (M.point i).1) (Sum.inl (M.markedStrand m i a))
      ((M.soloFamily k).dot m ha hd) := by
  rw [M.soloFamily_dot k ha hd]
  exact (M.isDotMap_soloDot k ha hd).isPointDot

end TangleMarking

end FoamCat

end
