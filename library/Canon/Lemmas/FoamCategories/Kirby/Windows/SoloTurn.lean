/-
The cups and caps of a turn alone.
-/
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.Turnbacks
import Canon.Lemmas.FoamCategories.Kirby.Windows.RunExists
import Canon.Lemmas.FoamCategories.Kirby.Windows.TurnMark

/-!
# A turn alone

A cup is a turn that is born, runs around its component and becomes two parallels at the mark; a
cap is the same backwards.  The shifts at the turn all round are those of the cable it comes
from, moved by one at the component.

## Main definitions

* `FoamCat.TangleMarking.soloPairs`, `FoamCat.TangleMarking.soloObj`: a turn alone on its way.
* `FoamCat.TangleMarking.SoloMoves`: its run and the moves at the mark.
* `FoamCat.TangleMarking.SoloMoves.cupMap`, `FoamCat.TangleMarking.SoloMoves.capMap`.

## Main results

* `FoamCat.TangleMarking.nonempty_soloMoves`: they exist.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {n b pos : ℕ} {S S' U : List TowerStage}
  {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}

/-- A move into a tower is one into an equal tower. -/
theorem IsTopMove.exists_of_target {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'}
    (hf : IsTopMove pos f) (e : S' = U) (hU : towerAfter n U = b) :
    ∃ f' : towerArrow k n S hS ⟶ towerArrow k n U hU, IsTopMove pos f' := by
  subst e
  exact ⟨f, hf⟩

/-- A move out of a tower is one out of an equal tower. -/
theorem IsTopMove.exists_of_source {f : towerArrow k n S' hS' ⟶ towerArrow k n S hS}
    (hf : IsTopMove pos f) (e : S' = U) (hU : towerAfter n U = b) :
    ∃ f' : towerArrow k n U hU ⟶ towerArrow k n S hS, IsTopMove pos f' := by
  subst e
  exact ⟨f, hf⟩

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T)
  {m : Fin r → ℕ} {i : Fin r} {a : ℕ}

/-- The turn that is not there, on the right of all parallels of its component. -/
abbrev absentTurn (i : Fin r) (m : Fin r → ℕ) : Turn r := ⟨i, m i, m i, 0⟩

theorem isTurnOn_absentTurn (i : Fin r) (m : Fin r → ℕ) : M.IsTurnOn m (absentTurn i m) :=
  ⟨le_rfl, le_rfl, Nat.zero_le _⟩

/-- A turn alone on its way around the component `i`. -/
abbrev soloPairs (m : Fin r → ℕ) (i : Fin r) (a b : ℕ) : ℕ → Turn r × Turn r :=
  M.leftPairs i a b (absentTurn i m)

theorem isTurnOn_soloPairs {a b : ℕ} (ha : a ≤ m i) (hb : b ≤ m i) (n : ℕ) :
    M.IsTurnOn m (M.soloPairs m i a b n).1 ∧ M.IsTurnOn m (M.soloPairs m i a b n).2 :=
  M.isTurnOn_leftPairs ha hb (M.isTurnOn_absentTurn i m) n

/-- The step at which a turn has gone all the way round. -/
abbrev lastStep (i : Fin r) : ℕ := (M.path i).length - 1 + 1

theorem lastStep_eq (i : Fin r) : M.lastStep i = (M.path i).length := by
  have := M.one_lt_length_path i
  unfold lastStep
  omega

/-- The complex of a cable of colours, between the numbers of ends. -/
abbrev colourArrow (k : Type) [CommRing k] (t : Fin r → ℤ) (m : Fin r → ℕ) :
    (⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩ :=
  towerArrow k u.length (M.colourTower t m) (M.towerAfter_colourTower t m)

/-- A state of a turn alone, as an arrow. -/
abbrev soloObj (k : Type) [CommRing k] (ha : a ≤ m i) (n : ℕ) (τ : Fin r → ℤ) :
    (⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩ :=
  M.turnObj k (M.isTurnOn_soloPairs ha ha n).1 (M.isTurnOn_soloPairs ha ha n).2 τ

/-- Before its birth a turn is the cable. -/
theorem turnObj_soloPairs_zero (ha : a ≤ m i) (τ : Fin r → ℤ) :
    M.turnObj k (M.isTurnOn_soloPairs ha ha 0).1 (M.isTurnOn_soloPairs ha ha 0).2 τ =
      M.colourArrow k τ m :=
  towerArrow_congr (M.turnTower_colour (by simp [leftPairs, runTurn]) rfl τ) _ _

/-- The turn all the way round. -/
abbrev fullObj (k : Type) [CommRing k] (ha : a ≤ m i) (τ : Fin r → ℤ) :
    (⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩ :=
  M.turnObj k (M.isTurnOn_soloPairs ha ha (M.lastStep i)).1
    (M.isTurnOn_soloPairs ha ha (M.lastStep i)).2 τ

/-- **The maps of a turn alone**: a run, and the moves at the mark between the turn all round and
two parallels more. -/
structure SoloMoves (k : Type) [Field k] (m : Fin r → ℕ) (i : Fin r) (a : ℕ) (ha : a ≤ m i) where
  /-- The run. -/
  run : M.TurnRun k m i (M.soloPairs m i a a) (M.isTurnOn_soloPairs ha ha)
  /-- Its laws. -/
  isRun : run.IsRun
  /-- The last step of a cup. -/
  up : ∀ τ, M.fullObj k ha τ ⟶ M.colourArrow k (τ - Pi.single i 1) (addTwo m i)
  /-- The first step of a cap. -/
  down : ∀ τ, M.colourArrow k (τ + Pi.single i 1) (addTwo m i) ⟶ M.fullObj k ha τ
  /-- The last step is the saddle at the mark. -/
  isTopMove_up : ∀ τ, IsTopMove (2 * (M.point i).1) (up τ)
  /-- The first step is the saddle at the mark. -/
  isTopMove_down : ∀ τ, IsTopMove (2 * (M.point i).1) (down τ)

variable (k : Type) [Field k]

/-- The maps of a turn alone exist. -/
theorem nonempty_soloMoves (ha : a ≤ m i) : Nonempty (M.SoloMoves k m i a ha) := by
  obtain ⟨F, hF⟩ := M.exists_isRun_left (k := k) (i := i) (β := absentTurn i m) ha
    (M.isTurnOn_absentTurn i m) (fun _ => ⟨ha, ha⟩) (Or.inl rfl)
  have hα := (M.isTurnOn_soloPairs ha ha (M.lastStep i)).1
  have hp : (M.soloPairs m i a a (M.lastStep i)).1.reach = (M.path i).length := by
    simp [leftPairs, runTurn, M.lastStep_eq i]
  have hmove := M.exists_isTopMove_left (k := k) (i := i) hα
    (M.isTurnOn_soloPairs ha ha (M.lastStep i)).2 rfl hp rfl rfl (fun _ => ha)
  have htower : ∀ τ, M.turnTower { (M.soloPairs m i a a (M.lastStep i)).1 with reach := 0 }
      ((M.soloPairs m i a a (M.lastStep i)).2.shifted (if i = i then 2 else 0)) (addTwo m i) τ =
        M.colourTower τ (addTwo m i) := fun τ => M.turnTower_colour rfl rfl τ
  have up : ∀ τ, ∃ f : M.fullObj k ha τ ⟶ M.colourArrow k (τ - Pi.single i 1) (addTwo m i),
      IsTopMove (2 * (M.point i).1) f := fun τ => by
    obtain ⟨⟨f, hf⟩, -⟩ := hmove τ (τ - Pi.single i 1) rfl
    exact hf.exists_of_target (htower _) _
  have down : ∀ τ, ∃ f : M.colourArrow k (τ + Pi.single i 1) (addTwo m i) ⟶ M.fullObj k ha τ,
      IsTopMove (2 * (M.point i).1) f := fun τ => by
    obtain ⟨-, f, hf⟩ := hmove (τ + Pi.single i 1) τ (add_sub_cancel_right _ _).symm
    exact hf.exists_of_source (htower _) _
  choose U hU using up
  choose D hD using down
  exact ⟨⟨F, hF, U, D, hU, hD⟩⟩

namespace SoloMoves

variable {k} {M} {ha : a ≤ m i} (S : M.SoloMoves k m i a ha) (τ : Fin r → ℤ)

/-- **The cup**: birth, slides and the saddle at the mark. -/
def cupMap :
    M.colourArrow k (τ - Pi.single i 1) m ⟶ M.colourArrow k (τ - Pi.single i 1) (addTwo m i) :=
  eqToHom (M.turnObj_soloPairs_zero ha (τ - Pi.single i 1)).symm ≫ S.run.cupPart τ ≫ S.up τ

/-- **The cap**: the saddle at the mark, the slides back and the death. -/
def capMap :
    M.colourArrow k (τ + Pi.single i 1) (addTwo m i) ⟶ M.colourArrow k (τ + Pi.single i 1) m :=
  S.down τ ≫ S.run.capPart S.isRun τ ≫
    eqToHom (M.turnObj_soloPairs_zero ha (τ + Pi.single i 1))

end SoloMoves

end TangleMarking

end FoamCat

end
