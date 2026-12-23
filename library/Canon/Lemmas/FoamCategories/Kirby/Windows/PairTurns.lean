/-
The maps of two turns side by side.
-/
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.SoloFamily
import Canon.Lemmas.FoamCategories.Kirby.Windows.SideDots
import Canon.Lemmas.FoamCategories.Kirby.Windows.TwoTurns

/-!
# Two turns side by side

Each of two turns may run while the other has gone all the way round, and may become two
parallels at its mark; the other turn is then a turn alone on two parallels more.  The maps of a
turn are read off a run: the birth followed by the slides, the slides back followed by the death
and the dot of the left one of its parallels at the mark.

## Main definitions

* `FoamCat.TangleMarking.runBirth`, `FoamCat.TangleMarking.runDeath`,
  `FoamCat.TangleMarking.firstDot`: the maps of a turn over the shifts.
* `FoamCat.TangleMarking.soloSteps`: the saddles of a turn alone.
* `FoamCat.TangleMarking.PairMoves`: the runs and saddles of two turns.

## Main results

* `FoamCat.TangleMarking.soloCup_eq`, `FoamCat.TangleMarking.soloCap_eq`: cups and caps.
* `FoamCat.TangleMarking.nonempty_pairMoves`: the maps of two turns exist.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

/-- A move followed by an equality of towers in a family. -/
theorem IsTopMove.comp_eqToHom {k : Type} [CommRing k] {n b pos : ℕ} {ι : Sort*}
    {U : ι → List TowerStage} {hU : ∀ x, towerAfter n (U x) = b} {S : List TowerStage}
    {hS : towerAfter n S = b} {x y : ι} {f : towerArrow k n S hS ⟶ towerArrow k n (U x) (hU x)}
    (hf : IsTopMove pos f) (e : x = y) :
    IsTopMove pos (f ≫ eqToHom (congrArg (fun z => towerArrow k n (U z) (hU z)) e)) := by
  subst e
  simpa using hf

/-- An equality of towers in a family followed by a move. -/
theorem IsTopMove.eqToHom_comp {k : Type} [CommRing k] {n b pos : ℕ} {ι : Sort*}
    {U : ι → List TowerStage} {hU : ∀ x, towerAfter n (U x) = b} {S : List TowerStage}
    {hS : towerAfter n S = b} {x y : ι} {f : towerArrow k n (U x) (hU x) ⟶ towerArrow k n S hS}
    (hf : IsTopMove pos f) (e : y = x) :
    IsTopMove pos (eqToHom (congrArg (fun z => towerArrow k n (U z) (hU z)) e) ≫ f) := by
  subst e
  simpa using hf

theorem isDotStep_of_eq {r : ℕ} {i : Fin r} {t t' : Fin r → ℤ}
    (h : t = t' + (Pi.single i 1 + Pi.single i 1)) : IsDotStep i t t' := by
  subst h
  exact ⟨by simp, fun j hj => by simp [hj]⟩

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T} {k : Type}
  [Field k] {m : Fin r → ℕ} {i : Fin r} {pr : ℕ → Turn r × Turn r}
  {hp : ∀ n, M.IsTurnOn m (pr n).1 ∧ M.IsTurnOn m (pr n).2} (F : M.TurnRun k m i pr hp)
  {X : (Fin r → ℤ) → ((⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩)}
  (hX : ∀ τ, X τ = M.turnObj k (hp 0).1 (hp 0).2 τ)

/-- The birth of a turn and its slides. -/
def runBirth {s t : Fin r → ℤ} (h : t = s + Pi.single i 1) :
    X s ⟶ M.turnObj k (hp (M.lastStep i)).1 (hp (M.lastStep i)).2 t :=
  eqToHom (by rw [hX s, h, add_sub_cancel_right]) ≫ F.cupPart t

/-- The slides back and the death of a turn. -/
def runDeath (hF : F.IsRun) {t s : Fin r → ℤ} (h : s = t + Pi.single i 1) :
    M.turnObj k (hp (M.lastStep i)).1 (hp (M.lastStep i)).2 t ⟶ X s :=
  F.capPart hF t ≫ eqToHom (by rw [hX s, h])

variable (M k) in
/-- The dot of the parallel `A` of the first segment at the mark, over the shifts. -/
def firstDot (P : Turn r × Turn r) (hP : M.IsTurnOn m P.1 ∧ M.IsTurnOn m P.2) {A : ℕ}
    (hA : A < M.turnMultiplicity m P.1 P.2 ((M.path i).getD 0 (0, 0))) {t t' : Fin r → ℤ}
    (h : t = t' + (Pi.single i 1 + Pi.single i 1)) :
    M.turnObj k hP.1 hP.2 t ⟶ M.turnObj k hP.1 hP.2 t' :=
  Classical.choose (M.exists_isFirstDot (k := k) hP hA (isDotStep_of_eq h))

theorem isFirstDot_firstDot {P : Turn r × Turn r} (hP : M.IsTurnOn m P.1 ∧ M.IsTurnOn m P.2)
    {A : ℕ} (hA : A < M.turnMultiplicity m P.1 P.2 ((M.path i).getD 0 (0, 0)))
    {t t' : Fin r → ℤ} (h : t = t' + (Pi.single i 1 + Pi.single i 1)) :
    M.IsFirstDot m i P A (M.firstDot k P hP hA h) :=
  Classical.choose_spec (M.exists_isFirstDot (k := k) hP hA (isDotStep_of_eq h))

variable (M k) {a : ℕ}

/-- The saddles of a turn alone. -/
def soloSteps (ha : a ≤ m i) :
    MarkSteps (fun τ => M.fullObj k ha τ) (fun τ => M.colourArrow k τ (addTwo m i))
      (Pi.single i 1) where
  up {t s} h := (M.soloChoice k m i a ha).up t ≫ eqToHom (by rw [h, add_sub_cancel_right])
  down {t s} h := eqToHom (by rw [h]) ≫ (M.soloChoice k m i a ha).down s

theorem isTopMove_soloSteps_up (ha : a ≤ m i) {t s : Fin r → ℤ} (h : t = s + Pi.single i 1) :
    IsTopMove (2 * (M.point i).1) ((M.soloSteps k ha).up h) :=
  ((M.soloChoice k m i a ha).isTopMove_up t).comp_eqToHom
    (U := fun τ => M.colourTower τ (addTwo m i))
    (hU := fun τ => M.towerAfter_colourTower τ (addTwo m i)) (by rw [h, add_sub_cancel_right])

theorem isTopMove_soloSteps_down (ha : a ≤ m i) {t s : Fin r → ℤ} (h : t = s + Pi.single i 1) :
    IsTopMove (2 * (M.point i).1) ((M.soloSteps k ha).down h) :=
  ((M.soloChoice k m i a ha).isTopMove_down s).eqToHom_comp
    (U := fun τ => M.colourTower τ (addTwo m i))
    (hU := fun τ => M.towerAfter_colourTower τ (addTwo m i)) h

/-- The cable before the birth of a turn alone. -/
theorem colourArrow_eq_solo (ha : a ≤ m i) (τ : Fin r → ℤ) :
    M.colourArrow k τ m = M.turnObj k (M.isTurnOn_soloPairs ha ha 0).1
      (M.isTurnOn_soloPairs ha ha 0).2 τ :=
  (M.turnObj_soloPairs_zero ha τ).symm

variable {m' : Fin r → ℕ}

/-- **A cup** is a birth and a saddle. -/
theorem soloCup_eq (t : Fin r → ℤ) (ha : a ≤ m i) (hs : IsTurnStep i m m') :
    M.soloCup k t ha hs =
      runBirth (M.soloChoice k m i a ha).run (M.colourArrow_eq_solo k ha) (s := t) rfl ≫
        (M.soloSteps k ha).up rfl ≫ eqToHom (by rw [hs.eq_addTwo]) := by
  simp [soloCup, SoloMoves.cupMap, runBirth, soloSteps]

/-- **A cap** is a saddle and a death. -/
theorem soloCap_eq (t : Fin r → ℤ) (ha : a ≤ m i) (hs : IsTurnStep i m m') :
    M.soloCap k t ha hs = eqToHom (by rw [hs.eq_addTwo]) ≫
      (M.soloSteps k ha).down (sub_add_cancel t (Pi.single i 1)).symm ≫
        runDeath (M.soloChoice k m i a ha).run (M.colourArrow_eq_solo k ha)
          (M.soloChoice k m i a ha).isRun (sub_add_cancel t (Pi.single i 1)).symm := by
  simp [soloCap, SoloMoves.capMap, runDeath, soloSteps]

variable {j : Fin r} {c c' : ℕ} {m₁ m₂ m₃ : Fin r → ℕ}

/-- The complex of two turns all the way round. -/
abbrev pairObj (ha : a ≤ m i) (hc : c ≤ m j) (τ : Fin r → ℤ) :
    (⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩ :=
  M.turnObj k (M.isTurnOn_runTurn ha ha (M.lastStep i)) (M.isTurnOn_runTurn hc hc (M.lastStep j)) τ

/-- Before the birth of the left turn the right one is alone. -/
theorem fullObj_eq_leftPairs (ha : a ≤ m i) (hc : c ≤ m j) (τ : Fin r → ℤ) :
    M.fullObj k hc τ = M.turnObj k
      (M.isTurnOn_leftPairs ha ha (M.isTurnOn_runTurn hc hc (M.lastStep j)) 0).1
      (M.isTurnOn_leftPairs ha ha (M.isTurnOn_runTurn hc hc (M.lastStep j)) 0).2 τ :=
  towerArrow_congr (M.turnTower_swap (by simp [leftPairs, runTurn]) rfl τ).symm _ _

/-- Before the birth of the right turn the left one is alone. -/
theorem fullObj_eq_rightPairs (ha : a ≤ m i) (hc : c ≤ m j) (τ : Fin r → ℤ) :
    M.fullObj k ha τ = M.turnObj k
      (M.isTurnOn_rightPairs hc hc (M.isTurnOn_runTurn ha ha (M.lastStep i)) 0).1
      (M.isTurnOn_rightPairs hc hc (M.isTurnOn_runTurn ha ha (M.lastStep i)) 0).2 τ :=
  towerArrow_congr
    ((M.turnTower_swap (α := absentTurn i m) (γ := absentTurn i m) rfl rfl τ).symm.trans
      (M.turnTower_swap (α := absentTurn i m) (γ := M.runTurn j c c 0) rfl (by simp [runTurn]) τ))
    _ _

/-- **The maps of two turns**: each runs beside the other all the way round and becomes two
parallels at its mark. -/
structure PairMoves (P : GenFamily.TurnPair i j a c c' m m₁ m₂ m₃) where
  /-- The run of the left turn. -/
  left : M.TurnRun k m i (M.leftPairs i a a (M.runTurn j c c (M.lastStep j)))
    (M.isTurnOn_leftPairs P.left_le P.left_le
      (M.isTurnOn_runTurn P.right_le P.right_le (M.lastStep j)))
  /-- The run of the right turn. -/
  right : M.TurnRun k m j (M.rightPairs j c c (M.runTurn i a a (M.lastStep i)))
    (M.isTurnOn_rightPairs P.right_le P.right_le
      (M.isTurnOn_runTurn P.left_le P.left_le (M.lastStep i)))
  /-- Its laws. -/
  isRun_left : left.IsRun
  /-- Its laws. -/
  isRun_right : right.IsRun
  /-- The saddles of the left turn. -/
  leftSteps : MarkSteps (fun τ => M.pairObj k P.left_le P.right_le τ)
    (fun τ => M.fullObj k (m := m₁) (i := j) P.right_le' τ) (Pi.single i 1)
  /-- The saddles of the right turn. -/
  rightSteps : MarkSteps (fun τ => M.pairObj k P.left_le P.right_le τ)
    (fun τ => M.fullObj k (m := m₂) (i := i) P.left_le' τ) (Pi.single j 1)
  /-- The left saddle is at the mark of the left turn. -/
  isTopMove_left : ∀ {t s : Fin r → ℤ} (h : t = s + Pi.single i 1),
    IsTopMove (2 * (M.point i).1) (leftSteps.up h) ∧
      IsTopMove (2 * (M.point i).1) (leftSteps.down h)
  /-- The right saddle is at the mark of the right turn. -/
  isTopMove_right : ∀ {t s : Fin r → ℤ} (h : t = s + Pi.single j 1),
    IsTopMove (2 * (M.point j).1) (rightSteps.up h) ∧
      IsTopMove (2 * (M.point j).1) (rightSteps.down h)

/-- **The maps of two turns exist.** -/
theorem nonempty_pairMoves (P : GenFamily.TurnPair i j a c c' m m₁ m₂ m₃) :
    Nonempty (M.PairMoves k P) := by
  obtain rfl := P.left.eq_addTwo
  obtain rfl := P.right.eq_addTwo
  have hi := P.left_le
  have hj := P.right_le
  have hαL : (M.runTurn i a a (M.lastStep i)).reach = (M.path i).length := by
    simp [runTurn, M.lastStep_eq i]
  have hβL : (M.runTurn j c c (M.lastStep j)).reach = (M.path j).length := by
    simp [runTurn, M.lastStep_eq j]
  have hα := M.isTurnOn_runTurn hi hi (M.lastStep i)
  have hβ := M.isTurnOn_runTurn hj hj (M.lastStep j)
  obtain ⟨F, hF⟩ := M.exists_isRun_left (k := k) (i := i)
    (β := M.runTurn j c c (M.lastStep j)) hi hβ (fun e => ⟨P.order e, P.order e⟩) (Or.inr hβL)
  obtain ⟨G, hG⟩ := M.exists_isRun_right (k := k) (i := j)
    (α := M.runTurn i a a (M.lastStep i)) hj hα (fun e => P.order e) (Or.inr hαL)
  have eL : ∀ τ, M.turnTower { M.runTurn i a a (M.lastStep i) with reach := 0 }
      ((M.runTurn j c c (M.lastStep j)).shifted (if i = j then 2 else 0)) (addTwo m i) τ =
      M.turnTower (M.runTurn j c' c' (M.lastStep j)) (absentTurn j (addTwo m i)) (addTwo m i) τ :=
    fun τ => by
      rw [M.turnTower_swap (γ := absentTurn j (addTwo m i)) rfl rfl τ]
      congr 1
      rw [P.moved]
      split_ifs <;> rfl
  have eR : ∀ τ, M.turnTower (M.runTurn i a a (M.lastStep i))
      { M.runTurn j c c (M.lastStep j) with reach := 0 } (addTwo m j) τ =
      M.turnTower (M.runTurn i a a (M.lastStep i)) (absentTurn i (addTwo m j)) (addTwo m j) τ :=
    fun τ => (M.turnTower_swap (α := absentTurn i (addTwo m j))
      (γ := { M.runTurn j c c (M.lastStep j) with reach := 0 }) rfl rfl τ).symm.trans
      (M.turnTower_swap (α := absentTurn i (addTwo m j)) (γ := absentTurn i (addTwo m j)) rfl rfl τ)
  have mL := M.exists_isTopMove_left (k := k) (i := i) hα hβ rfl hαL rfl rfl P.order
  have mR := M.exists_isTopMove_right (k := k) (i := j) hα hβ rfl hβL rfl rfl P.order
  have upL : ∀ t s : Fin r → ℤ, t = s + Pi.single i 1 →
      ∃ f : M.pairObj k hi hj t ⟶ M.fullObj k (m := addTwo m i) P.right_le' s,
        IsTopMove (2 * (M.point i).1) f := fun t s h => by
    obtain ⟨⟨f, hf⟩, -⟩ := mL t s (eq_sub_of_add_eq h.symm)
    exact hf.exists_of_target (eL s) _
  have downL : ∀ t s : Fin r → ℤ, t = s + Pi.single i 1 →
      ∃ f : M.fullObj k (m := addTwo m i) P.right_le' t ⟶ M.pairObj k hi hj s,
        IsTopMove (2 * (M.point i).1) f := fun t s h => by
    obtain ⟨-, f, hf⟩ := mL t s (eq_sub_of_add_eq h.symm)
    exact hf.exists_of_source (eL t) _
  have upR : ∀ t s : Fin r → ℤ, t = s + Pi.single j 1 →
      ∃ f : M.pairObj k hi hj t ⟶ M.fullObj k (m := addTwo m j) P.left_le' s,
        IsTopMove (2 * (M.point j).1) f := fun t s h => by
    obtain ⟨⟨f, hf⟩, -⟩ := mR t s (eq_sub_of_add_eq h.symm)
    exact hf.exists_of_target (eR s) _
  have downR : ∀ t s : Fin r → ℤ, t = s + Pi.single j 1 →
      ∃ f : M.fullObj k (m := addTwo m j) P.left_le' t ⟶ M.pairObj k hi hj s,
        IsTopMove (2 * (M.point j).1) f := fun t s h => by
    obtain ⟨-, f, hf⟩ := mR t s (eq_sub_of_add_eq h.symm)
    exact hf.exists_of_source (eR t) _
  choose U hU using upL
  choose D hD using downL
  choose U' hU' using upR
  choose D' hD' using downR
  exact ⟨⟨F, G, hF, hG, ⟨fun h => U _ _ h, fun h => D _ _ h⟩,
    ⟨fun h => U' _ _ h, fun h => D' _ _ h⟩,
    fun h => ⟨hU _ _ h, hD _ _ h⟩, fun h => ⟨hU' _ _ h, hD' _ _ h⟩⟩⟩

end TangleMarking

end FoamCat

end
