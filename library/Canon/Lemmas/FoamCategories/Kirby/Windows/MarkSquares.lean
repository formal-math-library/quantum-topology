/-
Composites of the moves at the marks between turns.
-/
import Canon.Lemmas.FoamCategories.Kirby.Planar.TurnbackArcs
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.SoloFamily
import Canon.Lemmas.FoamCategories.Kirby.Windows.MarkTower

/-!
# Saddles at the marks

A turn alone that has gone all the way round is a cap and a cup at the mark of the cable with two
parallels more, so the move to the parallels and back gives the dots at the places of the two
ends, and the other round the dots at the two parallels.  The squares of two turns at their marks
commute, and so do the two ways from a turn to the turn at a neighbouring place.

## Main results

* `FoamCat.TangleMarking.IsMarkTower.isPointDot_arc`: the two ends of an arc at a mark carry one
  dot.
* `FoamCat.TangleMarking.SoloMoves.up_down`, `FoamCat.TangleMarking.SoloMoves.down_up`: the two
  round trips of a turn alone.
* `FoamCat.TangleMarking.markSquare_down`, `FoamCat.TangleMarking.markSquare_up`,
  `FoamCat.TangleMarking.markSquare_mixed`, `FoamCat.TangleMarking.markSquare_mixed_swap`: the
  squares of two turns.
* `FoamCat.TangleMarking.zigzag_through`, `FoamCat.TangleMarking.zigzag_back_cap`,
  `FoamCat.TangleMarking.zigzag_back_cup`: one end of a turn to the next place.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open TemperleyLiebB (Diagram)
open PlanarPiece (cap cup)

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T}
  {m : Fin r → ℕ} {i : Fin r} {a b : ℕ}

/-- The marked strand among the strands of its level. -/
theorem markedStrand_eq {d : Bool}
    (hd : (levelWord u T.layers (M.point i).1)[(M.point i).2]? = some (some i, d)) (m : Fin r → ℕ)
    (a : ℕ) : M.markedStrand m i a = ((markStrands T m (M.point i).1).take (M.point i).2).sum +
      if d then a else m i - 1 - a := by
  simp [markedStrand, hd, List.map_take]

/-- Straight words at a level make the straight word. -/
theorem IsMarkTower.sideWord_straight_level {S : List TowerStage} {j : ℕ}
    {W : ℕ × ℕ → List PlanarPiece} {τ : Fin r → ℤ} (h : M.IsMarkTower m j S W τ)
    (hW : ∀ P, W (j, P) = []) :
    sideWord (levelPieces (levelWord u T.layers j) (markStrands T m j) (markStrands T m j) W j) =
      [] := by
  have hl := h.isLevel
  have e : levelPieces (levelWord u T.layers j) (markStrands T m j) (markStrands T m j) W j =
      (markStrands T m j).map fun c => (c, ([] : List PlanarPiece)) := by
    refine List.ext_getElem? fun Q => ?_
    simp only [getElem?_levelPieces, List.getElem?_map]
    rcases (levelWord u T.layers j)[Q]? with _ | ⟨c, _ | _⟩ <;>
      simp [hW Q, pointPiece, turnWord]
  rw [e, sideWord_straight]

/-- **The word of one turnback at a mark**: a cap at the parallels of its first place if the
component goes up there, of its last if it goes down, and the cup at those of the other. -/
theorem IsMarkTower.sideWord_turnback {S : List TowerStage} {W : ℕ × ℕ → List PlanarPiece}
    {τ : Fin r → ℤ} (h : M.IsMarkTower m (M.point i).1 S W τ) {d : Bool}
    (hd : (levelWord u T.layers (M.point i).1)[(M.point i).2]? = some (some i, d))
    (hW : W (M.point i) = [cap a, cup b]) (hoff : ∀ Q, Q ≠ M.point i → W Q = []) :
    ∃ p p', sideWord (levelPieces (levelWord u T.layers (M.point i).1)
        (markStrands T m (M.point i).1) (markStrands T m (M.point i).1) W (M.point i).1) =
          [cap p, cup p'] ∧
      p + 2 ≤ (markStrands T m (M.point i).1).sum ∧ p' + 2 ≤ (markStrands T m (M.point i).1).sum ∧
      a + 2 ≤ m i ∧ b + 2 ≤ m i ∧
      (d = true → p = M.markedStrand m i a ∧ p + 1 = M.markedStrand m i (a + 1) ∧
        p' = M.markedStrand m i b ∧ p' + 1 = M.markedStrand m i (b + 1)) ∧
      (d = false → p = M.markedStrand m i (b + 1) ∧ p + 1 = M.markedStrand m i b ∧
        p' = M.markedStrand m i (a + 1) ∧ p' + 1 = M.markedStrand m i a) := by
  have hP := (List.getElem?_eq_some_iff.1 hd).1
  obtain ⟨x, N, p, p', hx, hN, -, h₁, h₂, ha, hb, e₁, e₂, e, hsum⟩ :=
    h.isLevel.exists_turnback hP (by simpa using hW)
      (fun Q hQ => hoff _ fun e => hQ (congrArg Prod.snd e))
  obtain rfl := Option.some_injective _ (hd.symm.trans hx)
  obtain rfl : m i = N := by
    simpa [hd, cableBase] using hN
  refine ⟨_, _, e, by omega, by omega, ha, hb, ?_, ?_⟩
  · rintro rfl
    obtain ⟨rfl, rfl⟩ := e₁ rfl
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [markedStrand_eq hd, if_true] <;> omega
  · rintro rfl
    obtain ⟨rfl, rfl⟩ := e₂ rfl
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [markedStrand_eq hd, Bool.false_eq_true, if_false] <;>
      omega

variable (M) in
/-- A turn all the way round beside one without segments. -/
theorem exists_isMarkTower_single {α β : Turn r} (hα : M.IsTurnOn m α) (hβ : M.IsTurnOn m β)
    (hi : α.comp = i) (hp : α.reach = (M.path α.comp).length) (hr : β.reach = 0)
    (τ : Fin r → ℤ) :
    M.IsMarkTower (addTwo m i) (M.point i).1 (M.turnTower α β m τ) (M.turnWords α β) τ ∧
      M.turnWords α β (M.point i) = [cap α.capAt, cup α.cupAt] ∧
      ∀ Q, Q ≠ M.point i → M.turnWords α β Q = [] := by
  subst hi
  have hL := M.one_lt_length_path α.comp
  refine ⟨M.isMarkTower_turns hα hβ (Or.inr ⟨hp, rfl⟩) (Or.inl hr) (fun c => ?_)
    (M.exists_point_strand α.comp).1 τ, ?_, fun Q hQ => ?_⟩
  · rcases eq_or_ne α.comp c with rfl | hc
    · simp [addTwo, hr, show 1 ≤ α.reach by omega]
    · simp [addTwo, hr, hc, Function.update_of_ne (Ne.symm hc)]
  · rw [← M.pathPoint_zero]
    simp [turnWords, turnCap, turnCup, hp, hr, pathPoint_length,
      show 1 ≤ (M.path α.comp).length by omega]
  · rw [← M.pathPoint_zero] at hQ
    simp [turnWords, turnCap, turnCup, hp, hr, pathPoint_length, hQ]

variable {k : Type} [CommRing k]

/-- **The two ends of an arc at a mark carry one dot.** -/
theorem IsMarkTower.isPointDot_arc {S S' : List TowerStage} {W : ℕ × ℕ → List PlanarPiece}
    {τ : Fin r → ℤ} (h : M.IsMarkTower m (M.point i).1 S W τ) {d : Bool}
    (hd : (levelWord u T.layers (M.point i).1)[(M.point i).2]? = some (some i, d))
    (hW : W (M.point i) = [cap a, cup b]) (hoff : ∀ Q, Q ≠ M.point i → W Q = []) {c : ℕ}
    {hS : towerAfter u.length S = c} {hS' : towerAfter u.length S' = c}
    (f : towerArrow k u.length S hS ⟶ towerArrow k u.length S' hS') :
    (IsPointDot (2 * (M.point i).1) (Sum.inl (M.markedStrand m i (bif d then a else b))) f ↔
      IsPointDot (2 * (M.point i).1)
        (Sum.inl (M.markedStrand m i ((bif d then a else b) + 1))) f) ∧
    (IsPointDot (2 * (M.point i).1) (Sum.inr (M.markedStrand m i (bif d then b else a))) f ↔
      IsPointDot (2 * (M.point i).1)
        (Sum.inr (M.markedStrand m i ((bif d then b else a) + 1))) f) := by
  obtain ⟨pre, post, bal, hl, hm, eS, -, -⟩ :=
    h.exists_stages h h (fun _ _ => rfl) (fun _ _ => rfl)
  obtain ⟨p, p', e, hp, hp', -, -, u₁, u₂⟩ := h.sideWord_turnback hd hW hoff
  rw [e] at eS
  generalize (markStrands T m (M.point i).1).sum = N at hm hp hp'
  have hfit : Fits N [cap p, cup p'] ∧ wordAfter N [cap p, cup p'] = N := by
    simp [Fits, PlanarPiece.place, PlanarPiece.ins, PlanarPiece.after, wordAfter]
    omega
  have low := dotSlides_turn_below (k := k) [] (post := [cup p']) hfit.1
    (show p < N by omega) (show p + 1 < N by omega) rfl rfl
  obtain ⟨hx, hy, high⟩ := dotSlides_turn_above (k := k) (n := N) [cap p] (post := [])
    (i := p') hfit.1 rfl rfl
  have lo : ∀ {g : towerArrow k u.length S hS ⟶ towerArrow k u.length S' hS'},
      IsPointDot (2 * (M.point i).1) (Sum.inl p) g ↔
        IsPointDot (2 * (M.point i).1) (Sum.inl (p + 1)) g :=
    ⟨IsPointDot.congr (hw := rfl) eS hm hl (isPointAt_below _) (isPointAt_below _) low,
      IsPointDot.congr (hw := rfl) eS hm hl (isPointAt_below _) (isPointAt_below _)
        (low.symm (one_mul 1))⟩
  have hi : ∀ {g : towerArrow k u.length S hS ⟶ towerArrow k u.length S' hS'},
      IsPointDot (2 * (M.point i).1) (Sum.inr p') g ↔
        IsPointDot (2 * (M.point i).1) (Sum.inr (p' + 1)) g :=
    ⟨IsPointDot.congr (hw := rfl) eS hm hl (isPointAt_above hx) (isPointAt_above hy) high,
      IsPointDot.congr (hw := rfl) eS hm hl (isPointAt_above hy) (isPointAt_above hx)
        (high.symm (one_mul 1))⟩
  cases d
  · obtain ⟨v₁, v₂, v₃, v₄⟩ := u₂ rfl
    simp only [cond_false, ← v₁, ← v₂, ← v₃, ← v₄]
    exact ⟨lo.symm, hi.symm⟩
  · obtain ⟨v₁, v₂, v₃, v₄⟩ := u₁ rfl
    simp only [cond_true, ← v₁, ← v₂, ← v₃, ← v₄]
    exact ⟨lo, hi⟩

/-- A dot at a point of the level exists. -/
theorem IsMarkTower.exists_dot {S S' : List TowerStage} {j : ℕ}
    {W : ℕ × ℕ → List PlanarPiece} {τ τ' : Fin r → ℤ} (h : M.IsMarkTower m j S W τ)
    (h' : M.IsMarkTower m j S' W τ')
    (e : ∀ l, M.levelShift (fun c => -τ' c) l =
      M.levelShift (fun c => -τ c) l + if l = j then 2 else 0)
    {c : ℕ} {hS : towerAfter u.length S = c} {hS' : towerAfter u.length S' = c}
    (x : Fin (markStrands T m j).sum ⊕ Fin (markStrands T m j).sum) :
    ∃ f : towerArrow k u.length S hS ⟶ towerArrow k u.length S' hS',
      IsPointDot (2 * j) (Sum.map Fin.val Fin.val x) f := by
  obtain ⟨pre, post, bal, hl, hm, eS, eS', -⟩ :=
    h.exists_stages h' h' (fun l hl => by simp [e, hl]) (fun l hl => by simp [e, hl])
  rw [e, if_pos rfl, ← add_assoc] at eS'
  have hw := h.isPlanarWord.after
  have hc : towerAfter (markStrands T m j).sum post = c := by
    have h₀ := hS
    rw [eS, towerAfter_append, hm, towerAfter_append] at h₀
    simpa [towerAfter, hw] using h₀
  obtain ⟨f, hf⟩ := exists_isPointDot (k := k) (hS := hS) (hS' := hS') hw hm hc eS eS'
    (boundaryEquiv _ _ x) (P := Sum.map Fin.val Fin.val x) (by simp [IsPointAt])
  exact ⟨f, hl ▸ hf⟩

variable (M) in
/-- One less in a component is one more at the level of its mark. -/
theorem levelShift_step {τ τ' : Fin r → ℤ} (e : τ' = τ - Pi.single i 1) (l : ℕ) :
    M.levelShift (fun c => -τ' c) l =
      M.levelShift (fun c => -τ c) l + if l = (M.point i).1 then 1 else 0 := by
  subst e
  rw [M.levelShift_sub_single]
  simp [eq_comm]

variable (M) in
/-- Two less in a component is two more at the level of its mark. -/
theorem levelShift_step_step {τ τ₁ τ₂ : Fin r → ℤ} (e : τ₁ = τ - Pi.single i 1)
    (e' : τ₂ = τ₁ - Pi.single i 1) (l : ℕ) :
    M.levelShift (fun c => -τ₂ c) l =
      M.levelShift (fun c => -τ c) l + if l = (M.point i).1 then 2 else 0 := by
  rw [M.levelShift_step e', M.levelShift_step e]
  split_ifs <;> ring

/-! ### A turn alone -/

namespace SoloMoves

variable {k : Type} [Field k] {ha : a ≤ m i} (S : M.SoloMoves k m i a ha)

theorem isMarkTower_fullObj (M : TangleMarking T) (ha : a ≤ m i) (τ : Fin r → ℤ) :
    M.IsMarkTower (addTwo m i) (M.point i).1
      (M.turnTower (M.soloPairs m i a a (M.lastStep i)).1 (M.soloPairs m i a a (M.lastStep i)).2
        m τ)
      (M.turnWords (M.soloPairs m i a a (M.lastStep i)).1
        (M.soloPairs m i a a (M.lastStep i)).2) τ ∧
      M.turnWords (M.soloPairs m i a a (M.lastStep i)).1 (M.soloPairs m i a a (M.lastStep i)).2
        (M.point i) = [cap a, cup a] ∧
      ∀ Q, Q ≠ M.point i → M.turnWords (M.soloPairs m i a a (M.lastStep i)).1
        (M.soloPairs m i a a (M.lastStep i)).2 Q = [] :=
  M.exists_isMarkTower_single (M.isTurnOn_soloPairs ha ha _).1 (M.isTurnOn_soloPairs ha ha _).2 rfl
    (by simp [leftPairs, runTurn, M.lastStep_eq i]) rfl τ

include S in
/-- **From the turn to the parallels and back**: the dots below and above the mark at the new
parallel. -/
theorem up_down {τ τ' : Fin r → ℤ} (e : τ' + Pi.single i 1 = τ - Pi.single i 1) :
    ∃ Db Dt : M.fullObj k ha τ ⟶ M.fullObj k ha τ',
      IsPointDot (2 * (M.point i).1) (Sum.inl (M.markedStrand (addTwo m i) i a)) Db ∧
      IsPointDot (2 * (M.point i).1) (Sum.inr (M.markedStrand (addTwo m i) i a)) Dt ∧
      S.up τ ≫ eqToHom (by rw [e]) ≫ S.down τ' = Db + Dt := by
  obtain ⟨h₀, hW, hoff⟩ := isMarkTower_fullObj M ha τ
  obtain ⟨h₂, -, -⟩ := isMarkTower_fullObj M ha τ'
  obtain ⟨-, d, hd⟩ := M.exists_point_strand i
  have h₁ := M.isMarkTower_colour (addTwo m i) (τ - Pi.single i 1) h₀.le_length
  have e₂ := M.levelShift_step_step (τ := τ) rfl
    (show τ' = τ - Pi.single i 1 - Pi.single i 1 by rw [← e, add_sub_cancel_right])
  have hp₀ := M.isTurnOn_soloPairs ha ha (M.lastStep i)
  obtain ⟨p, p', ew, hp, hp', hai, -, u₁, u₂⟩ := h₀.sideWord_turnback hd hW hoff
  obtain ⟨Db, hDb⟩ := h₀.exists_dot (k := k) h₂ e₂ (Sum.inl ⟨p, by omega⟩)
    (hS := M.towerAfter_turnTower hp₀.1 hp₀.2 τ) (hS' := M.towerAfter_turnTower hp₀.1 hp₀.2 τ')
  obtain ⟨Dt, hDt⟩ := h₀.exists_dot (k := k) h₂ e₂ (Sum.inr ⟨p, by omega⟩)
    (hS := M.towerAfter_turnTower hp₀.1 hp₀.2 τ) (hS' := M.towerAfter_turnTower hp₀.1 hp₀.2 τ')
  simp only [Sum.map_inl, Sum.map_inr] at hDb hDt
  obtain ⟨kb, kt⟩ := And.intro ((h₀.isPointDot_arc hd hW hoff Db).1)
    ((h₀.isPointDot_arc hd hW hoff Dt).2)
  refine ⟨Db, Dt, ?_, ?_, ?_⟩
  · cases d
    · rw [(u₂ rfl).1] at hDb
      simpa using kb.2 hDb
    · rwa [(u₁ rfl).1] at hDb
  · cases d
    · rw [(u₂ rfl).1] at hDt
      simpa using kt.2 hDt
    · rwa [(u₁ rfl).1] at hDt
  have key : ∀ (σ : Fin r → ℤ) (g : M.colourArrow k σ (addTwo m i) ⟶ M.fullObj k ha τ')
      (eσ : τ - Pi.single i 1 = σ), IsTopMove (2 * (M.point i).1) g →
      S.up τ ≫ eqToHom (by rw [eσ]) ≫ g = Db + Dt := by
    intro σ g eσ hg
    subst eσ
    rw [eqToHom_refl, Category.id_comp]
    refine h₀.comp_back h₁ h₂ (S.isTopMove_up τ) hg (M.levelShift_step rfl) e₂
      (x := Sum.inl ⟨p, by omega⟩) hDb hDt (fun D D' hD hD' => ?_) rfl
    rw [ew] at hD
    rw [h₁.sideWord_straight_level fun _ => rfl] at hD'
    obtain rfl := (hD'.unique (HasSmoothing.nil _)).1
    rw [(hD.arcs_cap_cup hp hp').1]
    exact ⟨Sum.inr_ne_inl, rfl⟩
  exact key _ _ e.symm (S.isTopMove_down τ')

include S in
/-- **From the parallels to the turn and back**: the dots at the two parallels. -/
theorem down_up (τ : Fin r → ℤ) (ha₁ : a + 1 < addTwo m i i)
    (hd : IsDotStep i (τ + Pi.single i 1) (τ - Pi.single i 1)) :
    S.down τ ≫ S.up τ =
      (M.soloFamily k).dot (addTwo m i) (Nat.lt_of_succ_lt ha₁) hd +
        (M.soloFamily k).dot (addTwo m i) ha₁ hd := by
  obtain ⟨h₁, hW, hoff⟩ := isMarkTower_fullObj M ha τ
  obtain ⟨-, d, hdir⟩ := M.exists_point_strand i
  have h₀ := M.isMarkTower_colour (addTwo m i) (τ + Pi.single i 1) h₁.le_length
  have h₂ := M.isMarkTower_colour (addTwo m i) (τ - Pi.single i 1) h₁.le_length
  have e₁ : τ = τ + Pi.single i 1 - Pi.single i 1 := (add_sub_cancel_right _ _).symm
  obtain ⟨p, p', ew, hp, hp', -, -, u₁, u₂⟩ := h₁.sideWord_turnback hdir hW hoff
  have hA := M.isPointDot_soloFamily_dot k (Nat.lt_of_succ_lt ha₁) hd
  have hB := M.isPointDot_soloFamily_dot k ha₁ hd
  have back : ∀ {P P' : ℕ ⊕ ℕ} {d₁ d₂}, IsPointDot (2 * (M.point i).1) P d₁ →
      IsPointDot (2 * (M.point i).1) P' d₂ → Sum.inl p = P → Sum.inl (p + 1) = P' →
      S.down τ ≫ S.up τ = d₁ + d₂ := by
    intro P P' d₁ d₂ k₁ k₂ eP eP'
    refine h₀.comp_back h₁ h₂ (S.isTopMove_down τ) (S.isTopMove_up τ) (M.levelShift_step e₁)
      (M.levelShift_step_step e₁ rfl) (x := Sum.inl ⟨p, by omega⟩) k₁ k₂ (fun D D' hD hD' => ?_)
      (by simpa using eP)
    rw [ew] at hD'
    rw [h₀.sideWord_straight_level fun _ => rfl] at hD
    obtain rfl := (hD.unique (HasSmoothing.nil _)).1
    rw [(hD'.arcs_cap_cup hp hp').1]
    exact ⟨Sum.inl_ne_inr, by simpa using eP'⟩
  cases d
  · obtain ⟨v₁, v₂, -, -⟩ := u₂ rfl
    exact (back hB hA (by rw [v₁]) (by rw [v₂])).trans (add_comm _ _)
  · obtain ⟨v₁, v₂, -, -⟩ := u₁ rfl
    exact back hA hB (by rw [v₁]) (by rw [v₂])

end SoloMoves

/-! ### Two moves at one level -/

/-- **Squares of moves at one level** commute if the outer diagrams differ. -/
theorem IsMarkTower.square [Nontrivial k] {m : Fin r → ℕ} {j c : ℕ}
    {S₀ S₁ S₁' S₂ : List TowerStage} {W₀ W₁ W₁' W₂ : ℕ × ℕ → List PlanarPiece}
    {τ₀ τ₁ τ₁' τ₂ : Fin r → ℤ} (h₀ : M.IsMarkTower m j S₀ W₀ τ₀)
    (h₁ : M.IsMarkTower m j S₁ W₁ τ₁) (h₁' : M.IsMarkTower m j S₁' W₁' τ₁')
    (h₂ : M.IsMarkTower m j S₂ W₂ τ₂) {x y : Fin r} (hx : (M.point x).1 = j)
    (hy : (M.point y).1 = j) (e₁ : τ₁ = τ₀ - Pi.single x 1) (e₂ : τ₂ = τ₁ - Pi.single y 1)
    {z : Fin r} (hz : (M.point z).1 = j) (e₁' : τ₁' = τ₀ - Pi.single z 1)
    (hne : ∀ D D' : Diagram (markStrands T m j).sum (markStrands T m j).sum,
      HasSmoothing k _ (sideWord (levelPieces (levelWord u T.layers j) (markStrands T m j)
        (markStrands T m j) W₀ j)) D 0 →
      HasSmoothing k _ (sideWord (levelPieces (levelWord u T.layers j) (markStrands T m j)
        (markStrands T m j) W₂ j)) D' 0 → D ≠ D')
    {hS₀ : towerAfter u.length S₀ = c} {hS₁ : towerAfter u.length S₁ = c}
    {hS₁' : towerAfter u.length S₁' = c} {hS₂ : towerAfter u.length S₂ = c}
    {f : towerArrow k u.length S₀ hS₀ ⟶ towerArrow k u.length S₁ hS₁}
    {g : towerArrow k u.length S₁ hS₁ ⟶ towerArrow k u.length S₂ hS₂}
    {f' : towerArrow k u.length S₀ hS₀ ⟶ towerArrow k u.length S₁' hS₁'}
    {g' : towerArrow k u.length S₁' hS₁' ⟶ towerArrow k u.length S₂ hS₂}
    (hf : IsTopMove (2 * j) f) (hg : IsTopMove (2 * j) g) (hf' : IsTopMove (2 * j) f')
    (hg' : IsTopMove (2 * j) g') : f ≫ g = f' ≫ g' := by
  have shift : ∀ l, M.levelShift (fun c => -τ₂ c) l =
      M.levelShift (fun c => -τ₀ c) l + if l = j then 2 else 0 := fun l => by
    rw [M.levelShift_step e₂, M.levelShift_step e₁, hx, hy]
    split_ifs <;> ring
  have off : ∀ {τ : Fin r → ℤ} {x : Fin r}, (M.point x).1 = j → τ = τ₀ - Pi.single x 1 →
      ∀ l, l ≠ j → M.levelShift (fun c => -τ₀ c) l = M.levelShift (fun c => -τ c) l :=
    fun hx e l hl => by rw [M.levelShift_step e, hx, if_neg hl, add_zero]
  have off₂ : ∀ l, l ≠ j →
      M.levelShift (fun c => -τ₀ c) l = M.levelShift (fun c => -τ₂ c) l :=
    fun l hl => by rw [shift, if_neg hl, add_zero]
  have hq : M.levelShift (fun c => -τ₂ c) j ≤ M.levelShift (fun c => -τ₀ c) j + 2 := by
    rw [shift, if_pos rfl]
  exact (h₀.isTopMove_comp h₁ h₂ hf hg (off hx e₁) off₂ hq hne).eq
    (h₀.isTopMove_comp h₁' h₂ hf' hg' (off hz e₁') off₂ hq hne)

/-- A level with a word that starts with a cap and ends with a cup is not straight. -/
theorem IsMarkTower.ne_straight [Nontrivial k] {m : Fin r → ℕ} {j : ℕ} {S S' : List TowerStage}
    {W W' : ℕ × ℕ → List PlanarPiece} {τ τ' : Fin r → ℤ} (h : M.IsMarkTower m j S W τ)
    (h' : M.IsMarkTower m j S' W' τ') {Q : ℕ × ℕ} (hQ : Q.1 = j)
    (hQl : Q.2 < (levelWord u T.layers j).length)
    (hW : ∃ x y w, W Q = cap x :: (w ++ [cup y])) (hW' : ∀ P, W' (j, P) = [])
    {D D' : Diagram (markStrands T m j).sum (markStrands T m j).sum}
    (hs : HasSmoothing k _ (sideWord (levelPieces (levelWord u T.layers j) (markStrands T m j)
      (markStrands T m j) W j)) D 0)
    (hs' : HasSmoothing k _ (sideWord (levelPieces (levelWord u T.layers j) (markStrands T m j)
      (markStrands T m j) W' j)) D' 0) : D ≠ D' := by
  obtain ⟨j', P⟩ := Q
  obtain rfl : j' = j := hQ
  rw [h'.sideWord_straight_level hW'] at hs'
  obtain rfl := (hs'.unique (HasSmoothing.nil _)).1
  have hl := h.isLevel
  obtain ⟨p, A, B, -, -, -, e, hw⟩ := hl.getElem hQl
  obtain ⟨x, y, w, ew⟩ := hW
  obtain ⟨i', rest, epiece⟩ : ∃ i' rest, pointPiece p.2 A B (W (j', P)) = (A, cap i' :: rest) := by
    rcases hp : p.2 with _ | _
    · exact ⟨wordAfter (B - 2) w - y, turnWord (B - 2) w ++ [cup (B - 2 - x)], by
        simp [pointPiece, ew, turnWord, turnWord_append, turnPiece, PlanarPiece.after]⟩
    · exact ⟨x, w ++ [cup y], by simp [pointPiece, ew]⟩
  rw [epiece] at e
  obtain ⟨T₁, T₃, e', -⟩ := exists_cut_getElem? e
  have side := hl.spec.1
  rw [e'] at side hs
  obtain ⟨s₁, s₂⟩ := IsSide.append_iff.1 side
  refine HasSmoothing.ne_id_of_sideWord s₁ (s₂ _ List.mem_cons_self)
    (fun z hz => s₂ z (List.mem_cons_of_mem _ hz)) ?_ hs
  rw [← e', hl.spec.2.1]

/-- The arcs of a cap and a cup are at their places alone. -/
theorem _root_.FoamCat.HasSmoothing.arc_unique [Nontrivial k] {N p p' q : ℕ} (hp : p + 2 ≤ N)
    (hp' : p' + 2 ≤ N) {D : Diagram N N}
    (hs : HasSmoothing k N [PlanarPiece.cap p, PlanarPiece.cup p'] D 0) (hq : q + 1 < N) :
    (D.1 (Sum.inl ⟨q, by omega⟩) = Sum.inl ⟨q + 1, hq⟩ → q = p) ∧
      (D.1 (Sum.inr ⟨q, by omega⟩) = Sum.inr ⟨q + 1, hq⟩ → q = p') := by
  obtain ⟨c, rfl⟩ : ∃ c, N = c + 2 := ⟨N - 2, by omega⟩
  obtain rfl := (hs.unique (hasSmoothing_cap_cup (by omega) (by omega))).1
  obtain ⟨a₁, a₂, a₃⟩ := capAt_comp_cupAt_apply (show p ≤ c by omega) (show p' ≤ c by omega)
  set D := (Diagram.capAt p (show p ≤ c by omega)).comp (Diagram.cupAt p' (show p' ≤ c by omega))
  have back : ∀ {x y}, D.1 x = y → D.1 y = x := fun h => h ▸ D.isPairing.1 _
  constructor <;> intro h <;> by_contra hne
  · by_cases e : q = p + 1
    · subst e
      have := h.symm.trans (back a₁)
      simp [Fin.ext_iff] at this
      omega
    · obtain ⟨z, hz⟩ :=
        TemperleyLiebB.exists_skipTwo_eq (n := c) (by omega) (k := ⟨q, by omega⟩) hne e
      exact Sum.inr_ne_inl ((hz ▸ a₃ z).symm.trans h)
  · by_cases e : q = p' + 1
    · subst e
      have := h.symm.trans (back a₂)
      simp [Fin.ext_iff] at this
      omega
    · obtain ⟨z, hz⟩ :=
        TemperleyLiebB.exists_skipTwo_eq (n := c) (by omega) (k := ⟨q, by omega⟩) hne e
      exact Sum.inl_ne_inr ((back (hz ▸ a₃ z)).symm.trans h)

/-! ### Two turns -/

section TwoTurns

variable {j : Fin r} {α β : Turn r} (hα : M.IsTurnOn m α) (hβ : M.IsTurnOn m β)
  (hi : α.comp = i) (hj : β.comp = j) (hp : α.reach = (M.path α.comp).length)
  (hq : β.reach = (M.path β.comp).length)

include hα hβ hi hj hp hq

/-- The towers at the four corners, if the two marks share their level. -/
theorem isMarkTower_corners (hl : (M.point j).1 = (M.point i).1) (τ : Fin r → ℤ) :
    (M.IsMarkTower (addTwo (addTwo m i) j) (M.point i).1 (M.turnTower α β m τ)
        (M.turnWords α β) τ ∧
      ∃ x y w, M.turnWords α β (M.point i) = cap x :: (w ++ [cup y])) ∧
    (M.IsMarkTower (addTwo (addTwo m i) j) (M.point i).1
        (M.turnTower α { β with reach := 0 } (addTwo m j) τ)
        (M.turnWords α { β with reach := 0 }) τ ∧
      M.turnWords α { β with reach := 0 } (M.point i) = [cap α.capAt, cup α.cupAt] ∧
      ∀ Q, Q ≠ M.point i → M.turnWords α { β with reach := 0 } Q = []) ∧
    (M.IsMarkTower (addTwo (addTwo m i) j) (M.point i).1
        (M.turnTower { α with reach := 0 } (β.shifted (if i = j then 2 else 0)) (addTwo m i) τ)
        (M.turnWords { α with reach := 0 } (β.shifted (if i = j then 2 else 0))) τ ∧
      M.turnWords { α with reach := 0 } (β.shifted (if i = j then 2 else 0)) (M.point j) =
        [cap (β.capAt + if i = j then 2 else 0), cup (β.cupAt + if i = j then 2 else 0)] ∧
      ∀ Q, Q ≠ M.point j →
        M.turnWords { α with reach := 0 } (β.shifted (if i = j then 2 else 0)) Q = []) := by
  subst hi hj
  have hLi := M.one_lt_length_path α.comp
  have hLj := M.one_lt_length_path β.comp
  have hle := (M.exists_point_strand α.comp).1
  have comm : addTwo (addTwo m β.comp) α.comp = addTwo (addTwo m α.comp) β.comp := by
    rcases eq_or_ne α.comp β.comp with e | e
    · rw [e]
    · funext c
      simp only [addTwo, Function.update_apply]
      split_ifs <;> simp_all
  refine ⟨⟨M.isMarkTower_turns hα hβ (Or.inr ⟨hp, rfl⟩) (Or.inr ⟨hq, hl⟩) (fun c => ?_) hle τ,
    ?_⟩, ?_, ?_⟩
  · simp only [addTwo, Function.update_apply, show 1 ≤ α.reach by omega,
      show 1 ≤ β.reach by omega, and_true]
    grind
  · rw [← M.pathPoint_zero, M.turnWords_mark α β hα.reach_le hβ.reach_le]
    by_cases e : α.comp = β.comp
    · refine ⟨β.capAt + 2, β.cupAt + 2, [cap α.capAt, cup α.cupAt], ?_⟩
      simp [← e, hp, show β.reach = (M.path α.comp).length by rw [hq, e],
        show 1 ≤ (M.path α.comp).length by omega]
    · refine ⟨α.capAt, α.cupAt, [], ?_⟩
      simp [Ne.symm e, hp, show 1 ≤ (M.path α.comp).length by omega]
  · obtain ⟨h, hW, hoff⟩ := M.exists_isMarkTower_single (β := { β with reach := 0 })
      (hα.beside M β.comp) (hβ.withoutReach M rfl) rfl hp rfl τ
    exact ⟨comm ▸ h, hW, hoff⟩
  · have hW := M.turnWords_swap { α with reach := 0 }
      (β.shifted (if α.comp = β.comp then 2 else 0)) (α := { α with reach := 0 }) rfl rfl
    obtain ⟨h, e, hoff⟩ := M.exists_isMarkTower_single
      (α := β.shifted (if α.comp = β.comp then 2 else 0)) (β := { α with reach := 0 })
      (hβ.shifted M α.comp) (hα.withoutReach M rfl) rfl hq rfl τ
    rw [hl] at h
    rw [hW, M.turnTower_swap (m := addTwo m α.comp) (α := { α with reach := 0 })
      (γ := { α with reach := 0 }) rfl rfl τ]
    exact ⟨h, e, hoff⟩

/-- The two turns alone have other diagrams. -/
theorem corners_ne [Nontrivial k] (hord : i = j → α.capAt ≤ β.capAt)
    (hl : (M.point j).1 = (M.point i).1)
    {D D' : Diagram (markStrands T (addTwo (addTwo m i) j) (M.point i).1).sum
      (markStrands T (addTwo (addTwo m i) j) (M.point i).1).sum}
    (hD : HasSmoothing k _ (sideWord (levelPieces (levelWord u T.layers (M.point i).1)
      (markStrands T (addTwo (addTwo m i) j) (M.point i).1)
      (markStrands T (addTwo (addTwo m i) j) (M.point i).1)
      (M.turnWords α { β with reach := 0 }) (M.point i).1)) D 0)
    (hD' : HasSmoothing k _ (sideWord (levelPieces (levelWord u T.layers (M.point i).1)
      (markStrands T (addTwo (addTwo m i) j) (M.point i).1)
      (markStrands T (addTwo (addTwo m i) j) (M.point i).1)
      (M.turnWords { α with reach := 0 } (β.shifted (if i = j then 2 else 0))) (M.point i).1))
      D' 0) : D ≠ D' := by
  obtain ⟨-, ⟨h₁, w₁, o₁⟩, h₂, w₂, o₂⟩ := isMarkTower_corners hα hβ hi hj hp hq hl 0
  obtain ⟨-, d, hd⟩ := M.exists_point_strand i
  obtain ⟨-, d', hd'⟩ := M.exists_point_strand j
  rw [hl] at hd'
  have ej : M.point j = ((M.point i).1, (M.point j).2) := Prod.ext hl rfl
  refine h₁.isLevel.diagram_ne_of_turnback h₂.isLevel (List.getElem?_eq_some_iff.1 hd).1
    (List.getElem?_eq_some_iff.1 hd').1 w₁ (by rw [← ej]; exact w₂)
    (fun Q hQ => o₁ _ fun e => hQ (congrArg Prod.snd e))
    (fun Q hQ => o₂ _ fun e => hQ (congrArg Prod.snd e)) ?_ hD hD'
  rcases eq_or_ne i j with e | e
  · refine Or.inr (Or.inl ?_)
    have := hord e
    simp only [if_pos e]
    omega
  · refine Or.inl fun h' => e ?_
    have hLi := M.one_lt_length_path i
    have hLj := M.one_lt_length_path j
    refine (M.pathPoint_inj i (x := 0) (y := 0) (by omega) (by omega) ?_).1
    rw [M.pathPoint_zero, M.pathPoint_zero]
    exact Prod.ext hl.symm h'

variable (hord : i = j → α.capAt ≤ β.capAt) {SK SL SR SV : List TowerStage}
  {τK τL τR τV : Fin r → ℤ} (eK : SK = M.turnTower α β m τK)
  (eL : SL = M.turnTower α { β with reach := 0 } (addTwo m j) τL)
  (eR : SR = M.turnTower { α with reach := 0 } (β.shifted (if i = j then 2 else 0))
    (addTwo m i) τR)
  (eV : SV = M.colourTower τV (addTwo (addTwo m i) j)) {c : ℕ}
  {hK : towerAfter u.length SK = c} {hL : towerAfter u.length SL = c}
  {hR : towerAfter u.length SR = c} {hV : towerAfter u.length SV = c}

include eK eL eR eV

/-- **Two turns all round become parallels in either order.** -/
theorem markSquare_down [Nontrivial k] (kL : τL = τK - Pi.single j 1)
    (kR : τR = τK - Pi.single i 1) (kV : τV = τK - Pi.single j 1 - Pi.single i 1)
    {f : towerArrow k u.length SK hK ⟶ towerArrow k u.length SL hL}
    {g : towerArrow k u.length SL hL ⟶ towerArrow k u.length SV hV}
    {f' : towerArrow k u.length SK hK ⟶ towerArrow k u.length SR hR}
    {g' : towerArrow k u.length SR hR ⟶ towerArrow k u.length SV hV}
    (hf : IsTopMove (2 * (M.point j).1) f) (hg : IsTopMove (2 * (M.point i).1) g)
    (hf' : IsTopMove (2 * (M.point i).1) f') (hg' : IsTopMove (2 * (M.point j).1) g') :
    f ≫ g = f' ≫ g' := by
  by_cases hl : (M.point j).1 = (M.point i).1
  swap
  · exact hf.comm hg hf' hg' (by omega)
  obtain ⟨⟨h₀, hw⟩, -, -⟩ := isMarkTower_corners hα hβ hi hj hp hq hl τK
  obtain ⟨-, ⟨h₁, -⟩, -⟩ := isMarkTower_corners hα hβ hi hj hp hq hl τL
  obtain ⟨-, -, h₁', -⟩ := isMarkTower_corners hα hβ hi hj hp hq hl τR
  have h₂ := M.isMarkTower_colour (addTwo (addTwo m i) j) τV (M.exists_point_strand i).1
  rw [← eK] at h₀
  rw [← eL] at h₁
  rw [← eR] at h₁'
  rw [← eV] at h₂
  obtain ⟨-, d, hd⟩ := M.exists_point_strand i
  rw [hl] at hf hg'
  exact h₀.square h₁ h₁' h₂ hl rfl kL (by rw [kV, kL]) rfl kR
    (fun D D' hD hD' => h₀.ne_straight h₂ rfl (List.getElem?_eq_some_iff.1 hd).1 hw
      (fun _ => rfl) hD hD') hf hg hf' hg'

/-- **Two pairs of parallels become turns in either order.** -/
theorem markSquare_up [Nontrivial k] (kL : τL = τV - Pi.single i 1)
    (kR : τR = τV - Pi.single j 1) (kK : τK = τV - Pi.single i 1 - Pi.single j 1)
    {f : towerArrow k u.length SV hV ⟶ towerArrow k u.length SL hL}
    {g : towerArrow k u.length SL hL ⟶ towerArrow k u.length SK hK}
    {f' : towerArrow k u.length SV hV ⟶ towerArrow k u.length SR hR}
    {g' : towerArrow k u.length SR hR ⟶ towerArrow k u.length SK hK}
    (hf : IsTopMove (2 * (M.point i).1) f) (hg : IsTopMove (2 * (M.point j).1) g)
    (hf' : IsTopMove (2 * (M.point j).1) f') (hg' : IsTopMove (2 * (M.point i).1) g') :
    f ≫ g = f' ≫ g' := by
  by_cases hl : (M.point j).1 = (M.point i).1
  swap
  · exact hf.comm hg hf' hg' (by omega)
  obtain ⟨⟨h₂, hw⟩, -, -⟩ := isMarkTower_corners hα hβ hi hj hp hq hl τK
  obtain ⟨-, ⟨h₁, -⟩, -⟩ := isMarkTower_corners hα hβ hi hj hp hq hl τL
  obtain ⟨-, -, h₁', -⟩ := isMarkTower_corners hα hβ hi hj hp hq hl τR
  have h₀ := M.isMarkTower_colour (addTwo (addTwo m i) j) τV (M.exists_point_strand i).1
  rw [← eK] at h₂
  rw [← eL] at h₁
  rw [← eR] at h₁'
  rw [← eV] at h₀
  obtain ⟨-, d, hd⟩ := M.exists_point_strand i
  rw [hl] at hg hf'
  exact h₀.square h₁ h₁' h₂ rfl hl kL (by rw [kK, kL]) hl kR
    (fun D D' hD hD' e => h₂.ne_straight h₀ rfl (List.getElem?_eq_some_iff.1 hd).1 hw
      (fun _ => rfl) hD' hD e.symm) hf hg hf' hg'

include hord

/-- **From the left turn to the right one**, through the parallels or through both. -/
theorem markSquare_mixed [Nontrivial k] (kV : τV = τL - Pi.single i 1)
    (kK : τK = τL - Pi.single j 1) (kR : τR = τL - Pi.single i 1 - Pi.single j 1)
    {f : towerArrow k u.length SL hL ⟶ towerArrow k u.length SV hV}
    {g : towerArrow k u.length SV hV ⟶ towerArrow k u.length SR hR}
    {f' : towerArrow k u.length SL hL ⟶ towerArrow k u.length SK hK}
    {g' : towerArrow k u.length SK hK ⟶ towerArrow k u.length SR hR}
    (hf : IsTopMove (2 * (M.point i).1) f) (hg : IsTopMove (2 * (M.point j).1) g)
    (hf' : IsTopMove (2 * (M.point j).1) f') (hg' : IsTopMove (2 * (M.point i).1) g') :
    f ≫ g = f' ≫ g' := by
  by_cases hl : (M.point j).1 = (M.point i).1
  swap
  · exact hf.comm hg hf' hg' (by omega)
  obtain ⟨⟨h₁', -⟩, -, -⟩ := isMarkTower_corners hα hβ hi hj hp hq hl τK
  obtain ⟨-, ⟨h₀, -⟩, -⟩ := isMarkTower_corners hα hβ hi hj hp hq hl τL
  obtain ⟨-, -, h₂, -⟩ := isMarkTower_corners hα hβ hi hj hp hq hl τR
  have h₁ := M.isMarkTower_colour (addTwo (addTwo m i) j) τV (M.exists_point_strand i).1
  rw [← eK] at h₁'
  rw [← eL] at h₀
  rw [← eR] at h₂
  rw [← eV] at h₁
  rw [hl] at hg hf'
  exact h₀.square h₁ h₁' h₂ rfl hl kV (by rw [kR, kV]) hl kK
    (fun D D' hD hD' => corners_ne hα hβ hi hj hp hq hord hl hD hD')
    hf hg hf' hg'

/-- **From the right turn to the left one**, through the parallels or through both. -/
theorem markSquare_mixed_swap [Nontrivial k] (kV : τV = τR - Pi.single j 1)
    (kK : τK = τR - Pi.single i 1) (kL : τL = τR - Pi.single j 1 - Pi.single i 1)
    {f : towerArrow k u.length SR hR ⟶ towerArrow k u.length SV hV}
    {g : towerArrow k u.length SV hV ⟶ towerArrow k u.length SL hL}
    {f' : towerArrow k u.length SR hR ⟶ towerArrow k u.length SK hK}
    {g' : towerArrow k u.length SK hK ⟶ towerArrow k u.length SL hL}
    (hf : IsTopMove (2 * (M.point j).1) f) (hg : IsTopMove (2 * (M.point i).1) g)
    (hf' : IsTopMove (2 * (M.point i).1) f') (hg' : IsTopMove (2 * (M.point j).1) g') :
    f ≫ g = f' ≫ g' := by
  by_cases hl : (M.point j).1 = (M.point i).1
  swap
  · exact hf.comm hg hf' hg' (by omega)
  obtain ⟨⟨h₁', -⟩, -, -⟩ := isMarkTower_corners hα hβ hi hj hp hq hl τK
  obtain ⟨-, ⟨h₂, -⟩, -⟩ := isMarkTower_corners hα hβ hi hj hp hq hl τL
  obtain ⟨-, -, h₀, -⟩ := isMarkTower_corners hα hβ hi hj hp hq hl τR
  have h₁ := M.isMarkTower_colour (addTwo (addTwo m i) j) τV (M.exists_point_strand i).1
  rw [← eK] at h₁'
  rw [← eL] at h₂
  rw [← eR] at h₀
  rw [← eV] at h₁
  rw [hl] at hf hg'
  exact h₀.square h₁ h₁' h₂ hl rfl kV (by rw [kL, kV]) rfl kK
    (fun D D' hD hD' e =>
      corners_ne hα hβ hi hj hp hq hord hl hD' hD e.symm) hf hg hf' hg'

end TwoTurns

/-! ### One end of a turn to the next place -/

section Zigzag

variable {α γ μ β : Turn r} (hα : M.IsTurnOn m α) (hβ : M.IsTurnOn m β)
  (hi : α.comp = i) (hp : α.reach = (M.path α.comp).length) (hr : β.reach = 0)
  (hμ : M.IsTurnOn m μ) (hμi : μ.comp = i) (hμp : μ.reach = (M.path μ.comp).length)

include hα hβ hi hp hr hμ hμi hμp

/-- **From a turn to the turn at another place**, through the parallels or through one with an
end at each. -/
theorem zigzag_through [Nontrivial k] (hγ : M.IsTurnOn m γ) (hγi : γ.comp = i)
    (hγp : γ.reach = (M.path γ.comp).length) (hac : α.capAt ≠ γ.capAt)
    {S₀ S₁ S₁' S₂ : List TowerStage} {τ₀ τ₁ τ₂ : Fin r → ℤ}
    (e₀ : S₀ = M.turnTower α β m τ₀) (e₁ : S₁ = M.colourTower τ₁ (addTwo m i))
    (e₁' : S₁' = M.turnTower μ β m τ₁) (e₂ : S₂ = M.turnTower γ β m τ₂)
    (k₁ : τ₁ = τ₀ - Pi.single i 1) (k₂ : τ₂ = τ₁ - Pi.single i 1) {c : ℕ}
    {hS₀ : towerAfter u.length S₀ = c} {hS₁ : towerAfter u.length S₁ = c}
    {hS₁' : towerAfter u.length S₁' = c} {hS₂ : towerAfter u.length S₂ = c}
    {f : towerArrow k u.length S₀ hS₀ ⟶ towerArrow k u.length S₁ hS₁}
    {g : towerArrow k u.length S₁ hS₁ ⟶ towerArrow k u.length S₂ hS₂}
    {f' : towerArrow k u.length S₀ hS₀ ⟶ towerArrow k u.length S₁' hS₁'}
    {g' : towerArrow k u.length S₁' hS₁' ⟶ towerArrow k u.length S₂ hS₂}
    (hf : IsTopMove (2 * (M.point i).1) f) (hg : IsTopMove (2 * (M.point i).1) g)
    (hf' : IsTopMove (2 * (M.point i).1) f') (hg' : IsTopMove (2 * (M.point i).1) g') :
    f ≫ g = f' ≫ g' := by
  obtain ⟨h₀, w₀, o₀⟩ := M.exists_isMarkTower_single hα hβ hi hp hr τ₀
  obtain ⟨h₁', -, -⟩ := M.exists_isMarkTower_single hμ hβ hμi hμp hr τ₁
  obtain ⟨h₂, w₂, o₂⟩ := M.exists_isMarkTower_single hγ hβ hγi hγp hr τ₂
  have h₁ := M.isMarkTower_colour (addTwo m i) τ₁ (M.exists_point_strand i).1
  rw [← e₀] at h₀
  rw [← e₁] at h₁
  rw [← e₁'] at h₁'
  rw [← e₂] at h₂
  obtain ⟨-, d, hd⟩ := M.exists_point_strand i
  refine h₀.square h₁ h₁' h₂ rfl rfl k₁ k₂ rfl k₁ (fun D D' hD hD' => ?_) hf hg hf' hg'
  exact h₀.isLevel.diagram_ne_of_turnback h₂.isLevel (List.getElem?_eq_some_iff.1 hd).1
    (List.getElem?_eq_some_iff.1 hd).1 w₀ w₂
    (fun Q hQ => o₀ _ fun e => hQ (congrArg Prod.snd e))
    (fun Q hQ => o₂ _ fun e => hQ (congrArg Prod.snd e)) (Or.inr (Or.inl hac)) hD hD'

variable (ha : α.capAt = α.cupAt)

include ha

/-- **The cap stays and the cup moves to the place `q` and back**: the dots at the ends of the
arc there, above the mark if the component goes up. -/
theorem zigzag_back_cap [Nontrivial k] (hcap : μ.capAt = α.capAt) (hne : μ.cupAt ≠ α.capAt)
    {d : Bool} (hd : (levelWord u T.layers (M.point i).1)[(M.point i).2]? = some (some i, d))
    {S₀ S₁ S₂ : List TowerStage} {τ₀ τ₁ τ₂ : Fin r → ℤ}
    (e₀ : S₀ = M.turnTower α β m τ₀) (e₁ : S₁ = M.turnTower μ β m τ₁)
    (e₂ : S₂ = M.turnTower α β m τ₂)
    (k₁ : τ₁ = τ₀ - Pi.single i 1) (k₂ : τ₂ = τ₁ - Pi.single i 1) {c : ℕ}
    {hS₀ : towerAfter u.length S₀ = c} {hS₁ : towerAfter u.length S₁ = c}
    {hS₂ : towerAfter u.length S₂ = c}
    {f : towerArrow k u.length S₀ hS₀ ⟶ towerArrow k u.length S₁ hS₁}
    {g : towerArrow k u.length S₁ hS₁ ⟶ towerArrow k u.length S₂ hS₂}
    (hf : IsTopMove (2 * (M.point i).1) f) (hg : IsTopMove (2 * (M.point i).1) g)
    {D₁ D₂ : towerArrow k u.length S₀ hS₀ ⟶ towerArrow k u.length S₂ hS₂}
    (hD₁ : IsPointDot (2 * (M.point i).1) ((bif d then Sum.inr else Sum.inl)
      (M.markedStrand (addTwo m i) i μ.cupAt)) D₁)
    (hD₂ : IsPointDot (2 * (M.point i).1) ((bif d then Sum.inr else Sum.inl)
      (M.markedStrand (addTwo m i) i (μ.cupAt + 1))) D₂) :
    f ≫ g = D₁ + D₂ := by
  obtain ⟨h₀, w₀, o₀⟩ := M.exists_isMarkTower_single hα hβ hi hp hr τ₀
  obtain ⟨h₁, w₁, o₁⟩ := M.exists_isMarkTower_single hμ hβ hμi hμp hr τ₁
  obtain ⟨h₂, -, -⟩ := M.exists_isMarkTower_single hα hβ hi hp hr τ₂
  rw [← e₀] at h₀
  rw [← e₁] at h₁
  rw [← e₂] at h₂
  rw [← ha] at w₀
  obtain ⟨p, p', ew, hp₀, hp₀', b₁, -, u₁, u₂⟩ := h₀.sideWord_turnback hd w₀ o₀
  obtain ⟨q, q', ew', hq₀, hq₀', b₂, b₃, v₁, v₂⟩ := h₁.sideWord_turnback hd w₁ o₁
  cases d
  · obtain ⟨x₁, x₂, -, -⟩ := v₂ rfl
    obtain ⟨y₁, -, -, -⟩ := u₂ rfl
    have hqp : q ≠ p := by
      rw [x₁, y₁, markedStrand_eq hd, markedStrand_eq hd]
      simp only [Bool.false_eq_true, if_false]
      omega
    rw [cond_false, ← x₂] at hD₁
    rw [cond_false, ← x₁] at hD₂
    rw [add_comm]
    refine h₀.comp_back h₁ h₂ hf hg (M.levelShift_step k₁) (M.levelShift_step_step k₁ k₂)
      (x := Sum.inl ⟨q, by omega⟩) hD₂ hD₁ (fun D D' hD hD' => ?_) rfl
    rw [ew] at hD
    rw [ew'] at hD'
    have e := (hD'.arcs_cap_cup hq₀ hq₀').1
    refine ⟨fun h => hqp ((hD.arc_unique hp₀ hp₀' (by omega)).1 (h.symm.trans e)), ?_⟩
    rw [e]
    rfl
  · obtain ⟨-, -, x₁, x₂⟩ := v₁ rfl
    obtain ⟨-, -, y₁, -⟩ := u₁ rfl
    have hqp : q' ≠ p' := by
      rw [x₁, y₁, markedStrand_eq hd, markedStrand_eq hd]
      simp only [if_true]
      omega
    rw [cond_true, ← x₁] at hD₁
    rw [cond_true, ← x₂] at hD₂
    refine h₀.comp_back h₁ h₂ hf hg (M.levelShift_step k₁) (M.levelShift_step_step k₁ k₂)
      (x := Sum.inr ⟨q', by omega⟩) hD₁ hD₂ (fun D D' hD hD' => ?_) rfl
    rw [ew] at hD
    rw [ew'] at hD'
    have e := (hD'.arcs_cap_cup hq₀ hq₀').2
    refine ⟨fun h => hqp ((hD.arc_unique hp₀ hp₀' (by omega)).2 (h.symm.trans e)), ?_⟩
    rw [e]
    rfl

/-- **The cup stays and the cap moves to the place `q` and back**: the dots at the ends of the
arc there, below the mark if the component goes up. -/
theorem zigzag_back_cup [Nontrivial k] (hcup : μ.cupAt = α.capAt) (hne : μ.capAt ≠ α.capAt)
    {d : Bool} (hd : (levelWord u T.layers (M.point i).1)[(M.point i).2]? = some (some i, d))
    {S₀ S₁ S₂ : List TowerStage} {τ₀ τ₁ τ₂ : Fin r → ℤ}
    (e₀ : S₀ = M.turnTower α β m τ₀) (e₁ : S₁ = M.turnTower μ β m τ₁)
    (e₂ : S₂ = M.turnTower α β m τ₂)
    (k₁ : τ₁ = τ₀ - Pi.single i 1) (k₂ : τ₂ = τ₁ - Pi.single i 1) {c : ℕ}
    {hS₀ : towerAfter u.length S₀ = c} {hS₁ : towerAfter u.length S₁ = c}
    {hS₂ : towerAfter u.length S₂ = c}
    {f : towerArrow k u.length S₀ hS₀ ⟶ towerArrow k u.length S₁ hS₁}
    {g : towerArrow k u.length S₁ hS₁ ⟶ towerArrow k u.length S₂ hS₂}
    (hf : IsTopMove (2 * (M.point i).1) f) (hg : IsTopMove (2 * (M.point i).1) g)
    {D₁ D₂ : towerArrow k u.length S₀ hS₀ ⟶ towerArrow k u.length S₂ hS₂}
    (hD₁ : IsPointDot (2 * (M.point i).1) ((bif d then Sum.inl else Sum.inr)
      (M.markedStrand (addTwo m i) i μ.capAt)) D₁)
    (hD₂ : IsPointDot (2 * (M.point i).1) ((bif d then Sum.inl else Sum.inr)
      (M.markedStrand (addTwo m i) i (μ.capAt + 1))) D₂) :
    f ≫ g = D₁ + D₂ := by
  obtain ⟨h₀, w₀, o₀⟩ := M.exists_isMarkTower_single hα hβ hi hp hr τ₀
  obtain ⟨h₁, w₁, o₁⟩ := M.exists_isMarkTower_single hμ hβ hμi hμp hr τ₁
  obtain ⟨h₂, -, -⟩ := M.exists_isMarkTower_single hα hβ hi hp hr τ₂
  rw [← e₀] at h₀
  rw [← e₁] at h₁
  rw [← e₂] at h₂
  rw [← ha] at w₀
  obtain ⟨p, p', ew, hp₀, hp₀', b₁, -, u₁, u₂⟩ := h₀.sideWord_turnback hd w₀ o₀
  obtain ⟨q, q', ew', hq₀, hq₀', b₂, b₃, v₁, v₂⟩ := h₁.sideWord_turnback hd w₁ o₁
  cases d
  · obtain ⟨-, -, x₁, x₂⟩ := v₂ rfl
    obtain ⟨-, -, y₁, -⟩ := u₂ rfl
    have hqp : q' ≠ p' := by
      rw [x₁, y₁, markedStrand_eq hd, markedStrand_eq hd]
      simp only [Bool.false_eq_true, if_false]
      omega
    rw [cond_false, ← x₂] at hD₁
    rw [cond_false, ← x₁] at hD₂
    rw [add_comm]
    refine h₀.comp_back h₁ h₂ hf hg (M.levelShift_step k₁) (M.levelShift_step_step k₁ k₂)
      (x := Sum.inr ⟨q', by omega⟩) hD₂ hD₁ (fun D D' hD hD' => ?_) rfl
    rw [ew] at hD
    rw [ew'] at hD'
    have e := (hD'.arcs_cap_cup hq₀ hq₀').2
    refine ⟨fun h => hqp ((hD.arc_unique hp₀ hp₀' (by omega)).2 (h.symm.trans e)), ?_⟩
    rw [e]
    rfl
  · obtain ⟨x₁, x₂, -, -⟩ := v₁ rfl
    obtain ⟨y₁, -, -, -⟩ := u₁ rfl
    have hqp : q ≠ p := by
      rw [x₁, y₁, markedStrand_eq hd, markedStrand_eq hd]
      simp only [if_true]
      omega
    rw [cond_true, ← x₁] at hD₁
    rw [cond_true, ← x₂] at hD₂
    refine h₀.comp_back h₁ h₂ hf hg (M.levelShift_step k₁) (M.levelShift_step_step k₁ k₂)
      (x := Sum.inl ⟨q, by omega⟩) hD₁ hD₂ (fun D D' hD hD' => ?_) rfl
    rw [ew] at hD
    rw [ew'] at hD'
    have e := (hD'.arcs_cap_cup hq₀ hq₀').1
    refine ⟨fun h => hqp ((hD.arc_unique hp₀ hp₀' (by omega)).1 (h.symm.trans e)), ?_⟩
    rw [e]
    rfl

end Zigzag

end TangleMarking

end FoamCat

end
