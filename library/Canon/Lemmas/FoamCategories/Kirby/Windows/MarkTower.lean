/-
Towers of turns that stand still, with the words at the marks of one level.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.TopComposites
import Canon.Lemmas.FoamCategories.Kirby.Windows.TurnMark

/-!
# Towers at the marks

Turns with no segment or all of their component are a cable of colours with words at the marks.
Towers of this kind that differ at one level differ in one stage there, whose words lie on the
strands of the cable; moves between them compose as the diagrams of that stage do.

## Main definitions

* `FoamCat.TangleMarking.IsMarkTower`: a cable of colours with words at one level.
* `FoamCat.TangleMarking.markStrands`: the strands of the cable at a level.

## Main results

* `FoamCat.TangleMarking.isMarkTower_colour`, `FoamCat.TangleMarking.isMarkTower_turns`: the
  towers of this kind.
* `FoamCat.TangleMarking.IsMarkTower.isTopMove_comp`,
  `FoamCat.TangleMarking.IsMarkTower.comp_back`: composites of moves between them.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open TemperleyLiebB (Diagram)
open PlanarPiece (cap cup)

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T)

/-- The strands of the cable of the multiplicities `m` through the points of a level. -/
abbrev markStrands (T : FramedTangle r u v) (m : Fin r → ℕ) (j : ℕ) : List ℕ :=
  (levelWord u T.layers j).map fun x => cableBase m x.1

/-- **A cable of colours with words at the level `j`**, and the shift `-τ c` at each mark. -/
structure IsMarkTower (m : Fin r → ℕ) (j : ℕ) (S : List TowerStage)
    (W : ℕ × ℕ → List PlanarPiece) (τ : Fin r → ℤ) : Prop where
  /-- The level is one of the tangle. -/
  le_length : j ≤ T.layers.length
  /-- The words fit the cable. -/
  config : IsConfig u T.layers (cableBase m) (segmentBase T.layers m) W
  /-- The words are caps and then cups. -/
  capsCups : ∀ Q, ∃ a b, W Q = a ++ b ∧ (∀ p ∈ a, ∃ i, p = cap i) ∧ ∀ p ∈ b, ∃ i, p = cup i
  /-- Other levels are straight. -/
  straight : ∀ Q : ℕ × ℕ, Q.1 ≠ j → W Q = []
  /-- The tower. -/
  tower : S = stateTower T.layers (cableBase m) (segmentBase T.layers m)
    (configPieces u T.layers (cableBase m) (segmentBase T.layers m) W)
    (M.levelShift fun c => -τ c)

/-- The cable of colours. -/
theorem isMarkTower_colour (m : Fin r → ℕ) (τ : Fin r → ℤ) {j : ℕ}
    (hj : j ≤ T.layers.length) :
    M.IsMarkTower m j (M.colourTower τ m) (fun _ => []) τ := by
  let α : Fin r → Turn r := fun c => ⟨c, 0, 0, 0⟩
  rcases isEmpty_or_nonempty (Fin r) with h | ⟨⟨c⟩⟩
  · have hc : IsConfig u T.layers (cableBase m) (segmentBase T.layers m) fun _ => [] :=
      M.isConfig_of_path rfl (fun s σ hs hn => by simp [segmentBase, hs, hn, cableBase])
        (fun _ _ _ _ => rfl) fun i => h.elim i
    exact ⟨hj, hc, fun _ => ⟨[], [], rfl, by simp, by simp⟩, fun _ _ => rfl,
      (M.colourTower_eq τ m).trans (hc.levelTower_eq (a := 0) (fun _ => Or.inl rfl) _)⟩
  · have h₀ : ∀ c, M.IsTurnOn m (α c) := fun _ => ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    have hW : M.turnWords (α c) (α c) = fun _ => [] := by
      funext Q
      simp [α, turnWords, turnCap, turnCup]
    have hν : M.turnMultiplicity m (α c) (α c) = segmentBase T.layers m := by
      funext s
      simp [α, turnMultiplicity, turnExtra]
    have hc := M.isConfig_turns (h₀ c) (h₀ c)
    rw [hW, hν] at hc
    exact ⟨hj, hc, fun _ => ⟨[], [], rfl, by simp, by simp⟩, fun _ _ => rfl,
      (M.colourTower_eq τ m).trans (hc.levelTower_eq (fun _ => Or.inl rfl) _)⟩

/-- **Turns without segments or with all of their component**, those with the mark at the level
`j`, on the cable with two parallels more for each that has all. -/
theorem isMarkTower_turns {m m' : Fin r → ℕ} {j : ℕ} {α β : Turn r} (hα : M.IsTurnOn m α)
    (hβ : M.IsTurnOn m β)
    (hpα : α.reach = 0 ∨ α.reach = (M.path α.comp).length ∧ (M.point α.comp).1 = j)
    (hpβ : β.reach = 0 ∨ β.reach = (M.path β.comp).length ∧ (M.point β.comp).1 = j)
    (hm : ∀ c, m' c = m c + (if α.comp = c ∧ 1 ≤ α.reach then 2 else 0) +
      if β.comp = c ∧ 1 ≤ β.reach then 2 else 0) (hj : j ≤ T.layers.length) (τ : Fin r → ℤ) :
    M.IsMarkTower m' j (M.turnTower α β m τ) (M.turnWords α β) τ := by
  have hν : M.turnMultiplicity m α β = segmentBase T.layers m' := by
    funext s
    have extra : ∀ t : Turn r, (t.reach = 0 ∨ t.reach = (M.path t.comp).length) → ∀ σ,
        segmentAt T.layers s = some σ →
        M.turnExtra t s = if σ.strand.1 = some t.comp ∧ 1 ≤ t.reach then 2 else 0 := by
      intro t ht σ hσ
      rcases ht with h | h
      · simp [turnExtra, h]
      · have h1 := M.one_lt_length_path t.comp
        rw [turnExtra, h, List.take_length]
        refine if_congr ?_ rfl rfl
        refine ⟨fun hs => ?_, fun hs => (M.isCircuit t.comp).2 s σ hσ hs.1⟩
        obtain ⟨σ', hσ', hc⟩ := (M.isCircuit t.comp).1.2.2.1 s hs
        obtain rfl : σ = σ' := Option.some_injective _ (hσ.symm.trans hσ')
        exact ⟨hc, by omega⟩
    cases hs : segmentAt T.layers s with
    | none =>
      have hoff : ∀ t : Turn r, M.turnExtra t s = 0 := fun t => if_neg fun h => by
        obtain ⟨σ, hσ, -⟩ := (M.isCircuit t.comp).1.2.2.1 s (List.mem_of_mem_take h)
        simp [hs] at hσ
      simp [turnMultiplicity, segmentBase, hs, hoff]
    | some σ =>
      simp only [turnMultiplicity, segmentBase, hs, Option.elim_some,
        extra α (hpα.imp_right And.left) σ hs, extra β (hpβ.imp_right And.left) σ hs]
      cases hc : σ.strand.1 with
      | none => simp [cableBase]
      | some c => simp [cableBase, hm c, eq_comm (a := c)]
  have hpar : ∀ c, Odd (cableBase m c) ↔ Odd (cableBase m' c) := by
    rintro (_ | c)
    · rfl
    · simp only [cableBase, hm c]
      split_ifs <;> simp [Nat.odd_add]
  have hc := (M.isConfig_turns hα hβ).congr_base (base := cableBase m)
    (base' := cableBase m') T.isPath rfl
  rw [hν] at hc
  refine ⟨hj, hc, M.exists_caps_cups_turnWords α β, fun Q hQ => ?_, ?_⟩
  · have off : ∀ t : Turn r,
        (t.reach = 0 ∨ t.reach = (M.path t.comp).length ∧ (M.point t.comp).1 = j) → ∀ d,
        M.turnCap t d Q = [] ∧ M.turnCup t d Q = [] := by
      rintro t ht d
      rcases ht with h | ⟨h, h'⟩
      · simp [turnCap, turnCup, h]
      · have hne : Q ≠ M.pathPoint t.comp 0 := fun e => hQ (by rw [e, M.pathPoint_zero, h'])
        simp [turnCap, turnCup, h, pathPoint_length, hne]
    simp [turnWords, off α hpα, off β hpβ]
  · rw [turnTower, hν]
    exact stateTower_configPieces_congr T.isPath rfl hpar

variable {M}

namespace IsMarkTower

variable {m : Fin r → ℕ} {j : ℕ} {S₀ S₁ S₂ : List TowerStage}
  {W₀ W₁ W₂ : ℕ × ℕ → List PlanarPiece} {τ₀ τ₁ τ₂ : Fin r → ℤ}
  (h₀ : M.IsMarkTower m j S₀ W₀ τ₀)

include h₀

/-- The words of the level lie on the strands of the cable. -/
theorem isLevel :
    IsLevel (levelWord u T.layers j) (markStrands T m j) (markStrands T m j) W₀ j := by
  have h := h₀.config j h₀.le_length
  rwa [belowMultiplicities_colours m h₀.le_length, aboveMultiplicities_colours m] at h

theorem pieces_eq :
    configPieces u T.layers (cableBase m) (segmentBase T.layers m) W₀ j =
      levelPieces (levelWord u T.layers j) (markStrands T m j) (markStrands T m j) W₀ j := by
  rw [configPieces, belowMultiplicities_colours m h₀.le_length, aboveMultiplicities_colours m]

/-- The word of the level is planar. -/
theorem isPlanarWord : IsPlanarWord (markStrands T m j).sum (markStrands T m j).sum
    (sideWord (levelPieces (levelWord u T.layers j) (markStrands T m j) (markStrands T m j) W₀
      j)) := by
  obtain ⟨s, s₁, s₂, cr⟩ := h₀.isLevel.spec
  obtain ⟨f, f'⟩ := fits_sideWord s
  rw [s₁, s₂] at f'
  rw [s₁] at f
  exact ⟨f, wordCrossings_sideWord cr, f'⟩

/-- The word of the level has a diagram without circles. -/
theorem exists_hasSmoothing (k : Type) [CommRing k] :
    ∃ D : Diagram (markStrands T m j).sum (markStrands T m j).sum,
      HasSmoothing k _ (sideWord (levelPieces (levelWord u T.layers j) (markStrands T m j)
        (markStrands T m j) W₀ j)) D 0 := by
  have hl := h₀.isLevel
  have hfree : IsCapsCups (markStrands T m j).sum (sideWord (levelPieces (levelWord u T.layers j)
      (markStrands T m j) (markStrands T m j) W₀ j)) := by
    have := isCapsCups_sideWord (l := levelPieces (levelWord u T.layers j) (markStrands T m j)
        (markStrands T m j) W₀ j) fun p hp => by
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hp
      have hlt := (List.getElem?_eq_some_iff.1 hi).1
      rw [hl.length_levelPieces] at hlt
      obtain ⟨y, c, d, -, -, -, ey, hy⟩ := hl.getElem hlt
      obtain rfl := Option.some_injective _ (hi.symm.trans ey)
      obtain ⟨x, z, e, hx, hz⟩ := h₀.capsCups (j, i)
      exact isCapsCups_pointPiece hy e hx hz
    rwa [hl.spec.2.1] at this
  obtain ⟨c, D, hD⟩ := hfree.exists_hasSmoothing k
  obtain rfl : c = (markStrands T m j).sum := hD.wordAfter_eq.symm.trans h₀.isPlanarWord.after
  exact ⟨D, hD⟩

/-- **The stages of three towers** at the level. -/
theorem exists_stages (h₁ : M.IsMarkTower m j S₁ W₁ τ₁) (h₂ : M.IsMarkTower m j S₂ W₂ τ₂)
    (e₁ : ∀ i, i ≠ j → M.levelShift (fun c => -τ₀ c) i = M.levelShift (fun c => -τ₁ c) i)
    (e₂ : ∀ i, i ≠ j → M.levelShift (fun c => -τ₀ c) i = M.levelShift (fun c => -τ₂ c) i) :
    ∃ (pre post : List TowerStage) (b : ℤ), pre.length = 2 * j ∧
      towerAfter u.length pre = (markStrands T m j).sum ∧
      S₀ = pre ++ ([(b, b + M.levelShift (fun c => -τ₀ c) j, sideWord (levelPieces
        (levelWord u T.layers j) (markStrands T m j) (markStrands T m j) W₀ j))] ++ post) ∧
      S₁ = pre ++ ([(b, b + M.levelShift (fun c => -τ₁ c) j, sideWord (levelPieces
        (levelWord u T.layers j) (markStrands T m j) (markStrands T m j) W₁ j))] ++ post) ∧
      S₂ = pre ++ ([(b, b + M.levelShift (fun c => -τ₂ c) j, sideWord (levelPieces
        (levelWord u T.layers j) (markStrands T m j) (markStrands T m j) W₂ j))] ++ post) := by
  have agree : ∀ {S W τ}, M.IsMarkTower m j S W τ → ∀ i, i ≠ j →
      configPieces u T.layers (cableBase m) (segmentBase T.layers m) W₀ i =
        configPieces u T.layers (cableBase m) (segmentBase T.layers m) W i := fun h i hi =>
    configPieces_congr (fun P => by rw [h₀.straight _ hi, h.straight _ hi]) fun _ _ _ => rfl
  obtain ⟨pre, post, hlen, epre, eS, eS'⟩ := stateTower_surgery_junction
    (base := cableBase m) (μ := segmentBase T.layers m) h₀.le_length (agree h₁) e₁
  obtain ⟨pre', post', -, epre', eT, eT'⟩ := stateTower_surgery_junction
    (base := cableBase m) (μ := segmentBase T.layers m) h₀.le_length (agree h₂) e₂
  obtain rfl : pre' = pre := epre'.trans epre.symm
  obtain rfl : post' = post := (List.cons.inj (List.append_cancel_left (eT.symm.trans eS))).2
  have hA := towerAfter_stateLevels (q := M.levelShift fun c => -τ₀ c) h₀.config.isState
    (rfl : cableBase m none = 1) (j := j) h₀.le_length
  rw [← epre, h₀.config.isState.bottoms_eq j h₀.le_length,
    belowMultiplicities_colours m h₀.le_length] at hA
  refine ⟨pre', post', junctionBalance T.layers (cableBase m) j, hlen, hA,
    h₀.tower.trans (eS.trans ?_), h₁.tower.trans (eS'.trans ?_), h₂.tower.trans (eT'.trans ?_)⟩
  · simp [stateStage, h₀.pieces_eq]
  · simp [stateStage, h₁.pieces_eq]
  · simp [stateStage, h₂.pieces_eq]

variable {k : Type} [CommRing k] [Nontrivial k] {b : ℕ} {hS₀ : towerAfter u.length S₀ = b}
  {hS₁ : towerAfter u.length S₁ = b} {hS₂ : towerAfter u.length S₂ = b}
  {f : towerArrow k u.length S₀ hS₀ ⟶ towerArrow k u.length S₁ hS₁}
  {g : towerArrow k u.length S₁ hS₁ ⟶ towerArrow k u.length S₂ hS₂}

/-- **Two moves at the level compose to one** if the outer diagrams differ. -/
theorem isTopMove_comp (h₁ : M.IsMarkTower m j S₁ W₁ τ₁) (h₂ : M.IsMarkTower m j S₂ W₂ τ₂)
    (hf : IsTopMove (2 * j) f) (hg : IsTopMove (2 * j) g)
    (e₁ : ∀ i, i ≠ j → M.levelShift (fun c => -τ₀ c) i = M.levelShift (fun c => -τ₁ c) i)
    (e₂ : ∀ i, i ≠ j → M.levelShift (fun c => -τ₀ c) i = M.levelShift (fun c => -τ₂ c) i)
    (hq : M.levelShift (fun c => -τ₂ c) j ≤ M.levelShift (fun c => -τ₀ c) j + 2)
    (hne : ∀ D D' : Diagram (markStrands T m j).sum (markStrands T m j).sum,
      HasSmoothing k _ (sideWord (levelPieces (levelWord u T.layers j) (markStrands T m j)
        (markStrands T m j) W₀ j)) D 0 →
      HasSmoothing k _ (sideWord (levelPieces (levelWord u T.layers j) (markStrands T m j)
        (markStrands T m j) W₂ j)) D' 0 → D ≠ D') :
    IsTopMove (2 * j) (f ≫ g) := by
  obtain ⟨pre, post, bal, hl, hm, eS, eS', eT⟩ := h₀.exists_stages h₁ h₂ e₁ e₂
  obtain ⟨D, hD⟩ := h₀.exists_hasSmoothing k
  obtain ⟨D', hD'⟩ := h₁.exists_hasSmoothing k
  obtain ⟨D'', hD''⟩ := h₂.exists_hasSmoothing k
  exact hf.comp_of_diagram_ne hg hl hm eS eS' eT h₀.isPlanarWord h₁.isPlanarWord h₂.isPlanarWord
    hD hD' hD'' (hne D D'' hD hD'') (by omega)

/-- **A move and the move back** at the level: the dots at the ends of an arc new in between. -/
theorem comp_back (h₁ : M.IsMarkTower m j S₁ W₁ τ₁) (h₂ : M.IsMarkTower m j S₂ W₀ τ₂)
    (hf : IsTopMove (2 * j) f) (hg : IsTopMove (2 * j) g)
    (e₁ : ∀ i, M.levelShift (fun c => -τ₁ c) i =
      M.levelShift (fun c => -τ₀ c) i + if i = j then 1 else 0)
    (e₂ : ∀ i, M.levelShift (fun c => -τ₂ c) i =
      M.levelShift (fun c => -τ₀ c) i + if i = j then 2 else 0)
    {x : Fin (markStrands T m j).sum ⊕ Fin (markStrands T m j).sum} {P P' : ℕ ⊕ ℕ}
    {d d' : towerArrow k u.length S₀ hS₀ ⟶ towerArrow k u.length S₂ hS₂}
    (hd : IsPointDot (2 * j) P d) (hd' : IsPointDot (2 * j) P' d')
    (hx : ∀ D D' : Diagram (markStrands T m j).sum (markStrands T m j).sum,
      HasSmoothing k _ (sideWord (levelPieces (levelWord u T.layers j) (markStrands T m j)
        (markStrands T m j) W₀ j)) D 0 →
      HasSmoothing k _ (sideWord (levelPieces (levelWord u T.layers j) (markStrands T m j)
        (markStrands T m j) W₁ j)) D' 0 →
      D'.1 x ≠ D.1 x ∧ Sum.map Fin.val Fin.val (D'.1 x) = P')
    (hP : Sum.map Fin.val Fin.val x = P) : f ≫ g = d + d' := by
  obtain ⟨pre, post, bal, hl, hm, eS, eS', eT⟩ := h₀.exists_stages h₁ h₂
    (fun i hi => by simp [e₁, hi]) (fun i hi => by simp [e₂, hi])
  rw [e₁, if_pos rfl, ← add_assoc] at eS'
  rw [e₂, if_pos rfl, ← add_assoc] at eT
  obtain ⟨D, hD⟩ := h₀.exists_hasSmoothing k
  obtain ⟨D', hD'⟩ := h₁.exists_hasSmoothing k
  obtain ⟨hne, hP'⟩ := hx D D' hD hD'
  exact hf.comp_back hg hd hd' hl hm eS eS' eT h₀.isPlanarWord h₁.isPlanarWord hD hD' hne hP hP'

end IsMarkTower

end TangleMarking

end FoamCat

end
