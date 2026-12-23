/-
The steps of a turn with its cup next to the place of its cap.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.RunDot
import Canon.Lemmas.FoamCategories.Kirby.Windows.ShiftBumps
import Canon.Lemmas.FoamCategories.Kirby.Windows.TurnSquares

/-!
# The turn with ends at neighbouring places

A turn with the cap at a place and the cup at a neighbouring one is, along its first segment, a
zigzag, so its first step is an isomorphism of the cable like all the others.  With the shift one
higher at a level that may move inside the windows, all sequences of local moves of its steps
agree up to a unit.

## Main definitions

* `FoamCat.TangleMarking.soloStateObj`: a turn alone on its way with any shifts at the levels.

## Main results

* `FoamCat.TangleMarking.exists_mixedStep`: every step keeps the word along its segment.
* `FoamCat.TangleMarking.exists_mixedMove`: a step has an invertible local move.
* `FoamCat.TangleMarking.eqUpToUnit_mixedLadder`: all sequences of steps agree.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open PlanarPiece (cap cup)

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T) {k : Type}
  [Field k] {m : Fin r → ℕ} {i : Fin r} {a c : ℕ}

/-- A turn alone on its way, with the cap at `a` and the cup at `c`, and any shifts at the
levels. -/
abbrev soloStateObj (k : Type) [CommRing k] (ha : a ≤ m i) (hc : c ≤ m i) (n : ℕ) (p : ℕ → ℤ) :
    (⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩ :=
  towerArrow k u.length
    (stateTower T.layers (cableBase m) (M.turnMultiplicity m (M.runTurn i a c n) ⟨i, m i, m i, 0⟩)
      (configPieces u T.layers (cableBase m)
        (M.turnMultiplicity m (M.runTurn i a c n) ⟨i, m i, m i, 0⟩)
        (M.turnWords (M.runTurn i a c n) ⟨i, m i, m i, 0⟩)) p)
    ((M.isConfig_turns (M.isTurnOn_runTurn ha hc n)
      (β := ⟨i, m i, m i, 0⟩) ⟨le_rfl, le_rfl, Nat.zero_le _⟩).towerAfter_stateTower T.isPath rfl p)

/-- **Every step of the turn with ends at neighbouring places** keeps the word along its segment
up to moves and closes no circle. -/
theorem exists_mixedStep (ha : a ≤ m i) (hc : c ≤ m i) (hac : a + 1 = c ∨ c + 1 = a) {n : ℕ}
    (hn : n < (M.path i).length) {j t : ℕ} (hs : (M.path i)[n] = (j, t)) :
    ∃ (σ : Segment r) (l : TangleLayer r), T.layers[j]? = some l ∧
      (∀ p p' : ℕ → ℤ, (∀ q, q ≠ j → q ≠ j + 1 → p q = p' q) →
        IsWindowChange u T.layers (cableBase m) (j, t) σ
          (M.turnMultiplicity m (M.runTurn i a c n) ⟨i, m i, m i, 0⟩)
          (M.turnMultiplicity m (M.runTurn i a c (n + 1)) ⟨i, m i, m i, 0⟩)
          (M.turnWords (M.runTurn i a c n) ⟨i, m i, m i, 0⟩)
          (M.turnWords (M.runTurn i a c (n + 1)) ⟨i, m i, m i, 0⟩) p p') ∧
      (let ν := M.turnMultiplicity m (M.runTurn i a c n) ⟨i, m i, m i, 0⟩
       let N := startMultiplicity j (belowMultiplicities u T.layers (cableBase m) ν j)
          (aboveMultiplicities u T.layers (cableBase m) ν (j + 1)) σ
       ∃ x, WordMove N (M.turnWords (M.runTurn i a c (n + 1)) ⟨i, m i, m i, 0⟩ σ.tail ++
            M.turnWords (M.runTurn i a c (n + 1)) ⟨i, m i, m i, 0⟩ σ.head) x ∧
          CirclesIn N (M.turnWords (M.runTurn i a c n) ⟨i, m i, m i, 0⟩ σ.tail ++
            M.turnWords (M.runTurn i a c n) ⟨i, m i, m i, 0⟩ σ.head) x 0) ∧
      ∀ p ∈ layerThrough l
        (configPieces u T.layers (cableBase m)
          (M.turnMultiplicity m (M.runTurn i a c n) ⟨i, m i, m i, 0⟩)
          (M.turnWords (M.runTurn i a c n) ⟨i, m i, m i, 0⟩) j)
        (configPieces u T.layers (cableBase m)
          (M.turnMultiplicity m (M.runTurn i a c n) ⟨i, m i, m i, 0⟩)
          (M.turnWords (M.runTurn i a c n) ⟨i, m i, m i, 0⟩) (j + 1)),
        IsCapsCups p.1 p.2 := by
  have hβ : M.IsTurnOn m (⟨i, m i, m i, 0⟩ : Turn r) := ⟨le_rfl, le_rfl, Nat.zero_le _⟩
  have e : M.runTurn i a c n = ⟨i, a, c, n⟩ := by simp [runTurn, hn.le]
  have e' : M.runTurn i a c (n + 1) = ⟨i, a, c, n + 1⟩ := by simp [runTurn]; omega
  have hα : M.IsTurnOn m ⟨i, a, c, n⟩ := ⟨ha, hc, hn.le⟩
  rw [e, e']
  obtain ⟨σ, hσ, -, ht, hh⟩ := M.exists_pathSegment i hn
  obtain ⟨l, hl, -⟩ := segmentAt_eq_some.1 hσ
  have hfree := M.isCapsCups_step hα hβ hn hl fun t ht => by
    rcases ht with rfl | rfl
    exacts [Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl rfl)]
  simp only [hs] at hl hfree
  refine ⟨σ, l, hl, fun p p' hp => hs ▸ M.isWindowChange_left hα hβ hn hσ
    (by simpa only [hs] using hp), ?_, hfree⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn'
  · have hL := M.one_lt_length_path i
    obtain ⟨w, -, hw, -, hxw, -⟩ := M.exists_neighbours i hn
    have hN := M.startMultiplicity_path (cableBase m)
      (M.turnMultiplicity m ⟨i, a, c, 0⟩ ⟨i, m i, m i, 0⟩) i hn hw hxw hσ
    rw [M.turnMultiplicity_path i _ _ hw] at hN
    simp only [hs, Nat.not_lt_zero, and_false, if_false, Nat.add_zero] at hN
    refine ⟨[], ?_, ?_⟩
    · have h₁ : 0 + 1 ≤ (M.path i).length := hn
      rw [hN, ht, hh, M.turnWords_mark _ _ h₁ (Nat.zero_le _),
        M.turnWords_next _ _ h₁ (Nat.zero_le _) i hn]
      simp [show (1 : ℕ) ≠ (M.path i).length by omega,
        show 0 ≠ (M.path i).length by omega]
      exact WordMove.zigzag (by omega) (by omega) (by omega)
    · rw [hN, ht, hh, M.turnWords_mark _ _ (Nat.zero_le _) (Nat.zero_le _),
        M.turnWords_next _ _ (Nat.zero_le _) (Nat.zero_le _) i hn]
      simp [show 0 ≠ (M.path i).length by omega]
      exact CirclesIn.refl
  · obtain ⟨σ', hch, x, hx, hcirc⟩ := M.isTurnStepData_left (m := m) ha hc hβ
      (fun _ => ⟨ha, hc⟩) hn (fun h => absurd h hn'.ne')
    obtain rfl : σ = σ' :=
      Option.some_injective _ (hσ.symm.trans (hch 0 0 fun _ _ _ => rfl).segment)
    simp only [hs, if_neg hn'.ne', leftPairs, e, e'] at hx hcirc
    exact ⟨x, hx, hcirc⟩

variable (k) in
/-- A step has an invertible local move between any shifts that differ at most inside its window
and have the same sum there. -/
theorem exists_mixedMove (ha : a ≤ m i) (hc : c ≤ m i) (hac : a + 1 = c ∨ c + 1 = a) {n : ℕ}
    (hn : n < (M.path i).length) {p p' : ℕ → ℤ}
    (hp : ∀ q, q ≠ M.stepLevel i n → q ≠ M.stepLevel i n + 1 → p q = p' q)
    (hsum : p (M.stepLevel i n) + p (M.stepLevel i n + 1) =
      p' (M.stepLevel i n) + p' (M.stepLevel i n + 1)) :
    ∃ g : M.soloStateObj k ha hc n p ⟶ M.soloStateObj k ha hc (n + 1) p', IsIso g ∧
      IsStageMove (2 * M.stepLevel i n) _ _ _ _ g := by
  obtain ⟨⟨j, t⟩, hs⟩ : ∃ s, (M.path i)[n] = s := ⟨_, rfl⟩
  obtain ⟨σ, l, hl, hch, ⟨x, hx, hcirc⟩, hfree⟩ := M.exists_mixedStep ha hc hac hn hs
  have hj : M.stepLevel i n = j := by rw [M.stepLevel_eq hn, hs]
  rw [hj] at hp hsum ⊢
  have hW := hch p p' hp
  obtain ⟨f, hf⟩ := hW.exists_isSplitMove (k := k) T.isPath hl rfl hx hcirc
    (by simpa using hsum) (Nat.zero_le 1)
    (hS := ((M.isConfig_turns (M.isTurnOn_runTurn ha hc n)
      (β := ⟨i, m i, m i, 0⟩) ⟨le_rfl, le_rfl, Nat.zero_le _⟩).towerAfter_stateTower T.isPath rfl
        p))
    (hS' := ((M.isConfig_turns (M.isTurnOn_runTurn ha hc (n + 1))
      (β := ⟨i, m i, m i, 0⟩) ⟨le_rfl, le_rfl, Nat.zero_le _⟩).towerAfter_stateTower T.isPath rfl
        p'))
  have hmove := hW.isStageMove T.isPath hl rfl hx hcirc (by simpa using hsum) hfree hf
  refine ⟨f, ?_, hmove⟩
  have hword : ∀ {N : ℕ} {A B : List PlanarPiece},
      WordMove N B x → CirclesIn N A x 0 → WordMove N A B := fun h₁ h₂ => by
    cases h₂
    exact h₁.symm
  replace hword := hword hx hcirc
  obtain ⟨-, -, -, -, -, -, hb, hb'⟩ := hW.exists_window rfl hl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, G, hG, hlift⟩ := hmove.exists_isLift
  obtain ⟨G', hG', hne, -⟩ := hW.exists_isLift_block hl rfl rfl rfl rfl hb hb' hlift
  obtain ⟨iso⟩ := nonempty_iso_slideBlock (k := k) T.isPath hW hl rfl hb hb' hword hsum
  have : IsIso G' := (hasFreeHom_slide (k := k) T.isPath hW hl rfl hb hb' hword hsum
    hfree).1.isIso_of_ne_zero iso (hne hG)
  exact hG'.isIso

/-- **All sequences of steps agree up to a unit**, whatever level inside the windows is raised. -/
theorem eqUpToUnit_mixedLadder (ha : a ≤ m i) (hc : c ≤ m i) (hac : a + 1 = c ∨ c + 1 = a)
    (q : ℕ → ℤ) {N : ℕ} (hN : N ≤ (M.path i).length)
    {f g : ℕ → ℕ}
    (hf : ∀ n < N, f n ≤ T.layers.length ∧ (f n = f (n + 1) ∨
      (f n = M.stepLevel i n ∨ f n = M.stepLevel i n + 1) ∧
        (f (n + 1) = M.stepLevel i n ∨ f (n + 1) = M.stepLevel i n + 1)))
    (hg : ∀ n < N, g n ≤ T.layers.length ∧ (g n = g (n + 1) ∨
      (g n = M.stepLevel i n ∨ g n = M.stepLevel i n + 1) ∧
        (g (n + 1) = M.stepLevel i n ∨ g (n + 1) = M.stepLevel i n + 1)))
    (hfg₀ : f 0 = g 0) (hfgN : f N = g N) (hfN : f N ≤ T.layers.length)
    (F : ∀ n, M.soloStateObj k ha hc n (shiftBump 1 q (f n)) ⟶
      M.soloStateObj k ha hc (n + 1) (shiftBump 1 q (f (n + 1))))
    (G : ∀ n, M.soloStateObj k ha hc n (shiftBump 1 q (g n)) ⟶
      M.soloStateObj k ha hc (n + 1) (shiftBump 1 q (g (n + 1))))
    (hF : ∀ n < N, IsStageMove (2 * M.stepLevel i n) _ _ _ _ (F n))
    (hG : ∀ n < N, IsStageMove (2 * M.stepLevel i n) _ _ _ _ (G n)) :
    EqUpToUnit k (seqComp F N)
      (eqToHom (by rw [hfg₀]) ≫ seqComp G N ≫ eqToHom (by rw [hfgN])) := by
  have hS := fun n p => (M.isConfig_turns (M.isTurnOn_runTurn (m := m) ha hc n)
      (β := ⟨i, m i, m i, 0⟩) ⟨le_rfl, le_rfl, Nat.zero_le _⟩).towerAfter_stateTower T.isPath
      (rfl : cableBase m none = 1) p
  choose E hE using fun n => IsConfig.exists_isShiftRaise (k := k) (z := 1) (q := q) (hS n)
  have low : ∀ n, ∃ g₀ : M.soloStateObj k ha hc n (shiftBump 1 q 0) ⟶
      M.soloStateObj k ha hc (n + 1) (shiftBump 1 q 0),
      n < N → IsStageMove (2 * M.stepLevel i n) _ _ _ _ g₀ := fun n => by
    by_cases hn : n < N
    · obtain ⟨g₀, -, h⟩ := M.exists_mixedMove k ha hc hac (hn.trans_le hN)
        (p := shiftBump 1 q 0) (p' := shiftBump 1 q 0) (fun _ _ _ => rfl) rfl
      exact ⟨g₀, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose L hL using low
  have step : ∀ (x y : ℕ) (n : ℕ), n < N → x ≤ T.layers.length →
      (x = y ∨ (x = M.stepLevel i n ∨ x = M.stepLevel i n + 1) ∧
        (y = M.stepLevel i n ∨ y = M.stepLevel i n + 1)) →
      ∀ φ : M.soloStateObj k ha hc n (shiftBump 1 q x) ⟶
        M.soloStateObj k ha hc (n + 1) (shiftBump 1 q y),
      IsStageMove (2 * M.stepLevel i n) _ _ _ _ φ →
        EqUpToUnit k (seqComp (E n) x ≫ φ) (L n ≫ seqComp (E (n + 1)) y) := by
    intro x y n hn hx hxy φ hφ
    have hn' := hn.trans_le hN
    obtain ⟨⟨j, t⟩, hs⟩ : ∃ s, (M.path i)[n] = s := ⟨_, rfl⟩
    obtain ⟨σ, l, hl, hch, ⟨w, hw, hcirc⟩, hfree⟩ := M.exists_mixedStep ha hc hac hn' hs
    have hj : M.stepLevel i n = j := by rw [M.stepLevel_eq hn', hs]
    have h₀ := hL n hn
    rw [hj] at hxy hφ h₀
    exact IsWindowChange.eqUpToUnit_raise T.isPath rfl hch hl hw hcirc hfree (hE n) (hE (n + 1))
      hxy hx h₀ hφ
  have hf' := eqUpToUnit_seqComp_comm (k := k) (f := L) (g := F) (fun n => seqComp (E n) (f n)) N
    fun n hn => step _ _ n hn (hf n hn).1 (hf n hn).2 _ (hF n hn)
  have hg' := eqUpToUnit_seqComp_comm (k := k) (f := L) (g := G) (fun n => seqComp (E n) (g n)) N
    fun n hn => step _ _ n hn (hg n hn).1 (hg n hn).2 _ (hG n hn)
  have key : ∀ {x₀ y₀ xN yN : ℕ} (e₀ : x₀ = y₀) (eN : xN = yN)
      (A : M.soloStateObj k ha hc 0 (shiftBump 1 q x₀) ⟶ M.soloStateObj k ha hc N (shiftBump 1 q xN))
      (B : M.soloStateObj k ha hc 0 (shiftBump 1 q y₀) ⟶ M.soloStateObj k ha hc N (shiftBump 1 q yN))
      (_ : IsIso (seqComp (E 0) x₀)),
      EqUpToUnit k (seqComp (E 0) x₀ ≫ A) (seqComp L N ≫ seqComp (E N) xN) →
      EqUpToUnit k (seqComp (E 0) y₀ ≫ B) (seqComp L N ≫ seqComp (E N) yN) →
      EqUpToUnit k A (eqToHom (by rw [e₀]) ≫ B ≫ eqToHom (by rw [eN])) := by
    rintro x₀ _ xN _ rfl rfl A B hi hA hB
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    obtain ⟨z, hz⟩ := hA.trans hB.symm
    exact ⟨z, (cancel_epi (seqComp (E 0) x₀)).1 (hz.trans (Linear.comp_smul _ _ _ _ _ _).symm)⟩
  refine key hfg₀ hfgN _ _ ((hE 0).isIso ?_) hf' hg'
  rcases Nat.eq_zero_or_pos N with rfl | h
  exacts [hfN, (hf 0 h).1]

end TangleMarking

end FoamCat

end
