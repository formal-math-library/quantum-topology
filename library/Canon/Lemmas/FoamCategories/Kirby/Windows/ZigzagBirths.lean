/-
The births at the two ends of a zigzag.
-/
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.SoloZigzags
import Canon.Lemmas.FoamCategories.Kirby.Windows.MixedLadder
import Canon.Lemmas.FoamCategories.Kirby.Windows.TopSquare

/-!
# Births at the ends of a zigzag

On its way a turn alone has a move into the turn with the cap at a place and the cup at the next:
at the mark if it is the cup that moves, at the point it has reached if it is the cap.  These
moves carry the birth to the first step of the mixed turn and every slide to the next one.  So
the birth and slides of either turn, followed by the move at the mark, are the isomorphism of the
mixed ladder up to units.

## Main results

* `FoamCat.TangleMarking.exists_raisedTopMove`: the moves into the mixed turn.
* `FoamCat.TangleMarking.exists_mixedSteps_cupPart`: births and slides become steps of the mixed
  turn.
* `FoamCat.TangleMarking.eqUpToUnit_cupPart_mixed`: the two births agree in the mixed turn.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open PlanarPiece (cap cup place ins)

/-- The move into a tower is the move into an equal one followed by the equality. -/
theorem IsTopMove.eq_comp_eqToHom {k : Type} [CommRing k] {n b pos : ℕ}
    {S S' U : List TowerStage} {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
    {hU : towerAfter n U = b} {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'}
    {g : towerArrow k n S hS ⟶ towerArrow k n U hU}
    (hg : IsTopMove pos g) {pos' : ℕ} (hf : IsTopMove pos' f) (hpos : pos' = pos) (e : S' = U) :
    g = f ≫ eqToHom (C := (⟨n⟩ : TangleBicat k) ⟶ ⟨b⟩) (towerArrow_congr e hS' hU) := by
  subst e hpos
  exact (hg.eq hf).trans (Category.comp_id f).symm

/-- A birth that agrees up to a unit with the first step, and slides with the others. -/
theorem EqUpToUnit.birth_slides {k : Type} [CommRing k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] {P X₀ Y₀ X₁ Y₁ X Y Z : C} {b : P ⟶ X₁} {c : X₁ ⟶ X} {v₀ : X₁ ⟶ Y₁} {v : X ⟶ Y}
    {g₀ : Y₀ ⟶ Y₁} {s : Y₁ ⟶ Y} {e : Y₀ = X₀} {e' : X₀ = P} {e₁ : P = Y₀} {e₂ : Y = Z}
    (hb : EqUpToUnit k g₀ (eqToHom e ≫ (eqToHom e' ≫ b) ≫ v₀))
    (hs : EqUpToUnit k (v₀ ≫ s) (c ≫ v)) :
    EqUpToUnit k ((b ≫ c) ≫ v ≫ eqToHom e₂) (eqToHom e₁ ≫ (g₀ ≫ s) ≫ eqToHom e₂) := by
  subst e e' e₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc] at hb ⊢
  have h := (hb.comp_right s).trans (.trans (.of_eq (Category.assoc _ _ _)) (hs.comp_left b))
  exact h.symm

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T) {k : Type}
  [Field k] {m : Fin r → ℕ} {i : Fin r}

/-- The points at the two ends of a segment lie at the levels around its layer. -/
theorem pathPoint_window {n : ℕ} (hn : n < (M.path i).length) :
    ((M.pathPoint i n).1 = M.stepLevel i n ∨ (M.pathPoint i n).1 = M.stepLevel i n + 1) ∧
      ((M.pathPoint i (n + 1)).1 = M.stepLevel i n ∨
        (M.pathPoint i (n + 1)).1 = M.stepLevel i n + 1) := by
  obtain ⟨σ, hσ, -, ht, hh⟩ := M.exists_pathSegment i hn
  obtain ⟨l, -, hl⟩ := segmentAt_eq_some.1 hσ
  rw [← ht, ← hh, M.stepLevel_eq hn]
  exact segment_levels (List.mem_of_getElem? hl)

/-- Every point of a component is at a level of the tangle. -/
theorem pathPoint_valid (i : Fin r) (n : ℕ) :
    (M.pathPoint i n).1 ≤ T.layers.length ∧
      (M.pathPoint i n).2 < (levelWord u T.layers (M.pathPoint i n).1).length := by
  have hL := M.one_lt_length_path i
  have hx : n % (M.path i).length < (M.path i).length := Nat.mod_lt _ (by omega)
  obtain ⟨σ, hσ, -, ht, -⟩ := M.exists_pathSegment i hx
  rw [pathPoint_mod] at ht
  rw [← ht]
  refine ⟨?_, (List.getElem?_eq_some_iff.1 (strand_of_end T.isPath hσ (Or.inl rfl))).1⟩
  obtain ⟨h, -⟩ := M.path_layer i hx
  have := (M.pathPoint_window hx).1
  rw [pathPoint_mod, ← ht, M.stepLevel_eq hx] at this
  omega

/-- The words of a turn alone on its way. -/
theorem turnWords_runTurn (a c n : ℕ) (Q : ℕ × ℕ) :
    M.turnWords (M.runTurn i a c n) ⟨i, m i, m i, 0⟩ Q =
      (if 1 ≤ min n (M.path i).length ∧ Q = M.pathPoint i (min n (M.path i).length) then [cap a]
        else []) ++
      if 1 ≤ min n (M.path i).length ∧ Q = M.pathPoint i 0 then [cup c] else [] := by
  simp [turnWords, turnCap, turnCup, runTurn]

section Moves

variable {a : ℕ} (hb : a + 1 ≤ m i) {x : ℕ} (hx : x ≤ m i)

/-- **The moves into the mixed turn**: the cap or the cup goes to the other place, and the shift
at its level goes up by one. -/
theorem exists_raisedTopMove (hax : x = a ∨ x = a + 1) (q : ℕ → ℤ) {n : ℕ} (hn : 1 ≤ n) :
    let P := M.pathPoint i (if x = a then 0 else n)
    ∃ f : M.soloStateObj k hx hx n q ⟶
        M.soloStateObj k (Nat.le_of_succ_le hb) hb n (shiftBump 1 q P.1),
      n ≤ (M.path i).length → IsTopMove (2 * P.1) f := by
  intro P
  by_cases hnL : n ≤ (M.path i).length
  swap
  · exact ⟨0, fun h => absurd h hnL⟩
  have hL := M.one_lt_length_path i
  have hβ : M.IsTurnOn m (⟨i, m i, m i, 0⟩ : Turn r) := ⟨le_rfl, le_rfl, Nat.zero_le _⟩
  have hP0 : n < (M.path i).length → M.pathPoint i n ≠ M.pathPoint i 0 := fun h e => by
    have := (M.pathPoint_inj i h (by omega) e).2
    omega
  obtain ⟨hP, hP'⟩ := M.pathPoint_valid i (if x = a then 0 else n)
  have key : ∀ {ν ν' : ℕ × ℕ → ℕ} {W W' : ℕ × ℕ → List PlanarPiece} (_ : ν = ν')
      (_ : IsConfig u T.layers (cableBase m) ν W) (_ : IsConfig u T.layers (cableBase m) ν' W')
      (_ : ∀ R, R ≠ P → W R = W' R)
      (_ : ∀ N, Fits N (W P) → Fits N (W' P) → SaddleAbove N (W P) (W' P) ∨
        SaddleBelow N (W P) (W' P))
      (_ : ∀ R, ∃ a b, W R = a ++ b ∧ (∀ p ∈ a, ∃ i, p = cap i) ∧ ∀ p ∈ b, ∃ i, p = cup i)
      (_ : ∀ R, ∃ a b, W' R = a ++ b ∧ (∀ p ∈ a, ∃ i, p = cap i) ∧ ∀ p ∈ b, ∃ i, p = cup i)
      {hS : towerAfter u.length (stateTower T.layers (cableBase m) ν
        (configPieces u T.layers (cableBase m) ν W) q) = v.length}
      {hS' : towerAfter u.length (stateTower T.layers (cableBase m) ν'
        (configPieces u T.layers (cableBase m) ν' W') (shiftBump 1 q P.1)) = v.length},
      ∃ f : towerArrow k u.length _ hS ⟶ towerArrow k u.length _ hS',
        IsTopMove (2 * P.1) f := by
    rintro ν _ W W' rfl h h' hoff hs hW hW' hS hS'
    exact exists_isTopMove_point (k := k) rfl h h' hP hP' hoff
      (Or.inl fun up A B hw hw' => hs _ hw.1 hw'.1) hW hW'
      (fun l hl => by simp [shiftBump, P, hl]) (by simp [shiftBump, P]) hS hS'
  refine Exists.imp (fun f hf _ => hf) (key
    (ν := M.turnMultiplicity m (M.runTurn i x x n) ⟨i, m i, m i, 0⟩)
    (ν' := M.turnMultiplicity m (M.runTurn i a (a + 1) n) ⟨i, m i, m i, 0⟩)
    (funext fun _ => by simp only [turnMultiplicity, turnExtra, runTurn]; rfl)
    (M.isConfig_turns (M.isTurnOn_runTurn hx hx n) hβ)
    (M.isConfig_turns (M.isTurnOn_runTurn (Nat.le_of_succ_le hb) hb n) hβ) (fun R hR => ?_)
    (fun N f₁ f₂ => ?_) (M.exists_caps_cups_turnWords _ _) (M.exists_caps_cups_turnWords _ _))
  · -- the words agree off the point
    simp only [turnWords_runTurn, min_eq_left hnL]
    rcases hax with rfl | rfl
    · simp only [P, if_true] at hR
      simp [hR]
    · simp only [P, show ¬a + 1 = a by omega, if_false] at hR
      simp [hR]
  · simp only [P, turnWords_runTurn, min_eq_left hnL, hn, true_and] at f₁ f₂ ⊢
    rcases eq_or_lt_of_le hnL with rfl | hlt
    · -- the turn all the way round
      simp only [apply_ite (M.pathPoint i), pathPoint_length, ite_self, if_true,
        List.cons_append, List.nil_append, Fits, place, ins, PlanarPiece.after] at f₁ f₂ ⊢
      obtain ⟨s₁, s₂⟩ := saddle_turnback_mixed (n := N) (a := a) (c := a + 1) (Or.inl rfl)
        (by omega) (by omega)
      rcases hax with rfl | rfl
      exacts [Or.inl s₁, Or.inr s₂]
    · have h0 := hP0 hlt
      rcases hax with rfl | rfl
      · simp only [if_true, h0.symm, if_false, List.nil_append, Fits, place, ins] at f₁ f₂ ⊢
        obtain ⟨f₁, -⟩ := f₁
        exact Or.inl ⟨x, by simp only [wordAfter, PlanarPiece.after]; omega,
          ((WordMove.zigzag (n := N) (i := x) (j := x + 1) (Or.inr rfl) (by omega) (by omega)).append
            [cup x]).symm⟩
      · simp only [show ¬a + 1 = a by omega, if_false, h0, if_true, List.append_nil, Fits, place,
          ins] at f₁ f₂ ⊢
        refine Or.inr ⟨a + 1, by omega, ?_⟩
        refine (WordMove.cons (cap (a + 1)) (by simp only [place, ins]; omega) ?_).symm
        simpa [PlanarPiece.after] using
          (WordMove.zigzag (i := a) (j := a + 1) (Or.inr rfl) (by omega) (by omega) :
            WordMove (N - 2) [cup (a + 1), cap a] [])

end Moves

/-- The turn alone and the mixed turn have equal words off the level where they differ. -/
theorem turnWords_mixed_off {a x n : ℕ} (hax : x = a ∨ x = a + 1) (hnL : n ≤ (M.path i).length)
    {R : ℕ × ℕ} (hR : R.1 ≠ (M.pathPoint i (if x = a then 0 else n)).1) :
    M.turnWords (M.runTurn i x x n) ⟨i, m i, m i, 0⟩ R =
      M.turnWords (M.runTurn i a (a + 1) n) ⟨i, m i, m i, 0⟩ R := by
  simp only [turnWords_runTurn, min_eq_left hnL]
  rcases hax with rfl | rfl
  · simp only [if_true] at hR
    simp [show R ≠ M.pathPoint i 0 from fun e => hR (congrArg Prod.fst e)]
  · simp only [show ¬a + 1 = a by omega, if_false] at hR
    simp [show R ≠ M.pathPoint i n from fun e => hR (congrArg Prod.fst e)]

/-- **A slide passes the moves into the mixed turn.** -/
theorem eqUpToUnit_slide_mixed {a : ℕ} (hb : a + 1 ≤ m i) {x : ℕ} (hx : x ≤ m i)
    (hax : x = a ∨ x = a + 1) (q : ℕ → ℤ) {n : ℕ} (hn : 1 ≤ n) (hnL : n < (M.path i).length)
    {s : M.soloStateObj k hx hx n q ⟶ M.soloStateObj k hx hx (n + 1) q}
    (hs : IsStageMove (2 * M.stepLevel i n) _ _ _ _ s)
    {l l' : ℕ} (hl : l = (M.pathPoint i (if x = a then 0 else n)).1)
    (hl' : l' = (M.pathPoint i (if x = a then 0 else n + 1)).1)
    {f : M.soloStateObj k hx hx n q ⟶
      M.soloStateObj k (Nat.le_of_succ_le hb) hb n (shiftBump 1 q l)}
    {f' : M.soloStateObj k hx hx (n + 1) q ⟶
      M.soloStateObj k (Nat.le_of_succ_le hb) hb (n + 1) (shiftBump 1 q l')}
    (hf : IsTopMove (2 * l) f) (hf' : IsTopMove (2 * l') f')
    {g : M.soloStateObj k (Nat.le_of_succ_le hb) hb n (shiftBump 1 q l) ⟶
      M.soloStateObj k (Nat.le_of_succ_le hb) hb (n + 1) (shiftBump 1 q l')}
    (hg : IsStageMove (2 * M.stepLevel i n) _ _ _ _ g) :
    EqUpToUnit k (f ≫ g) (s ≫ f') := by
  obtain ⟨⟨j, t⟩, hjt⟩ : ∃ p, (M.path i)[n] = p := ⟨_, rfl⟩
  obtain ⟨σ₁, L, hL, hch₁, ⟨x₁, hx₁, hc₁⟩, hfree₁⟩ :=
    M.exists_mixedStep (Nat.le_of_succ_le hb) hb (Or.inl rfl) hnL hjt
  have hβ : M.IsTurnOn m (⟨i, m i, m i, 0⟩ : Turn r) := ⟨le_rfl, le_rfl, Nat.zero_le _⟩
  obtain ⟨σ, hch, w, hw, hcirc⟩ := M.isTurnStepData_left (m := m) hx hx hβ (fun _ => ⟨hx, hx⟩)
    hnL (fun h => absurd h (by omega))
  have hfree := M.isCapsCups_step (M.isTurnOn_runTurn (m := m) hx hx n) hβ hnL
    (l := L) (by rw [hjt]; exact hL) fun y hy => by
      rcases hy with rfl | rfl
      exacts [Or.inl ⟨rfl, min_eq_left hnL.le⟩, Or.inr (Or.inl rfl)]
  simp only [hjt, leftPairs, show n ≠ 0 by omega, if_false] at hch hw hcirc hfree
  have hj : M.stepLevel i n = j := by rw [M.stepLevel_eq hnL, hjt]
  have hwin := M.pathPoint_window hnL
  rw [hj] at hs hg hwin
  have hlev : l = l' ∨ (l = j ∨ l = j + 1) ∧ (l' = j ∨ l' = j + 1) := by
    subst hl hl'
    split_ifs
    exacts [Or.inl rfl, Or.inr hwin]
  have hout : ∀ i, i ≠ j → i ≠ j + 1 → shiftBump 1 q l i = shiftBump 1 q l' i := fun i h₁ h₂ => by
    rcases hlev with rfl | ⟨ha, ha'⟩
    · rfl
    · simp [shiftBump, show i ≠ l by omega, show i ≠ l' by omega]
  have h := hch q q fun _ _ _ => rfl
  have h₁ := hch₁ _ _ hout
  have hsum : shiftBump 1 q l j + shiftBump 1 q l (j + 1) =
      shiftBump 1 q l' j + shiftBump 1 q l' (j + 1) := by
    rcases hlev with rfl | ⟨rfl | rfl, rfl | rfl⟩ <;> simp [shiftBump] <;> ring
  have off : ∀ R : ℕ × ℕ, R.1 ≠ l → _ := fun R hR =>
    M.turnWords_mixed_off (m := m) hax hnL.le (hl ▸ hR)
  have off' : ∀ R : ℕ × ℕ, R.1 ≠ l' → _ := fun R hR =>
    M.turnWords_mixed_off (m := m) hax (show n + 1 ≤ _ from hnL) (hl' ▸ hR)
  have hnormal := fun p c (hp : (belowMultiplicities u T.layers (cableBase m) _ j).sum = p) hc =>
    h.hasBlockNormal (K := k) T.isPath hL hp (c := c) hc hw hcirc hfree
  have hbump : ∀ l₀ i, i ≠ l₀ → q i = shiftBump 1 q l₀ i := fun l₀ i hi => by simp [shiftBump, hi]
  by_cases hin : (l = j ∨ l = j + 1) ∧ (l' = j ∨ l' = j + 1)
  · exact ((h.topMove_square (K := k) rfl h₁ hL
      (fun V hV => by
        rcases hV with rfl | rfl | rfl | rfl <;> exact M.exists_caps_cups_turnWords _ _)
      hin.1 hin.2 off off' (hbump l) (hbump l') (by simp [shiftBump]) (by simp [shiftBump])
      (d := 0) (by simp)
      (fun p c hp => ⟨hnormal p c hp,
        fun hc => h₁.hasBlockNormal (K := k) T.isPath hL hp hc hx₁ hc₁ hfree₁⟩)
      hs hg hf hf').1).symm
  · obtain rfl : l = l' := hlev.resolve_right hin
    rw [and_self, not_or] at hin
    refine (h.topMove_far (K := k) rfl h₁ hL hin ?_ off off' (hbump l) (hbump l) (d := 0) (by simp)
      hnormal hs hg hf hf').symm
    rw [hl]
    exact (M.pathPoint_valid i _).1

/-- **A birth followed by the move is the first step of the mixed turn.** -/
theorem eqUpToUnit_birth_mixed {a : ℕ} (hb : a + 1 ≤ m i) {x : ℕ} (hx : x ≤ m i)
    (hax : x = a ∨ x = a + 1) (q : ℕ → ℤ)
    {l₀ : ℕ} (hl₀ : l₀ = (M.pathPoint i 0).1)
    {s : M.soloStateObj k hx hx 0 (shiftBump 1 q l₀) ⟶ M.soloStateObj k hx hx 1 q}
    (hs : IsStageMove (2 * M.stepLevel i 0) _ _ _ _ s) {l : ℕ}
    (hl : l = (M.pathPoint i (if x = a then 0 else 1)).1)
    {f : M.soloStateObj k hx hx 1 q ⟶
      M.soloStateObj k (Nat.le_of_succ_le hb) hb 1 (shiftBump 1 q l)}
    (hf : IsTopMove (2 * l) f)
    {g : M.soloStateObj k (Nat.le_of_succ_le hb) hb 0 (shiftBump 1 q l₀) ⟶
      M.soloStateObj k (Nat.le_of_succ_le hb) hb 1 (shiftBump 1 q l)}
    (hg : IsStageMove (2 * M.stepLevel i 0) _ _ _ _ g)
    (e : M.soloStateObj k (Nat.le_of_succ_le hb) hb 0 (shiftBump 1 q l₀) =
      M.soloStateObj k hx hx 0 (shiftBump 1 q l₀)) :
    EqUpToUnit k g (eqToHom e ≫ s ≫ f) := by
  subst hl₀
  have hpos : 0 < (M.path i).length := by have := M.one_lt_length_path i; omega
  obtain ⟨⟨j, t⟩, hjt⟩ : ∃ p, (M.path i)[0] = p := ⟨_, rfl⟩
  obtain ⟨σ₁, L, hL, hch₁, ⟨x₁, hx₁, hc₁⟩, hfree₁⟩ :=
    M.exists_mixedStep (Nat.le_of_succ_le hb) hb (Or.inl rfl) hpos hjt
  have hβ : M.IsTurnOn m (⟨i, m i, m i, 0⟩ : Turn r) := ⟨le_rfl, le_rfl, Nat.zero_le _⟩
  obtain ⟨σ, hch, w, hw, hcirc⟩ := M.isTurnStepData_left (m := m) hx hx hβ (fun _ => ⟨hx, hx⟩)
    hpos (fun _ => rfl)
  have hfree := M.isCapsCups_step (M.isTurnOn_runTurn (m := m) hx hx 0) hβ hpos
    (l := L) (by rw [hjt]; exact hL) fun y hy => by
      rcases hy with rfl | rfl
      exacts [Or.inl ⟨rfl, min_eq_left (Nat.zero_le _)⟩, Or.inr (Or.inl rfl)]
  simp only [hjt, leftPairs, if_true, zero_add] at hch hw hcirc hfree hch₁
  have hj : M.stepLevel i 0 = j := by rw [M.stepLevel_eq hpos, hjt]
  have hwin := M.pathPoint_window hpos
  rw [hj] at hs hg hwin
  have h₀ := hwin.1
  have hlw : l = j ∨ l = j + 1 := by
    subst hl
    split_ifs
    exacts [h₀, hwin.2]
  have hout : ∀ i', i' ≠ j → i' ≠ j + 1 → shiftBump 1 q (M.pathPoint i 0).1 i' = q i' :=
    fun i' h₁ h₂ => by simp [shiftBump, show i' ≠ (M.pathPoint i 0).1 by omega]
  have h := hch _ _ hout
  have h₁ := hch₁ (shiftBump 1 q (M.pathPoint i 0).1) (shiftBump 1 q l) fun i' e₁ e₂ => by
    simp [shiftBump, show i' ≠ (M.pathPoint i 0).1 by omega, show i' ≠ l by omega]
  obtain ⟨pre, post, hlen, t₀, t₁, hm, bX, bY⟩ := h.exists_window rfl hL
  simp only at hm bX bY
  obtain ⟨A, hA, lA⟩ := hs.exists_blockLift hlen hm bX bY rfl rfl t₀ t₁
  obtain ⟨nX, nY⟩ := h.hasBlockNormal (K := k) T.isPath hL rfl bX hw hcirc hfree
  obtain ⟨pre₁, post₁, -, -, -, hm₁, bN, bT⟩ := h₁.exists_window rfl hL
  simp only at hm₁ bN bT
  obtain ⟨-, nT⟩ := h₁.hasBlockNormal (K := k) T.isPath hL rfl bN hx₁ hc₁ hfree₁
  obtain ⟨G, lG, kG⟩ := hf.exists_windowMove rfl hL h.config' h₁.config' h.config
    (M.exists_caps_cups_turnWords _ _) (M.exists_caps_cups_turnWords _ _)
    (congrArg List.sum h.outside_eq.1.symm) h.outside_eq.2 rfl hlw
    (fun R hR => M.turnWords_mixed_off (m := m) hax (show 1 ≤ _ from hpos) (hl ▸ hR))
    (fun i' hi' => by simp [shiftBump, hi']) (by simp [shiftBump]) nX nY nT bY bT
  have hX : shiftBump 1 q (M.pathPoint i 0).1 j + shiftBump 1 q (M.pathPoint i 0).1 (j + 1) =
      q j + q (j + 1) + 1 := by
    rcases h₀ with e | e <;> simp [shiftBump, e] <;> ring
  have hY : shiftBump 1 q l j + shiftBump 1 q l (j + 1) = q j + q (j + 1) + 1 := by
    rcases hlw with rfl | rfl <;> simp [shiftBump] <;> ring
  have hne := (kG _ bX).1 (by push_cast; omega) (by push_cast; omega) A hA
  have hmove := IsStageMove.of_source_eq (S₀ := stateTower T.layers (cableBase m) _
      (configPieces u T.layers (cableBase m) _
        (M.turnWords (M.runTurn i a (a + 1) 0) ⟨i, m i, m i, 0⟩))
      (shiftBump 1 q (M.pathPoint i 0).1))
    (h₀ := (h₁.config.towerAfter_stateTower T.isPath rfl _)) ?_ ((lA.comp lG).isStageMove hne)
  · exact h₁.eqUpToUnit_moves T.isPath hL rfl hx₁ hc₁ (by omega) hfree₁
      hg hmove
  · have eW : M.turnWords (M.runTurn i a (a + 1) 0) ⟨i, m i, m i, 0⟩ =
        M.turnWords (M.runTurn i x x 0) ⟨i, m i, m i, 0⟩ := funext fun R => by
      simp [turnWords_runTurn]
    rw [eW]
    rfl

variable (k) in
/-- Before its birth a turn does not depend on its places. -/
theorem soloStateObj_zero {a c x : ℕ} (ha : a ≤ m i) (hc : c ≤ m i) (hx : x ≤ m i) (q : ℕ → ℤ) :
    M.soloStateObj k ha hc 0 q = M.soloStateObj k hx hx 0 q := by
  refine towerArrow_congr ?_ _ _
  rw [show M.turnWords (M.runTurn i a c 0) ⟨i, m i, m i, 0⟩ =
    M.turnWords (M.runTurn i x x 0) ⟨i, m i, m i, 0⟩ from funext fun R => by
      simp [turnWords_runTurn]]
  rfl

/-- **The first half of a cup followed by the move at the mark** is a composite of steps of the
mixed turn, with the shift one higher at the level of the end that moves. -/
theorem exists_mixedSteps_cupPart {a : ℕ} (hb : a + 1 ≤ m i) {x : ℕ} (hx : x ≤ m i)
    (hax : x = a ∨ x = a + 1)
    {F : M.TurnRun k m i (M.soloPairs m i x x) (M.isTurnOn_soloPairs hx hx)} (hF : F.IsRun)
    {t τ : Fin r → ℤ} (ht : τ - Pi.single i 1 = t) {lev : ℕ → ℕ}
    (hlev : ∀ n, lev n = (M.pathPoint i (if x = a then 0 else n)).1)
    {G : M.fullObj k hx τ ⟶ M.mixedObj k hb t} (hG : IsTopMove (2 * (M.point i).1) G) :
    ∃ (g : ∀ n, M.soloStateObj k (Nat.le_of_succ_le hb) hb n
          (shiftBump 1 (M.levelShift fun c => -τ c) (lev n)) ⟶
        M.soloStateObj k (Nat.le_of_succ_le hb) hb (n + 1)
          (shiftBump 1 (M.levelShift fun c => -τ c) (lev (n + 1))))
      (e₁ : M.turnObj k (M.isTurnOn_soloPairs hx hx 0).1 (M.isTurnOn_soloPairs hx hx 0).2
          (τ - Pi.single i 1) = M.soloStateObj k (Nat.le_of_succ_le hb) hb 0
            (shiftBump 1 (M.levelShift fun c => -τ c) (lev 0)))
      (e₂ : M.soloStateObj k (Nat.le_of_succ_le hb) hb (M.lastStep i)
          (shiftBump 1 (M.levelShift fun c => -τ c) (lev (M.lastStep i))) = M.mixedObj k hb t),
      (∀ n < M.lastStep i, IsIso (g n) ∧ IsStageMove (2 * M.stepLevel i n) _ _ _ _ (g n)) ∧
      EqUpToUnit k (F.cupPart τ ≫ G) (eqToHom e₁ ≫ seqComp g (M.lastStep i) ≫ eqToHom e₂) := by
  subst ht
  set Q := M.levelShift fun c => -τ c
  have hL := M.lastStep_eq i
  have hQ : M.levelShift (fun c => -(τ - Pi.single i 1 : Fin r → ℤ) c) = shiftBump 1 Q (M.point i).1 :=
    funext fun j => by rw [levelShift_sub_single]; simp [shiftBump, Q, eq_comm]
  have h0 : lev 0 = (M.pathPoint i 0).1 := by simp [hlev]
  have hN : lev (M.lastStep i) = (M.point i).1 := by
    simp [hlev, hL, apply_ite (M.pathPoint i), pathPoint_length, pathPoint_zero]
  have hwin : ∀ n < M.lastStep i, lev n = lev (n + 1) ∨
      (lev n = M.stepLevel i n ∨ lev n = M.stepLevel i n + 1) ∧
        (lev (n + 1) = M.stepLevel i n ∨ lev (n + 1) = M.stepLevel i n + 1) := fun n hn => by
    simp only [hlev]
    split_ifs
    exacts [Or.inl rfl, Or.inr (M.pathPoint_window (hL ▸ hn))]
  have moves : ∀ n, ∃ g : M.soloStateObj k (Nat.le_of_succ_le hb) hb n (shiftBump 1 Q (lev n)) ⟶
      M.soloStateObj k (Nat.le_of_succ_le hb) hb (n + 1) (shiftBump 1 Q (lev (n + 1))),
      n < M.lastStep i → IsIso g ∧ IsStageMove (2 * M.stepLevel i n) _ _ _ _ g := fun n => by
    by_cases hn : n < M.lastStep i
    · obtain ⟨g, h₁, h₂⟩ := M.exists_mixedMove k (Nat.le_of_succ_le hb) hb (Or.inl rfl)
        (hL ▸ hn) (p := shiftBump 1 Q (lev n)) (p' := shiftBump 1 Q (lev (n + 1)))
        (fun j e₁ e₂ => by
          rcases hwin n hn with e | ⟨ha, ha'⟩
          · rw [e]
          · simp [shiftBump, show j ≠ lev n by omega, show j ≠ lev (n + 1) by omega])
        (by
          rcases hwin n hn with e | ⟨e | e, e' | e'⟩
          · rw [e]
          all_goals rw [e, e'] <;> simp [shiftBump] <;> ring)
      exact ⟨g, fun _ => ⟨h₁, h₂⟩⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose g hg using moves
  have ends : ∀ n, ∃ f : M.soloStateObj k hx hx (n + 1) Q ⟶
      M.soloStateObj k (Nat.le_of_succ_le hb) hb (n + 1) (shiftBump 1 Q (lev (n + 1))),
      n + 1 ≤ (M.path i).length → IsTopMove (2 * lev (n + 1)) f := fun n => by
    rw [hlev]
    exact M.exists_raisedTopMove hb hx hax Q n.succ_pos
  choose V hV using ends
  have hpos : 0 < M.lastStep i := Nat.succ_pos _
  have hs : IsStageMove (2 * M.stepLevel i 0) _ _ _ _
      (eqToHom (C := (⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩) (towerArrow_congr (k := k) ?e _ _) ≫
        F.birth τ) :=
    IsStageMove.of_source_eq (S₀ := stateTower T.layers (cableBase m)
        (M.turnMultiplicity m (M.runTurn i x x 0) ⟨i, m i, m i, 0⟩)
        (configPieces u T.layers (cableBase m)
          (M.turnMultiplicity m (M.runTurn i x x 0) ⟨i, m i, m i, 0⟩)
          (M.turnWords (M.runTurn i x x 0) ⟨i, m i, m i, 0⟩)) (shiftBump 1 Q (lev 0)))
      (h₀ := (M.isConfig_turns (M.isTurnOn_runTurn hx hx 0)
        (M.isTurnOn_absentTurn i m)).towerAfter_stateTower T.isPath rfl _) ?e (hF.birth_move τ)
  case e => rw [h0, pathPoint_zero, ← hQ]; rfl
  have birth := M.eqUpToUnit_birth_mixed hb hx hax Q h0 hs (hlev 1) (hV 0 (hL ▸ hpos))
    (hg 0 hpos).2 (M.soloStateObj_zero k _ _ hx _)
  have sq := eqUpToUnit_seqComp_comm (k := k)
    (X := fun n => M.soloStateObj k hx hx (n + 1) Q)
    (Y := fun n => M.soloStateObj k (Nat.le_of_succ_le hb) hb (n + 1)
      (shiftBump 1 Q (lev (n + 1))))
    (f := fun n => F.slide n τ) (g := fun n => g (n + 1)) V ((M.path i).length - 1) fun n hn =>
      M.eqUpToUnit_slide_mixed hb hx hax Q n.succ_pos (by omega)
        (hF.slide_move n τ (by omega)) (hlev _) (hlev _) (hV n (by omega))
        (hV (n + 1) (by omega)) (hg (n + 1) (by omega)).2
  have eG := IsTopMove.eq_comp_eqToHom (U := M.turnTower ⟨i, a, a + 1, (M.path i).length⟩
      (absentTurn i m) m (τ - Pi.single i 1)) hG
    (hV ((M.path i).length - 1) (by omega)) (congrArg (2 * ·) hN) (by
      have hN' : lev ((M.path i).length - 1 + 1) = (M.point i).1 := hN
      rw [hN', ← hQ]
      rw [show M.runTurn i a (a + 1) ((M.path i).length - 1 + 1) =
        ⟨i, a, a + 1, (M.path i).length⟩ by simp [runTurn]; omega]
      rfl)
  refine ⟨g, ?_, ?_, hg, ?_⟩
  · rw [M.soloStateObj_zero k _ _ hx, h0, pathPoint_zero, ← hQ]
    rfl
  · rw [hN, ← hQ]
    refine towerArrow_congr ?_ _ _
    rw [show M.runTurn i a (a + 1) (M.lastStep i) = ⟨i, a, a + 1, (M.path i).length⟩ by
      simp [runTurn]; omega]
    rfl
  have first : seqComp g (M.lastStep i) = _ := seqComp_succ' g ((M.path i).length - 1)
  rw [eG, first]
  exact birth.birth_slides sq

/-- **The two births agree in the mixed turn**, and are isomorphisms there. -/
theorem eqUpToUnit_cupPart_mixed {a : ℕ} (hb : a + 1 ≤ m i) (t : Fin r → ℤ)
    (G : M.fullObj k (Nat.le_of_succ_le hb) (t + Pi.single i 1) ⟶ M.mixedObj k hb t)
    (H : M.fullObj k hb (t + Pi.single i 1) ⟶ M.mixedObj k hb t)
    (hG : IsTopMove (2 * (M.point i).1) G) (hH : IsTopMove (2 * (M.point i).1) H) :
    EqUpToUnit k
        (eqToHom (by rw [add_sub_cancel_right, M.turnObj_soloPairs_zero (by omega)]) ≫
          (M.soloChoice k m i a (Nat.le_of_succ_le hb)).run.cupPart (t + Pi.single i 1) ≫ G :
          M.colourArrow k t m ⟶ _)
        (eqToHom (by rw [add_sub_cancel_right, M.turnObj_soloPairs_zero (by omega)]) ≫
          (M.soloChoice k m i (a + 1) hb).run.cupPart (t + Pi.single i 1) ≫ H) ∧
      IsIso (eqToHom (by rw [add_sub_cancel_right, M.turnObj_soloPairs_zero (by omega)]) ≫
        (M.soloChoice k m i (a + 1) hb).run.cupPart (t + Pi.single i 1) ≫ H :
        M.colourArrow k t m ⟶ _) := by
  have ht : t + Pi.single i 1 - Pi.single i 1 = t := add_sub_cancel_right _ _
  obtain ⟨g, e₁, e₂, hg, hA⟩ := M.exists_mixedSteps_cupPart (k := k) hb (Nat.le_of_succ_le hb)
    (Or.inl rfl) (M.soloChoice k m i a (Nat.le_of_succ_le hb)).isRun ht
    (lev := fun n => (M.pathPoint i (if a = a then 0 else n)).1) (fun _ => rfl) hG
  obtain ⟨g', e₁', e₂', hg', hB⟩ := M.exists_mixedSteps_cupPart (k := k) hb hb
    (Or.inr rfl) (M.soloChoice k m i (a + 1) hb).isRun ht
    (lev := fun n => (M.pathPoint i (if a + 1 = a then 0 else n)).1) (fun _ => rfl) hH
  have hL := M.lastStep_eq i
  have agree := M.eqUpToUnit_mixedLadder (k := k) (Nat.le_of_succ_le hb) hb (Or.inl rfl)
    (M.levelShift fun c => -(t + Pi.single i 1 : Fin r → ℤ) c) hL.le
    (f := fun n => (M.pathPoint i (if a = a then 0 else n)).1)
    (g := fun n => (M.pathPoint i (if a + 1 = a then 0 else n)).1)
    (fun n _ => ⟨(M.pathPoint_valid i _).1, Or.inl (by simp)⟩)
    (fun n hn => ⟨(M.pathPoint_valid i _).1, Or.inr (by
      simpa using M.pathPoint_window (hL ▸ hn))⟩)
    (by simp) (by simp [hL, pathPoint_length]) (M.pathPoint_valid i _).1 g g'
    (fun n hn => (hg n hn).2) (fun n hn => (hg' n hn).2)
  refine ⟨.trans ((hA.trans ((agree.comp_right _).comp_left _)).comp_left _)
    (.trans (.of_eq (by simp)) (hB.symm.comp_left _)), ?_⟩
  have := isIso_seqComp _ fun n hn => (hg' n hn).1
  obtain ⟨z, hz⟩ := hB.comp_left (eqToHom (C := (⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩)
    (show M.colourArrow k t m = _ by rw [ht, M.turnObj_soloPairs_zero (by omega)]))
  have iso : ∀ {X Y : (⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩} (f : X ⟶ Y) [IsIso f] (z : kˣ),
      IsIso ((z : k) • f) := fun f _ z =>
    ⟨(↑z⁻¹ : k) • inv f, by simp [smul_smul], by simp [smul_smul]⟩
  rw [hz]
  exact iso _ z

end TangleMarking

end FoamCat

end
