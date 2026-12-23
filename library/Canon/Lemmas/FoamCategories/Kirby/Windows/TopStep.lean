/-
Steps of turns pass moves at the marks.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.RunExists
import Canon.Lemmas.FoamCategories.Kirby.Windows.TopSquare
import Canon.Lemmas.FoamCategories.Kirby.Windows.TurnMark

/-!
# Steps of turns and moves at marks

A step of a turn, with a birth at the first, and the move at a mark between two pairs of turns
with equal multiplicities commute up to a unit, wherever the mark is.  Where it is at a level of
the step the composite is one local move.

## Main results

* `FoamCat.TangleMarking.topMove_step`: a step passes a move at a mark.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ} {u v : List Bool}

/-- The words of a level see the base at the ends alone. -/
theorem configPieces_congr_base {ls : List (TangleLayer r)} {base base' : Option (Fin r) → ℕ}
    (hp : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.map fun b => (none, b)) ls
      (v.map fun b => (none, b))) (h₀ : base none = base' none) (ν : ℕ × ℕ → ℕ)
    (W : ℕ × ℕ → List PlanarPiece) {j : ℕ} (hj : j ≤ ls.length) :
    configPieces u ls base ν W j = configPieces u ls base' ν W j := by
  have e₁ : belowMultiplicities u ls base ν j = belowMultiplicities u ls base' ν j := by
    cases j with
    | zero => simp [belowMultiplicities, levelWord, Function.comp_def, h₀]
    | succ i => rfl
  have e₂ : aboveMultiplicities u ls base ν j = aboveMultiplicities u ls base' ν j := by
    cases hl : ls[j]? with
    | none =>
      obtain rfl : j = ls.length := le_antisymm hj (List.getElem?_eq_none_iff.1 hl)
      simp [aboveMultiplicities, (levelWord_eq hp).2, Function.comp_def, h₀]
    | some l => simp [aboveMultiplicities, hl]
  simp only [configPieces, e₁, e₂]

/-- A change at a segment sees the base at the ends alone. -/
theorem IsWindowChange.congr_base {ls : List (TangleLayer r)} {base base' : Option (Fin r) → ℕ}
    {s : ℕ × ℕ} {σ : Segment r} {ν ν' : ℕ × ℕ → ℕ} {W W' : ℕ × ℕ → List PlanarPiece}
    {q q' : ℕ → ℤ} (h : IsWindowChange u ls base s σ ν ν' W W' q q')
    (hp : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.map fun b => (none, b)) ls
      (v.map fun b => (none, b))) (h₀ : base none = base' none) :
    IsWindowChange u ls base' s σ ν ν' W W' q q' :=
  ⟨h.config.congr_base hp h₀, h.config'.congr_base hp h₀, h.segment, h.words_eq, h.mult_eq,
    h.shift_eq⟩

namespace TangleMarking

variable {T : FramedTangle r u v} (M : TangleMarking T) {k : Type} [Field k] {m m₁ : Fin r → ℕ}
  {i x : Fin r} {P P' P₁ P₁' : Turn r × Turn r} {n : ℕ}

/-- The forms of the two blocks of a step of a turn, in the base of another cable. -/
theorem hasBlockNormal_step (hP : M.IsTurnOn m P.1 ∧ M.IsTurnOn m P.2)
    (hn : n < (M.path i).length) {l : TangleLayer r}
    (hl : T.layers[((M.path i)[n]).1]? = some l) (h : M.IsTurnStepData m i n hn P P')
    (hfree : ∀ t, t = P.1 ∨ t = P.2 →
      t.comp = i ∧ t.reach = n ∨ t.reach = 0 ∨ t.reach = (M.path t.comp).length)
    {base' : Option (Fin r) → ℕ} (h₀ : cableBase m none = base' none) {q : ℕ → ℤ} {a c : ℕ} :
    let j := ((M.path i)[n]).1
    let ν := M.turnMultiplicity m P.1 P.2
    let ν' := M.turnMultiplicity m P'.1 P'.2
    (belowMultiplicities u T.layers base' ν j).sum = a →
      towerAfter a (configBlock u T.layers base' ν (M.turnWords P.1 P.2) q l j) = c →
        HasBlockNormal k u T.layers base' ν (M.turnWords P.1 P.2) l j a c 0 ∧
          HasBlockNormal k u T.layers base' ν' (M.turnWords P'.1 P'.2) l j a c
            (if n = 0 then 1 else 0) := by
  intro j ν ν' hm hb
  obtain ⟨σ, hch, w, hw, hcirc⟩ := h
  obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.1 hl
  have e : ∀ μ W, configPieces u T.layers (cableBase m) μ W j =
      configPieces u T.layers base' μ W j ∧
      configPieces u T.layers (cableBase m) μ W (j + 1) =
        configPieces u T.layers base' μ W (j + 1) :=
    fun μ W => ⟨configPieces_congr_base T.isPath h₀ μ W hj.le,
      configPieces_congr_base T.isPath h₀ μ W hj⟩
  have hc := hch 0 0 fun _ _ _ => rfl
  have hm' : (belowMultiplicities u T.layers (cableBase m) ν j).sum = a := by
    rw [← hm, ← sum_sideBottoms_config hc.config hj,
      ← sum_sideBottoms_config (hc.congr_base T.isPath h₀).config hj, (e _ _).1]
  have hb' : towerAfter a (configBlock u T.layers (cableBase m) ν (M.turnWords P.1 P.2) 0 l j) =
      c := by
    rw [← hb, configBlock, configBlock, towerAfter_three, towerAfter_three]
    simp only [stateStage, TowerStage.word, (e _ _).1, (e _ _).2]
  obtain ⟨n₀, n₁⟩ := hc.hasBlockNormal (K := k) T.isPath hl hm' hb' hw hcirc
    (M.isCapsCups_step hP.1 hP.2 hn hl hfree)
  unfold HasBlockNormal at n₀ n₁ ⊢
  dsimp only
  rw [← (e ν _).1, ← (e ν _).2, ← (e ν' _).1, ← (e ν' _).2]
  exact ⟨n₀, n₁⟩

/-- **A step of a turn and the move at a mark commute** up to a unit; at a level of the step the
composite is a local move. -/
theorem topMove_step (hP : M.IsTurnOn m P.1 ∧ M.IsTurnOn m P.2)
    (hP' : M.IsTurnOn m P'.1 ∧ M.IsTurnOn m P'.2) (hP₁ : M.IsTurnOn m₁ P₁.1 ∧ M.IsTurnOn m₁ P₁.2)
    (hP₁' : M.IsTurnOn m₁ P₁'.1 ∧ M.IsTurnOn m₁ P₁'.2) (hn : n < (M.path i).length)
    (hstep : M.IsTurnStepData m i n hn P P') (hstep₁ : M.IsTurnStepData m₁ i n hn P₁ P₁')
    (hfree : ∀ t, t = P.1 ∨ t = P.2 →
      t.comp = i ∧ t.reach = n ∨ t.reach = 0 ∨ t.reach = (M.path t.comp).length)
    (hfree₁ : ∀ t, t = P₁.1 ∨ t = P₁.2 →
      t.comp = i ∧ t.reach = n ∨ t.reach = 0 ∨ t.reach = (M.path t.comp).length)
    (hν : M.turnMultiplicity m P.1 P.2 = M.turnMultiplicity m₁ P₁.1 P₁.2)
    (hν' : M.turnMultiplicity m P'.1 P'.2 = M.turnMultiplicity m₁ P₁'.1 P₁'.2)
    (hpar : ∀ c, Odd (cableBase m c) ↔ Odd (cableBase m₁ c))
    (hoff : ∀ Q, Q ≠ M.point x → M.turnWords P.1 P.2 Q = M.turnWords P₁.1 P₁.2 Q)
    (hoff' : ∀ Q, Q ≠ M.point x → M.turnWords P'.1 P'.2 Q = M.turnWords P₁'.1 P₁'.2 Q)
    {τ τ' τ₁ τ₁' : Fin r → ℤ} (hτ : τ' = τ + if n = 0 then Pi.single i 1 else 0)
    (hτ₁ : τ₁ = τ - Pi.single x 1) (hτ₁' : τ₁' = τ' - Pi.single x 1)
    {g : M.turnObj k hP.1 hP.2 τ ⟶ M.turnObj k hP'.1 hP'.2 τ'}
    {g₁ : M.turnObj k hP₁.1 hP₁.2 τ₁ ⟶ M.turnObj k hP₁'.1 hP₁'.2 τ₁'}
    {s : M.turnObj k hP.1 hP.2 τ ⟶ M.turnObj k hP₁.1 hP₁.2 τ₁}
    {s' : M.turnObj k hP'.1 hP'.2 τ' ⟶ M.turnObj k hP₁'.1 hP₁'.2 τ₁'}
    (hg : IsStageMove (2 * M.stepLevel i n) _ _ (M.towerAfter_turnTower hP.1 hP.2 τ)
      (M.towerAfter_turnTower hP'.1 hP'.2 τ') g)
    (hg₁ : IsStageMove (2 * M.stepLevel i n) _ _ (M.towerAfter_turnTower hP₁.1 hP₁.2 τ₁)
      (M.towerAfter_turnTower hP₁'.1 hP₁'.2 τ₁') g₁)
    (hs : IsTopMove (2 * (M.point x).1) s) (hs' : IsTopMove (2 * (M.point x).1) s') :
    EqUpToUnit k (g ≫ s') (s ≫ g₁) ∧
      ((M.point x).1 = M.stepLevel i n ∨ (M.point x).1 = M.stepLevel i n + 1 →
        IsStageMove (2 * M.stepLevel i n) _ _ (M.towerAfter_turnTower hP.1 hP.2 τ)
          (M.towerAfter_turnTower hP₁'.1 hP₁'.2 τ₁') (g ≫ s')) := by
  obtain ⟨σ, hch, -⟩ := id hstep
  obtain ⟨σ₁, hch₁, -⟩ := id hstep₁
  obtain ⟨l, hl, -⟩ := segmentAt_eq_some.1 (hch 0 0 fun _ _ _ => rfl).segment
  obtain ⟨hxl, -⟩ := M.exists_point_strand x
  rw [M.stepLevel_eq hn] at hg hg₁ ⊢
  set j := ((M.path i)[n]).1
  set L := (M.point x).1
  let q : (Fin r → ℤ) → ℕ → ℤ := fun τ => M.levelShift fun c => -τ c
  have hmark : n = 0 → (M.point i).1 = j ∨ (M.point i).1 = j + 1 := by
    rintro rfl
    exact (M.path_layer i hn).2 (Or.inl rfl)
  have hshift : ∀ l, q τ l = q τ' l + (if n = 0 ∧ (M.point i).1 = l then 1 else 0) := fun l => by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [show τ = τ' - Pi.single i 1 by simp [hτ, h0]]
      simpa [q, h0] using M.levelShift_sub_single (i := i) τ' l
    · simp [hτ, h0.ne']
  have off : ∀ {τ τ' : Fin r → ℤ}, (∀ l, q τ l = q τ' l +
      (if n = 0 ∧ (M.point i).1 = l then 1 else 0)) →
      ∀ l, l ≠ j → l ≠ j + 1 → q τ l = q τ' l := fun h l h₁ h₂ => by
    rw [h l, if_neg fun e => ?_, add_zero]
    rcases hmark e.1 with e' | e' <;> omega
  have hshift₁ : ∀ l, q τ₁ l = q τ₁' l + (if n = 0 ∧ (M.point i).1 = l then 1 else 0) := fun l => by
    simp only [q, hτ₁, hτ₁', M.levelShift_sub_single]
    have := hshift l
    simp only [q] at this
    omega
  have hq : ∀ τ₀ : Fin r → ℤ, ∀ l, q (τ₀ - Pi.single x 1) l = q τ₀ l + if L = l then 1 else 0 :=
    fun τ₀ l => M.levelShift_sub_single (i := x) τ₀ l
  have h := (hch _ _ (off hshift)).congr_base T.isPath (base' := cableBase m₁) rfl
  have h₁ := hch₁ _ _ (off hshift₁)
  rw [hν, hν'] at h
  have hdeg : q τ j + q τ (j + 1) = q τ' j + q τ' (j + 1) + (if n = 0 then 1 else 0 : ℕ) := by
    rw [hshift, hshift]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rcases hmark h0 with e | e <;> simp [h0, e] <;> ring
    · simp [h0.ne']
  have hn₀ : ∀ a c, (belowMultiplicities u T.layers (cableBase m₁)
      (M.turnMultiplicity m₁ P₁.1 P₁.2) j).sum = a →
      towerAfter a (configBlock u T.layers (cableBase m₁) (M.turnMultiplicity m₁ P₁.1 P₁.2)
        (M.turnWords P.1 P.2) (q τ) l j) = c → _ :=
    fun a c ha hb => M.hasBlockNormal_step (k := k) hP hn hl hstep hfree
      (base' := cableBase m₁) rfl (q := q τ) (a := a) (c := c) (hν ▸ ha) (hν ▸ hb)
  simp only [hν, hν'] at hn₀
  have key : ∀ {S S' : List TowerStage}
      (_ : S = stateTower T.layers (cableBase m₁) (M.turnMultiplicity m₁ P₁.1 P₁.2)
        (configPieces u T.layers (cableBase m₁) (M.turnMultiplicity m₁ P₁.1 P₁.2)
          (M.turnWords P.1 P.2)) (q τ))
      (_ : S' = stateTower T.layers (cableBase m₁) (M.turnMultiplicity m₁ P₁'.1 P₁'.2)
        (configPieces u T.layers (cableBase m₁) (M.turnMultiplicity m₁ P₁'.1 P₁'.2)
          (M.turnWords P'.1 P'.2)) (q τ'))
      {hS : towerAfter u.length S = v.length} {hS' : towerAfter u.length S' = v.length}
      {g : towerArrow k u.length S hS ⟶ towerArrow k u.length S' hS'}
      {s : towerArrow k u.length S hS ⟶ M.turnObj k hP₁.1 hP₁.2 τ₁}
      {s' : towerArrow k u.length S' hS' ⟶ M.turnObj k hP₁'.1 hP₁'.2 τ₁'},
      IsStageMove (2 * j) S S' hS hS' g → IsTopMove (2 * L) s → IsTopMove (2 * L) s' →
      EqUpToUnit k (g ≫ s') (s ≫ g₁) ∧
        (L = j ∨ L = j + 1 →
          IsStageMove (2 * j) S _ hS (M.towerAfter_turnTower hP₁'.1 hP₁'.2 τ₁') (g ≫ s')) := by
    rintro S S' rfl rfl hS hS' g s s' hg hs hs'
    have off₁ : ∀ R : ℕ × ℕ, R.1 ≠ L → R ≠ M.point x := fun R hR e => hR (congrArg Prod.fst e)
    have qoff : ∀ τ₀ : Fin r → ℤ, ∀ l, l ≠ L → q τ₀ l = q (τ₀ - Pi.single x 1) l :=
      fun τ₀ l hl => by rw [hq, if_neg (Ne.symm hl), add_zero]
    by_cases hL : L = j ∨ L = j + 1
    · obtain ⟨a, b⟩ := h.topMove_square rfl h₁ hl
        (fun V hV => by
          rcases hV with rfl | rfl | rfl | rfl <;> exact M.exists_caps_cups_turnWords _ _)
        hL hL (fun R hR => hoff R (off₁ R hR)) (fun R hR => hoff' R (off₁ R hR))
        (fun l hl => hτ₁ ▸ qoff τ l hl) (fun l hl => hτ₁' ▸ qoff τ' l hl)
        (by rw [hτ₁, hq, if_pos rfl]) (by rw [hτ₁', hq, if_pos rfl]) hdeg
        (fun a c ha => ⟨hn₀ a c ha,
          M.hasBlockNormal_step (k := k) hP₁ hn hl hstep₁ hfree₁ rfl ha⟩) hg hg₁ hs hs'
      exact ⟨a, fun _ => b⟩
    · rw [not_or] at hL
      exact ⟨h.topMove_far rfl h₁ hl hL hxl (fun R hR => hoff R (off₁ R hR))
        (fun R hR => hoff' R (off₁ R hR)) (fun l hl => hτ₁ ▸ qoff τ l hl)
        (fun l hl => hτ₁' ▸ qoff τ' l hl) hdeg hn₀ hg hg₁ hs hs',
        fun e => absurd e (not_or.2 hL)⟩
  exact key (by rw [turnTower, hν]; exact stateTower_configPieces_congr T.isPath rfl hpar)
    (by rw [turnTower, hν']; exact stateTower_configPieces_congr T.isPath rfl hpar) hg hs hs'

end TangleMarking

end FoamCat

end
