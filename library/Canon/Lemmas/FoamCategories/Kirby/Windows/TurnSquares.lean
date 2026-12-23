/-
Two turns that run around their components in either order.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.ConfigSquares
import Canon.Lemmas.FoamCategories.Kirby.Windows.RunExists
import Canon.Lemmas.FoamCategories.Kirby.Windows.TurnSplit

/-!
# Steps of two turns commute

A step of each of two turns makes a square.  Every step has a split move; where its window holds
the circle of the other turn, not all nonzero maps of the window are such, and the square chooses
the moves that leave its first state.  In windows without circle all moves agree up to units.  So
two runs around components agree up to a unit in either order.

## Main definitions

* `FoamCat.TangleMarking.gridShift`: the shifts of the states of two runs from their births.

## Main results

* `FoamCat.TangleMarking.exists_turnSquare`: one square, with the moves that leave its start.
* `FoamCat.TangleMarking.eqUpToUnit_turnGrid`: two runs from their births.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

/-- A composite along a sequence, the first map apart. -/
theorem seqComp_succ' {C : Type*} [Category C] {X : ℕ → C} (f : ∀ n, X n ⟶ X (n + 1)) :
    ∀ n, seqComp f (n + 1) = f 0 ≫ seqComp (X := fun n => X (n + 1)) (fun n => f (n + 1)) n
  | 0 => (Category.id_comp _).trans (Category.comp_id _).symm
  | n + 1 => by
    rw [seqComp, seqComp_succ' f n, Category.assoc]
    rfl

/-- Composites of maps that agree up to units agree up to a unit. -/
theorem EqUpToUnit.seqComp {k : Type} [CommRing k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] {X : ℕ → C} {f g : ∀ n, X n ⟶ X (n + 1)} :
    ∀ N, (∀ n < N, EqUpToUnit k (f n) (g n)) →
      EqUpToUnit k (FoamCat.seqComp f N) (FoamCat.seqComp g N)
  | 0, _ => .refl _
  | N + 1, h =>
    (EqUpToUnit.seqComp N fun n hn => h n (hn.trans N.lt_succ_self)).comp (h N N.lt_succ_self)

/-- A local move out of a tower is one out of an equal tower. -/
theorem IsStageMove.of_source_eq {k : Type} [CommRing k] {n b pos : ℕ}
    {S S₀ S' : List TowerStage} (e : S₀ = S) {h₀ : towerAfter n S₀ = b} {hS : towerAfter n S = b}
    {hS' : towerAfter n S' = b} {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'}
    (hf : IsStageMove pos S S' hS hS' f) :
    IsStageMove pos S₀ S' h₀ hS'
      (eqToHom (C := (⟨n⟩ : TangleBicat k) ⟶ ⟨b⟩) (towerArrow_congr (k := k) e h₀ hS) ≫ f) := by
  subst e
  exact (Category.id_comp f).symm ▸ hf

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T) {k : Type}
  [Field k] {m : Fin r → ℕ}

/-- The second segment of a component lies in a layer next to the first. -/
theorem first_layer {t : Turn r} (ht : t.reach < (M.path t.comp).length) (h : t.reach = 1)
    {s : ℕ × ℕ} (hs : (M.path t.comp)[0]? = some s) :
    s.1 + 1 = ((M.path t.comp)[t.reach]).1 ∨ ((M.path t.comp)[t.reach]).1 + 1 = s.1 := by
  obtain ⟨h₀, rfl⟩ := List.getElem?_eq_some_iff.1 hs
  obtain ⟨σ, hσ, -, ht', -⟩ := M.exists_pathSegment t.comp ht
  obtain ⟨ρ, hρ, -, -, hh⟩ := M.exists_pathSegment t.comp h₀
  rw [h] at ht'
  obtain ⟨-, -, -, -, ⟨-, e, -⟩ | ⟨-, e, -⟩⟩ := exists_slots_of_sharedEnd (P := σ.tail)
    (fun e => by
      have := ((M.isCircuit t.comp).1.2.1.getElem_inj_iff).1 e
      omega) hσ hρ (Or.inl rfl) (Or.inr (hh.trans ht'.symm))
  · exact Or.inl e.symm
  · exact Or.inr e.symm

/-- A segment lies on one component only, once. -/
theorem path_getElem_inj {i i' : Fin r} {p q : ℕ} {hp : p < (M.path i).length}
    {hq : q < (M.path i').length} (h : (M.path i)[p] = (M.path i')[q]) : i = i' ∧ p = q := by
  obtain ⟨σ, hσ, hi, -⟩ := M.exists_pathSegment i hp
  obtain ⟨ρ, hρ, hi', -⟩ := M.exists_pathSegment i' hq
  rw [h, hρ] at hσ
  obtain rfl := Option.some_injective _ hσ
  obtain rfl := Option.some_injective _ (hi.symm.trans hi')
  exact ⟨rfl, ((M.isCircuit i).1.2.1.getElem_inj_iff).1 h⟩

/-- The shifts before and after a step, which takes one away at the mark at a birth. -/
theorem shift_step {i : Fin r} {n : ℕ} (hn : n < (M.path i).length) {q q' : ℕ → ℤ}
    (h : ∀ j, q j = q' j + if n = 0 ∧ (M.point i).1 = j then 1 else 0) :
    (∀ j, j ≠ ((M.path i)[n]).1 → j ≠ ((M.path i)[n]).1 + 1 → q j = q' j) ∧
      q ((M.path i)[n]).1 + q (((M.path i)[n]).1 + 1) =
        q' ((M.path i)[n]).1 + q' (((M.path i)[n]).1 + 1) + (if n = 0 then 1 else 0 : ℕ) := by
  have hmark := (M.path_layer i hn).2
  refine ⟨fun j h₁ h₂ => ?_, ?_⟩
  · rw [h j, if_neg, add_zero]
    rintro ⟨rfl, rfl⟩
    rcases hmark (Or.inl rfl) with e | e <;> omega
  · rw [h, h]
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · rcases hmark (Or.inl rfl) with e | e <;> simp [e] <;> ring
    · simp [hn'.ne']

section Square

variable {α β : Turn r} (hα : M.IsTurnOn m α) (hβ : M.IsTurnOn m β)
  (hab : α.comp = β.comp → α.capAt ≤ β.capAt ∧ α.cupAt ≤ β.cupAt)
  {α' β' : Turn r} (hα' : M.IsTurnOn m α') (hβ' : M.IsTurnOn m β') {τ τ' : Fin r → ℤ}

include hα hβ hab

/-- The step of the left turn as a change of configurations with a circle at a birth. -/
theorem exists_leftStep (hp : α.reach < (M.path α.comp).length)
    (hbirth : α.reach = 0 → α.capAt = α.cupAt) (hnext : α' = α.next)
    (hτ : ∀ j, M.levelShift (fun c => -τ c) j = M.levelShift (fun c => -τ' c) j +
      if α.reach = 0 ∧ (M.point α.comp).1 = j then 1 else 0) {j t : ℕ}
    (hs : (M.path α.comp)[α.reach] = (j, t)) :
    ∃ σ l, segmentAt T.layers (M.path α.comp)[α.reach] = some σ ∧ T.layers[j]? = some l ∧
      IsWindowChange u T.layers (cableBase m) (j, t) σ (M.turnMultiplicity m α β)
        (M.turnMultiplicity m α' β) (M.turnWords α β) (M.turnWords α' β)
        (M.levelShift fun c => -τ c) (M.levelShift fun c => -τ' c) ∧
      M.levelShift (fun c => -τ c) j + M.levelShift (fun c => -τ c) (j + 1) =
        M.levelShift (fun c => -τ' c) j + M.levelShift (fun c => -τ' c) (j + 1) +
          (if α.reach = 0 then 1 else 0 : ℕ) ∧
      let n := startMultiplicity j
        (belowMultiplicities u T.layers (cableBase m) (M.turnMultiplicity m α β) j)
        (aboveMultiplicities u T.layers (cableBase m) (M.turnMultiplicity m α β) (j + 1)) σ
      ∃ x, WordMove n (M.turnWords α' β σ.tail ++ M.turnWords α' β σ.head) x ∧
        CirclesIn n (M.turnWords α β σ.tail ++ M.turnWords α β σ.head) x
          (if α.reach = 0 then 1 else 0) := by
  subst hnext
  obtain ⟨σ, hσ, -⟩ := M.exists_pathSegment α.comp hp
  obtain ⟨l, hl, -⟩ := segmentAt_eq_some.1 hσ
  obtain ⟨h₁, h₂⟩ := M.shift_step hp hτ
  have hW := M.isWindowChange_left hα hβ hp hσ h₁
  have hx := M.exists_circles_left hα hβ hab hp hbirth hσ
  simp only [hs] at hl h₂ hW hx
  exact ⟨σ, l, hσ, hl, hW, h₂, hx⟩

/-- The step of the right turn as a change of configurations with a circle at a birth. -/
theorem exists_rightStep (hq : β.reach < (M.path β.comp).length)
    (hbirth : β.reach = 0 → β.capAt = β.cupAt) (hnext : β' = β.next)
    (hτ : ∀ j, M.levelShift (fun c => -τ c) j = M.levelShift (fun c => -τ' c) j +
      if β.reach = 0 ∧ (M.point β.comp).1 = j then 1 else 0) {j t : ℕ}
    (hs : (M.path β.comp)[β.reach] = (j, t)) :
    ∃ σ l, segmentAt T.layers (M.path β.comp)[β.reach] = some σ ∧ T.layers[j]? = some l ∧
      IsWindowChange u T.layers (cableBase m) (j, t) σ (M.turnMultiplicity m α β)
        (M.turnMultiplicity m α β') (M.turnWords α β) (M.turnWords α β')
        (M.levelShift fun c => -τ c) (M.levelShift fun c => -τ' c) ∧
      M.levelShift (fun c => -τ c) j + M.levelShift (fun c => -τ c) (j + 1) =
        M.levelShift (fun c => -τ' c) j + M.levelShift (fun c => -τ' c) (j + 1) +
          (if β.reach = 0 then 1 else 0 : ℕ) ∧
      let n := startMultiplicity j
        (belowMultiplicities u T.layers (cableBase m) (M.turnMultiplicity m α β) j)
        (aboveMultiplicities u T.layers (cableBase m) (M.turnMultiplicity m α β) (j + 1)) σ
      ∃ x, WordMove n (M.turnWords α β' σ.tail ++ M.turnWords α β' σ.head) x ∧
        CirclesIn n (M.turnWords α β σ.tail ++ M.turnWords α β σ.head) x
          (if β.reach = 0 then 1 else 0) := by
  subst hnext
  obtain ⟨σ, hσ, -⟩ := M.exists_pathSegment β.comp hq
  obtain ⟨l, hl, -⟩ := segmentAt_eq_some.1 hσ
  obtain ⟨h₁, h₂⟩ := M.shift_step hq hτ
  have hW := M.isWindowChange_right hα hβ hq hσ h₁
  have hx := M.exists_circles_right hα hβ hq (fun e => (hab e).1) hbirth hσ
  simp only [hs] at hl h₂ hW hx
  exact ⟨σ, l, hσ, hl, hW, h₂, hx⟩

/-- **Every step of the left turn has a split move**, and it agrees up to a unit with all local
moves if the other turn does not show a circle in the window. -/
theorem exists_splitMove_left (hp : α.reach < (M.path α.comp).length)
    (hbirth : α.reach = 0 → α.capAt = α.cupAt) (hnext : α' = α.next)
    (hτ : ∀ j, M.levelShift (fun c => -τ c) j = M.levelShift (fun c => -τ' c) j +
      if α.reach = 0 ∧ (M.point α.comp).1 = j then 1 else 0) :
    (∃ f : M.turnObj k hα hβ τ ⟶ M.turnObj k hα' hβ τ',
      IsSplitMove (2 * ((M.path α.comp)[α.reach]).1) f) ∧
    ((β.reach = 1 → ∀ s, (M.path β.comp)[0]? = some s → s.1 ≠ ((M.path α.comp)[α.reach]).1) →
      ∀ f g : M.turnObj k hα hβ τ ⟶ M.turnObj k hα' hβ τ',
        IsSplitMove (2 * ((M.path α.comp)[α.reach]).1) f →
          IsStageMove (2 * ((M.path α.comp)[α.reach]).1) _ _ (M.towerAfter_turnTower hα hβ τ)
              (M.towerAfter_turnTower hα' hβ τ') f ∧
            (IsStageMove (2 * ((M.path α.comp)[α.reach]).1) _ _ (M.towerAfter_turnTower hα hβ τ)
              (M.towerAfter_turnTower hα' hβ τ') g → EqUpToUnit k f g)) := by
  obtain ⟨⟨j, t⟩, hs⟩ : ∃ s, (M.path α.comp)[α.reach] = s := ⟨_, rfl⟩
  obtain ⟨σ, l, -, hl, hW, hsum, x, hx, hc⟩ := M.exists_leftStep hα hβ hab hp hbirth hnext hτ hs
  rw [hs]
  refine ⟨hW.exists_isSplitMove T.isPath hl rfl hx hc hsum (by split_ifs <;> omega),
    fun hfirst f g hf => ?_⟩
  have hfree := M.isCapsCups_layerThrough hα hβ hl fun a ha h1 s hs₀ e => by
    rcases ha with rfl | rfl
    · have := M.first_layer hp h1 hs₀
      simp only [hs] at this
      omega
    · exact hfirst h1 s hs₀ e
  have hf' := hW.isStageMove T.isPath hl rfl hx hc hsum hfree hf
  exact ⟨hf', hW.eqUpToUnit_moves T.isPath hl rfl hx hc hsum hfree hf'⟩

/-- **Every step of the right turn has a split move**, and it agrees up to a unit with all local
moves if the other turn does not show a circle in the window. -/
theorem exists_splitMove_right (hq : β.reach < (M.path β.comp).length)
    (hbirth : β.reach = 0 → β.capAt = β.cupAt) (hnext : β' = β.next)
    (hτ : ∀ j, M.levelShift (fun c => -τ c) j = M.levelShift (fun c => -τ' c) j +
      if β.reach = 0 ∧ (M.point β.comp).1 = j then 1 else 0) :
    (∃ f : M.turnObj k hα hβ τ ⟶ M.turnObj k hα hβ' τ',
      IsSplitMove (2 * ((M.path β.comp)[β.reach]).1) f) ∧
    ((α.reach = 1 → ∀ s, (M.path α.comp)[0]? = some s → s.1 ≠ ((M.path β.comp)[β.reach]).1) →
      ∀ f g : M.turnObj k hα hβ τ ⟶ M.turnObj k hα hβ' τ',
        IsSplitMove (2 * ((M.path β.comp)[β.reach]).1) f →
          IsStageMove (2 * ((M.path β.comp)[β.reach]).1) _ _ (M.towerAfter_turnTower hα hβ τ)
              (M.towerAfter_turnTower hα hβ' τ') f ∧
            (IsStageMove (2 * ((M.path β.comp)[β.reach]).1) _ _ (M.towerAfter_turnTower hα hβ τ)
              (M.towerAfter_turnTower hα hβ' τ') g → EqUpToUnit k f g)) := by
  obtain ⟨⟨j, t⟩, hs⟩ : ∃ s, (M.path β.comp)[β.reach] = s := ⟨_, rfl⟩
  obtain ⟨σ, l, -, hl, hW, hsum, x, hx, hc⟩ := M.exists_rightStep hα hβ hab hq hbirth hnext hτ hs
  rw [hs]
  refine ⟨hW.exists_isSplitMove T.isPath hl rfl hx hc hsum (by split_ifs <;> omega),
    fun hfirst f g hf => ?_⟩
  have hfree := M.isCapsCups_layerThrough hα hβ hl fun a ha h1 s hs₀ e => by
    rcases ha with rfl | rfl
    · exact hfirst h1 s hs₀ e
    · have := M.first_layer hq h1 hs₀
      simp only [hs] at this
      omega
  have hf' := hW.isStageMove T.isPath hl rfl hx hc hsum hfree hf
  exact ⟨hf', hW.eqUpToUnit_moves T.isPath hl rfl hx hc hsum hfree hf'⟩

end Square

section Steps

variable {α β : Turn r} (hα : M.IsTurnOn m α) (hβ : M.IsTurnOn m β)
  (hab : α.comp = β.comp → α.capAt ≤ β.capAt ∧ α.cupAt ≤ β.cupAt)
  (hp : α.reach < (M.path α.comp).length) (hq : β.reach < (M.path β.comp).length)
  (hbα : α.reach = 0 → α.capAt = α.cupAt) (hbβ : β.reach = 0 → β.capAt = β.cupAt)
  {αs βs : Bool → Turn r} (eα : ∀ a, αs a = α.step a) (eβ : ∀ b, βs b = β.step b)
  (hA : ∀ a, M.IsTurnOn m (αs a)) (hB : ∀ b, M.IsTurnOn m (βs b))
  {s : Bool → Bool → Fin r → ℤ} {Q₀ : ℕ → ℤ}
  (hs : ∀ a b j, M.levelShift (fun c => -s a b c) j = Q₀ j +
    (if (αs a).reach = 0 ∧ (M.point α.comp).1 = j then 1 else 0) +
    if (βs b).reach = 0 ∧ (M.point β.comp).1 = j then 1 else 0)

include hα hβ hab hp hq hbα hbβ eα eβ hs

/-- **The square of a step of each turn**: some split moves that leave its start commute up to a
unit with all split moves that reach its end. -/
theorem exists_turnSquare :
    ∃ (F : M.turnObj k (hA false) (hB false) (s false false) ⟶
        M.turnObj k (hA true) (hB false) (s true false))
      (E : M.turnObj k (hA false) (hB false) (s false false) ⟶
        M.turnObj k (hA false) (hB true) (s false true)),
      IsSplitMove (2 * ((M.path α.comp)[α.reach]).1) F ∧
      IsSplitMove (2 * ((M.path β.comp)[β.reach]).1) E ∧
      ∀ (f₂ : M.turnObj k (hA true) (hB false) (s true false) ⟶
          M.turnObj k (hA true) (hB true) (s true true))
        (e₁ : M.turnObj k (hA false) (hB true) (s false true) ⟶
          M.turnObj k (hA true) (hB true) (s true true)),
        IsSplitMove (2 * ((M.path β.comp)[β.reach]).1) f₂ →
        IsSplitMove (2 * ((M.path α.comp)[α.reach]).1) e₁ →
          EqUpToUnit k (F ≫ f₂) (E ≫ e₁) := by
  obtain rfl : αs = α.step := funext eα
  obtain rfl : βs = β.step := funext eβ
  clear eα eβ
  have habA : ∀ a b, (α.step a).comp = (β.step b).comp →
      (α.step a).capAt ≤ (β.step b).capAt ∧ (α.step a).cupAt ≤ (β.step b).cupAt := fun a b => by
    cases a <;> cases b <;> exact hab
  have τL : ∀ c j, M.levelShift (fun i => -s false c i) j = M.levelShift (fun i => -s true c i) j +
      if α.reach = 0 ∧ (M.point α.comp).1 = j then 1 else 0 := fun c j => by
    rw [hs, hs]
    simp only [cond_false, cond_true, Turn.next, Nat.add_one_ne_zero, false_and, if_false,
      add_zero]
    ring
  have τR : ∀ a j, M.levelShift (fun i => -s a false i) j = M.levelShift (fun i => -s a true i) j +
      if β.reach = 0 ∧ (M.point β.comp).1 = j then 1 else 0 := fun a j => by
    rw [hs, hs]
    simp only [cond_false, cond_true, Turn.next, Nat.add_one_ne_zero, false_and, if_false,
      add_zero]
  have fL := fun c => M.exists_splitMove_left (k := k) (α := α) (β := β.step c) hα (hB c)
    (habA false c) (hA true) hp hbα rfl (τL c)
  have fR := fun a => M.exists_splitMove_right (k := k) (α := α.step a) (β := β) (hA a) hβ
    (habA a false) (hB true) hq hbβ rfl (τR a)
  obtain ⟨⟨j, t⟩, hj⟩ : ∃ x, (M.path α.comp)[α.reach] = x := ⟨_, rfl⟩
  obtain ⟨⟨j', t'⟩, hj'⟩ : ∃ x, (M.path β.comp)[β.reach] = x := ⟨_, rfl⟩
  -- where the next turn shows its circle
  have nα : α.next.reach = 1 → ∀ x, (M.path α.comp)[0]? = some x → x.1 = j := fun e x hx => by
    have h₀ : α.reach = 0 := by simp only at e; omega
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 hx
    simp only [h₀] at hj
    rw [hj]
  have nβ : β.next.reach = 1 → ∀ x, (M.path β.comp)[0]? = some x → x.1 = j' := fun e x hx => by
    have h₀ : β.reach = 0 := by simp only at e; omega
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 hx
    simp only [h₀] at hj'
    rw [hj']
  have oα : α.reach = 1 → ∀ x, (M.path α.comp)[0]? = some x → x.1 + 1 = j ∨ j + 1 = x.1 :=
    fun e x hx => by simpa [hj] using M.first_layer hp e hx
  have oβ : β.reach = 1 → ∀ x, (M.path β.comp)[0]? = some x → x.1 + 1 = j' ∨ j' + 1 = x.1 :=
    fun e x hx => by simpa [hj'] using M.first_layer hq e hx
  simp only [hj, hj'] at fL fR ⊢
  obtain ⟨σ, hσ, -⟩ := M.exists_pathSegment α.comp hp
  obtain ⟨σ', hσ', -⟩ := M.exists_pathSegment β.comp hq
  have L : ∀ c, IsWindowChange u T.layers (cableBase m) (j, t) σ
      (M.turnMultiplicity m α (β.step c)) (M.turnMultiplicity m α.next (β.step c))
      (M.turnWords α (β.step c)) (M.turnWords α.next (β.step c))
      (M.levelShift fun i => -s false c i) (M.levelShift fun i => -s true c i) := fun c => by
    obtain ⟨_, _, hσ₁, -, hW, -⟩ := M.exists_leftStep (α := α) (β := β.step c) hα (hB c)
      (habA false c) hp hbα rfl (τL c) hj
    obtain rfl := Option.some_injective _ (hσ.symm.trans hσ₁)
    exact hW
  have R : ∀ a, IsWindowChange u T.layers (cableBase m) (j', t') σ'
      (M.turnMultiplicity m (α.step a) β) (M.turnMultiplicity m (α.step a) β.next)
      (M.turnWords (α.step a) β) (M.turnWords (α.step a) β.next)
      (M.levelShift fun i => -s a false i) (M.levelShift fun i => -s a true i) := fun a => by
    obtain ⟨_, _, hσ₁, -, hW, -⟩ := M.exists_rightStep (α := α.step a) (β := β) (hA a) hβ
      (habA a false) hq hbβ rfl (τR a) hj'
    obtain rfl := Option.some_injective _ (hσ'.symm.trans hσ₁)
    exact hW
  obtain ⟨l, hl, -⟩ := segmentAt_eq_some.1 (L false).segment
  obtain ⟨l', hl', -⟩ := segmentAt_eq_some.1 (R false).segment
  have dL : ∀ c, ∃ x, WordMove _ _ x ∧ CirclesIn _ _ x _ := fun c =>
    M.exists_circles_left hα (hB c) (habA false c) hp hbα hσ
  have dR : ∀ a, ∃ x, WordMove _ _ x ∧ CirclesIn _ _ x _ := fun a =>
    M.exists_circles_right (hA a) hβ hq (fun e => (habA a false e).1) hbβ hσ'
  simp only [hj] at dL hl
  simp only [hj'] at dR hl'
  have sL := fun c => (M.shift_step hp (τL c)).2
  have sR := fun a => (M.shift_step hq (τR a)).2
  simp only [hj] at sL
  simp only [hj'] at sR
  have d₁ : (if α.reach = 0 then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega
  have d₂ : (if β.reach = 0 then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega
  by_cases hfar : j + 1 < j' ∨ j' + 1 < j
  · -- layers apart
    obtain ⟨F, hF⟩ := (fL false).1
    obtain ⟨E, hE⟩ := (fR false).1
    refine ⟨F, E, hF, hE, fun f₂ e₁ hf₂ he₁ => ?_⟩
    have mF := ((fL false).2 (fun e x hx => by have := oβ e x hx; omega) F F hF).1
    have mE := ((fR false).2 (fun e x hx => by have := oα e x hx; omega) E E hE).1
    have mf := ((fR true).2 (fun e x hx => by have := nα e x hx; omega) f₂ f₂ hf₂).1
    have me := ((fL true).2 (fun e x hx => by have := nβ e x hx; omega) e₁ e₁ he₁).1
    obtain ⟨x, hx, hc⟩ := dL false
    obtain ⟨x', hx', hc'⟩ := dR false
    have free : ∀ {J : ℕ} {L : TangleLayer r}, T.layers[J]? = some L → J = j ∨ J = j' →
        ∀ p ∈ layerThrough L (configPieces u T.layers (cableBase m) (M.turnMultiplicity m α β)
          (M.turnWords α β) J) (configPieces u T.layers (cableBase m) (M.turnMultiplicity m α β)
          (M.turnWords α β) (J + 1)), IsCapsCups p.1 p.2 := fun hL hJ =>
      M.isCapsCups_layerThrough hα hβ hL fun a ha h1 y hy e => by
        rcases ha with rfl | rfl
        · have := oα h1 y hy; omega
        · have := oβ h1 y hy; omega
    rcases hfar with hlt | hlt
    · exact IsWindowChange.eqUpToUnit_far (k := k) T.isPath rfl
        (ν := fun a b => M.turnMultiplicity m (α.step a) (β.step b))
        (W := fun a b => M.turnWords (α.step a) (β.step b))
        (q := fun a b => M.levelShift fun i => -s a b i)
        (hS := fun a b => M.towerAfter_turnTower (hA a) (hB b) (s a b))
        L R hlt hl hl' hx hc (sL false) (free hl (Or.inl rfl)) hx' hc' (sR false)
        (free hl' (Or.inr rfl)) mF mf mE me
    · exact (IsWindowChange.eqUpToUnit_far (k := k) T.isPath rfl
        (ν := fun b a => M.turnMultiplicity m (α.step a) (β.step b))
        (W := fun b a => M.turnWords (α.step a) (β.step b))
        (q := fun b a => M.levelShift fun i => -s a b i)
        (hS := fun b a => M.towerAfter_turnTower (hA a) (hB b) (s a b))
        R L hlt hl' hl hx' hc' (sR false) (free hl' (Or.inr rfl)) hx hc (sL false)
        (free hl (Or.inl rfl)) mE me mF mf).symm
  by_cases hsame : j = j'
  · -- one layer
    subst hsame
    obtain rfl : l = l' := Option.some_injective _ (hl.symm.trans hl')
    obtain ⟨F, hF⟩ := (fL false).1
    obtain ⟨E, hE⟩ := (fR false).1
    refine ⟨F, E, hF, hE, fun f₂ e₁ hf₂ he₁ => ?_⟩
    have free := M.isCapsCups_layerThrough hα hβ hl fun a ha h1 y hy e => by
      rcases ha with rfl | rfl
      · have := oα h1 y hy; omega
      · have := oβ h1 y hy; omega
    obtain ⟨x, hx, hc⟩ := dL false
    obtain ⟨x', hx', hc'⟩ := dR true
    have key : ∃ T₀, CircledSegments (layerThrough l
        (configPieces u T.layers (cableBase m) (M.turnMultiplicity m α β) (M.turnWords α β) j)
        (configPieces u T.layers (cableBase m) (M.turnMultiplicity m α β) (M.turnWords α β)
          (j + 1))) T₀ ((if α.reach = 0 then 1 else 0) + if β.reach = 0 then 1 else 0) ∧
        SideMove T₀ (layerThrough l
        (configPieces u T.layers (cableBase m) (M.turnMultiplicity m α.next β.next)
          (M.turnWords α.next β.next) j)
        (configPieces u T.layers (cableBase m) (M.turnMultiplicity m α.next β.next)
          (M.turnWords α.next β.next) (j + 1))) := by
      by_cases ht : t = t'
      · subst ht
        obtain ⟨hij, hpq⟩ := M.path_getElem_inj (hj.trans hj'.symm)
        obtain rfl : σ = σ' := Option.some_injective _ ((hj ▸ hσ).symm.trans (hj' ▸ hσ'))
        have hW : IsWindowChange u T.layers (cableBase m) (j, t) σ (M.turnMultiplicity m α β)
            (M.turnMultiplicity m α.next β.next) (M.turnWords α β) (M.turnWords α.next β.next)
            (M.levelShift fun i => -s false false i) (M.levelShift fun i => -s true true i) :=
          { config := (L false).config
            config' := (R true).config'
            segment := (L false).segment
            words_eq := fun P h h' => ((L false).words_eq P h h').trans ((R true).words_eq P h h')
            mult_eq := fun P h => ((L false).mult_eq P h).trans ((R true).mult_eq P h)
            shift_eq := fun i h h' => ((L false).shift_eq i h h').trans ((R true).shift_eq i h h') }
        by_cases h₀ : α.reach = 0
        · obtain ⟨w, hw, hcw⟩ := M.exists_circles_births hα hβ hab hij h₀ (hpq ▸ h₀) (hbα h₀)
            (hbβ (hpq ▸ h₀)) (s := (j, t))
            (by simpa [h₀] using (List.getElem?_eq_getElem hp).trans (congrArg some hj)) (hj ▸ hσ)
          simpa [h₀, (hpq ▸ h₀ : β.reach = 0)] using hW.exists_circled T.isPath hl hw hcw
        · obtain ⟨e₁, e₂⟩ := (L false).outside_eq
          simp only [cond_false, cond_true] at e₁ e₂ hx' hc'
          rw [← e₁, ← e₂] at hx' hc'
          rw [if_neg h₀] at hc ⊢
          rw [if_neg (hpq ▸ h₀)] at hc' ⊢
          cases hc'
          cases hc
          exact hW.exists_circled T.isPath hl (hx'.trans hx) .refl
      · exact (L false).exists_circled_both T.isPath (R true) ht hl hx hc hx' hc'
    obtain ⟨T₀, hc₀, hm₀⟩ := key
    exact IsWindowChange.eqUpToUnit_sameLayer (k := k) rfl
      (ν := fun a b => M.turnMultiplicity m (α.step a) (β.step b))
      (W := fun a b => M.turnWords (α.step a) (β.step b))
      (q := fun a b => M.levelShift fun i => -s a b i)
      (hS := fun a b => M.towerAfter_turnTower (hA a) (hB b) (s a b))
      L R hl hc₀ hm₀
      (by
        have := sL false
        have := sR true
        push_cast at *
        simp only [cond_false, cond_true] at *
        omega)
      free hF hf₂ hE he₁
  -- neighbouring layers
  obtain ⟨f₀, hf₀⟩ := (fR true).1
  obtain ⟨g₀, hg₀⟩ := (fL true).1
  have cR : (α.step true).reach = 1 →
      ∀ x, (M.path (α.step true).comp)[0]? = some x → x.1 ≠ j' :=
    fun e x hx => by have := nα e x hx; omega
  have cL : (β.step true).reach = 1 →
      ∀ x, (M.path (β.step true).comp)[0]? = some x → x.1 ≠ j :=
    fun e x hx => by have := nβ e x hx; omega
  have mf := ((fR true).2 cR f₀ f₀ hf₀).1
  have mg := ((fL true).2 cL g₀ g₀ hg₀).1
  have freeL := M.isCapsCups_layerThrough hα (hB true) hl fun a ha h1 y hy e => by
    rcases ha with rfl | rfl
    · have := oα h1 y hy; omega
    · exact cL h1 y hy e
  have freeR := M.isCapsCups_layerThrough (hA true) hβ hl' fun a ha h1 y hy e => by
    rcases ha with rfl | rfl
    · exact cR h1 y hy e
    · have := oβ h1 y hy; omega
  have finish : ∀ {F : M.turnObj k (hA false) (hB false) (s false false) ⟶
        M.turnObj k (hA true) (hB false) (s true false)}
      {E : M.turnObj k (hA false) (hB false) (s false false) ⟶
        M.turnObj k (hA false) (hB true) (s false true)},
      EqUpToUnit k (F ≫ f₀) (E ≫ g₀) → ∀ f₂ e₁, IsSplitMove (2 * j') f₂ →
        IsSplitMove (2 * j) e₁ → EqUpToUnit k (F ≫ f₂) (E ≫ e₁) :=
    fun he f₂ e₁ hf₂ he₁ => ((((fR true).2 cR f₂ f₀ hf₂).2 mf).comp_left _).trans
      (he.trans ((((fL true).2 cL e₁ g₀ he₁).2 mg).symm.comp_left _))
  have hmid : ∀ J, M.levelShift (fun i => -s true true i) J +
      M.levelShift (fun i => -s false false i) J =
      M.levelShift (fun i => -s true false i) J + M.levelShift (fun i => -s false true i) J :=
    fun J => by rw [hs, hs, hs, hs]; ring
  obtain hup | hdown : j' = j + 1 ∨ j = j' + 1 := by omega
  · subst hup
    obtain ⟨w, hw⟩ := M.exists_circles_leftHalf hα hβ hab hp hq hσ hσ' hbα
    obtain ⟨w', hw'⟩ := M.exists_circles_rightHalf hα hβ hp hq hσ hσ' (fun e => (hab e).1) hbβ
    simp only [hj] at hw
    simp only [hj'] at hw'
    obtain ⟨F, E, hF, hE, he⟩ := IsSplitSquare.exists_square (k := k) T.isPath rfl
      (ν := fun a b => M.turnMultiplicity m (α.step a) (β.step b))
      (W := fun a b => M.turnWords (α.step a) (β.step b))
      (q := fun a b => M.levelShift fun i => -s a b i)
      (hS := fun a b => M.towerAfter_turnTower (hA a) (hB b) (s a b))
      (M.isSplitSquare_left_right hα hβ hab hp hq hσ hσ' hj hj') L R hl hl' d₁ d₂ ⟨w, hw⟩
      ⟨w', hw'⟩ (dL true) (dR true) (sL false) (sR false) (hmid _) freeL freeR mf mg
    exact ⟨F, E, hF, hE, finish he⟩
  · subst hdown
    obtain ⟨w, hw⟩ := M.exists_circles_rightHalf hα hβ hp hq hσ hσ' (fun e => (hab e).1) hbβ
    obtain ⟨w', hw'⟩ := M.exists_circles_leftHalf hα hβ hab hp hq hσ hσ' hbα
    simp only [hj'] at hw
    simp only [hj] at hw'
    obtain ⟨E, F, hE, hF, he⟩ := IsSplitSquare.exists_square (k := k) T.isPath rfl
      (ν := fun b a => M.turnMultiplicity m (α.step a) (β.step b))
      (W := fun b a => M.turnWords (α.step a) (β.step b))
      (q := fun b a => M.levelShift fun i => -s a b i)
      (hS := fun b a => M.towerAfter_turnTower (hA a) (hB b) (s a b))
      (M.isSplitSquare_right_left hα hβ hab hp hq hσ' hσ hj' hj) R L hl' hl d₂ d₁ ⟨w, hw⟩
      ⟨w', hw'⟩ (dR true) (dL true) (sR false) (sL false)
      ((hmid _).trans (add_comm _ _)) freeR freeL mg mf
    exact ⟨F, E, hF, hE, finish he.symm⟩

end Steps

section Grid

variable {i i' : Fin r} {a c : ℕ}

/-- The shifts of the states of two runs that end at the shifts `τ`: one less at a component whose
turn is not born yet. -/
def gridShift (τ : Fin r → ℤ) (i i' : Fin r) : ℕ → ℕ → Fin r → ℤ
  | 0, 0 => τ - Pi.single i' 1 - Pi.single i 1
  | _ + 1, 0 => τ - Pi.single i' 1
  | 0, _ + 1 => τ - Pi.single i 1
  | _ + 1, _ + 1 => τ

theorem levelShift_gridShift (τ : Fin r → ℤ) (p q j : ℕ) :
    M.levelShift (fun l => -gridShift τ i i' p q l) j = M.levelShift (fun l => -τ l) j +
      (if p = 0 ∧ (M.point i).1 = j then 1 else 0) +
      if q = 0 ∧ (M.point i').1 = j then 1 else 0 := by
  have e : ∀ (σ : Fin r → ℤ) (x : Fin r), (fun l => -((σ - Pi.single x 1 : Fin r → ℤ) l)) =
      fun l => -σ l + if l = x then 1 else 0 := fun σ x => by
    funext l
    simp only [Pi.sub_apply, Pi.single_apply]
    split_ifs <;> ring
  cases p <;> cases q <;> simp only [gridShift, e, M.levelShift_add] <;> simp [add_right_comm]

variable (ha : a ≤ m i) (hc : c ≤ m i')

/-- The state of two runs from their births. -/
abbrev gridObj (k : Type) [CommRing k] (τ : Fin r → ℤ) (p q : ℕ) :
    (⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩ :=
  M.turnObj k (M.isTurnOn_runTurn (i := i) ha ha p) (M.isTurnOn_runTurn (i := i') hc hc q)
    (gridShift τ i i' p q)

/-- **Moves on all edges of the grid** with squares that commute up to units; along a side where
the other turn shows no circle they agree up to units with all local moves. -/
theorem exists_gridMoves (hac : i = i' → a ≤ c) (τ : Fin r → ℤ) :
    ∃ (f : ∀ p q, M.gridObj ha hc k τ p q ⟶ M.gridObj ha hc k τ (p + 1) q)
      (e : ∀ p q, M.gridObj ha hc k τ p q ⟶ M.gridObj ha hc k τ p (q + 1)),
      (∀ p q, p < (M.path i).length → q < (M.path i').length →
        EqUpToUnit k (f p q ≫ e (p + 1) q) (e p q ≫ f p (q + 1))) ∧
      (∀ p q, p < (M.path i).length → (M.runTurn i' c c q).reach ≠ 1 →
        ∀ g, IsStageMove (2 * M.stepLevel i p) _ _
          (M.towerAfter_turnTower (M.isTurnOn_runTurn ha ha p) (M.isTurnOn_runTurn hc hc q)
            (gridShift τ i i' p q))
          (M.towerAfter_turnTower (M.isTurnOn_runTurn ha ha (p + 1)) (M.isTurnOn_runTurn hc hc q)
            (gridShift τ i i' (p + 1) q)) g → EqUpToUnit k (f p q) g) ∧
      ∀ p q, q < (M.path i').length → (M.runTurn i a a p).reach ≠ 1 →
        ∀ g, IsStageMove (2 * M.stepLevel i' q) _ _
          (M.towerAfter_turnTower (M.isTurnOn_runTurn ha ha p) (M.isTurnOn_runTurn hc hc q)
            (gridShift τ i i' p q))
          (M.towerAfter_turnTower (M.isTurnOn_runTurn ha ha p) (M.isTurnOn_runTurn hc hc (q + 1))
            (gridShift τ i i' p (q + 1))) g → EqUpToUnit k (e p q) g := by

  let A := M.runTurn i a a
  let B := M.runTurn i' c c
  have hA : ∀ p, M.IsTurnOn m (A p) := M.isTurnOn_runTurn ha ha
  have hB : ∀ q, M.IsTurnOn m (B q) := M.isTurnOn_runTurn hc hc
  have rA : ∀ {p}, p ≤ (M.path i).length → (A p).reach = p := fun h => min_eq_left h
  have rB : ∀ {q}, q ≤ (M.path i').length → (B q).reach = q := fun h => min_eq_left h
  have nA : ∀ {p}, p < (M.path i).length → A (p + 1) = (A p).next := fun {p} h => by
    simp [A, runTurn, min_eq_left h.le, min_eq_left (show p + 1 ≤ (M.path i).length from h)]
  have nB : ∀ {q}, q < (M.path i').length → B (q + 1) = (B q).next := fun {q} h => by
    simp [B, runTurn, min_eq_left h.le, min_eq_left (show q + 1 ≤ (M.path i').length from h)]
  have hab : ∀ p q, (A p).comp = (B q).comp → (A p).capAt ≤ (B q).capAt ∧
      (A p).cupAt ≤ (B q).cupAt := fun _ _ e => ⟨hac e, hac e⟩
  let Q := fun j => M.levelShift (fun l => -τ l) j
  let G := fun p q => M.gridObj ha hc k τ p q
  have pA : ∀ {p} (h : p < (M.path i).length), (A p).reach < (M.path (A p).comp).length :=
    fun h => by rw [rA h.le]; exact h
  have pB : ∀ {q} (h : q < (M.path i').length), (B q).reach < (M.path (B q).comp).length :=
    fun h => by rw [rB h.le]; exact h
  have eA : ∀ {p} (h : p < (M.path i).length),
      ((M.path (A p).comp)[(A p).reach]'(pA h)).1 = M.stepLevel i p := fun h => by
    simp [A, runTurn, M.stepLevel_eq h, min_eq_left h.le]
  have eB : ∀ {q} (h : q < (M.path i').length),
      ((M.path (B q).comp)[(B q).reach]'(pB h)).1 = M.stepLevel i' q := fun h => by
    simp [B, runTurn, M.stepLevel_eq h, min_eq_left h.le]
  have tA : ∀ {p} (_ : p < (M.path i).length) (q j : ℕ),
      M.levelShift (fun l => -gridShift τ i i' p q l) j =
        M.levelShift (fun l => -gridShift τ i i' (p + 1) q l) j +
          if (A p).reach = 0 ∧ (M.point (A p).comp).1 = j then 1 else 0 := fun h q j => by
    rw [rA h.le, M.levelShift_gridShift, M.levelShift_gridShift]
    simp [A, runTurn]
    ring
  have tB : ∀ {q} (_ : q < (M.path i').length) (p j : ℕ),
      M.levelShift (fun l => -gridShift τ i i' p q l) j =
        M.levelShift (fun l => -gridShift τ i i' p (q + 1) l) j +
          if (B q).reach = 0 ∧ (M.point (B q).comp).1 = j then 1 else 0 := fun h p j => by
    rw [rB h.le, M.levelShift_gridShift, M.levelShift_gridShift]
    simp [B, runTurn]
  have oA := fun {p} (h : p < (M.path i).length) q =>
    eA h ▸ M.exists_splitMove_left (k := k) (τ := gridShift τ i i' p q)
      (τ' := gridShift τ i i' (p + 1) q) (hA p) (hB q) (hab p q) (hA (p + 1)) (pA h)
      (fun _ => rfl) (nA h) (tA h q)
  have oB := fun {q} (h : q < (M.path i').length) p =>
    eB h ▸ M.exists_splitMove_right (k := k) (τ := gridShift τ i i' p q)
      (τ' := gridShift τ i i' p (q + 1)) (hA p) (hB q) (hab p q) (hB (q + 1)) (pB h)
      (fun _ => rfl) (nB h) (tB h p)
  have hedge : ∀ p q, ∃ (f : G p q ⟶ G (p + 1) q) (e : G p q ⟶ G p (q + 1)),
      (p < (M.path i).length → IsSplitMove (2 * M.stepLevel i p) f) ∧
      (q < (M.path i').length → IsSplitMove (2 * M.stepLevel i' q) e) ∧
      (p < (M.path i).length → q < (M.path i').length →
        ∀ (f₂ : G (p + 1) q ⟶ G (p + 1) (q + 1)) (e₁ : G p (q + 1) ⟶ G (p + 1) (q + 1)),
          IsSplitMove (2 * M.stepLevel i' q) f₂ → IsSplitMove (2 * M.stepLevel i p) e₁ →
            EqUpToUnit k (f ≫ f₂) (e ≫ e₁)) := by
    intro p q
    by_cases h : p < (M.path i).length <;> by_cases h' : q < (M.path i').length
    · obtain ⟨F, E, hF, hE, hsq⟩ := M.exists_turnSquare (k := k) (hA p) (hB q) (hab p q) (pA h)
        (pB h') (fun _ => rfl) (fun _ => rfl)
        (αs := fun b => A (cond b (p + 1) p)) (βs := fun b => B (cond b (q + 1) q))
        (fun b => by cases b; exacts [rfl, nA h]) (fun b => by cases b; exacts [rfl, nB h'])
        (fun b => hA _) (fun b => hB _)
        (s := fun b b' => gridShift τ i i' (cond b (p + 1) p) (cond b' (q + 1) q)) (Q₀ := Q)
        (fun b b' j => by
          rw [M.levelShift_gridShift]
          cases b <;> cases b' <;>
            simp [Q, A, B, runTurn, min_eq_left h.le, min_eq_left h'.le,
              min_eq_left (show p + 1 ≤ (M.path i).length from h),
              min_eq_left (show q + 1 ≤ (M.path i').length from h')])
      simp only [eA h] at hF hsq
      simp only [eB h'] at hE hsq
      exact ⟨F, E, fun _ => hF, fun _ => hE, fun _ _ => hsq⟩
    · obtain ⟨f, hf⟩ := (oA h q).1
      exact ⟨f, 0, fun _ => hf, fun e => absurd e h', fun _ e => absurd e h'⟩
    · obtain ⟨e, he⟩ := (oB h' p).1
      exact ⟨0, e, fun e => absurd e h, fun _ => he, fun e => absurd e h⟩
    · exact ⟨0, 0, fun e => absurd e h, fun e => absurd e h', fun e => absurd e h⟩
  choose f e hf he hsq using hedge
  exact ⟨f, e, fun p q h h' => hsq p q h h' _ _ (he _ _ h') (hf _ _ h),
    fun p q h hq g hg => ((oA h q).2 (fun e => absurd e hq) _ g (hf p q h)).2 hg,
    fun p q h hp g hg => ((oB h p).2 (fun e => absurd e hp) _ g (he p q h)).2 hg⟩

variable
  {F₀ : M.TurnRun k m i (M.leftPairs i a a (M.runTurn i' c c 0))
    (M.isTurnOn_leftPairs ha ha (M.isTurnOn_runTurn hc hc 0))}
  {F₁ : M.TurnRun k m i (M.leftPairs i a a (M.runTurn i' c c ((M.path i').length - 1 + 1)))
    (M.isTurnOn_leftPairs ha ha (M.isTurnOn_runTurn hc hc _))}
  {G₀ : M.TurnRun k m i' (M.rightPairs i' c c (M.runTurn i a a 0))
    (M.isTurnOn_rightPairs hc hc (M.isTurnOn_runTurn ha ha 0))}
  {G₁ : M.TurnRun k m i' (M.rightPairs i' c c (M.runTurn i a a ((M.path i).length - 1 + 1)))
    (M.isTurnOn_rightPairs hc hc (M.isTurnOn_runTurn ha ha _))}

/-- **Two turns go around in either order**: the first halves of two cups agree up to a unit. -/
theorem eqUpToUnit_turnGrid (hac : i = i' → a ≤ c) (hF₀ : F₀.IsRun) (hF₁ : F₁.IsRun)
    (hG₀ : G₀.IsRun) (hG₁ : G₁.IsRun) (τ : Fin r → ℤ) :
    EqUpToUnit k (F₀.cupPart (τ - Pi.single i' 1) ≫ G₁.cupPart τ)
      (eqToHom (congrArg (M.turnObj k _ _) (sub_right_comm τ (Pi.single i' 1) (Pi.single i 1))) ≫
        G₀.cupPart (τ - Pi.single i 1) ≫ F₁.cupPart τ) := by
  have hL := M.one_lt_length_path i
  have hL' := M.one_lt_length_path i'
  obtain ⟨f, e, hsq, hf, he⟩ := M.exists_gridMoves (k := k) ha hc hac τ
  have grid := eqUpToUnit_seqComp_grid (k := k) (G := M.gridObj ha hc k τ) (fun q p => f p q) e
    ((M.path i).length - 1 + 1) ((M.path i').length - 1 + 1)
    fun p hp q hq => hsq p q (by omega) (by omega)
  rw [seqComp_succ', seqComp_succ', seqComp_succ', seqComp_succ'] at grid
  have zA : (M.runTurn i a a 0).reach ≠ 1 := by simp [runTurn]
  have zB : (M.runTurn i' c c 0).reach ≠ 1 := by simp [runTurn]
  have lA : (M.runTurn i a a ((M.path i).length - 1 + 1)).reach ≠ 1 := by simp [runTurn]; omega
  have lB : (M.runTurn i' c c ((M.path i').length - 1 + 1)).reach ≠ 1 := by
    simp [runTurn]; omega
  -- the four sides
  have bF₀ : EqUpToUnit k (f 0 0) (F₀.birth (τ - Pi.single i' 1)) :=
    hf 0 0 (by omega) zB _ (hF₀.birth_move _)
  have cF₀ : EqUpToUnit k (seqComp (X := fun p => M.gridObj ha hc k τ (p + 1) 0)
      (fun p => f (p + 1) 0) ((M.path i).length - 1)) (F₀.carry (τ - Pi.single i' 1)) :=
    EqUpToUnit.seqComp (k := k) (X := fun p => M.gridObj ha hc k τ (p + 1) 0)
      (f := fun p => f (p + 1) 0)
      (g := fun n => F₀.slide n (τ - Pi.single i' 1)) _ fun n hn =>
      hf (n + 1) 0 (by omega) zB _ (hF₀.slide_move n _ (by omega))
  have bG₁ : EqUpToUnit k (e ((M.path i).length - 1 + 1) 0) (G₁.birth τ) :=
    he _ 0 (by omega) lA _ (hG₁.birth_move _)
  have cG₁ : EqUpToUnit k
      (seqComp (X := fun q => M.gridObj ha hc k τ ((M.path i).length - 1 + 1) (q + 1))
        (fun q => e ((M.path i).length - 1 + 1) (q + 1)) ((M.path i').length - 1)) (G₁.carry τ) :=
    EqUpToUnit.seqComp (k := k)
      (X := fun q => M.gridObj ha hc k τ ((M.path i).length - 1 + 1) (q + 1))
      (f := fun q => e ((M.path i).length - 1 + 1) (q + 1))
      (g := fun n => G₁.slide n τ) _ fun n hn =>
      he _ (n + 1) (by omega) lA _ (hG₁.slide_move n _ (by omega))
  have bF₁ : EqUpToUnit k (f 0 ((M.path i').length - 1 + 1)) (F₁.birth τ) :=
    hf 0 _ (by omega) lB _ (hF₁.birth_move _)
  have cF₁ : EqUpToUnit k
      (seqComp (X := fun p => M.gridObj ha hc k τ (p + 1) ((M.path i').length - 1 + 1))
        (fun p => f (p + 1) ((M.path i').length - 1 + 1)) ((M.path i).length - 1)) (F₁.carry τ) :=
    EqUpToUnit.seqComp (k := k)
      (X := fun p => M.gridObj ha hc k τ (p + 1) ((M.path i').length - 1 + 1))
      (f := fun p => f (p + 1) ((M.path i').length - 1 + 1))
      (g := fun n => F₁.slide n τ) _ fun n hn =>
      hf (n + 1) _ (by omega) lB _ (hF₁.slide_move n _ (by omega))
  have hrot := sub_right_comm τ (Pi.single i' 1) (Pi.single i 1)
  have bG₀ : EqUpToUnit k (e 0 0)
      (eqToHom (congrArg (M.turnObj k _ _) hrot) ≫ G₀.birth (τ - Pi.single i 1)) :=
    he 0 0 (by omega) zA _ ((hG₀.birth_move _).of_source_eq (congrArg (M.turnTower _ _ m) hrot))
  have cG₀ : EqUpToUnit k (seqComp (X := fun q => M.gridObj ha hc k τ 0 (q + 1))
      (fun q => e 0 (q + 1)) ((M.path i').length - 1)) (G₀.carry (τ - Pi.single i 1)) :=
    EqUpToUnit.seqComp (k := k) (X := fun q => M.gridObj ha hc k τ 0 (q + 1))
      (f := fun q => e 0 (q + 1))
      (g := fun n => G₀.slide n (τ - Pi.single i 1)) _ fun n hn =>
      he 0 (n + 1) (by omega) zA _ (hG₀.slide_move n _ (by omega))
  refine (((bF₀.comp cF₀).comp (bG₁.comp cG₁)).symm.trans
    (grid.trans ((bG₀.comp cG₀).comp (bF₁.comp cF₁)))).trans (.of_eq ?_)
  exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm))

end Grid

end TangleMarking

end FoamCat

end
