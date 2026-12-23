/-
The checkerboard colouring of a closed web and the coordinates it gives to its circles.
-/
import Canon.Lemmas.FoamCategories.Sl2.StateSpace
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Order.Interval.Finset.Fin

/-!
# Checkerboard coordinates

Colour an upright labelled `1` by the parity of the number of such uprights on its left. Every
rung respects this, so a closed web has a checkerboard colouring. Measured from it, the pigment on
any upright labelled `1` is the coordinate of its circle changed by the parity there; so the dots,
signed by the parity, act as the variables of the circles with one global convention of signs.

## Main definitions

* `FoamCat.Sl2.checker`: the parity of an upright.
* `FoamCat.Sl2.signedDot`: the dot with the sign of its parity.
* `FoamCat.Sl2.IsCheckerCube`: coordinates measured from the checkerboard colouring.

## Main results

* `FoamCat.Sl2.exists_checkerCube`: every closed web has such coordinates.
-/

noncomputable section

open PresentedBicategory

namespace FoamCat.Sl2

variable {m n : ℕ}

/-- The parity of the labels on the left of an upright. -/
def checker (ν : Labels m) (j : Fin m) : Bool :=
  decide (Odd (∑ i ∈ Finset.Iio j, (ν i : ℤ)))

/-- The bit of the pigment `p` on an upright of label `N` and parity `c`. -/
def checkerBit (N : Fin 3) (c p : Bool) : Bool :=
  if N = 2 then true else if N = 1 then (if c = true then p else !p) else false

/-- The checkerboard colouring of a sequence of labels. -/
def checkerColouring (ν : Labels m) : Colouring m := fun p j => checkerBit (ν j) (checker ν j) p

/-- At the two uprights of a rung labelled `1` the checkerboard bits differ by one moved pigment.
The arguments are the labels and parities at the source and the target, before and after. -/
theorem exists_moving_pigment : ∀ (S T S' T' : Fin 3) (C D C' D' : Bool),
    ((S : ℕ) = S' + 1) → ((T' : ℕ) = T + 1) →
    (D' = D ∧ C = xor D (decide (T = 1)) ∧ C' = xor D (decide (T' = 1)) ∨
      C' = C ∧ D = xor C (decide (S = 1)) ∧ D' = xor C (decide (S' = 1))) →
    ∃ p, checkerBit S C p = true ∧ checkerBit T D p = false ∧
      ∀ q, checkerBit S' C' q = (if q = p then false else checkerBit S C q) ∧
        checkerBit T' D' q = (if q = p then true else checkerBit T D q) := by
  decide +kernel

/-- The checkerboard colouring has the labels. -/
theorem hasLabels_checkerColouring (ν : Labels m) : HasLabels (checkerColouring ν) ν := by
  intro j
  have key : ∀ (N : Fin 3) (c : Bool), ((if checkerBit N c false = true then 1 else 0) +
      if checkerBit N c true = true then 1 else 0 : ℤ) = ((N : ℕ) : ℤ) := by decide
  exact key (ν j) (checker ν j)

/-- The parity of the right upright of a step from that of the left one. -/
theorem checker_right (a : Step m) (ν : Labels m) :
    checker ν a.right = xor (checker ν a.left) (decide (ν a.left = 1)) := by
  have h : Finset.Iio a.right = insert a.left (Finset.Iio a.left) := by
    ext i
    simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff, Step.left, Step.right]
    omega
  unfold checker
  rw [h, Finset.sum_insert (by simp)]
  generalize ν a.left = N
  by_cases hS : Odd (∑ i ∈ Finset.Iio a.left, (ν i : ℤ)) <;> fin_cases N <;>
    simp [hS, Int.odd_add, ← Int.not_odd_iff_even, show ¬Odd (2 : ℤ) by decide]

/-- A rung changes only the parity of the right one of its two uprights. -/
theorem checker_act {l : Rung m} {ν ν' : Labels m} (h : l.act (some ν) = some ν') {j : Fin m}
    (hj : j ≠ l.step.right) : checker ν' j = checker ν j := by
  simp only [Rung.act] at h
  split_ifs at h with hl
  obtain rfl := Option.some.inj h
  have hne := l.step.source_ne_target
  unfold checker
  congr 2
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  trans ∑ i ∈ Finset.Iio j, ((if i = l.step.target then (l.label : ℤ) else 0) -
      if i = l.step.source then (l.label : ℤ) else 0)
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h₁ : i = l.step.source
    · subst h₁
      simp [hne]
      omega
    · by_cases h₂ : i = l.step.target
      · subst h₂
        simp [Ne.symm hne]
      · simp [h₁, h₂]
  · have hiff : l.step.target < j ↔ l.step.source < j := by
      have hj' : (j : ℕ) ≠ (l.step.right : ℕ) := fun e => hj (Fin.ext e)
      rcases Int.units_eq_one_or l.step.1 with e | e <;>
        simp [Step.source, Step.target, e, Fin.lt_def, Step.left, Step.right,
          show (-1 : ℤˣ) ≠ 1 by decide] at hj' ⊢ <;> omega
    simp [Finset.sum_sub_distrib, hiff]

/-- Every rung moves between checkerboard colourings. -/
theorem rungMove_checkerColouring {l : Rung m} {ν ν' : Labels m}
    (h : l.act (some ν) = some ν') :
    Colouring.rungMove l (checkerColouring ν') (checkerColouring ν) := by
  have hL : checker ν' l.step.left = checker ν l.step.left :=
    checker_act h (by simp [Step.left, Step.right, Fin.ext_iff])
  have hR := checker_right l.step ν
  have hR' := checker_right l.step ν'
  rw [hL] at hR'
  have hout : ∀ j, j ≠ l.step.left → j ≠ l.step.right → ∀ p,
      checkerColouring ν' p j = checkerColouring ν p j := by
    intro j h₁ h₂ p
    have hν : ν' j = ν j := by
      simp only [Rung.act] at h
      split_ifs at h with hl
      obtain rfl := Option.some.inj h
      rcases Int.units_eq_one_or l.step.1 with e | e <;>
        simp [Step.source, Step.target, e, h₁, h₂,
          show (-1 : ℤˣ) ≠ 1 by decide]
    simp only [checkerColouring, hν, checker_act h h₂]
  simp only [Rung.act] at h
  split_ifs at h with hl
  obtain ⟨hls, hlt⟩ := hl
  have hvals : (ν' l.step.source : ℕ) = ν l.step.source - l.label ∧
      (ν' l.step.target : ℕ) = ν l.step.target + l.label := by
    obtain rfl := Option.some.inj h
    rw [Function.update_of_ne l.step.source_ne_target, Function.update_self, Function.update_self]
    exact ⟨rfl, rfl⟩
  obtain ⟨h₁, h₂⟩ := hvals
  clear h
  cases l with
  | single a =>
    simp only [Rung.step, Rung.label] at *
    have hpar : checker ν' a.target = checker ν a.target ∧
          checker ν a.source = xor (checker ν a.target) (decide (ν a.target = 1)) ∧
          checker ν' a.source = xor (checker ν a.target) (decide (ν' a.target = 1)) ∨
        checker ν' a.source = checker ν a.source ∧
          checker ν a.target = xor (checker ν a.source) (decide (ν a.source = 1)) ∧
          checker ν' a.target = xor (checker ν a.source) (decide (ν' a.source = 1)) := by
      rcases Int.units_eq_one_or a.1 with e | e
      · rw [show a.target = a.left by simp [Step.target, e],
          show a.source = a.right by simp [Step.source, e]]
        exact Or.inl ⟨hL, hR, hR'⟩
      · rw [show a.target = a.right by simp [Step.target, e, show (-1 : ℤˣ) ≠ 1 by decide],
          show a.source = a.left by simp [Step.source, e, show (-1 : ℤˣ) ≠ 1 by decide]]
        exact Or.inr ⟨hL, hR, hR'⟩
    obtain ⟨p, hp₁, hp₂, hp₃⟩ := exists_moving_pigment (ν a.source) (ν a.target) (ν' a.source)
      (ν' a.target) _ _ _ _ (by omega) (by omega) hpar
    refine ⟨p, ⟨hp₁, hp₂⟩, ?_⟩
    funext q j
    unfold Colouring.move
    by_cases hjt : j = a.target
    · subst hjt
      simp only [checkerColouring, (hp₃ q).2]
      by_cases hq : q = p <;> simp [hq, Ne.symm a.source_ne_target]
    · by_cases hjs : j = a.source
      · subst hjs
        simp only [checkerColouring, (hp₃ q).1]
        by_cases hq : q = p <;> simp [hq, hjt]
      · rw [if_neg (fun e => hjt e.2), if_neg (fun e => hjs e.2)]
        rcases Int.units_eq_one_or a.1 with e | e <;>
          simp [Step.source, Step.target, e, show (-1 : ℤˣ) ≠ 1 by decide] at hjt hjs
        · exact hout j hjt hjs q
        · exact hout j hjs hjt q
  | double a =>
    simp only [Rung.step, Rung.label] at *
    have hs : ν a.source = 2 ∧ ν a.target = 0 ∧ ν' a.source = 0 ∧ ν' a.target = 2 := by
      have := (ν a.source).isLt
      have := (ν a.target).isLt
      refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;> simp only [Fin.val_two, Fin.val_zero] <;> omega
    obtain ⟨s₁, s₂, s₃, s₄⟩ := hs
    have hne := a.source_ne_target
    refine ⟨false, by simp [Colouring.CanMove, checkerColouring, checkerBit, s₁, s₂],
      by simp [Colouring.CanMove, checkerColouring, checkerBit, s₁, s₂], ?_⟩
    funext q j
    unfold Colouring.move
    by_cases hjt : j = a.target
    · subst hjt
      cases q <;> simp [checkerColouring, checkerBit, s₄]
    · by_cases hjs : j = a.source
      · subst hjs
        cases q <;> simp [checkerColouring, checkerBit, s₃, hjt]
      · simp only [if_neg (fun e : q = !false ∧ j = a.target => hjt e.2),
          if_neg (fun e : q = !false ∧ j = a.source => hjs e.2),
          if_neg (fun e : q = false ∧ j = a.target => hjt e.2),
          if_neg (fun e : q = false ∧ j = a.source => hjs e.2)]
        rcases Int.units_eq_one_or a.1 with e | e <;>
          simp [Step.source, Step.target, e, show (-1 : ℤˣ) ≠ 1 by decide] at hjt hjs
        · exact hout j hjt hjs q
        · exact hout j hjs hjt q

variable {ℓ : Labels m} {w : List (Rung m)}

/-- The checkerboard colourings of the regions of a ladder form a path. -/
theorem exists_checkerPath : ∀ {w : List (Rung m)} {ℓ μ : Labels m},
    wordAct Rung.act w (some ℓ) = some μ →
      ∃ s : ColouredPaths w (checkerColouring μ) (checkerColouring ℓ),
        ∀ a q, w = a ++ q → ∀ ν, wordAct Rung.act q (some ℓ) = some ν →
          s.1.getD a.length (checkerColouring ℓ) = checkerColouring ν
  | [], ℓ, μ, h => by
    obtain rfl := Option.some.inj h
    refine ⟨⟨[checkerColouring ℓ], ⟨_, rfl⟩, rfl, rfl⟩, fun a q e ν hν => ?_⟩
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 e.symm
    obtain rfl := Option.some.inj hν
    rfl
  | l :: w, ℓ, μ, h => by
    rw [wordAct_cons] at h
    rcases hw : wordAct Rung.act w (some ℓ) with _ | ν₀
    · simp [hw, Rung.act] at h
    rw [hw] at h
    obtain ⟨s, hs⟩ := exists_checkerPath hw
    have hchain : IsChain Colouring.rungMove (l :: w) (checkerColouring μ :: s.1) :=
      ⟨checkerColouring μ, checkerColouring ν₀, s.1.tail, by rw [s.cons_tail],
        rungMove_checkerColouring h, by rw [s.cons_tail]; exact isChain_colour_iff.1 s.2.1⟩
    refine ⟨⟨checkerColouring μ :: s.1, isChain_colour_iff.2 hchain, rfl, ?_⟩,
      fun a q e ν hν => ?_⟩
    · rw [← s.cons_tail, List.getLast?_cons_cons, s.cons_tail]
      exact s.2.2.2
    rcases a with _ | ⟨l', a⟩
    · simp only [List.nil_append] at e
      subst e
      rw [wordAct_cons, hw, h] at hν
      obtain rfl := Option.some.inj hν
      rfl
    · simp only [List.cons_append, List.cons.injEq] at e
      exact hs a q e.2 ν hν

variable (ℓ w) in
/-- Coordinates of the colourings of a closed web in which the pigment on an upright labelled
`1` is the coordinate of its circle, changed by the parity of the upright. -/
def IsCheckerCube (ψ : LadderColourings ℓ w ≃ (Fin n → Bool)) : Prop :=
  ∀ a q, w = a ++ q → ∀ ν, wordAct Rung.act q (some ℓ) = some ν → ∀ j, ν j = 1 →
    ∃ i, ∀ s, regionAt a.length s true j = xor (checker ν j) (ψ s i)

/-- Checkerboard coordinates are coordinates. -/
theorem IsCheckerCube.isCube {ψ : LadderColourings ℓ w ≃ (Fin n → Bool)}
    (hψ : IsCheckerCube ℓ w ψ) : IsCube ℓ w ψ := fun a q e ν hν j hj =>
  let ⟨i, hi⟩ := hψ a q e ν hν j hj
  ⟨i, checker ν j, hi⟩

/-- **Checkerboard coordinates.** -/
theorem exists_checkerCube (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2)
    (hw : wordAct Rung.act w (some ℓ) = some ℓ) :
    ∃ (n : ℕ) (ψ : LadderColourings ℓ w ≃ (Fin n → Bool)), IsCheckerCube ℓ w ψ := by
  obtain ⟨n, φ, hφ, -⟩ := exists_cupCap (x := Colouring.genericVar) Colouring.genericVar_ne h02 hw
  obtain ⟨s₀, hs₀⟩ := exists_checkerPath hw
  have hbase : checkerColouring ℓ = baseColouring ℓ :=
    eq_baseColouring h02 (hasLabels_checkerColouring ℓ)
  let t₀ : LadderColourings ℓ w :=
    ⟨s₀.1, s₀.2.1, by rw [← hbase]; exact s₀.2.2.1, by rw [← hbase]; exact s₀.2.2.2⟩
  let flipEquiv : (Fin n → Bool) ≃ (Fin n → Bool) :=
    ⟨fun t i => xor (φ t₀ i) (t i), fun t i => xor (φ t₀ i) (t i),
      fun t => funext fun i => by simp,
      fun t => funext fun i => by simp⟩
  refine ⟨n, φ.trans flipEquiv, fun a q e ν hν j hj => ?_⟩
  obtain ⟨i, f, hf⟩ := hφ a q e ν hν j hj
  refine ⟨i, fun s => ?_⟩
  simp only at hf
  have h₀ : checker ν j = xor f (φ t₀ i) := by
    rw [← hf t₀]
    show _ = (s₀.1.getD a.length (baseColouring ℓ)) true j
    rw [← hbase, hs₀ a q e ν hν]
    simp [checkerColouring, checkerBit, hj]
  rw [hf s, h₀]
  show _ = xor (xor f (φ t₀ i)) (xor (φ t₀ i) (φ s i))
  cases f <;> cases φ t₀ i <;> simp

/-- The dot on the upright `j` of the region under `q`, with the sign of its parity. -/
def signedDot (ℓ : Labels m) (a q : List (Rung m)) (ν : Labels m) (j : Fin m) : Cell m :=
  (if checker ν j = true then (-1 : ℤ) else 1) • foamCell (some ℓ) a (.dot j) q

end FoamCat.Sl2
