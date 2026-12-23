/-
The states of a signed word and the flows of its pivoted system.
-/
import Canon.Lemmas.HomogeneousBraid.Basic
import Canon.Lemmas.MelvinMorton.InvertedSystem

/-!
# States and flows

A state of a signed word gives a matrix of natural numbers with equal row and column sums that
lives on the entries of `MelvinMorton.Signed.pivotMatrix`, and every such matrix comes from
exactly one state.

* `HomogeneousBraid.flowMatrix`, `HomogeneousBraid.flowLabels`: the two maps.
* `HomogeneousBraid.sum_flowMatrix_left`: the column sums are the row sums.
* `HomogeneousBraid.flowLabels_flowMatrix`, `HomogeneousBraid.isFlowState_flowLabels`: they are
  inverse to each other.

Lemma-level file: no notion of the library is defined here.
-/

open Finset
open Matrix (of_apply submatrix_apply one_apply_ne cyclicBlock)

namespace HomogeneousBraid

open MelvinMorton MelvinMorton.Signed

variable {ι : Type*} [DecidableEq ι] {T : ℕ}

/-- The sign of a position: `+` unless it is inverted. -/
abbrev sgn (inv : ι → Bool) : ι → Bool := fun p => !inv p

/-- The states of `HomogeneousBraid.IsState` for a sequence of crossings. -/
def IsFlowState (inv : ι → Bool) (c : Fin T → Crossing ι) (o : ι)
    (x : Fin (T + 1) → ι → ℕ) : Prop :=
  x (Fin.last T) = x 0 ∧ x 0 o = 0 ∧
    ∀ u, Admissible inv (c u) (label inv (x u.castSucc)) (label inv (x u.succ))

variable (inv : ι → Bool) (c : Fin T → Crossing ι)

/-- The flow out of the position `p` above the crossing `u`. -/
def flowStdRow (x : Fin (T + 1) → ι → ℕ) (u : Fin T) (p : ι) : Fin (T + 1) × ι → ℕ :=
  if p = (c u).left then
    if (c u).pos then Pi.single (u.castSucc, (c u).left)
        (x u.succ (c u).left - x u.castSucc (c u).right) +
      Pi.single (u.castSucc, (c u).right) (x u.castSucc (c u).right)
    else Pi.single (u.castSucc, (c u).right) (x u.succ (c u).left)
  else if p = (c u).right then Pi.single (u.castSucc, (c u).left) (x u.succ (c u).right)
  else Pi.single (u.castSucc, p) (x u.succ p)

/-- The flow out of an inverted position `p` below the crossing `u`. -/
def flowInvRow (x : Fin (T + 1) → ι → ℕ) (u : Fin T) (p : ι) : Fin (T + 1) × ι → ℕ :=
  if p = (c u).left then
    if (c u).pos then Pi.single (u.succ, (c u).left) (x u.succ (c u).left) +
      Pi.single (u.castSucc, (c u).right) (x u.castSucc (c u).right)
    else Pi.single (u.succ, (c u).right) (x u.succ (c u).right) +
      Pi.single (u.castSucc, (c u).right) (x u.castSucc (c u).left - x u.succ (c u).right)
  else if p = (c u).right then
    if inv (c u).left then Pi.single (u.succ, (c u).left) (x u.succ (c u).left)
    else Pi.single (u.succ, (c u).right) (x u.succ (c u).right) +
      Pi.single (u.castSucc, (c u).left) (x u.castSucc (c u).left)
  else Pi.single (u.succ, p) (x u.succ p)

/-- The flow of a labelling. -/
def flowMatrix (x : Fin (T + 1) → ι → ℕ) : Fin (T + 1) × ι → Fin (T + 1) × ι → ℕ :=
  fun f => if inv f.2 then
      Fin.lastCases (Pi.single (0, f.2) (x 0 f.2)) (fun u => flowInvRow inv c x u f.2) f.1
    else Fin.cases (Pi.single (Fin.last T, f.2) (x 0 f.2)) (fun u => flowStdRow c x u f.2) f.1

/-- The labelling of a flow: the total flow out of a position, or, at an inverted position, the
flow from the variable solved by its equation. -/
def flowLabels [Fintype ι] (M : Fin (T + 1) × ι → Fin (T + 1) × ι → ℕ) :
    Fin (T + 1) → ι → ℕ :=
  fun t p => if inv p then M ((pivotPerm c (sgn inv)).symm (t, p)) (t, p)
    else ∑ g, M (t, p) g

variable {inv c} {o : ι} {lev : ι → ℕ}

omit [DecidableEq ι] in
/-- The right position of a crossing is inverted exactly at a negative crossing. -/
theorem inv_right (hc : Fits c o (sgn inv) lev) (u : Fin T) : inv (c u).right = !(c u).pos := by
  simpa using congrArg not (hc.right_sign u)

omit [DecidableEq ι] in
/-- What admissibility says in natural numbers. -/
theorem local_eq {x y : ι → ℕ} {d : Crossing ι} (hr : inv d.right = !d.pos)
    (h : Admissible inv d (label inv x) (label inv y)) :
    (∀ j, j ≠ d.left → j ≠ d.right → y j = x j) ∧
      (d.pos = true → inv d.left = false →
        y d.left + y d.right = x d.left + x d.right ∧ x d.right ≤ y d.left) ∧
      (d.pos = true → inv d.left = true →
        y d.right + x d.left = x d.right + y d.left) ∧
      (d.pos = false → inv d.left = false →
        y d.left + x d.right = x d.left + y d.right) ∧
      (d.pos = false → inv d.left = true →
        y d.left + y d.right = x d.left + x d.right ∧ y d.right ≤ x d.left) := by
  have h1 := h.conserved
  have h2 := h.dir
  unfold units at h2
  refine ⟨fun j hl hr' => ?_, ?_, ?_, ?_, ?_⟩
  · have := h.off j (by unfold src; split_ifs <;> assumption)
      (by unfold tgt; split_ifs <;> assumption)
    unfold label at this
    split_ifs at this <;> omega
  · intro hp hl
    rcases h2 with h2 | ⟨h2, h3⟩
    · simp only [src, tgt, hp, if_true, label, hr, hl, Bool.not_true, Bool.false_eq_true,
        if_false] at h1 h2
      omega
    · simp [src, hp, hl] at h2
  · intro hp hl
    simp only [src, tgt, hp, if_true, label, hr, hl, Bool.not_true, Bool.false_eq_true,
      if_false] at h1
    omega
  · intro hp hl
    simp only [src, tgt, hp, if_true, label, hr, hl, Bool.not_false, Bool.false_eq_true,
      if_false] at h1
    omega
  · intro hp hl
    rcases h2 with h2 | ⟨h2, h3⟩
    · simp only [src, tgt, hp, if_true, label, hr, hl, Bool.not_false, Bool.false_eq_true,
        if_false] at h1 h2
      omega
    · simp [tgt, hp, hl] at h3

omit [DecidableEq ι] in
/-- Admissibility from its four cases in natural numbers. -/
theorem admissible_of_eq {x y : ι → ℕ} {d : Crossing ι} (hr : inv d.right = !d.pos)
    (hoff : ∀ j, j ≠ d.left → j ≠ d.right → y j = x j)
    (h : if d.pos = inv d.left then
        (if d.pos then y d.right + x d.left = x d.right + y d.left
          else y d.left + x d.right = x d.left + y d.right)
      else y d.left + y d.right = x d.left + x d.right ∧
        (if d.pos then x d.right ≤ y d.left else y d.right ≤ x d.left)) :
    Admissible inv d (label inv x) (label inv y) := by
  refine ⟨fun j h1 h2 => ?_, ?_, ?_⟩
  · have : y j = x j := by
      unfold src at h1
      unfold tgt at h2
      cases hp : d.pos <;> simp only [hp, Bool.false_eq_true, if_false, if_true] at h1 h2
      exacts [hoff j h2 h1, hoff j h1 h2]
    simp [label, this]
  · cases hp : d.pos <;> cases hl : inv d.left <;>
      simp [hp, hl] at h <;> simp [src, tgt, label, hp, hl, hr] <;> omega
  · cases hp : d.pos <;> cases hl : inv d.left <;>
      simp [hp, hl] at h <;> simp [units, src, tgt, label, hp, hl, hr] <;> omega

/-- The variable solved by an equation above a crossing. -/
theorem symm_pivotPerm_succ (hc : Fits c o (sgn inv) lev) (u : Fin T) (p : ι) :
    (pivotPerm c (sgn inv)).symm (u.succ, p) =
      if inv p then (u.castSucc, partner c (sgn inv) u p) else (u.succ, p) := by
  rw [Equiv.symm_apply_eq]
  cases hp : inv p
  · simp only [Bool.false_eq_true, if_false]
    rw [pivotPerm_of_pos hc _ (by simp [hp])]
  · simp only [if_true]
    have h1 : partner c (sgn inv) u (partner c (sgn inv) u p) = p := by
      unfold partner
      split_ifs <;> simp
    rw [pivotPerm_castSucc hc u (by rw [partner_sign hc]; simp [hp]), h1]

/-- The variable solved by an equation of the cut. -/
theorem symm_pivotPerm_zero (hc : Fits c o (sgn inv) lev) (p : ι) :
    (pivotPerm c (sgn inv)).symm (0, p) =
      if inv p then (Fin.last T, p) else (0, p) := by
  rw [Equiv.symm_apply_eq]
  cases hp : inv p
  · simp only [Bool.false_eq_true, if_false]
    rw [pivotPerm_of_pos hc _ (by simp [hp])]
  · simp only [if_true]
    rw [pivotPerm_last (by simp [hp])]

variable [Fintype ι]

/-- The column sums of the flow of a state are its row sums. -/
theorem sum_flowMatrix_left (hc : Fits c o (sgn inv) lev) {x : Fin (T + 1) → ι → ℕ}
    (hx : IsFlowState inv c o x) (g : Fin (T + 1) × ι) :
    ∑ f, flowMatrix inv c x f g = ∑ h, flowMatrix inv c x g h := by
  let δ : Fin (T + 1) × ι → ℤ := fun v => (Pi.single v (1 : ℤ) : Fin (T + 1) × ι → ℤ) g
  let D : Fin (T + 1) × ι → ℤ := fun f =>
    (flowMatrix inv c x f g : ℤ) - δ f * ∑ h, (flowMatrix inv c x f h : ℤ)
  let ε : ι → ℤ := fun p => if inv p then -1 else 1
  let Φ : Fin (T + 1) → ℤ := fun t => ∑ p, ε p * x t p * δ (t, p)
  suffices h : ∑ f, D f = 0 by
    simp only [D, δ, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, sub_eq_zero] at h
    exact_mod_cast h
  have hsc : ∀ (v : Fin (T + 1) × ι) (a : ℕ),
      (((Pi.single v a : Fin (T + 1) × ι → ℕ) g : ℕ) : ℤ) = a * δ v := fun v a => by
    simp [δ, Pi.single_apply]
  have hrow : ∀ (v : Fin (T + 1) × ι) (a : ℕ),
      ∑ h, (((Pi.single v a : Fin (T + 1) × ι → ℕ) h : ℕ) : ℤ) = a := fun v a => by
    simp [Pi.single_apply, apply_ite (Nat.cast : ℕ → ℤ)]
  rw [← Equiv.sum_comp (pivotPerm c (sgn inv)).symm, Fintype.sum_prod_type, Fin.sum_univ_succ]
  have hcut : ∑ p, D ((pivotPerm c (sgn inv)).symm (0, p)) = Φ (Fin.last T) - Φ 0 := by
    simp only [Φ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [symm_pivotPerm_zero hc, hx.1]
    cases hp : inv p <;>
      simp only [D, ε, hp, Bool.false_eq_true, if_false, if_true, flowMatrix, Fin.cases_zero,
        Fin.lastCases_last, hsc, hrow] <;> ring
  have hcross : ∀ u : Fin T, ∑ p, D ((pivotPerm c (sgn inv)).symm (u.succ, p)) =
      Φ u.castSucc - Φ u.succ := by
    intro u
    obtain ⟨hoff, hpp, hmp, hpm, hmm⟩ := local_eq (inv_right hc u) (hx.2.2 u)
    simp only [Φ, ← Finset.sum_sub_distrib]
    rw [← Finset.sum_add_sum_compl {(c u).left, (c u).right},
      ← Finset.sum_add_sum_compl ({(c u).left, (c u).right} : Finset ι)
        (f := fun p => ε p * x u.castSucc p * δ (u.castSucc, p) - _)]
    congr 1
    · rw [Finset.sum_pair (c u).ne, Finset.sum_pair (c u).ne, symm_pivotPerm_succ hc,
        symm_pivotPerm_succ hc]
      have hr := inv_right hc u
      have hne := (c u).ne
      cases hp : (c u).pos <;> cases hl : inv (c u).left <;>
        simp only [hp, Bool.not_true, Bool.not_false] at hr
      · have h := hpm hp hl
        have hP : partner c (sgn inv) u = 1 := by simp [partner, hl]
        simp only [D, ε, hr, hl, hp, hP, Bool.false_eq_true,
          if_false, if_true, Equiv.Perm.one_apply, flowMatrix,
          Fin.cases_succ, Fin.lastCases_castSucc, flowStdRow, flowInvRow, hne.symm, Pi.add_apply,
          Nat.cast_add, Finset.sum_add_distrib, hsc, hrow, hne]
        have h' : (x u.succ (c u).left : ℤ) + x u.castSucc (c u).right =
            x u.castSucc (c u).left + x u.succ (c u).right := by exact_mod_cast h
        linear_combination (δ (u.castSucc, (c u).right)) * h'
      · obtain ⟨h, hle⟩ := hmm hp hl
        have hP : partner c (sgn inv) u = Equiv.swap (c u).left (c u).right := by
          simp [partner, hp, hl]
        simp only [D, ε, hr, hl, hp, hP, Bool.false_eq_true,
          if_false, if_true, Equiv.swap_apply_left, Equiv.swap_apply_right, flowMatrix,
          Fin.lastCases_castSucc, flowInvRow, hne.symm, Pi.add_apply,
          Nat.cast_add, Nat.cast_sub hle, Finset.sum_add_distrib, hsc, hrow]
        have h' : (x u.succ (c u).left : ℤ) + x u.succ (c u).right =
            x u.castSucc (c u).left + x u.castSucc (c u).right := by exact_mod_cast h
        linear_combination (-(δ (u.castSucc, (c u).right))) * h'
      · obtain ⟨h, hle⟩ := hpp hp hl
        simp only [D, ε, hr, hl, hp, Bool.false_eq_true, if_false, if_true, flowMatrix,
          Fin.cases_succ, flowStdRow, hne.symm, Pi.add_apply, Nat.cast_add, Nat.cast_sub hle,
          Finset.sum_add_distrib, hsc, hrow]
        have h' : (x u.succ (c u).left : ℤ) + x u.succ (c u).right =
            x u.castSucc (c u).left + x u.castSucc (c u).right := by exact_mod_cast h
        linear_combination (δ (u.castSucc, (c u).left)) * h'
      · have h := hmp hp hl
        have hP : partner c (sgn inv) u = 1 := by simp [partner, hp]
        simp only [D, ε, hr, hl, hp, hP, Bool.false_eq_true,
          if_false, if_true, Equiv.Perm.one_apply, flowMatrix,
          Fin.cases_succ, Fin.lastCases_castSucc, flowStdRow, flowInvRow, hne.symm, Pi.add_apply,
          Nat.cast_add, Finset.sum_add_distrib, hsc, hrow]
        have h' : (x u.succ (c u).right : ℤ) + x u.castSucc (c u).left =
            x u.castSucc (c u).right + x u.succ (c u).left := by exact_mod_cast h
        linear_combination (δ (u.castSucc, (c u).left)) * h'
    · refine Finset.sum_congr rfl fun p hp => ?_
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      rw [symm_pivotPerm_succ hc]
      have hpart : partner c (sgn inv) u p = p := by
        unfold partner
        split_ifs
        · exact Equiv.swap_apply_of_ne_of_ne hp.1 hp.2
        · rfl
      cases hi : inv p <;>
        simp only [D, ε, hi, hpart, Bool.false_eq_true, if_false, if_true, flowMatrix,
          Fin.cases_succ, Fin.lastCases_castSucc, flowStdRow, flowInvRow, hp.1, hp.2,
          hoff p hp.1 hp.2, hsc, hrow] <;> ring
  rw [hcut, Finset.sum_congr rfl fun u _ => hcross u, Finset.sum_sub_distrib]
  have h1 := Fin.sum_univ_succ Φ
  have h2 := Fin.sum_univ_castSucc Φ
  linarith

/-- The labels of the flow of a state are the state. -/
theorem flowLabels_flowMatrix (hc : Fits c o (sgn inv) lev) {x : Fin (T + 1) → ι → ℕ}
    (hx : IsFlowState inv c o x) : flowLabels inv c (flowMatrix inv c x) = x := by
  funext t p
  have hrow : ∀ (v : Fin (T + 1) × ι) (a : ℕ),
      ∑ h, (Pi.single v a : Fin (T + 1) × ι → ℕ) h = a := fun v a => by simp
  induction t using Fin.cases with
  | zero =>
    simp only [flowLabels, symm_pivotPerm_zero hc]
    cases hp : inv p <;>
      simp only [flowMatrix, hp, Bool.false_eq_true, if_false, if_true, Fin.cases_zero,
        Fin.lastCases_last, hrow, Pi.single_eq_same]
  | succ u =>
    obtain ⟨hoff, hpp, hmp, hpm, hmm⟩ := local_eq (inv_right hc u) (hx.2.2 u)
    have hr := inv_right hc u
    have hne := (c u).ne
    have hs : u.succ ≠ u.castSucc := u.castSucc_lt_succ.ne'
    simp only [flowLabels, symm_pivotPerm_succ hc]
    by_cases hl : p = (c u).left
    · subst hl
      cases hp : (c u).pos <;> cases hl : inv (c u).left <;> simp only [hp] at hr <;>
        simp [flowMatrix, flowStdRow, flowInvRow, partner, hp, hl, hr, hne, hne.symm, hs,
          Finset.sum_add_distrib]
      exact Nat.sub_add_cancel (hpp hp hl).2
    · by_cases hr' : p = (c u).right
      · subst hr'
        cases hp : (c u).pos <;> cases hl : inv (c u).left <;> simp only [hp] at hr <;>
          simp [flowMatrix, flowStdRow, flowInvRow, partner, hp, hl, hr, hne.symm, hs]
      · have hpart : partner c (sgn inv) u p = p := by
          unfold partner
          split_ifs
          · exact Equiv.swap_apply_of_ne_of_ne hl hr'
          · rfl
        cases hi : inv p <;>
          simp [flowMatrix, flowStdRow, flowInvRow, hpart, hi, hl, hr']

/-- Slice data all equal to `1`. -/
def unitData : SliceData ℤ ι T where
  α _ := 1
  β _ := 1
  δ _ := 1
  αi _ := 1
  βi _ := 1
  δi _ := 1
  γ _ := 1
  γ' _ := 1
  z _ := 1
  zi _ := 1

variable (inv c) (o) in
/-- A matrix of natural numbers lives on the entries of the pivoted system. -/
def IsSupported (M : Fin (T + 1) × ι → Fin (T + 1) × ι → ℕ) : Prop :=
  ∀ f g, pivotMatrix c o (sgn inv) unitData f g = 0 → M f g = 0

omit [Fintype ι] in
/-- An entry that vanishes for unit data vanishes for all data. -/
theorem pivotMatrix_eq_zero {R : Type*} [CommRing R] (D : SliceData R ι T)
    {f g : Fin (T + 1) × ι} (h : pivotMatrix c o (sgn inv) unitData f g = 0) :
    pivotMatrix c o (sgn inv) D f g = 0 := by
  obtain ⟨t, p⟩ := f
  have hs : ∀ u : Fin T, u.castSucc ≠ u.succ := fun u => u.castSucc_lt_succ.ne
  have hne : ∀ u : Fin T, (c u).right ≠ (c u).left := fun u => (c u).ne.symm
  simp only [pivotMatrix, of_apply] at h ⊢
  split_ifs at h ⊢ with hp
  · induction t using Fin.cases with
    | zero =>
      simp only [Fin.cases_zero, cutRow, unitData, Pi.single_apply] at h ⊢
      split_ifs at h ⊢ <;> simp_all
    | succ u =>
      simp only [Fin.cases_succ, stdRow, unitData] at h ⊢
      split_ifs at h ⊢ <;> simp only [Pi.add_apply, Pi.single_apply] at h ⊢ <;>
        split_ifs at h ⊢ <;> simp_all
  · induction t using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last, unitData, Pi.single_apply] at h ⊢
      split_ifs at h ⊢ <;> simp_all
    | cast u =>
      simp only [Fin.lastCases_castSucc, invRow, unitData] at h ⊢
      split_ifs at h ⊢ <;> simp only [Pi.add_apply, Pi.single_apply] at h ⊢ <;>
        split_ifs at h ⊢ <;> simp_all

omit [Fintype ι] in
/-- A function that vanishes outside two points. -/
theorem eq_single_add_single {X : Type*} [DecidableEq X] {F : X → ℕ} {a b : X} (hab : a ≠ b)
    (h : ∀ g, g ≠ a → g ≠ b → F g = 0) : F = Pi.single a (F a) + Pi.single b (F b) := by
  funext g
  rcases eq_or_ne g a with rfl | ha
  · simp [hab]
  rcases eq_or_ne g b with rfl | hb
  · simp [hab.symm]
  simp [ha, hb, h g ha hb]

omit [Fintype ι] in
/-- A function that vanishes outside one point. -/
theorem eq_single {X : Type*} [DecidableEq X] {F : X → ℕ} {a : X}
    (h : ∀ g, g ≠ a → F g = 0) : F = Pi.single a (F a) := by
  funext g
  rcases eq_or_ne g a with rfl | ha
  · simp
  simp [ha, h g ha]

omit [Fintype ι] in
/-- A function that vanishes outside one point is concentrated there with its total. -/
theorem eq_single_sum {X : Type*} [Fintype X] [DecidableEq X] {F : X → ℕ} {a : X}
    (h : ∀ g, g ≠ a → F g = 0) : F = Pi.single a (∑ g, F g) := by
  rw [Finset.sum_eq_single a (fun g _ hg => h g hg) (fun ha => absurd (Finset.mem_univ a) ha)]
  exact eq_single h

/-- A flow enters a variable only from the equations of the slice above and, at an inverted
position, from the equation solved for the variable. -/
theorem sum_left_eq (hc : Fits c o (sgn inv) lev)
    {M : Fin (T + 1) × ι → Fin (T + 1) × ι → ℕ} (hM : IsSupported inv c o M)
    (g : Fin (T + 1) × ι) :
    ∑ f, M f g = ∑ p, M ((pivotPerm c (sgn inv)).symm (g.1 + 1, p)) g +
      if inv g.2 then flowLabels inv c M g.1 g.2 else 0 := by
  obtain ⟨t, q⟩ := g
  have hone : Compatible c (sgn inv) (unitData : SliceData ℤ ι T) := by
    constructor <;> intros <;> simp [unitData]
  have hσ : inv q = true → (pivotPerm c (sgn inv) (t, q)).1 = t + 1 := by
    intro hq
    induction t using Fin.lastCases with
    | last => simp [pivotPerm_last (c := c) (s := sgn inv) (p := q) (by simp [hq])]
    | cast u => simp [pivotPerm_castSucc hc u (p := q) (by simp [hq]), Fin.coeSucc_eq_succ]
  have hzero : ∀ f : Fin (T + 1) × ι, (pivotPerm c (sgn inv) f).1 ≠ t + 1 →
      (inv q = true → pivotPerm c (sgn inv) f ≠ (t, q)) → M f (t, q) = 0 := by
    intro f h1 h2
    refine hM _ _ ?_
    have hC : ∀ e : Fin (T + 1) × ι, e.1 ≠ t + 1 →
        (cyclicBlock fun s : Fin (T + 1) => sliceMatrix c o (unitData : SliceData ℤ ι T) s)
          e (t, q) = 0 := fun e he => by simp [cyclicBlock, he]
    have hid := congrFun (congrFun (one_sub_pivotMatrix hc _ hone) f) (t, q)
    simp only [Matrix.sub_apply, of_apply, submatrix_apply, id_eq, hC _ h1, sub_zero] at hid
    by_cases he : pivotPerm c (sgn inv) f = (t, q)
    · cases hq : inv q
      · have hf : f = (t, q) := (pivotPerm c (sgn inv)).injective
          (he.trans (pivotPerm_of_pos hc t (by simp [hq])).symm)
        subst hf
        rw [he, Matrix.one_apply_eq, pivotFactor, if_pos (by simp [hq]), one_mul] at hid
        linarith
      · exact absurd he (h2 hq)
    · rw [one_apply_ne he, mul_zero] at hid
      by_cases hf : f = (t, q)
      · subst hf
        cases hq : inv q
        · exact absurd (pivotPerm_of_pos hc t (by simp [hq])) he
        · exact absurd (hσ hq) h1
      · rwa [one_apply_ne hf, zero_sub, neg_eq_zero] at hid
  have hT : inv q = true → t + 1 ≠ t := by
    intro hq e
    have hqo : q ≠ o := fun e' => by
      have := hc.base
      simp [← e', hq] at this
    obtain ⟨u, -⟩ := hc.exists_right q hqo
    have hlen : NeZero T := ⟨u.pos.ne'⟩
    have h1 : (1 : Fin (T + 1)) = 0 := add_left_cancel (e.trans (add_zero t).symm)
    exact absurd (congrArg Fin.val h1) (by simp [u.pos.ne'])
  rw [← Equiv.sum_comp (pivotPerm c (sgn inv)).symm, Fintype.sum_prod_type,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (t + 1))]
  congr 1
  cases hq : inv q
  · simp only [Bool.false_eq_true, if_false]
    refine Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun p _ => hzero _ ?_ ?_
    · simpa using Finset.ne_of_mem_erase hs
    · simp [hq]
  · simp only [if_true, flowLabels, hq]
    rw [Finset.sum_eq_single t ?_ (fun h => absurd
      (Finset.mem_erase.mpr ⟨(hT hq).symm, Finset.mem_univ t⟩) h),
      Finset.sum_eq_single q ?_ (fun h => absurd (Finset.mem_univ q) h)]
    · intro p _ hp
      refine hzero _ (by simpa using (hT hq).symm) fun _ => ?_
      simp [hp]
    · intro s hs hst
      refine Finset.sum_eq_zero fun p _ => hzero _ ?_ fun _ => ?_
      · simpa using Finset.ne_of_mem_erase hs
      · simp [hst]

/-- The rows of a supported matrix at a crossing, in terms of its labels. -/
theorem symm_row_eq (hc : Fits c o (sgn inv) lev)
    {M : Fin (T + 1) × ι → Fin (T + 1) × ι → ℕ} (hM : IsSupported inv c o M) (u : Fin T) :
    (∀ p, p ≠ (c u).left → p ≠ (c u).right →
      M ((pivotPerm c (sgn inv)).symm (u.succ, p)) =
        Pi.single (if inv p then u.succ else u.castSucc, p) (flowLabels inv c M u.succ p)) ∧
    ((c u).pos = true → M ((pivotPerm c (sgn inv)).symm (u.succ, (c u).right)) =
      Pi.single (u.castSucc, (c u).left) (flowLabels inv c M u.succ (c u).right)) ∧
    ((c u).pos = true → inv (c u).left = false → ∃ a b,
      M ((pivotPerm c (sgn inv)).symm (u.succ, (c u).left)) =
        Pi.single (u.castSucc, (c u).left) a + Pi.single (u.castSucc, (c u).right) b ∧
      flowLabels inv c M u.succ (c u).left = a + b) ∧
    ((c u).pos = true → inv (c u).left = true → ∃ b,
      M ((pivotPerm c (sgn inv)).symm (u.succ, (c u).left)) =
        Pi.single (u.succ, (c u).left) (flowLabels inv c M u.succ (c u).left) +
          Pi.single (u.castSucc, (c u).right) b) ∧
    ((c u).pos = false → M ((pivotPerm c (sgn inv)).symm (u.succ, (c u).left)) =
      Pi.single (if inv (c u).left then u.succ else u.castSucc,
        if inv (c u).left then (c u).left else (c u).right)
          (flowLabels inv c M u.succ (c u).left)) ∧
    ((c u).pos = false → ∃ b, M ((pivotPerm c (sgn inv)).symm (u.succ, (c u).right)) =
      Pi.single (u.succ, (c u).right) (flowLabels inv c M u.succ (c u).right) +
        Pi.single (u.castSucc, if inv (c u).left then (c u).right else (c u).left) b) := by
  have hne := (c u).ne
  have hs : u.castSucc ≠ u.succ := u.castSucc_lt_succ.ne
  have hr := inv_right hc u
  refine ⟨fun p hl hr' => ?_, fun hp => ?_, fun hp hl => ?_, fun hp hl => ?_, fun hp => ?_,
    fun hp => ?_⟩
  · have hpart : partner c (sgn inv) u p = p := by
      unfold partner
      split_ifs
      · exact Equiv.swap_apply_of_ne_of_ne hl hr'
      · rfl
    rw [symm_pivotPerm_succ hc, hpart]
    cases hi : inv p
    · simp only [Bool.false_eq_true, if_false]
      simp only [flowLabels, hi, Bool.false_eq_true, if_false]
      exact eq_single_sum fun g hg => hM _ _ (by simp [pivotMatrix, stdRow, hi, hl, hr', hg])
    · simp only [if_true]
      have h := eq_single (a := (u.succ, p)) (F := M (u.castSucc, p)) fun g hg =>
        hM _ _ (by simp [pivotMatrix, invRow, hi, hl, hr', hg])
      conv_lhs => rw [h]
      simp [flowLabels, hi, symm_pivotPerm_succ hc, hpart]
  · rw [hp] at hr
    rw [symm_pivotPerm_succ hc]
    simp only [Bool.not_true] at hr
    simp only [hr, Bool.false_eq_true, if_false]
    simp only [flowLabels, hr, Bool.false_eq_true, if_false]
    exact eq_single_sum fun g hg => hM _ _ (by simp [pivotMatrix, stdRow, hr, hp, hne.symm, hg])
  · rw [symm_pivotPerm_succ hc]
    simp only [hl, Bool.false_eq_true, if_false]
    have h := eq_single_add_single (a := (u.castSucc, (c u).left))
      (b := (u.castSucc, (c u).right)) (F := M (u.succ, (c u).left)) (by simp [hne]) fun g h1 h2 =>
        hM _ _ (by simp [pivotMatrix, stdRow, hl, hp, h1, h2])
    refine ⟨_, _, h, ?_⟩
    simp only [flowLabels, hl, Bool.false_eq_true, if_false]
    conv_lhs => rw [h]
    simp [Finset.sum_add_distrib]
  · have hP : partner c (sgn inv) u = 1 := by simp [partner, hp]
    have h := eq_single_add_single (a := (u.succ, (c u).left))
      (b := (u.castSucc, (c u).right)) (F := M (u.castSucc, (c u).left))
      (by simp [hs.symm]) fun g h1 h2 =>
        hM _ _ (by simp [pivotMatrix, invRow, hl, hp, h1, h2])
    rw [symm_pivotPerm_succ hc]
    simp only [hl, if_true, hP, Equiv.Perm.one_apply, flowLabels, symm_pivotPerm_succ hc]
    exact ⟨_, h⟩
  · cases hl : inv (c u).left
    · rw [symm_pivotPerm_succ hc]
      simp only [hl, Bool.false_eq_true, if_false]
      simp only [flowLabels, hl, Bool.false_eq_true, if_false]
      exact eq_single_sum fun g hg => hM _ _ (by simp [pivotMatrix, stdRow, hl, hp, hg])
    · rw [hp] at hr
      simp only [Bool.not_false] at hr
      have hP : partner c (sgn inv) u (c u).left = (c u).right := by simp [partner, hp, hl]
      rw [symm_pivotPerm_succ hc]
      simp only [hl, if_true, hP]
      have h := eq_single (a := (u.succ, (c u).left)) (F := M (u.castSucc, (c u).right)) fun g hg =>
        hM _ _ (by simp [pivotMatrix, invRow, hr, hl, hne.symm, hg])
      conv_lhs => rw [h]
      simp [flowLabels, hl, symm_pivotPerm_succ hc, hP]
  · rw [hp] at hr
    simp only [Bool.not_false] at hr
    rw [symm_pivotPerm_succ hc]
    simp only [hr, if_true, flowLabels, symm_pivotPerm_succ hc]
    cases hl : inv (c u).left
    · have hP : partner c (sgn inv) u = 1 := by simp [partner, hl]
      simp only [hP, Equiv.Perm.one_apply, Bool.false_eq_true, if_false]
      exact ⟨_, eq_single_add_single (by simp [hs.symm]) fun g h1 h2 =>
        hM _ _ (by simp [pivotMatrix, invRow, hr, hl, hne.symm, h1, h2])⟩
    · have hP : partner c (sgn inv) u (c u).right = (c u).left := by simp [partner, hp, hl]
      simp only [hP, if_true]
      exact ⟨_, eq_single_add_single (by simp [hs.symm]) fun g h1 h2 =>
        hM _ _ (by simp [pivotMatrix, invRow, hl, hp, h1, h2])⟩

/-- **The converse.** The labels of a supported flow form a state, and the flow is the flow of
these labels. -/
theorem isFlowState_flowLabels (hc : Fits c o (sgn inv) lev) {a : Fin (T + 1) × ι →₀ ℕ}
    {M : Fin (T + 1) × ι → Fin (T + 1) × ι → ℕ} (hM : IsSupported inv c o M)
    (hflow : M ∈ Matrix.flows a) :
    IsFlowState inv c o (flowLabels inv c M) ∧
      flowMatrix inv c (flowLabels inv c M) = M := by
  obtain ⟨hrow, hcol⟩ := Matrix.mem_flows.mp hflow
  set x := flowLabels inv c M with hx
  have hbal : ∀ g : Fin (T + 1) × ι, ∑ h, M g h =
      ∑ p, M ((pivotPerm c (sgn inv)).symm (g.1 + 1, p)) g +
        if inv g.2 then x g.1 g.2 else 0 := fun g => by
    rw [hrow g, ← hcol g, sum_left_eq hc hM]
  have hout : ∀ t p, inv p = false → ∑ h, M (t, p) h = x t p := fun t p hp => by
    simp [hx, flowLabels, hp]
  -- the cut
  have hcut : ∀ p, M ((pivotPerm c (sgn inv)).symm (0, p)) =
      Pi.single (if inv p then 0 else Fin.last T, p) (x 0 p) := by
    intro p
    rw [symm_pivotPerm_zero hc]
    cases hp : inv p
    · simp only [Bool.false_eq_true, if_false]
      have h := eq_single (a := (Fin.last T, p)) (F := M (0, p)) fun g hg =>
        hM _ _ (by simp [pivotMatrix, cutRow, hp, hg])
      rw [← hout 0 p hp]
      conv_lhs => rw [h]
      conv_rhs => rw [h]
      simp
    · simp only [if_true]
      have h := eq_single (a := ((0 : Fin (T + 1)), p)) (F := M (Fin.last T, p)) fun g hg =>
        hM _ _ (by simp [pivotMatrix, hp, hg])
      conv_lhs => rw [h]
      simp [hx, flowLabels, hp, symm_pivotPerm_zero hc]
  have hinvo : inv o = false := by simpa using hc.base
  have hzero : x 0 o = 0 := by
    have h := hcut o
    rw [symm_pivotPerm_zero hc, hinvo] at h
    simp only [Bool.false_eq_true, if_false] at h
    rw [← hout 0 o hinvo]
    refine Finset.sum_eq_zero fun g _ => hM _ _ ?_
    simp [pivotMatrix, cutRow, hinvo]
  have htop : x (Fin.last T) = x 0 := by
    funext p
    have h := hbal (Fin.last T, p)
    simp only [Fin.last_add_one, hcut] at h
    rw [Finset.sum_eq_single p (fun q _ hq => by simp [Ne.symm hq]) (fun hq => absurd
      (Finset.mem_univ p) hq)] at h
    cases hp : inv p
    · simp only [hp, Bool.false_eq_true, if_false, Pi.single_eq_same, add_zero] at h
      rw [← hout _ p hp, h]
    · simp only [hp, if_true] at h
      have h' := hcut p
      rw [symm_pivotPerm_zero hc, hp] at h'
      simp only [if_true] at h'
      rw [h'] at h
      have hT : (Fin.last T) ≠ (0 : Fin (T + 1)) := by
        have hpo : p ≠ o := fun e => by rw [e, hinvo] at hp; exact Bool.noConfusion hp
        obtain ⟨u, -⟩ := hc.exists_right p hpo
        exact fun e => absurd (congrArg Fin.val e) (by simpa using u.pos.ne')
      simpa [hT] using h.symm
  -- the crossings
  have hcross : ∀ u, Admissible inv (c u) (label inv (x u.castSucc)) (label inv (x u.succ)) ∧
      ∀ p, flowMatrix inv c x ((pivotPerm c (sgn inv)).symm (u.succ, p)) =
        M ((pivotPerm c (sgn inv)).symm (u.succ, p)) := by
    intro u
    obtain ⟨hidle, hposR, hpp, hmp, hnegL, hnegR⟩ := symm_row_eq hc hM u
    rw [← hx] at hidle hposR hpp hmp hnegL hnegR
    have hne := (c u).ne
    have hs : u.castSucc ≠ u.succ := u.castSucc_lt_succ.ne
    have hr := inv_right hc u
    -- the flow into a variable below the crossing
    have hin : ∀ q, ∑ p, M ((pivotPerm c (sgn inv)).symm (u.succ, p)) (u.castSucc, q) =
        M ((pivotPerm c (sgn inv)).symm (u.succ, (c u).left)) (u.castSucc, q) +
          M ((pivotPerm c (sgn inv)).symm (u.succ, (c u).right)) (u.castSucc, q) +
          if q ≠ (c u).left ∧ q ≠ (c u).right ∧ inv q = false then x u.succ q else 0 := by
      intro q
      rw [← Finset.sum_add_sum_compl {(c u).left, (c u).right}, Finset.sum_pair hne]
      congr 1
      have h : ∀ p ∈ ({(c u).left, (c u).right} : Finset ι)ᶜ,
          M ((pivotPerm c (sgn inv)).symm (u.succ, p)) (u.castSucc, q) =
            if p = q then (if inv p then 0 else x u.succ p) else 0 := by
        intro p hp
        simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        rw [hidle p hp.1 hp.2]
        cases hi : inv p <;> simp [Pi.single_apply, hs, eq_comm]
      rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
      by_cases hq : q = (c u).left ∨ q = (c u).right
      · rcases hq with rfl | rfl <;> simp
      · push Not at hq
        cases hi : inv q <;> simp [hq.1, hq.2]
    have hb : ∀ q, ∑ h, M (u.castSucc, q) h =
        ∑ p, M ((pivotPerm c (sgn inv)).symm (u.succ, p)) (u.castSucc, q) +
          if inv q then x u.castSucc q else 0 := fun q => by
      rw [hbal, Fin.coeSucc_eq_succ]
    have hoff : ∀ q, q ≠ (c u).left → q ≠ (c u).right → x u.succ q = x u.castSucc q := by
      intro q hl hr'
      have h := hb q
      rw [hin q] at h
      have hL : M ((pivotPerm c (sgn inv)).symm (u.succ, (c u).left)) (u.castSucc, q) = 0 ∧
          M ((pivotPerm c (sgn inv)).symm (u.succ, (c u).right)) (u.castSucc, q) = 0 := by
        cases hp : (c u).pos
        · obtain ⟨b, hR⟩ := hnegR hp
          rw [hnegL hp, hR]
          cases hi : inv (c u).left <;> simp [hs, hl, hr']
        · rw [hposR hp]
          cases hi : inv (c u).left
          · obtain ⟨a, b, hA, -⟩ := hpp hp hi
            rw [hA]
            simp [hl, hr']
          · obtain ⟨b, hA⟩ := hmp hp hi
            rw [hA]
            simp [hs, hl, hr']
      rw [hL.1, hL.2] at h
      cases hi : inv q
      · simp only [hi, hl, hr', ne_eq, not_false_eq_true, and_self, if_true, Bool.false_eq_true,
          if_false, zero_add, add_zero, hout _ q hi] at h
        exact h.symm
      · have hpart : partner c (sgn inv) u q = q := by
          unfold partner
          split_ifs
          · exact Equiv.swap_apply_of_ne_of_ne hl hr'
          · rfl
        have h' := hidle q hl hr'
        rw [symm_pivotPerm_succ hc, hi] at h'
        simp only [if_true, hpart] at h'
        rw [h'] at h
        simpa [hi] using h
    have hidle' : ∀ p, p ≠ (c u).left → p ≠ (c u).right →
        flowMatrix inv c x ((pivotPerm c (sgn inv)).symm (u.succ, p)) =
          M ((pivotPerm c (sgn inv)).symm (u.succ, p)) := by
      intro p hl hr'
      rw [hidle p hl hr', symm_pivotPerm_succ hc]
      have hpart : partner c (sgn inv) u p = p := by
        unfold partner
        split_ifs
        · exact Equiv.swap_apply_of_ne_of_ne hl hr'
        · rfl
      cases hi : inv p <;> simp [flowMatrix, flowStdRow, flowInvRow, hi, hpart, hl, hr']
    have hbl := hb (c u).left
    have hbr := hb (c u).right
    rw [hin] at hbl hbr
    suffices key : (if (c u).pos = inv (c u).left then
          (if (c u).pos then
            x u.succ (c u).right + x u.castSucc (c u).left =
              x u.castSucc (c u).right + x u.succ (c u).left
          else x u.succ (c u).left + x u.castSucc (c u).right =
              x u.castSucc (c u).left + x u.succ (c u).right)
        else x u.succ (c u).left + x u.succ (c u).right =
            x u.castSucc (c u).left + x u.castSucc (c u).right ∧
          (if (c u).pos then x u.castSucc (c u).right ≤ x u.succ (c u).left
            else x u.succ (c u).right ≤ x u.castSucc (c u).left)) ∧
        flowMatrix inv c x ((pivotPerm c (sgn inv)).symm (u.succ, (c u).left)) =
          M ((pivotPerm c (sgn inv)).symm (u.succ, (c u).left)) ∧
        flowMatrix inv c x ((pivotPerm c (sgn inv)).symm (u.succ, (c u).right)) =
          M ((pivotPerm c (sgn inv)).symm (u.succ, (c u).right)) by
      refine ⟨admissible_of_eq hr hoff key.1, fun p => ?_⟩
      by_cases hl : p = (c u).left
      · rw [hl]; exact key.2.1
      · by_cases hr' : p = (c u).right
        · rw [hr']; exact key.2.2
        · exact hidle' p hl hr'
    cases hp : (c u).pos <;> cases hl : inv (c u).left <;>
      simp only [hp, Bool.not_true, Bool.not_false] at hr
    · -- negative, left `+`
      have hP : partner c (sgn inv) u = 1 := by simp [partner, hl]
      have hπR : (pivotPerm c (sgn inv)).symm (u.succ, (c u).right) =
          (u.castSucc, (c u).right) := by simp [symm_pivotPerm_succ hc, hr, hP]
      have hπL : (pivotPerm c (sgn inv)).symm (u.succ, (c u).left) = (u.succ, (c u).left) := by
        simp [symm_pivotPerm_succ hc, hl]
      obtain ⟨b, hR⟩ := hnegR hp
      have hL := hnegL hp
      simp only [hl, Bool.false_eq_true, if_false, hπR, hπL] at hR hL
      simp [hout _ _ hl, hR, hL, hπR, hπL, hl, hr, hne, hne.symm, hs,
        Finset.sum_add_distrib] at hbl hbr
      refine ⟨by simp; omega, ?_, ?_⟩
      · rw [hπL, hL]
        simp [flowMatrix, flowStdRow, hl, hp]
      · rw [hπR, hR, ← hbl]
        simp [flowMatrix, flowInvRow, hr, hl, hne.symm]
    · -- negative, left `-`
      have hπR : (pivotPerm c (sgn inv)).symm (u.succ, (c u).right) =
          (u.castSucc, (c u).left) := by simp [symm_pivotPerm_succ hc, hr, partner, hp, hl]
      have hπL : (pivotPerm c (sgn inv)).symm (u.succ, (c u).left) =
          (u.castSucc, (c u).right) := by simp [symm_pivotPerm_succ hc, partner, hp, hl]
      obtain ⟨b, hR⟩ := hnegR hp
      have hL := hnegL hp
      simp only [hl, if_true, hπR, hπL] at hR hL
      simp [hR, hL, hπR, hπL, hl, hr, hne, hne.symm, hs,
        Finset.sum_add_distrib] at hbl hbr
      refine ⟨by simp; omega, ?_, ?_⟩
      · rw [hπL, hL]
        simp [flowMatrix, flowInvRow, hr, hl, hne.symm]
      · rw [hπR, hR, show b = x u.castSucc (c u).left - x u.succ (c u).right by omega]
        simp [flowMatrix, flowInvRow, hl, hp]
    · -- positive, left `+`
      have hπR : (pivotPerm c (sgn inv)).symm (u.succ, (c u).right) = (u.succ, (c u).right) := by
        simp [symm_pivotPerm_succ hc, hr]
      have hπL : (pivotPerm c (sgn inv)).symm (u.succ, (c u).left) = (u.succ, (c u).left) := by
        simp [symm_pivotPerm_succ hc, hl]
      obtain ⟨a, b, hA, hab⟩ := hpp hp hl
      have hR := hposR hp
      simp only [hπR, hπL] at hR hA
      simp [hout _ _ hl, hout _ _ hr, hR, hA, hπR, hπL, hl, hr, hne, hne.symm] at hbl hbr
      refine ⟨by simp; omega, ?_, ?_⟩
      · rw [hπL, hA, show b = x u.castSucc (c u).right by omega,
          show a = x u.succ (c u).left - x u.castSucc (c u).right by omega]
        simp [flowMatrix, flowStdRow, hl, hp]
      · rw [hπR, hR]
        simp [flowMatrix, flowStdRow, hr, hne.symm]
    · -- positive, left `-`
      have hπR : (pivotPerm c (sgn inv)).symm (u.succ, (c u).right) = (u.succ, (c u).right) := by
        simp [symm_pivotPerm_succ hc, hr]
      have hπL : (pivotPerm c (sgn inv)).symm (u.succ, (c u).left) =
          (u.castSucc, (c u).left) := by simp [symm_pivotPerm_succ hc, partner, hp, hl]
      obtain ⟨b, hA⟩ := hmp hp hl
      have hR := hposR hp
      simp only [hπR, hπL] at hR hA
      simp [hout _ _ hr, hR, hA, hπR, hπL, hl, hr, hne, hne.symm, hs,
        Finset.sum_add_distrib] at hbl hbr
      refine ⟨by simp; omega, ?_, ?_⟩
      · rw [hπL, hA, show b = x u.castSucc (c u).right by omega]
        simp [flowMatrix, flowInvRow, hl, hp]
      · rw [hπR, hR]
        simp [flowMatrix, flowStdRow, hr, hne.symm]
  refine ⟨⟨htop, hzero, fun u => (hcross u).1⟩, ?_⟩
  funext f
  obtain ⟨⟨t, p⟩, rfl⟩ := (pivotPerm c (sgn inv)).symm.surjective f
  induction t using Fin.cases with
  | zero =>
    rw [hcut, symm_pivotPerm_zero hc]
    cases hp : inv p <;> simp [flowMatrix, hp]
  | succ u => exact (hcross u).2 p

end HomogeneousBraid
