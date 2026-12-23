/-
The complex of a diagram as a family of local complexes at some of its crossings.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CancellationMatrix
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexAssembly
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComponentHomotopy
import Mathlib.Data.ZMod.Basic

/-!
# Local complexes of a diagram

A split `e` of the crossings of an uncoloured diagram into `p` outer and `q` local ones makes its
complex a family of local complexes over the outer choices.  With the signs corrected by
`GlFoam.DrawnDiagram.splitSign` the outer steps have the signs of the outer crossings alone and
the local steps those of the local crossings alone, and the complex is the total one.

* `GlFoam.DrawnDiagram.localFamily`: the family; `GlFoam.DrawnDiagram.localFamily_diff_apply`
  gives its local entries.
* `GlFoam.DrawnDiagram.isNaturalComplex_localFamily`: it is a natural complex.
* `GlFoam.DrawnDiagram.isNaturalMap_localFamily`: natural maps between local choices.
* `GlFoam.DrawnDiagram.gradedHomotopyEquivalent_of_localFamily`: equivalent families of two
  diagrams with the same outer crossings give a graded homotopy equivalence.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

namespace DrawnDiagram

variable {p q : ℕ} {D : DrawnDiagram} (hD : ∀ x, D.colour x = 1)
  (e : Fin p ⊕ Fin q ≃ Fin D.numCrossings)

/-- The choice with given choices at the outer and at the local crossings. -/
noncomputable def splitState : (Fin p → Fin 2) × (Fin q → Fin 2) ≃ D.State :=
  (Equiv.sumArrowEquivProdArrow (Fin p) (Fin q) (Fin 2)).symm.trans
    (Equiv.piCongr e fun _ => finCongr (by simp [leftColour, rightColour, hD]))

/-- The value of the choice at a crossing. -/
theorem val_splitState (x : (Fin p → Fin 2) × (Fin q → Fin 2)) (a : Fin p ⊕ Fin q) :
    (splitState hD e x (e a) : ℕ) = (Sum.elim x.1 x.2 a : Fin 2) := by
  rw [splitState, Equiv.trans_apply, Equiv.piCongr_apply_apply]
  rfl

/-- The pairs of crossings out of the order outer before local, counted with the choices. -/
noncomputable def splitInversions (x : (Fin p → Fin 2) × (Fin q → Fin 2)) : ℤ :=
  ∑ a, ∑ b, if a < b ∧ finSumFinEquiv (e.symm b) < finSumFinEquiv (e.symm a) then
    ((splitState hD e x a : ℕ) : ℤ) * (splitState hD e x b : ℕ) else 0

/-- The sign that corrects the signs of the steps for the order outer before local. -/
noncomputable def splitSign (x : (Fin p → Fin 2) × (Fin q → Fin 2)) : ℤ :=
  (((splitInversions hD e x).negOnePow : ℤˣ) : ℤ)

/-- The correcting sign squares to one. -/
theorem splitSign_mul_self (x : (Fin p → Fin 2) × (Fin q → Fin 2)) :
    splitSign hD e x * splitSign hD e x = 1 := by
  rw [splitSign, ← Units.val_mul, Int.units_mul_self, Units.val_one]

/-- A step after correction has the parity of the choices before it in the order outer before
local. -/
theorem stepSign_splitSign {x y : (Fin p → Fin 2) × (Fin q → Fin 2)} {c : Fin p ⊕ Fin q}
    (h : D.IsStepAt (e c) (splitState hD e x) (splitState hD e y)) :
    splitSign hD e x * splitSign hD e y * D.stepSign (e c) (splitState hD e x) =
      (((∑ a, if finSumFinEquiv a < finSumFinEquiv c then
        ((Sum.elim x.1 x.2 a : Fin 2) : ℤ) else 0).negOnePow : ℤˣ) : ℤ) := by
  classical
  simp only [splitSign, stepSign, ← Units.val_mul, ← Int.negOnePow_add]
  refine congrArg _ ((Int.negOnePow_eq_iff _ _).2 ?_)
  rw [even_iff_two_dvd, ← Nat.cast_two, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hval : ∀ a, ((splitState hD e y a : ℕ) : ZMod 2) =
      (splitState hD e x a : ℕ) + if a = e c then 1 else 0 := by
    intro a
    by_cases ha : a = e c
    · subst ha
      have hstep := h.2
      rw [if_pos rfl]
      split_ifs at hstep
      · rw [hstep, Nat.cast_add, Nat.cast_one, add_assoc]
        simp [show (1 : ZMod 2) + 1 = 0 by decide]
      · rw [hstep, Nat.cast_add, Nat.cast_one]
    · rw [h.1 a ha, if_neg ha, add_zero]
  have hsum : (∑ a, if finSumFinEquiv a < finSumFinEquiv c then
      ((Sum.elim x.1 x.2 a : Fin 2) : ℤ) else 0) =
        ∑ d, if finSumFinEquiv (e.symm d) < finSumFinEquiv c then
          ((splitState hD e x d : ℕ) : ℤ) else 0 := by
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Equiv.symm_apply_apply, val_splitState]
  rw [hsum, splitInversions, splitInversions, Finset.sum_filter]
  simp only [Int.cast_sub, Int.cast_add, Int.cast_sum, apply_ite (Int.cast : ℤ → ZMod 2),
    Int.cast_mul, Int.cast_natCast, Int.cast_zero, hval]
  rw [← Finset.sum_add_distrib]
  have key : ∀ a b : Fin D.numCrossings,
      ((if a < b ∧ finSumFinEquiv (e.symm b) < finSumFinEquiv (e.symm a) then
          ((splitState hD e x a : ℕ) : ZMod 2) * (splitState hD e x b : ℕ) else 0) +
        if a < b ∧ finSumFinEquiv (e.symm b) < finSumFinEquiv (e.symm a) then
          (((splitState hD e x a : ℕ) : ZMod 2) + if a = e c then 1 else 0) *
            ((splitState hD e x b : ℕ) + if b = e c then 1 else 0) else 0) =
      (if a = e c then (if e c < b ∧ finSumFinEquiv (e.symm b) < finSumFinEquiv c then
          ((splitState hD e x b : ℕ) : ZMod 2) else 0) else 0) +
        if b = e c then (if a < e c ∧ finSumFinEquiv c < finSumFinEquiv (e.symm a) then
          ((splitState hD e x a : ℕ) : ZMod 2) else 0) else 0 := by
    intro a b
    have two : ∀ z : ZMod 2, z + z = 0 := by decide
    by_cases ha : a = e c
    · subst ha
      by_cases hb : b = e c
      · subst hb; simp
      · by_cases hc : e c < b ∧ finSumFinEquiv (e.symm b) < finSumFinEquiv c
        · simp [hb, hc, add_mul, ← add_assoc, two]
        · simp [hb, hc]
    · by_cases hb : b = e c
      · subst hb
        by_cases hc : a < e c ∧ finSumFinEquiv c < finSumFinEquiv (e.symm a)
        · simp [ha, hc, mul_add, ← add_assoc, two]
        · simp [ha, hc]
      · split_ifs <;> simp [two]
  have hG : (∑ a, ((∑ b, if a < b ∧ finSumFinEquiv (e.symm b) < finSumFinEquiv (e.symm a) then
        ((splitState hD e x a : ℕ) : ZMod 2) * (splitState hD e x b : ℕ) else 0) +
      ∑ b, if a < b ∧ finSumFinEquiv (e.symm b) < finSumFinEquiv (e.symm a) then
        (((splitState hD e x a : ℕ) : ZMod 2) + if a = e c then 1 else 0) *
          ((splitState hD e x b : ℕ) + if b = e c then 1 else 0) else 0)) =
      ∑ d, ((if e c < d ∧ finSumFinEquiv (e.symm d) < finSumFinEquiv c then
          ((splitState hD e x d : ℕ) : ZMod 2) else 0) +
        if d < e c ∧ finSumFinEquiv c < finSumFinEquiv (e.symm d) then
          ((splitState hD e x d : ℕ) : ZMod 2) else 0) := by
    simp only [← Finset.sum_add_distrib, key]
    simp only [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      simp
    · simp
  rw [hG, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun d _ => ?_
  have two : ∀ z : ZMod 2, z + z = 0 := by decide
  rcases lt_trichotomy d (e c) with h₁ | rfl | h₁
  · rcases lt_trichotomy (finSumFinEquiv (e.symm d)) (finSumFinEquiv c) with h₂ | h₂ | h₂
    · simp [h₁, h₂, h₁.not_gt, h₂.not_gt]
    · exact absurd ((e.symm_apply_eq).1 (finSumFinEquiv.injective h₂)) h₁.ne
    · simp [h₁, h₂, h₁.not_gt, h₂.not_gt, two]
  · simp
  · rcases lt_trichotomy (finSumFinEquiv (e.symm d)) (finSumFinEquiv c) with h₂ | h₂ | h₂
    · simp [h₁, h₂, h₁.not_gt, h₂.not_gt]
    · exact absurd ((e.symm_apply_eq).1 (finSumFinEquiv.injective h₂)) h₁.ne'
    · simp [h₁, h₂, h₁.not_gt, h₂.not_gt]

/-- The outer sign of a step: the parity of the choices at the earlier outer crossings. -/
noncomputable def outerSign (c : Fin p) (o : Fin p → Fin 2) : ℤ :=
  (((∑ b, if b < c then ((o b : Fin 2) : ℤ) else 0).negOnePow : ℤˣ) : ℤ)

/-- The parity of all the outer choices. -/
noncomputable def outerParity (o : Fin p → Fin 2) : ℤ :=
  (((∑ b, ((o b : Fin 2) : ℤ)).negOnePow : ℤˣ) : ℤ)

/-- The parity of the outer choices squares to one. -/
theorem outerParity_mul_self (o : Fin p → Fin 2) : outerParity o * outerParity o = 1 := by
  rw [outerParity, ← Units.val_mul, Int.units_mul_self, Units.val_one]

/-- After correction an outer step has the outer sign. -/
theorem stepSign_outer {x y : (Fin p → Fin 2) × (Fin q → Fin 2)} {c : Fin p}
    (h : D.IsStepAt (e (.inl c)) (splitState hD e x) (splitState hD e y)) :
    splitSign hD e x * splitSign hD e y * D.stepSign (e (.inl c)) (splitState hD e x) =
      outerSign c x.1 := by
  have h₁ : ∀ b, (finSumFinEquiv (.inl b : Fin p ⊕ Fin q) <
      finSumFinEquiv (.inl c : Fin p ⊕ Fin q)) ↔ b < c := fun b => by
        simp only [finSumFinEquiv_apply_left, Fin.lt_def, Fin.val_castAdd]
  have h₂ : ∀ b, ¬ finSumFinEquiv (.inr b : Fin p ⊕ Fin q) <
      finSumFinEquiv (.inl c : Fin p ⊕ Fin q) := fun b => by
        simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.lt_def,
          Fin.val_castAdd, Fin.val_natAdd]
        omega
  rw [stepSign_splitSign hD e h, outerSign, Fintype.sum_sum_type]
  simp only [h₁, h₂, if_false, Finset.sum_const_zero, add_zero, Sum.elim_inl]

/-- After correction a local step has the sign of the local crossings times the outer parity. -/
theorem stepSign_inner {x y : (Fin p → Fin 2) × (Fin q → Fin 2)} {a : Fin q}
    (h : D.IsStepAt (e (.inr a)) (splitState hD e x) (splitState hD e y)) :
    outerParity x.1 *
        (splitSign hD e x * splitSign hD e y * D.stepSign (e (.inr a)) (splitState hD e x)) =
      outerSign a x.2 := by
  have h₁ : ∀ b, finSumFinEquiv (.inl b : Fin p ⊕ Fin q) <
      finSumFinEquiv (.inr a : Fin p ⊕ Fin q) := fun b => by
        simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.lt_def,
          Fin.val_castAdd, Fin.val_natAdd]
        omega
  have h₂ : ∀ b, (finSumFinEquiv (.inr b : Fin p ⊕ Fin q) <
      finSumFinEquiv (.inr a : Fin p ⊕ Fin q)) ↔ b < a := fun b => by
        simp only [finSumFinEquiv_apply_right, Fin.lt_def, Fin.val_natAdd]
        omega
  rw [stepSign_splitSign hD e h, outerSign, outerParity, ← Units.val_mul, ← Int.negOnePow_add,
    Fintype.sum_sum_type]
  simp only [h₁, h₂, if_true, Sum.elim_inl, Sum.elim_inr]
  refine congrArg _ ((Int.negOnePow_eq_iff _ _).2 ?_)
  rw [← add_assoc, add_sub_cancel_right]
  exact ⟨∑ b, ((x.1 b : Fin 2) : ℤ), rfl⟩

/-- A step changes the choice at its crossing only, by one. -/
theorem splitState_step {x y : (Fin p → Fin 2) × (Fin q → Fin 2)} {c : Fin p ⊕ Fin q}
    (h : D.IsStepAt (e c) (splitState hD e x) (splitState hD e y)) :
    (∀ a, a ≠ c → Sum.elim y.1 y.2 a = Sum.elim x.1 x.2 a) ∧
      Sum.elim y.1 y.2 c ≠ Sum.elim x.1 x.2 c := by
  refine ⟨fun a ha => ?_, fun he => ?_⟩
  · have h₁ := congrArg Fin.val (h.1 (e a) fun hh => ha (e.injective hh))
    rw [val_splitState, val_splitState] at h₁
    exact Fin.ext h₁
  · have h₂ := h.2
    rw [val_splitState, val_splitState, he] at h₂
    split_ifs at h₂ <;> omega

/-- An outer step changes the parity. -/
theorem outerParity_step {x y : (Fin p → Fin 2) × (Fin q → Fin 2)} {c : Fin p}
    (h : D.IsStepAt (e (.inl c)) (splitState hD e x) (splitState hD e y)) :
    outerParity y.1 = -outerParity x.1 := by
  obtain ⟨h₁, h₂⟩ := splitState_step hD e h
  have e₁ : (∑ b, ((y.1 b : Fin 2) : ℤ)) =
      (∑ b, ((x.1 b : Fin 2) : ℤ)) + (((y.1 c : Fin 2) : ℤ) - ((x.1 c : Fin 2) : ℤ)) := by
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_single c (fun b _ hb => ?_) (fun hc => absurd (Finset.mem_univ c) hc)
    rw [show y.1 b = x.1 b from h₁ (.inl b) (by simpa using hb), sub_self]
  have e₂ : (((y.1 c : Fin 2) : ℤ) - ((x.1 c : Fin 2) : ℤ)).negOnePow = -1 := by
    replace h₂ : y.1 c ≠ x.1 c := h₂
    revert h₂
    generalize y.1 c = a
    generalize x.1 c = b
    revert a b
    decide
  rw [outerParity, outerParity, e₁, Int.negOnePow_add, e₂, mul_neg_one, Units.val_neg]

variable (N : ℕ) (k : Type) [CommRing k]

/-- The part of the differential between two states of the split, with the corrected sign. -/
noncomputable def splitTransition (x y : (Fin p → Fin 2) × (Fin q → Fin 2)) :
    StateSpace N k (D.resolution (splitState hD e x)) →ₗ[SymPoly N k]
      StateSpace N k (D.resolution (splitState hD e y)) :=
  (splitSign hD e x * splitSign hD e y) •
    D.transition N k (splitState hD e x) (splitState hD e y)

/-- The local complexes over the outer choices. -/
noncomputable def localFamily :
    StateFamily k (SymPoly N k)
      (fun o l => StateSpace N k (D.resolution (splitState hD e (o, l)))) :=
  StateFamily.ofMatrix (fun l => -∑ a, D.crossingSign (e (.inr a)) * ((l a : Fin 2) : ℤ))
    (fun o l j => StateSpace.part N k (D.resolution (splitState hD e (o, l)))
      (j - D.stateShift N (splitState hD e (o, l))))
    outerParity fun x y => splitTransition hD e N k (x.1, x.2) (y.1, y.2)

/-- The homological degree of the outer choices. -/
noncomputable def outerDegree (o : Fin p → Fin 2) : ℤ :=
  -∑ c, D.crossingSign (e (.inl c)) * ((o c : Fin 2) : ℤ)

/-- The degree of a state is the sum of the outer and the local one. -/
theorem stateDegree_splitState (x : (Fin p → Fin 2) × (Fin q → Fin 2)) :
    D.stateDegree (splitState hD e x) =
      outerDegree e x.1 + (localFamily hD e N k).deg x.2 := by
  rw [stateDegree, ← e.sum_comp, Fintype.sum_sum_type]
  simp only [val_splitState, Sum.elim_inl, Sum.elim_inr, outerDegree, localFamily,
    StateFamily.ofMatrix]
  abel

/-- A part of the differential between states that are not one step apart vanishes. -/
theorem transition_eq_zero {r r' : D.State} (h : ∀ c, ¬ D.IsStepAt c r r') :
    D.transition N k r r' = 0 :=
  Finset.sum_eq_zero fun c _ => dif_neg (h c)

/-- A part of the differential along a step. -/
theorem transition_of_step {c : Fin D.numCrossings} {r r' : D.State} (h : D.IsStepAt c r r') :
    D.transition N k r r' = D.stepSign c r • StateSpace.foamMap N k (D.stepFoam h) := by
  rw [transition]
  refine (Finset.sum_eq_single c (fun d _ hd => dif_neg fun h' => ?_)
    (fun hc => absurd (Finset.mem_univ c) hc)).trans (dif_pos h)
  have h₂ := h.2
  rw [h'.1 c (Ne.symm hd)] at h₂
  split_ifs at h₂ <;> omega

/-- The differential of the family along a step at a local crossing. -/
theorem localFamily_diff_apply {o : Fin p → Fin 2} {l l' : Fin q → Fin 2} {b : Fin q}
    (h : D.IsStepAt (e (.inr b)) (splitState hD e (o, l)) (splitState hD e (o, l')))
    (a : StateSpace N k (D.resolution (splitState hD e (o, l)))) :
    (localFamily hD e N k).diff o (Pi.single l a) l' =
      outerSign b l • StateSpace.foamMap N k (D.stepFoam h) a := by
  rw [localFamily, StateFamily.diff_ofMatrix_single, splitTransition, transition_of_step N k h,
    smul_smul, LinearMap.smul_apply, smul_smul, stepSign_inner hD e h]

variable {N k}

/-- A nonzero part of the differential changes one choice, outer or local, by a step. -/
theorem splitTransition_ne_zero {x y : (Fin p → Fin 2) × (Fin q → Fin 2)}
    (h : splitTransition hD e N k x y ≠ 0) :
    (x.1 = y.1 ∨ x.2 = y.2) ∧
      D.stateDegree (splitState hD e y) = D.stateDegree (splitState hD e x) + 1 := by
  obtain ⟨c, hc⟩ : ∃ c, D.IsStepAt c (splitState hD e x) (splitState hD e y) := by
    by_contra hn
    refine h ?_
    rw [splitTransition, transition_eq_zero N k (not_exists.1 hn), smul_zero]
  refine ⟨?_, D.stateDegree_step hc⟩
  obtain ⟨c | b, rfl⟩ := e.surjective c
  · exact .inr (funext fun b => ((splitState_step hD e hc).1 (.inr b) (by simp)).symm)
  · exact .inl (funext fun b => ((splitState_step hD e hc).1 (.inl b) (by simp)).symm)

/-- The signs change along the steps. -/
theorem outerParity_or_splitTransition (o o' : Fin p → Fin 2) (l : Fin q → Fin 2) :
    outerParity o' = -outerParity o ∨ splitTransition hD e N k (o, l) (o', l) = 0 := by
  by_cases h : ∃ c, D.IsStepAt (e (.inl c)) (splitState hD e (o, l)) (splitState hD e (o', l))
  · obtain ⟨c, hc⟩ := h
    exact .inl (outerParity_step hD e hc)
  · refine .inr ?_
    rw [splitTransition, transition_eq_zero, smul_zero]
    intro c hc
    obtain ⟨c | b, rfl⟩ := e.surjective c
    · exact h ⟨c, hc⟩
    · exact (splitState_step hD e hc).2 rfl

/-- The signs change along the steps of the family. -/
theorem outerParity_or_step (o o' : Fin p → Fin 2) :
    outerParity o' = -outerParity o ∨ (localFamily hD e N k).step o o' = 0 := by
  by_cases h : outerParity o' = -outerParity o
  · exact .inl h
  · refine .inr (LinearMap.ext fun a => funext fun l => ?_)
    rw [localFamily, StateFamily.step_ofMatrix_apply,
      (outerParity_or_splitTransition hD e o o' l).resolve_left h]
    rfl

open Classical in
/-- The components of the square of the differential vanish. -/
theorem sum_transition_comp (hC : IsGradedComplex (D.differential N k)
    (D.chainPart N k)) (r r'' : D.State)
    (a : StateSpace N k (D.resolution r)) :
    ∑ r', D.transition N k r' r'' (D.transition N k r r' a) = 0 := by
  by_cases hd : D.stateDegree r'' = D.stateDegree r + 1 + 1
  · have h := congrFun (LinearMap.congr_fun (hC.1 (D.stateDegree r))
      (Pi.single (⟨r, rfl⟩ : {s : D.State // D.stateDegree s = D.stateDegree r}) a)) ⟨r'', hd⟩
    rw [LinearMap.comp_apply, ← componentMap_transition, ← componentMap_transition,
      componentMap_comp_apply _ _ _ _ ?_, Finset.sum_eq_single ⟨r, rfl⟩ ?_ ?_] at h
    · simpa using h
    · exact fun b _ hb => by simp [Pi.single_eq_of_ne hb]
    · exact fun hb => absurd (Finset.mem_univ _) hb
    · intro s s' hs hs' z
      rw [transition_eq_zero N k (r := s) (r' := s') fun c hc => hs'
        ((D.stateDegree_step hc).trans (by rw [hs])), LinearMap.zero_apply, map_zero]
  · refine Finset.sum_eq_zero fun r' _ => ?_
    by_cases h₁ : ∃ c, D.IsStepAt c r r'
    · obtain ⟨c, hc⟩ := h₁
      rw [transition_eq_zero N k (r := r') fun c' hc' => hd
        ((D.stateDegree_step hc').trans (by rw [D.stateDegree_step hc])), LinearMap.zero_apply]
    · rw [transition_eq_zero N k (r := r) (not_exists.1 h₁), LinearMap.zero_apply, map_zero]

/-- The local complexes form a natural complex. -/
theorem isNaturalComplex_localFamily (hC : IsGradedComplex (D.differential N k) (D.chainPart N k)) :
    (localFamily hD e N k).IsNaturalComplex := by
  refine StateFamily.isNaturalComplex_ofMatrix (outerDegree e) (fun x y h => ?_)
    (fun x y j a ha => ?_) (outerParity_or_splitTransition hD e) fun x z a => ?_
  · obtain ⟨h₁, h₂⟩ := splitTransition_ne_zero hD e h
    rw [stateDegree_splitState hD e N k, stateDegree_splitState hD e N k] at h₂
    exact ⟨h₁, h₂⟩
  · rw [splitTransition, LinearMap.smul_apply]
    exact zsmul_mem (D.transition_mem_part k N _ _ ha) _
  · simp only [splitTransition, LinearMap.smul_apply, map_zsmul, smul_smul]
    have h := sum_transition_comp hC (splitState hD e x) (splitState hD e z) a
    rw [← (splitState hD e).sum_comp] at h
    refine Eq.trans ?_ ((congrArg ((splitSign hD e x * splitSign hD e z) • ·) h).trans
      (smul_zero _))
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    linear_combination (splitSign hD e x * splitSign hD e z) * splitSign_mul_self hD e y

/-- The complex is, up to signs, the total one of the family. -/
theorem totalDiff_localFamily (a : ∀ r, StateSpace N k (D.resolution r))
    (z : (Fin p → Fin 2) × (Fin q → Fin 2)) :
    (localFamily hD e N k).totalDiff outerParity
        (StateFamily.signedEquiv (R := SymPoly N k)
          (X := fun r => StateSpace N k (D.resolution r)) (splitState hD e) (splitSign hD e)
          (splitSign_mul_self hD e) a) z =
      splitSign hD e z •
        ∑ r, D.transition N k r (splitState hD e (z.1, z.2)) (a r) := by
  rw [localFamily, StateFamily.totalDiff_ofMatrix outerParity_mul_self ?_,
    Finset.smul_sum, ← (splitState hD e).sum_comp]
  · refine Finset.sum_congr rfl fun y _ => ?_
    show splitTransition hD e N k y z (splitSign hD e y • a (splitState hD e y)) = _
    rw [splitTransition, LinearMap.smul_apply, map_zsmul, smul_smul]
    congr 1
    linear_combination (splitSign hD e z) * splitSign_mul_self hD e y
  · intro x y h
    obtain ⟨h₁, h₂⟩ := splitTransition_ne_zero hD e h
    refine ⟨h₁, fun h' => ?_⟩
    subst h'
    omega

/-- A step at an outer crossing depends on the outer choices alone. -/
theorem isStepAt_outer_iff {o o' : Fin p → Fin 2} {l : Fin q → Fin 2} {c : Fin p} :
    D.IsStepAt (e (.inl c)) (splitState hD e (o, l)) (splitState hD e (o', l)) ↔
      (∀ b, b ≠ c → o' b = o b) ∧
        ((D.IsPositive (e (.inl c)) → (o c : ℕ) = (o' c : ℕ) + 1) ∧
          (¬ D.IsPositive (e (.inl c)) → (o' c : ℕ) = (o c : ℕ) + 1)) := by
  classical
  rw [IsStepAt, val_splitState, val_splitState]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun b hb => Fin.ext ?_, fun hp => ?_, fun hp => ?_⟩
    · have h := congrArg Fin.val (h₁ (e (.inl b)) fun h => hb (Sum.inl.inj (e.injective h)))
      rwa [val_splitState, val_splitState] at h
    · rwa [if_pos hp] at h₂
    · rwa [if_neg hp] at h₂
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨fun d hd => Fin.ext ?_, ?_⟩
    · obtain ⟨b | b, rfl⟩ := e.surjective d <;> rw [val_splitState, val_splitState]
      · exact congrArg Fin.val (h₁ b fun h => hd (by rw [h]))
      · rfl
    · by_cases hp : D.IsPositive (e (.inl c))
      · rw [if_pos hp]; exact h₂ hp
      · rw [if_neg hp]; exact h₃ hp

/-- A part along a step at an outer crossing, with the corrected sign. -/
theorem splitTransition_outer {o o' : Fin p → Fin 2} {l : Fin q → Fin 2} {c : Fin p}
    (h : D.IsStepAt (e (.inl c)) (splitState hD e (o, l)) (splitState hD e (o', l))) :
    splitTransition hD e N k (o, l) (o', l) =
      outerSign c o • StateSpace.foamMap N k (D.stepFoam h) := by
  rw [splitTransition, transition_of_step N k h, smul_smul, stepSign_outer hD e h]

/-- The part between two states that agree at the local crossings and are no step apart. -/
theorem splitTransition_eq_zero {o o' : Fin p → Fin 2} {l : Fin q → Fin 2}
    (h : ∀ c, ¬ D.IsStepAt (e (.inl c)) (splitState hD e (o, l)) (splitState hD e (o', l))) :
    splitTransition hD e N k (o, l) (o', l) = 0 := by
  rw [splitTransition, transition_eq_zero, smul_zero]
  intro d hd
  obtain ⟨c | c, rfl⟩ := e.surjective d
  · exact h c hd
  · exact (splitState_step hD e hd).2 rfl

/-- A commuting square does so with one sign at two sides. -/
theorem square_zsmul {R A A' B B' : Type} [CommRing R] [AddCommGroup A] [AddCommGroup A']
    [AddCommGroup B] [AddCommGroup B'] [Module R A] [Module R A'] [Module R B] [Module R B']
    {F T : A →ₗ[R] A'} {G T' : B →ₗ[R] B'} {φ : A →ₗ[R] B} {ψ : A' →ₗ[R] B'} {z : ℤ}
    (hT : T = z • F) (hT' : T' = z • G) (h : ∀ x, G (φ x) = ψ (F x)) (x : A) :
    T' (φ x) = ψ (T x) := by
  simp [hT, hT', h]

/-- A square with two vanishing sides commutes. -/
theorem square_zero {R A A' B B' : Type} [CommRing R] [AddCommGroup A] [AddCommGroup A']
    [AddCommGroup B] [AddCommGroup B'] [Module R A] [Module R A'] [Module R B] [Module R B']
    {T : A →ₗ[R] A'} {T' : B →ₗ[R] B'} {φ : A →ₗ[R] B} {ψ : A' →ₗ[R] B'}
    (hT : T = 0) (hT' : T' = 0) (x : A) : T' (φ x) = ψ (T x) := by
  simp [hT, hT']

/-- A map that commutes with the steps at the outer crossings commutes with those parts of the
differentials. -/
theorem comp_splitTransition {q' : ℕ} {D' : DrawnDiagram} (hD' : ∀ x, D'.colour x = 1)
    (e' : Fin p ⊕ Fin q' ≃ Fin D'.numCrossings)
    (hsign : ∀ c, D'.IsPositive (e' (.inl c)) ↔ D.IsPositive (e (.inl c)))
    {a : Fin q → Fin 2} {b : Fin q' → Fin 2}
    (φ : ∀ o, StateSpace N k (D.resolution (splitState hD e (o, a))) →ₗ[SymPoly N k]
      StateSpace N k (D'.resolution (splitState hD' e' (o, b))))
    (hcomm : ∀ o o' c
      (h : D.IsStepAt (e (.inl c)) (splitState hD e (o, a)) (splitState hD e (o', a)))
      (h' : D'.IsStepAt (e' (.inl c)) (splitState hD' e' (o, b)) (splitState hD' e' (o', b))) x,
      StateSpace.foamMap N k (D'.stepFoam h') (φ o x) =
        φ o' (StateSpace.foamMap N k (D.stepFoam h) x))
    (o o' : Fin p → Fin 2) (x : StateSpace N k (D.resolution (splitState hD e (o, a)))) :
    φ o' (splitTransition hD e N k (o, a) (o', a) x) =
      splitTransition hD' e' N k (o, b) (o', b) (φ o x) := by
  by_cases h : ∃ c, D.IsStepAt (e (.inl c)) (splitState hD e (o, a)) (splitState hD e (o', a))
  · obtain ⟨c, hc⟩ := h
    have hc' : D'.IsStepAt (e' (.inl c)) (splitState hD' e' (o, b))
        (splitState hD' e' (o', b)) := by
      rw [isStepAt_outer_iff hD' e', hsign]
      exact (isStepAt_outer_iff hD e).1 hc
    exact (square_zsmul (φ := φ o) (ψ := φ o') (splitTransition_outer hD e hc)
      (splitTransition_outer hD' e' hc') (hcomm o o' c hc hc') x).symm
  · have h' : ¬ ∃ c, D'.IsStepAt (e' (.inl c)) (splitState hD' e' (o, b))
        (splitState hD' e' (o', b)) := by
      rintro ⟨c, hc⟩
      refine h ⟨c, ?_⟩
      rw [isStepAt_outer_iff hD e, ← hsign]
      exact (isStepAt_outer_iff hD' e').1 hc
    exact (square_zero (φ := φ o) (ψ := φ o')
      (splitTransition_eq_zero hD e (not_exists.1 h))
      (splitTransition_eq_zero hD' e' (not_exists.1 h')) x).symm

/-- A map between one local choice of each diagram is natural when it commutes with the foams of
the steps at the outer crossings. -/
theorem isNaturalMap_localFamily {q' : ℕ} {D' : DrawnDiagram} (hD' : ∀ x, D'.colour x = 1)
    (e' : Fin p ⊕ Fin q' ≃ Fin D'.numCrossings)
    (hsign : ∀ c, D'.IsPositive (e' (.inl c)) ↔ D.IsPositive (e (.inl c))) {n : ℤ}
    (a : Fin q → Fin 2) (b : Fin q' → Fin 2)
    (φ : ∀ o, StateSpace N k (D.resolution (splitState hD e (o, a))) →ₗ[SymPoly N k]
      StateSpace N k (D'.resolution (splitState hD' e' (o, b))))
    (hdeg : (localFamily hD' e' N k).deg b = (localFamily hD e N k).deg a + n)
    (hpart : ∀ o j x,
      x ∈ StateSpace.part N k (D.resolution (splitState hD e (o, a)))
          (j - D.stateShift N (splitState hD e (o, a))) →
        φ o x ∈ StateSpace.part N k (D'.resolution (splitState hD' e' (o, b)))
          (j - D'.stateShift N (splitState hD' e' (o, b))))
    (hcomm : ∀ o o' c
      (h : D.IsStepAt (e (.inl c)) (splitState hD e (o, a)) (splitState hD e (o', a)))
      (h' : D'.IsStepAt (e' (.inl c)) (splitState hD' e' (o, b)) (splitState hD' e' (o', b))) x,
      StateSpace.foamMap N k (D'.stepFoam h') (φ o x) =
        φ o' (StateSpace.foamMap N k (D.stepFoam h) x)) :
    StateFamily.IsNaturalMap (localFamily hD e N k) (localFamily hD' e' N k) n fun o =>
      (LinearMap.single (SymPoly N k)
        (fun l => StateSpace N k (D'.resolution (splitState hD' e' (o, l)))) b).comp
        ((φ o).comp (LinearMap.proj a)) := by
  unfold localFamily at hdeg ⊢
  suffices key : ∀ o o' x, splitTransition hD' e' N k (o, b) (o', b) (φ o x) =
      φ o' (splitTransition hD e N k (o, a) (o', a) x) from
    StateFamily.isNaturalMap_component
      (M := fun o l => StateSpace N k (D.resolution (splitState hD e (o, l))))
      (M' := fun o l => StateSpace N k (D'.resolution (splitState hD' e' (o, l))))
      φ hdeg hpart key
  exact fun o o' x => (comp_splitTransition hD e hD' e' hsign φ hcomm o o' x).symm

/-- **From local families to diagrams.**  Two diagrams with outer crossings of the same signs
whose local families are equivalent have homotopy equivalent complexes keeping the degrees. -/
theorem gradedHomotopyEquivalent_of_localFamily {q' : ℕ} {D' : DrawnDiagram}
    (hD' : ∀ x, D'.colour x = 1) (e' : Fin p ⊕ Fin q' ≃ Fin D'.numCrossings)
    (hsign : ∀ c, D'.IsPositive (e' (.inl c)) ↔ D.IsPositive (e (.inl c)))
    (h : StateFamily.Equivalent (localFamily hD e N k) (localFamily hD' e' N k)) :
    GradedHomotopyEquivalent N k D D' := by
  classical
  have hdeg : ∀ o, outerDegree (D := D') e' o = outerDegree (D := D) e o := fun o => by
    simp only [outerDegree, crossingSign, hsign]
  obtain ⟨f, g, u, v, ⟨fs, gs, us, vs⟩, ⟨fd, gd, ud, vd⟩, ⟨fc, gc⟩, hu, hv⟩ :=
    h.exists_components (E := splitState hD e) (E' := splitState hD' e') (outerDegree e)
      outerParity outerParity_mul_self (outerParity_or_step hD e) (outerParity_or_step hD' e')
      D.stateDegree D'.stateDegree
      (fun r j => StateSpace.part N k (D.resolution r) (j - D.stateShift N r))
      (fun r j => StateSpace.part N k (D'.resolution r) (j - D'.stateShift N r))
      (stateDegree_splitState hD e N k)
      (fun x => by rw [stateDegree_splitState hD' e' N k, hdeg])
      (fun _ _ => rfl) (fun _ _ => rfl) (D.transition N k) (D'.transition N k)
      (splitSign hD e) (splitSign hD' e') (splitSign_mul_self hD e) (splitSign_mul_self hD' e')
      (totalDiff_localFamily hD e) (totalDiff_localFamily hD' e')
  refine gradedHomotopyEquivalent_of_components f g u v fs gs us vs
    (fun r r' j x hx => ?_) (fun r r' j x hx => ?_) (fun r r' j x hx => ?_)
    (fun r r' j x hx => ?_) (fun r r'' _ x => fc r r'' x) (fun r r'' _ x => gc r r'' x)
    (fun r r'' _ x => hu r r'' x) fun r r'' _ x => hv r r'' x
  · exact fd r r' (j + D.stateShift N r) x (by rwa [add_sub_cancel_right])
  · exact gd r r' (j + D'.stateShift N r) x (by rwa [add_sub_cancel_right])
  · exact ud r r' (j + D.stateShift N r) x (by rwa [add_sub_cancel_right])
  · exact vd r r' (j + D'.stateShift N r) x (by rwa [add_sub_cancel_right])

end DrawnDiagram

end GlFoam
