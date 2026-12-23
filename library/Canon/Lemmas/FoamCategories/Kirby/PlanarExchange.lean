/-
Caps and cups on different strands exchange.
-/
import Canon.Lemmas.TemperleyLieb.CapAt
import Canon.Lemmas.TemperleyLieb.ComposeLaws

/-!
# Turnbacks on different strands exchange

Two turnbacks on disjoint pairs of strands give the same diagram in either order, after the places
have been renumbered, and close no circle.  Two are computed by the rules for a cap stacked with a
pairing, the other two are their reflections.

## Main results

* `FoamCat.capAt_comp_capAt`, `FoamCat.cupAt_comp_cupAt`: turnbacks of one kind.
* `FoamCat.capAt_comp_cupAt_of_le`, `FoamCat.cupAt_comp_capAt_of_le`: turnbacks of two kinds.
-/

namespace FoamCat

open TemperleyLiebB

variable {n i j : ℕ}

/-- Leaving out two pairs of places in either order. -/
theorem skipTwo_skipTwo (hij : i ≤ j) (m : Fin n) :
    skipTwo i (skipTwo j m) = skipTwo (j + 2) (skipTwo i m) := by
  apply Fin.ext
  simp only [skipTwo_val]
  split_ifs <;> omega

/-- **Two caps exchange.** -/
theorem capAt_comp_capAt (hij : i ≤ j) (hj : j ≤ n) :
    (Diagram.capAt i (n := n + 2) (by omega)).comp (Diagram.capAt j hj) =
        (Diagram.capAt (j + 2) (n := n + 2) (by omega)).comp (Diagram.capAt i (by omega)) ∧
      (Diagram.capAt i (n := n + 2) (by omega)).loops (Diagram.capAt j hj) = 0 ∧
      (Diagram.capAt (j + 2) (n := n + 2) (by omega)).loops (Diagram.capAt i (n := n) (by omega))
        = 0 := by
  set R :=
    (Diagram.capAt (j + 2) (n := n + 2) (by omega)).comp (Diagram.capAt i (n := n) (by omega))
  have hi : i ≤ n := by omega
  obtain ⟨hA, hB, hC⟩ := capAtPartner_stack_spec (n := n + 2) (j := j + 2) (by omega)
    (isPairing_capAtPartner (n := n) hi)
  change R.1 _ = _ at hA
  replace hB : ∀ x, R.1 (Sum.map (skipTwo (j + 2)) id x) =
      Sum.map (skipTwo (j + 2)) id (capAtPartner i hi x) := hB
  have key := capAtPartner_stack_eq (n := n + 2) (j := i) (by omega)
    (isPairing_capAtPartner hj) R.isPairing ?_ ?_
  · exact ⟨Subtype.ext (congrArg Prod.fst key :), congrArg Prod.snd key, hC⟩
  · have e₀ : (⟨i, by omega⟩ : Fin (n + 2 + 2)) = skipTwo (j + 2) ⟨i, by omega⟩ :=
      Fin.ext (by rw [skipTwo_val]; simp only; split_ifs <;> omega)
    have e₁ : (⟨i + 1, by omega⟩ : Fin (n + 2 + 2)) = skipTwo (j + 2) ⟨i + 1, by omega⟩ :=
      Fin.ext (by rw [skipTwo_val]; simp only; split_ifs <;> omega)
    rw [e₀, e₁]
    exact (hB (Sum.inl _)).trans (congrArg _ (capAtPartner_inl_left hi))
  · rintro (m | m)
    · rcases eq_or_eq_or_exists_skipTwo hj m with rfl | rfl | ⟨m, rfl⟩
      · have e₀ : skipTwo i (⟨j, by omega⟩ : Fin (n + 2)) = ⟨j + 2, by omega⟩ :=
          Fin.ext (by rw [skipTwo_val]; simp only; split_ifs <;> omega)
        have e₁ : skipTwo i (⟨j + 1, by omega⟩ : Fin (n + 2)) = ⟨j + 2 + 1, by omega⟩ :=
          Fin.ext (by rw [skipTwo_val]; simp only; split_ifs <;> omega)
        simp only [Sum.map_inl, capAtPartner_inl_left, e₀, e₁]
        exact hA
      · have e₀ : skipTwo i (⟨j, by omega⟩ : Fin (n + 2)) = ⟨j + 2, by omega⟩ :=
          Fin.ext (by rw [skipTwo_val]; simp only; split_ifs <;> omega)
        have e₁ : skipTwo i (⟨j + 1, by omega⟩ : Fin (n + 2)) = ⟨j + 2 + 1, by omega⟩ :=
          Fin.ext (by rw [skipTwo_val]; simp only; split_ifs <;> omega)
        simp only [Sum.map_inl, capAtPartner_inl_right, e₀, e₁, ← hA, R.isPairing.1]
      · have e := hB (Sum.inl (skipTwo i m))
        simp only [Sum.map_inl, capAtPartner_inl_skipTwo, Sum.map_inr, id,
          ← skipTwo_skipTwo hij] at e ⊢
        exact e
    · have e := hB (Sum.inr m)
      simp only [Sum.map_inr, id, capAtPartner_inr, Sum.map_inl, ← skipTwo_skipTwo hij] at e ⊢
      exact e

/-- **Two cups exchange.** -/
theorem cupAt_comp_cupAt (hij : i ≤ j) (hj : j ≤ n) :
    (Diagram.cupAt j hj).comp (Diagram.cupAt i (n := n + 2) (by omega)) =
        (Diagram.cupAt i (by omega)).comp (Diagram.cupAt (j + 2) (n := n + 2) (by omega)) ∧
      (Diagram.cupAt j hj).loops (Diagram.cupAt i (n := n + 2) (by omega)) = 0 ∧
      (Diagram.cupAt i (n := n) (by omega)).loops (Diagram.cupAt (j + 2) (n := n + 2) (by omega))
        = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := capAt_comp_capAt hij hj
  have h₁' := congrArg Diagram.flip h₁
  rw [Diagram.flip_comp, Diagram.flip_comp] at h₁'
  exact ⟨h₁', (Diagram.loops_flip _ _).trans h₂, (Diagram.loops_flip _ _).trans h₃⟩

/-- **A cap on the left and a cup on the right exchange.** -/
theorem capAt_comp_cupAt_of_le (hij : i ≤ j) (hj : j ≤ n) :
    (Diagram.capAt i (hij.trans hj)).comp (Diagram.cupAt j hj) =
        (Diagram.cupAt (j + 2) (n := n + 2) (by omega)).comp
          (Diagram.capAt i (n := n + 2) (by omega)) ∧
      (Diagram.capAt i (hij.trans hj)).loops (Diagram.cupAt j hj) = 0 ∧
      (Diagram.cupAt (j + 2) (n := n + 2) (by omega)).loops
        (Diagram.capAt i (n := n + 2) (by omega)) = 0 := by
  classical
  have hi : i ≤ n := hij.trans hj
  set L := (Diagram.capAt i hi).comp (Diagram.cupAt j hj)
  obtain ⟨hA, hB, hC⟩ := capAtPartner_stack_spec hi
    (isPairing_flipPartner (isPairing_capAtPartner hj))
  change L.1 _ = _ at hA
  replace hB : ∀ x, L.1 (Sum.map (skipTwo i) id x) =
      Sum.map (skipTwo i) id (flipPartner (capAtPartner j hj) x) := hB
  have hj2 : j + 2 ≤ n + 2 := by omega
  set f := flipPartner (capAtPartner (n := n + 2) (j + 2) hj2) with hf
  set I : Fin (n + 2 + 2) := ⟨i, by omega⟩
  set I' : Fin (n + 2 + 2) := ⟨i + 1, by omega⟩
  have fl : ∀ a, f (Sum.inl a) = Sum.inr (skipTwo (j + 2) a) := fun a => rfl
  have fr : ∀ a, f (Sum.inr (skipTwo (j + 2) a)) = Sum.inl a := fun a =>
    congrArg Sum.swap (capAtPartner_inl_skipTwo hj2 a)
  have fJ : f (Sum.inr ⟨j + 2, by omega⟩) = Sum.inr ⟨j + 3, by omega⟩ :=
    congrArg Sum.swap (capAtPartner_inl_left hj2)
  have fJ' : f (Sum.inr ⟨j + 3, by omega⟩) = Sum.inr ⟨j + 2, by omega⟩ :=
    congrArg Sum.swap (capAtPartner_inl_right hj2)
  have eI : I = skipTwo (j + 2) ⟨i, by omega⟩ :=
    Fin.ext (by rw [skipTwo_val]; simp only [I]; split_ifs <;> omega)
  have eI' : I' = skipTwo (j + 2) ⟨i + 1, by omega⟩ :=
    Fin.ext (by rw [skipTwo_val]; simp only [I']; split_ifs <;> omega)
  have hII : I ≠ I' := fun e => by simp [I, I', Fin.ext_iff] at e
  have fI : f (Sum.inr I) = Sum.inl ⟨i, by omega⟩ := by rw [eI, fr]
  have fI' : f (Sum.inr I') = Sum.inl ⟨i + 1, by omega⟩ := by rw [eI', fr]
  -- the joined pairing at the four kinds of points
  have fF : ∀ m : Fin n, f (Sum.inl (skipTwo i m)) ≠ Sum.inr I ∧
      f (Sum.inl (skipTwo i m)) ≠ Sum.inr I' := by
    intro m
    rw [fl, eI, eI']
    exact ⟨fun e => skipTwo_ne_left i m (congrArg Fin.val
        (skipTwo_injective _ (Sum.inr_injective e))),
      fun e => skipTwo_ne_right i m (congrArg Fin.val
        (skipTwo_injective _ (Sum.inr_injective e)))⟩
  have sA : splice f (Sum.inr I) (Sum.inr I') (Sum.inl ⟨i, by omega⟩) =
      Sum.inl ⟨i + 1, by omega⟩ := by
    rw [splice, if_neg (by simp), if_pos (by rw [fl, ← eI]), fI']
  have sA' : splice f (Sum.inr I) (Sum.inr I') (Sum.inl ⟨i + 1, by omega⟩) =
      Sum.inl ⟨i, by omega⟩ := by
    rw [splice, if_neg (by simp), if_neg (by rw [fl, ← eI']; simp [hII.symm]),
      if_pos (by rw [fl, ← eI']), fI]
  have hs : ∀ a : Fin (n + 2), skipTwo i a ≠ (⟨i, by omega⟩ : Fin (n + 2 + 2)) ∧
      skipTwo i a ≠ ⟨i + 1, by omega⟩ := fun a =>
    ⟨fun e => skipTwo_ne_left i a (congrArg Fin.val e),
      fun e => skipTwo_ne_right i a (congrArg Fin.val e)⟩
  have key := stack_capAtPartner_eq (m := n + 2) (n := n + 2) (j := i) (by omega) (f := f)
    (g := L.1) (isPairing_flipPartner (isPairing_capAtPartner hj2)) L.isPairing (fun x => ?_)
  · have hne : f (Sum.inr I) ≠ Sum.inr I' := by rw [fI]; exact Sum.inl_ne_inr
    rw [if_neg hne] at key
    exact ⟨(Subtype.ext (congrArg Prod.fst key :)).symm, hC, congrArg Prod.snd key⟩
  · rcases x with m | m
    · rcases eq_or_eq_or_exists_skipTwo hi m with rfl | rfl | ⟨m, rfl⟩
      · simp only [Sum.map_inl, id, hA]
        exact sA.symm
      · have hA' : L.1 (Sum.inl ⟨i + 1, by omega⟩) = Sum.inl ⟨i, by omega⟩ := by
          rw [← hA, L.isPairing.1]
        simp only [Sum.map_inl, id, hA']
        exact sA'.symm
      · have e := hB (Sum.inl m)
        have e' : flipPartner (capAtPartner j hj) (Sum.inl m) = Sum.inr (skipTwo j m) := rfl
        simp only [Sum.map_inl, id, e', Sum.map_inr] at e ⊢
        rw [e, splice, if_neg (by simp), if_neg (fF m).1, if_neg (fF m).2, fl, Sum.map_inr,
          skipTwo_skipTwo hij]
    · rcases eq_or_eq_or_exists_skipTwo hj m with rfl | rfl | ⟨m, rfl⟩
      · have e := hB (Sum.inr ⟨j, by omega⟩)
        have e' : flipPartner (capAtPartner j hj) (Sum.inr ⟨j, by omega⟩) =
            Sum.inr ⟨j + 1, by omega⟩ := congrArg Sum.swap (capAtPartner_inl_left hj)
        have eJ : skipTwo i (⟨j, by omega⟩ : Fin (n + 2)) = ⟨j + 2, by omega⟩ :=
          Fin.ext (by rw [skipTwo_val]; simp only; split_ifs <;> omega)
        have eJ' : skipTwo i (⟨j + 1, by omega⟩ : Fin (n + 2)) = ⟨j + 3, by omega⟩ :=
          Fin.ext (by rw [skipTwo_val]; simp only; split_ifs <;> omega)
        simp only [Sum.map_inr, id, e'] at e ⊢
        rw [e, Sum.map_inr, splice, if_neg (by simp [hs]), eJ, eJ', fJ,
          if_neg (by rw [← eJ']; simp [hs]), if_neg (by rw [← eJ']; simp [hs])]
      · have e := hB (Sum.inr ⟨j + 1, by omega⟩)
        have e' : flipPartner (capAtPartner j hj) (Sum.inr ⟨j + 1, by omega⟩) =
            Sum.inr ⟨j, by omega⟩ := congrArg Sum.swap (capAtPartner_inl_right hj)
        have eJ : skipTwo i (⟨j, by omega⟩ : Fin (n + 2)) = ⟨j + 2, by omega⟩ :=
          Fin.ext (by rw [skipTwo_val]; simp only; split_ifs <;> omega)
        have eJ' : skipTwo i (⟨j + 1, by omega⟩ : Fin (n + 2)) = ⟨j + 3, by omega⟩ :=
          Fin.ext (by rw [skipTwo_val]; simp only; split_ifs <;> omega)
        simp only [Sum.map_inr, id, e'] at e ⊢
        rw [e, Sum.map_inr, splice, if_neg (by simp [hs]), eJ, eJ', fJ',
          if_neg (by rw [← eJ]; simp [hs]), if_neg (by rw [← eJ]; simp [hs])]
      · have e := hB (Sum.inr (skipTwo j m))
        have e' : flipPartner (capAtPartner j hj) (Sum.inr (skipTwo j m)) = Sum.inl m :=
          congrArg Sum.swap (capAtPartner_inl_skipTwo hj m)
        simp only [Sum.map_inr, id, e', Sum.map_inl] at e ⊢
        rw [e, Sum.map_inl, splice, if_neg (by simp [hs]), skipTwo_skipTwo hij, fr,
          if_neg (by simp), if_neg (by simp)]
        simp

/-- **A cup on the left and a cap on the right exchange.** -/
theorem cupAt_comp_capAt_of_le (hij : i ≤ j) (hj : j ≤ n) :
    (Diagram.capAt j hj).comp (Diagram.cupAt i (hij.trans hj)) =
        (Diagram.cupAt i (n := n + 2) (by omega)).comp
          (Diagram.capAt (j + 2) (n := n + 2) (by omega)) ∧
      (Diagram.capAt j hj).loops (Diagram.cupAt i (hij.trans hj)) = 0 ∧
      (Diagram.cupAt i (n := n + 2) (by omega)).loops
        (Diagram.capAt (j + 2) (n := n + 2) (by omega)) = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := capAt_comp_cupAt_of_le hij hj
  have h₁' := congrArg Diagram.flip h₁
  simp only [Diagram.cupAt, Diagram.flip_comp, Diagram.flip_flip] at h₁'
  refine ⟨h₁', ?_, ?_⟩
  · rw [← Diagram.loops_flip, Diagram.cupAt, Diagram.flip_flip]
    exact h₂
  · rw [← Diagram.loops_flip, Diagram.cupAt, Diagram.flip_flip]
    exact h₃

end FoamCat
