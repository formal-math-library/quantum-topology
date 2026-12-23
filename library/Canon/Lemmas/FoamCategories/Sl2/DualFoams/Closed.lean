/-
Every closed ladder has dual families of foams.
-/
import Canon.Lemmas.FoamCategories.Sl2.DualFoams.Rotation
import Canon.Lemmas.FoamCategories.Sl2.LadderDecomposition
import Canon.Lemmas.FoamCategories.Sl2.ThickMoves

/-!
# Dual families for closed ladders

The trivial ladder has the dual families of dots on its uprights labelled `1`.  A closed ladder,
conjugated by sorting, is a sum of shifts of one ladder of cups above caps; moving a cap or a cup to
the other end leaves a closed ladder over fewer labels `1`.

## Main results

* `FoamCat.Sl2.HasDualFoams.rotate`: a closed ladder can be cut at another height.
* `FoamCat.Sl2.hasDualFoams`: every closed ladder has dual families of foams.
-/

open PresentedBicategory
open Finsupp (single)

noncomputable section

namespace FoamCat.Sl2

open Colouring

variable {m : ℕ} [FoamRelations m] {K : Type*} [Field K] {x : Bool → K} {ℓ ℓ' s t : Labels m}
  {y z w : List (Rung m)} {l : Rung m}

omit [FoamRelations m] in
/-- Where a rung labelled `2` acts, two rungs labelled `1` act. -/
theorem exists_act_twice {a : Step m} (h : (Rung.double a).act (some ℓ) = some ℓ') :
    ∃ ν, (Rung.single a).act (some ℓ) = some ν ∧ (Rung.single a).act (some ν) = some ℓ' := by
  obtain ⟨R, rfl⟩ := exists_labels_eq ℓ
  obtain ⟨h₁, h₂⟩ := act_bounds h
  have hR : ∀ p, CanMove a p R := by
    simp only [Rung.label, Rung.step, labels, number] at h₁ h₂
    intro p
    unfold CanMove
    revert h₁ h₂
    cases p <;> cases R false a.source <;> cases R true a.source <;> cases R false a.target <;>
      cases R true a.target <;> simp
  refine ⟨_, act_single_labels (hR false), ?_⟩
  rw [← h, act_double_labels (hR false) (hR true)]
  exact act_single_labels ((canMove_move_of_ne (Bool.not_ne_self false)).2 (hR true))

/-- The top rung of a closed ladder can move to the bottom. -/
theorem HasDualFoams.rotate_cons (h : HasDualFoams ℓ' (z ++ [l]))
    (hz : wordAct Rung.act z (some ℓ) = some ℓ') (hl : l.act (some ℓ') = some ℓ) :
    HasDualFoams ℓ (l :: z) := by
  cases l with
  | single a => exact h.rotate_single hl
  | double a =>
    obtain ⟨ν, hν, e'⟩ := exists_act_twice hl
    have h₁ : HasDualFoams ℓ' (z ++ [.single a, .single a]) :=
      h.of_splitsTwo ((splitsTwo_double (some ℓ') a).whisk_left z)
    have h₂ : HasDualFoams ν (.single a :: (z ++ [.single a])) :=
      HasDualFoams.rotate_single (by rwa [List.append_assoc]) hν
    have h₃ : HasDualFoams ℓ (.single a :: (.single a :: z)) :=
      HasDualFoams.rotate_single (by rwa [List.cons_append]) e'
    have h₄ := (splitsTwo_double (some ℓ') a).whisk_right z hz
    simp only [List.cons_append, List.nil_append] at h₄
    exact HasDualFoams.of_splitsTwo' h₃ h₄

/-- **A closed ladder can be cut at another height.** -/
theorem HasDualFoams.rotate (h : HasDualFoams ℓ' (z ++ y))
    (hz : wordAct Rung.act z (some ℓ) = some ℓ') (hy : wordAct Rung.act y (some ℓ') = some ℓ) :
    HasDualFoams ℓ (y ++ z) := by
  induction y generalizing ℓ z with
  | nil =>
    obtain rfl := Option.some_injective _ hy
    simpa using h
  | cons l y ih =>
    rcases hν : wordAct Rung.act y (some ℓ') with _ | ν
    · simp [wordAct_cons, hν] at hy
    rw [wordAct_cons, hν] at hy
    have h₁ := ih (ℓ := ν) (z := z ++ [l]) (by simpa using h)
      (wordAct_append_of_eq (wordAct_singleton hy) hz) hν
    exact HasDualFoams.rotate_cons (by simpa using h₁) (wordAct_append_of_eq hz hν) hy

omit [FoamRelations m] in
/-- The value of a dot on an upright. -/
theorem evaluation_dot {j : Fin m} {R : Colouring m} (hj : ℓ j = 1) :
    evaluation x (foamCell (some ℓ) [] (.dot j) []) (single [R] 1) =
      x (R true j) • single [R] 1 := by
  have hv : wordAct Rung.act [] (some ℓ) = some ℓ := rfl
  unfold foamCell
  rw [hv]
  dsimp only
  split_ifs with hf
  · rw [evaluation, pathOp_ι]
    refine (labelOp_single_context (pre := []) (t := [R]) (post := []) _ _ rfl rfl).trans ?_
    simp [pieceValue, embed_single]
  · exact (hf ⟨rfl, rfl, hj⟩).elim

omit [FoamRelations m] in
/-- Dots on some uprights labelled `1`. -/
theorem exists_dots (S : Finset (Fin m)) (hS : ∀ j ∈ S, ℓ j = 1) :
    ∃ c ∈ foamCells (some ℓ) [] [], ∀ {K : Type} [Field K] {x : Bool → K} {R : Colouring m},
      evaluation x c (single [R] 1) = (∏ j ∈ S, x (R true j)) • single [R] 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_mem_cells _ _, by simp [evaluation, pathOp_one]⟩
  | insert j S hj ih =>
    obtain ⟨c, hc, h⟩ := ih fun i hi => hS i (Finset.mem_insert_of_mem hi)
    refine ⟨c * foamCell (some ℓ) [] (.dot j) [], mul_mem_cells hc (foamCell_mem_of_eq rfl rfl),
      fun {K} _ {x R} => ?_⟩
    rw [evaluation_mul, h, map_smul, evaluation_dot (hS j (Finset.mem_insert_self j S)),
      smul_smul, Finset.prod_insert hj, mul_comm]

omit [FoamRelations m] in
/-- The trivial ladder has dual families of foams: dots on some of the uprights labelled `1` are
dual to dots on the others. -/
theorem hasDualFoams_nil : HasDualFoams ℓ [] := by
  classical
  set O := Finset.univ.filter fun j => ℓ j = 1 with hO
  have hmem : ∀ S : {S // S ∈ O.powerset}, (∀ j ∈ S.1, ℓ j = 1) ∧ ∀ j ∈ O \ S.1, ℓ j = 1 :=
    fun S => ⟨fun j hj => (Finset.mem_filter.1 (Finset.mem_powerset.1 S.2 hj)).2,
      fun j hj => (Finset.mem_filter.1 (Finset.mem_sdiff.1 hj).1).2⟩
  choose e he he' using fun S : {S // S ∈ O.powerset} => exists_dots S.1 (hmem S).1
  choose g hg hg' using fun S : {S // S ∈ O.powerset} => exists_dots (O \ S.1) (hmem S).2
  refine ⟨_, inferInstance, e, g, he, hg, fun {K} _ {x} hx h0 c c' p hc hp hp₁ hp₂ => ?_⟩
  obtain ⟨⟨R, rfl⟩, R', hR', hfit⟩ := hp
  obtain rfl : R = c' := by simpa using hp₁
  obtain rfl : R = R' := by simpa using hR'
  obtain rfl : ℓ = labels R := Option.some_injective _ hfit
  have key : ∑ S : {S // S ∈ O.powerset}, sphereWeight x R * ((∏ j ∈ O \ S.1, x (R true j)) *
      ∏ j ∈ S.1, x (c true j)) = if c = R then 1 else 0 := by
    have hneg : ∀ r, x (!r) = -x r := fun r => by
      cases r
      exacts [eq_neg_of_add_eq_zero_right h0, eq_neg_of_add_eq_zero_left h0]
    have hw : sphereWeight x R = ∏ j ∈ O, (x (R true j) - x (!R true j))⁻¹ := sphereWeight_eq rfl
    rw [Finset.sum_coe_sort O.powerset fun S => sphereWeight x R * ((∏ j ∈ O \ S, x (R true j)) *
      ∏ j ∈ S, x (c true j)), ← Finset.mul_sum]
    simp only [mul_comm (∏ j ∈ O \ _, _)]
    rw [← Finset.prod_add, hw, ← Finset.prod_mul_distrib]
    split_ifs with h
    · subst h
      refine Finset.prod_eq_one fun j _ => ?_
      have hne : x (c true j) - x (!c true j) ≠ 0 := by
        cases c true j
        exacts [sub_ne_zero.2 hx, sub_ne_zero.2 hx.symm]
      rw [hneg, sub_neg_eq_add] at hne ⊢
      exact inv_mul_cancel₀ hne
    · obtain ⟨j, hj⟩ : ∃ j, c true j ≠ R true j ∧ labels R j = 1 := by
        by_contra! hj
        refine h (funext fun b => funext fun j => ?_)
        have e := congrFun hc j
        have hj' : c true j ≠ R true j → ¬R false j ≠ R true j := fun h =>
          mt labels_eq_one_iff.2 (hj j h)
        rw [Fin.ext_iff, labels_val, labels_val, number, number] at e
        revert e hj'
        cases b <;> cases c false j <;> cases c true j <;> cases R false j <;> cases R true j <;>
          simp
      refine Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj.2⟩) ?_
      rw [show c true j = !R true j by simpa [Bool.eq_not_iff] using hj.1, hneg]
      simp
  simp only [he', hg', Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
    mul_one, smul_smul, mul_assoc]
  rw [← Finset.sum_smul, key]
  split_ifs with h
  · rw [one_smul, h]
  · rw [zero_smul]

/-- **Every closed ladder has dual families of foams.** -/
theorem hasDualFoams (hw : wordAct Rung.act w (some ℓ) = some ℓ) : HasDualFoams ℓ w := by
  induction hn : ones ℓ using Nat.strong_induction_on generalizing ℓ w with
  | _ n ih =>
    obtain ⟨s, Q, hQ⟩ := exists_sorting ℓ
    have hs : ones s = n := hQ.ones_eq.trans hn
    -- a ladder through fewer labels `1`
    have cut : ∀ {t : Labels m} {y z : List (Rung m)}, ones t < n →
        wordAct Rung.act z (some s) = some t → wordAct Rung.act y (some t) = some s →
          HasDualFoams s (y ++ z) := fun {t y z} ht hz hy =>
      (ih _ ht (wordAct_append_of_eq hy hz) rfl).rotate hz hy
    have normal : ∀ {t : Labels m} {N : List (Rung m)}, NormalLadder s t N → t = s →
        HasDualFoams s N := by
      rintro t N (h | ⟨hC, h⟩) rfl
      · cases h with
        | nil _ => exact hasDualFoams_nil
        | cons hC h => exact cut (by have := hC.ones_add_two; omega) hC.act h.act
      · exact cut (by have := hC.ones_add_two; omega) h.act (wordAct_revWord hC.act)
    have reduced : ∀ {s' t : Labels m} {v : List (Rung m)}, Reduces s' t v → s' = s → t = s →
        HasDualFoams s v := by
      intro s' t v h hs' ht
      induction h with
      | normal hN h =>
        subst hs'
        exact (normal hN ht).of_iso h
      | split h _ ih' =>
        subst hs'
        exact ih'.of_splitsTwo h
    have h := reduced (exists_reduces hw hQ hQ) rfl rfl
    rw [List.append_assoc] at h
    have h' := HasDualFoams.rotate (y := w ++ revWord Q) (z := Q) (ℓ := ℓ) h hQ.inversePair.act
      (wordAct_append_of_eq hQ.inversePair.act' hw)
    have hi := hQ.inversePair.iso.whisk_left w
    rw [List.append_assoc] at h'
    rw [List.append_nil] at hi
    exact h'.of_iso hi.symm

end FoamCat.Sl2

end
