/-
Choices of resolutions of a drawn braid closure as resolutions of the letters.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidWebDimension
import Canon.LinkPoly.FoamEvaluation.Complex
import Canon.KhovanovRozansky.Rasmussen
import Canon.Lemmas.KhovanovRozansky.Moves.ResolvedTower

/-!
# The cube of a drawn braid closure

A choice of resolutions of the drawn closure of a braid word is a resolution of every letter, with
the thick edge or not, as in the cube of resolutions of the word.  The homological degree is the
degree in that cube, the word of the thick edges is that of the resolved word, and a step takes
the thick edge away at a generator and puts it in at the inverse of one.

## Main results

* `GlFoam.BraidDrawing.stateEquiv`: the choices are the resolutions of the letters.
* `GlFoam.BraidDrawing.stateDegree_eq_cubeDegree`, `GlFoam.BraidDrawing.stateShift_eq`: the
  degrees.
* `GlFoam.BraidDrawing.wideWord_eq_wideLetters`: the word of the thick edges.
* `GlFoam.BraidDrawing.isStepAt_iff`, `GlFoam.BraidDrawing.stepSign_diagram`: steps and signs.
-/

namespace GlFoam

namespace BraidDrawing

variable {m : ℕ} (w : List (Fin (m - 1) × Bool)) (r r' : (diagram w).State)

/-- The choices of resolutions are the resolutions of the letters. -/
def stateEquiv : (diagram w).State ≃ (Fin w.length → Bool) where
  toFun r := wide w r
  invFun ε c := ⟨if ε c then 1 else 0, by
    show _ < min 1 1 + 1
    split_ifs <;> omega⟩
  left_inv r := funext fun (c : Fin w.length) => Fin.ext (state_val w r c).symm
  right_inv ε := funext fun c => by
    show decide _ = _
    cases h : ε c <;> simp [h]

/-- The resolution of a choice says which letters have their thick edge. -/
@[simp]
theorem stateEquiv_apply : stateEquiv w r = wide w r := rfl

/-- The homological degree is the degree in the cube of resolutions. -/
theorem stateDegree_eq_cubeDegree :
    (diagram w).stateDegree r = KhovanovRozansky.Rasmussen.cubeDegree w (wide w r) := by
  rw [stateDegree_diagram, KhovanovRozansky.Rasmussen.cubeDegree, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp

/-- The writhe is the sum of the signs of the letters. -/
theorem writhe_eq_sum : ∀ w : List (Fin (m - 1) × Bool),
    KhovanovRozansky.Rasmussen.writhe w = ∑ c : Fin w.length, if (w.get c).2 then 1 else -1
  | [] => by simp [KhovanovRozansky.Rasmussen.writhe]
  | x :: w => by
    show _ = ∑ c : Fin (w.length + 1), if ((x :: w).get c).2 then 1 else -1
    rw [Fin.sum_univ_succ]
    show _ = (if x.2 then 1 else -1) + ∑ c : Fin w.length, if (w.get c).2 then 1 else -1
    rw [← writhe_eq_sum w]
    simp only [KhovanovRozansky.Rasmussen.writhe, List.countP_cons]
    cases x.2 <;> simp <;> ring

/-- The power of `q` is the writhe times `N - 1`, less the homological degree. -/
theorem stateShift_eq (N : ℕ) : (diagram w).stateShift N r =
    ((N : ℤ) - 1) * KhovanovRozansky.Rasmussen.writhe w -
      KhovanovRozansky.Rasmussen.cubeDegree w (wide w r) := by
  rw [stateShift_diagram, writhe_eq_sum, KhovanovRozansky.Rasmussen.cubeDegree, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun c _ => by split_ifs <;> ring

/-- The word of the thick edges is that of the wide letters of the resolved word. -/
theorem wideWord_eq_wideLetters : wideWord w r =
    (KhovanovRozansky.wideLetters (List.ofFn fun c => ((w.get c).1, wide w r c))).map Fin.val := by
  have key : ∀ (n : ℕ) (p : Fin n → Fin (m - 1)) (ε : Fin n → Bool),
      Vinyl.presentLetters (fun c => (p c).1) ε =
        (KhovanovRozansky.wideLetters (List.ofFn fun c => (p c, ε c))).map Fin.val := by
    intro n
    induction n with
    | zero => intro p ε; simp [Vinyl.presentLetters, KhovanovRozansky.wideLetters]
    | succ n ih =>
      intro p ε
      rw [Vinyl.presentLetters_succ, List.ofFn_succ, ih (fun c => p c.succ) fun c => ε c.succ]
      cases ε 0 <;> simp [KhovanovRozansky.wideLetters]
  exact key w.length (fun c => (w.get c).1) (wide w r)

/-- A step takes the thick edge away at a generator and puts it in at an inverse of one. -/
theorem isStepAt_iff (c : Fin w.length) :
    (diagram w).IsStepAt c r r' ↔
      wide w r c = (w.get c).2 ∧ wide w r' = Function.update (wide w r) c (!(w.get c).2) := by
  classical
  have hv := state_val w r
  have hv' := state_val w r'
  unfold DrawnDiagram.IsStepAt
  constructor
  · rintro ⟨h, hc⟩
    have hoff : ∀ d, d ≠ c → wide w r' d = wide w r d := fun d hd => by
      simp only [wide, h d hd]
    have hcc : wide w r c = (w.get c).2 ∧ wide w r' c = !(w.get c).2 := by
      rw [if_congr (isPositive_iff w c) rfl rfl, hv c, hv' c] at hc
      revert hc
      cases wide w r c <;> cases wide w r' c <;> cases (w.get c).2 <;> simp
    refine ⟨hcc.1, funext fun d => ?_⟩
    rcases eq_or_ne d c with rfl | hd
    · rw [Function.update_self, hcc.2]
    · rw [Function.update_of_ne hd, hoff d hd]
  · rintro ⟨hc, he⟩
    refine ⟨fun (d : Fin w.length) hd => Fin.ext ?_, ?_⟩
    · rw [hv' d, hv d, he]
      exact congrArg (fun b : Bool => if b = true then 1 else 0) (Function.update_of_ne hd _ _)
    · rw [if_congr (isPositive_iff w c) rfl rfl, hv c, hv' c, he, Function.update_self, hc]
      cases (w.get c).2 <;> simp

/-- The sign of a step is the parity of the thick edges before its letter. -/
theorem stepSign_diagram (c : Fin w.length) :
    (diagram w).stepSign c r =
      (-1) ^ (Finset.univ.filter fun d : Fin w.length => d < c ∧ wide w r d = true).card := by
  classical
  show ((Int.negOnePow _ : ℤˣ) : ℤ) = _
  have h : (∑ d ∈ Finset.univ.filter fun d : Fin (diagram w).numCrossings => d < c,
        ((r d : ℕ) : ℤ)) =
      ((Finset.univ.filter fun d : Fin w.length => d < c ∧ wide w r d = true).card : ℤ) := by
    rw [Finset.sum_filter, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun (d : Fin w.length) _ => ?_
    by_cases h₁ : d < c
    · refine (if_pos h₁).trans ?_
      rw [state_val]
      by_cases h₂ : wide w r d = true <;> simp [h₁, h₂]
    · refine (if_neg h₁).trans ?_
      simp [h₁]
  refine (congrArg (fun z : ℤ => ((z.negOnePow : ℤˣ) : ℤ)) h).trans ?_
  show ((Int.negOnePow _ : ℤˣ) : ℤ) = _
  rw [Int.negOnePow_def, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

/-- The present indices with and without one of them. -/
theorem exists_filter_update {n : ℕ} (ε : Fin n → Bool) (c : Fin n) :
    ∃ u v : List (Fin n), u.length = (Finset.univ.filter fun d => d < c ∧ ε d = true).card ∧
      ∀ b, (List.finRange n).filter (Function.update ε c b) =
        if b then u ++ c :: v else u ++ v := by
  refine ⟨((List.finRange n).take c).filter ε, ((List.finRange n).drop (c + 1)).filter ε, ?_,
    fun b => ?_⟩
  · rw [← List.toFinset_card_of_nodup
      (((List.nodup_finRange _).sublist (List.take_sublist _ _)).filter _)]
    congr 1
    ext d
    simp [List.mem_take_iff_getElem, Fin.ext_iff]
  · have hne : ∀ d ∈ (List.finRange n).take c ++ (List.finRange n).drop (c + 1),
        Function.update ε c b d = ε d := fun d hd => by
      rw [Function.update_of_ne]
      rintro rfl
      simp [List.mem_take_iff_getElem, List.mem_drop_iff_getElem, Fin.ext_iff] at hd
      omega
    conv_lhs => rw [← List.take_append_drop c (List.finRange n)]
    rw [List.drop_eq_getElem_cons (by simp), List.getElem_finRange, List.filter_append,
      List.filter_cons, Fin.cast_mk, Fin.eta,
      List.filter_congr fun d hd => hne d (List.mem_append_left _ hd),
      List.filter_congr fun d hd => hne d (List.mem_append_right _ hd), Function.update_self]
    cases b <;> simp

end BraidDrawing

end GlFoam
