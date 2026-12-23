/-
In which direction the maps of third moves are filtered.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.GluedColours
import Canon.Lemmas.FoamCategories.Reidemeister.ThirdThin

/-!
# The direction of the maps of a third move

The entries of a chain map between two diagrams change the degree at a crossing, before and after,
only downwards.  Then steps at this crossing lead to steps: where the strands at the crossing have
different pigments they have different ones after it, or conversely.

* `FoamCat.slideWeight_ne_zero_of_falling`: the pigments of the strands at such crossings.
* `FoamCat.exists_rise_of_joints`: **a map of a third move has an entry that goes upwards**, if
  pigments of the strands tell the crossings apart.
-/

open GlFoam GlFoam.DrawnDiagram FloerLinks FloerLinks.Sweep FloerLinks.RootValue

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' : DrawnDiagram}

/-- An entry of the sum of all steps is one of a step. -/
theorem exists_step_of_sum_ne_zero {x y : Coloured N D}
    (h : (∑ c, stepEntries N D c) x y ≠ 0) : ∃ c, stepEntries N D c x y ≠ 0 := by
  rw [Matrix.sum_apply] at h
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨c, hc⟩

/-- A step is the only one with its ends. -/
theorem sum_stepEntries_eq (hD : D.IsUncoloured) {x y : Coloured N D} {c : Fin D.numCrossings}
    (h : stepEntries N D c x y ≠ 0) : (∑ c, stepEntries N D c) x y = stepEntries N D c x y := by
  rw [Matrix.sum_apply]
  refine Finset.sum_eq_single c (fun e _ he => by_contra fun hne => ?_) (by simp)
  have hc := ((stepEntries_ne_zero_iff hD).1 h).1
  have hc' := congrArg Fin.val (((stepEntries_ne_zero_iff hD).1 hne).1.1 c he.symm)
  rcases choices_of_step hD hc with ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩ <;> omega

/-- **Steps lead to steps.**  If no entry of a chain map raises the degree at the crossings `c` and
`c'`, of one sign, then the pigments of the strands at these crossings are related. -/
theorem slideWeight_ne_zero_of_falling (hD : D.IsUncoloured) (hD' : D'.IsUncoloured)
    {f : GradedChainMap N D D' 0} {c : Fin D.numCrossings} {c' : Fin D'.numCrossings}
    (hs : D.IsPositive c ↔ D'.IsPositive c')
    (h : ∀ r s, D'.crossingSign c' * (s c' : ℕ) < D.crossingSign c * (r c : ℕ) →
      f.component r s = 0) {x : Coloured N D} {y : Coloured N D'} (hx : (x.1 c : ℕ) = 0)
    (hy : (y.1 c' : ℕ) = 0) (hxy : componentEntries f x y ≠ 0) :
    (D.IsPositive c → slideWeight c x ≠ 0 → slideWeight c' y ≠ 0) ∧
      (¬D.IsPositive c → slideWeight c' y ≠ 0 → slideWeight c x ≠ 0) := by
  classical
  have key : ∀ (p : Coloured N D) (q : Coloured N D'), componentEntries f p q ≠ 0 →
      D.crossingSign c * (p.1 c : ℕ) ≤ D'.crossingSign c' * (q.1 c' : ℕ) := fun p q hpq =>
    not_lt.1 fun hlt => component_ne_zero hpq (h _ _ hlt)
  constructor <;> intro hpos hw
  · -- a step to `x` has to go over into one to `y`
    have sign : D.crossingSign c = 1 ∧ D'.crossingSign c' = 1 := ⟨if_pos hpos, if_pos (hs.1 hpos)⟩
    rw [sign.1, sign.2] at key
    obtain ⟨z, hz⟩ := (exists_step_to_iff hD (c := c)).2
      ⟨by rw [hx, sourceChoice, if_pos hpos]; exact zero_ne_one, hw⟩
    have hzc : (z.1 c : ℕ) = 1 := by
      rcases choices_of_step hD ((stepEntries_ne_zero_iff hD).1 hz).1 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have e := congrFun (congrFun (componentEntries_comm f) z) y
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (a := x) (fun x' _ hx' => ?_)
      (fun h => absurd (Finset.mem_univ _) h), sum_stepEntries_eq hD hz] at e
    · obtain ⟨y', -, hy'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e.trans_ne (mul_ne_zero hz hxy))
      obtain ⟨d, hd⟩ := exists_step_of_sum_ne_zero (right_ne_zero_of_mul hy')
      have := key _ _ (left_ne_zero_of_mul hy')
      obtain rfl : d = c' := by
        by_contra hne
        have := congrArg Fin.val (((stepEntries_ne_zero_iff hD').1 hd).1.1 c' (Ne.symm hne))
        omega
      exact ((exists_step_to_iff hD').1 ⟨y', hd⟩).2
    · by_contra hne
      obtain ⟨d, hd⟩ := exists_step_of_sum_ne_zero (left_ne_zero_of_mul hne)
      have := key _ _ (right_ne_zero_of_mul hne)
      obtain rfl : d = c := by
        by_contra hne
        have := congrArg Fin.val (((stepEntries_ne_zero_iff hD).1 hd).1.1 c (Ne.symm hne))
        omega
      exact hx' (stepEntries_row hD hd hz)
  · -- a step from `y` has to come from one from `x`
    have sign : D.crossingSign c = -1 ∧ D'.crossingSign c' = -1 :=
      ⟨if_neg hpos, if_neg (mt hs.2 hpos)⟩
    rw [sign.1, sign.2] at key
    obtain ⟨z, hz⟩ := (exists_step_from_iff hD' (c := c')).2
      ⟨by rw [hy, sourceChoice, if_neg (mt hs.2 hpos)], hw⟩
    have hzc : (z.1 c' : ℕ) = 1 := by
      rcases choices_of_step hD' ((stepEntries_ne_zero_iff hD').1 hz).1 with ⟨_, _⟩ | ⟨_, _⟩ <;>
        omega
    have e := congrFun (congrFun (componentEntries_comm f) x) z
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (a := y) (fun y' _ hy' => ?_)
      (fun h => absurd (Finset.mem_univ _) h), sum_stepEntries_eq hD' hz] at e
    · obtain ⟨x', -, hx'⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (e.symm.trans_ne (mul_ne_zero hxy hz))
      obtain ⟨d, hd⟩ := exists_step_of_sum_ne_zero (left_ne_zero_of_mul hx')
      have := key _ _ (right_ne_zero_of_mul hx')
      obtain rfl : d = c := by
        by_contra hne
        have := congrArg Fin.val (((stepEntries_ne_zero_iff hD).1 hd).1.1 c (Ne.symm hne))
        omega
      exact ((exists_step_from_iff hD).1 ⟨x', hd⟩).2
    · by_contra hne
      obtain ⟨d, hd⟩ := exists_step_of_sum_ne_zero (right_ne_zero_of_mul hne)
      have := key _ _ (left_ne_zero_of_mul hne)
      obtain rfl : d = c' := by
        by_contra hne
        have := congrArg Fin.val (((stepEntries_ne_zero_iff hD').1 hd).1.1 c' (Ne.symm hne))
        omega
      exact hy' (stepEntries_col hD' hd hz)

/-- The pigments of the left strand at a crossing, told by those at the joints. -/
theorem slideWeight_eq_zero_iff_joints (hD : D.IsUncoloured) {x : Coloured N D} {v : ℝ × ℝ → Fin N}
    (hx : pigments x = jointPigments x.1 v) {c : Fin D.numCrossings} :
    slideWeight c x = 0 ↔ v (D.node c 0) = v (D.node c 2) := by
  rw [slideWeight_eq_zero_iff hD, hx]
  unfold jointPigments pieceJoints
  simp only [Sum.elim_inr]
  split_ifs <;> exact Finset.singleton_inj

/-- **Some entry of a map of a third move raises the degree** at two crossings of one sign, if
pigments of the strands without thick edges tell them apart. -/
theorem exists_rise_of_joints (hN : 2 ≤ N) {m : ℕ} {U : Set (ℝ × ℝ)} {f : GradedChainMap N D D' 0}
    (hf : IsReidemeisterMap U f) (hn : D.numCrossings = m + 3) (hn' : D'.numCrossings = m + 3)
    {c : Fin D.numCrossings} {c' : Fin D'.numCrossings} (hs : D.IsPositive c ↔ D'.IsPositive c')
    {v : ℝ × ℝ → Fin N} (hv : FitsJoints (orientedState D) v)
    (hv' : FitsJoints (orientedState D') v)
    (hp : D.IsPositive c → v (D.node c 0) ≠ v (D.node c 2) ∧ v (D'.node c' 0) = v (D'.node c' 2))
    (hp' : ¬D.IsPositive c →
      v (D.node c 0) = v (D.node c 2) ∧ v (D'.node c' 0) ≠ v (D'.node c' 2)) :
    ∃ r r', D'.crossingSign c' * (r' c' : ℕ) < D.crossingSign c * (r c : ℕ) ∧
      f.component r r' ≠ 0 := by
  classical
  by_contra h
  push Not at h
  obtain ⟨hA, ⟨tf, hfl⟩, -, hr'⟩ := hf.exists_thirdPieces hn hn'
  have hD := hA.2.2.2.1
  have hD' := hA.2.2.2.2.1
  obtain ⟨⟨r, γ⟩, rfl, hx⟩ := hv.exists_coloured hD
  obtain ⟨⟨r', δ₀⟩, rfl, hy⟩ := hv'.exists_coloured hD'
  obtain ⟨δ, hδ⟩ := (exists_entry_of_isThinPair hN hn hn' hf isThinPair_orientedState).1 γ
  obtain ⟨ho, hcol⟩ := FurtherTheory.sameOuter_of_componentEntries_ne_zero hA hfl
    (x := ⟨_, γ⟩) (y := ⟨_, δ⟩) hδ
  have col := FurtherTheory.sameOuterColours_trans hA.symm (fun _ _ _ _ => rfl)
    (sameOuterColours_of_joints hA.symm hy hx (fun _ _ _ _ => rfl) fun _ _ => ⟨rfl, rfl⟩) hcol
  have same : δ₀.1 = δ.1 := Locality.colours_eq_of_ranked
    (not_isVertex_of_isThinFrom hA.symm fun _ _ => rfl) (hr' _)
    (Finset.mem_filter.1 δ₀.2).2 (Finset.mem_filter.1 δ.2).2 col
  obtain rfl : δ₀ = δ := Subtype.ext same
  obtain ⟨k₁, k₂⟩ := slideWeight_ne_zero_of_falling hD hD' hs h (x := ⟨_, γ⟩) (y := ⟨_, δ₀⟩)
    rfl rfl hδ
  simp only [ne_eq, slideWeight_eq_zero_iff_joints hD hx, slideWeight_eq_zero_iff_joints hD' hy]
    at k₁ k₂
  by_cases q : D.IsPositive c
  · exact k₁ q (hp q).1 (hp q).2
  · exact k₂ q (hp' q).2 (hp' q).1

end FoamCat
