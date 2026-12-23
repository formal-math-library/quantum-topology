/-
The direction of the diagonal during the three changes of a crossing.
-/
import Canon.Lemmas.FurtherProofs.SkeinTriangle.Triple

/-!
# The direction of the diagonal

The direction of the diagonal of the matrices rests near the beginning and near the end of each
change of a crossing.  So the three changes, one after the other, are smooth.

## Main results

* `FurtherProofs.SkeinTriangle.contDiff_tripleAxis`: the direction is smooth.
* `FurtherProofs.SkeinTriangle.contDiff_tripleMap`: the matrices are smooth in time and place.
-/

open InstantonFloer.CubeExample
open FurtherProofs.InstantonKnot.Circuit (root coe_root)
open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace FurtherProofs.SkeinTriangle

theorem root_add (j k : Fin 3) : root (j + k) = root j * root k := by
  have h (a : ℝ) : Circle.exp (a + 2 * Real.pi) = Circle.exp a := Circle.periodic_exp a
  rw [root, root, root, ← Circle.exp_add]
  by_cases h1 : (j : ℕ) + k < 3
  · rw [Fin.val_add, Nat.mod_eq_of_lt h1]
    congr 1
    push_cast
    ring
  · rw [Fin.val_add, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), ← h]
    congr 1
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring

/-! ### One change -/

/-- The direction before the change. -/
theorem turnAxis_of_le (j : ZMod 3) {t : ℝ} (h : t ≤ 1 / 8) :
    turnAxis j t = -root (j + 1 : ZMod 3) := by
  have h1 : (root 1 + ((-1 : ℝ) : ℂ) * (1 - root 2)) / 2 = -1 := by
    apply Complex.ext
    all_goals simp [coe_root]
    norm_num
  rw [turnAxis, saddleTime_of_le h, mul_div_assoc, h1, mul_neg_one]

/-- The direction after the change. -/
theorem turnAxis_of_ge (j : ZMod 3) {t : ℝ} (h : 7 / 8 ≤ t) : turnAxis j t = -root j := by
  have h1 : (root 1 + ((1 : ℝ) : ℂ) * (1 - root 2)) / 2 = -root 2 := by
    apply Complex.ext
    all_goals simp [coe_root]
    all_goals norm_num
  have h2 : root (j + 1 : ZMod 3) * root 2 = root j :=
    (root_add _ _).symm.trans (congrArg root (by decide +revert : (j + 1 + 2 : ZMod 3) = j))
  rw [turnAxis, saddleTime_of_ge h, mul_div_assoc, h1, mul_neg, ← Circle.coe_mul, h2]

/-- The diagonal does not vanish. -/
theorem turnAxis_ne_zero (j : ZMod 3) (t : ℝ) : turnAxis j t ≠ 0 := by
  refine div_ne_zero (mul_ne_zero (root _).coe_ne_zero fun h => ?_) two_ne_zero
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [coe_root] at h1 h2
  have h3 : 0 < √3 := by positivity
  nlinarith

/-- The diagonal moves on a line. -/
theorem turnAxis_eq (j : Fin 3) (t : ℝ) :
    turnAxis j t = root (j + 2) * ((1 - saddleTime t * √3 * Complex.I) / 2) := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h : (root 1 : ℂ) * (root 1 + saddleTime t * (1 - root 2)) =
      root 2 * (1 - saddleTime t * √3 * Complex.I) := by
    apply Complex.ext <;> simp [coe_root]
    · linear_combination (-1 / 4 + saddleTime t / 4) * h3
    · ring
  show (root (j + 1 : Fin 3) : ℂ) * (root 1 + saddleTime t * (1 - root 2)) / 2 = _
  rw [root_add, root_add, Circle.coe_mul, Circle.coe_mul, mul_assoc, h]
  ring

theorem contDiff_turnAxis (j : ZMod 3) : ContDiff ℝ ∞ (turnAxis j) :=
  (contDiff_const.mul (contDiff_const.add
    ((Complex.ofRealCLM.contDiff.comp contDiff_saddleTime).mul contDiff_const))).div_const 2

variable {h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ}

theorem contDiff_saddleMap (hh : IsSaddleRadius h) (j : ZMod 3) : ContDiff ℝ ∞ (saddleMap h j) :=
  ((Complex.ofRealCLM.contDiff.comp hh.contDiff).mul
    ((contDiff_turnAxis j).comp contDiff_fst)).prodMk (contDiff_snd.const_smul √3)

/-- The matrices do not vanish. -/
theorem saddleMap_ne_zero (hh : IsSaddleRadius h) (j : ZMod 3)
    (x : ℝ × EuclideanSpace ℝ (Fin 3)) : saddleMap h j x ≠ 0 := by
  intro h0
  obtain ⟨t, q⟩ := x
  obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 h0
  obtain rfl : q = 0 := (smul_eq_zero_iff_right (by positivity)).1 h2
  rw [mul_eq_zero, Complex.ofReal_eq_zero] at h1
  exact h1.elim (hh.pos t (by norm_num)).ne' (turnAxis_ne_zero j t)

/-! ### The three changes -/

variable {τ : Fin 3 → ℝ}

theorem tripleMap_ne_zero (hh : IsSaddleRadius h) (x : ℝ × EuclideanSpace ℝ (Fin 3)) :
    tripleMap h τ x ≠ 0 := saddleMap_ne_zero hh _ _

theorem tripleAxis_ne_zero (τ : Fin 3 → ℝ) (t : ℝ) : tripleAxis τ t ≠ 0 := turnAxis_ne_zero _ _

/-- Before the first change the direction rests. -/
theorem tripleAxis_of_le (h₁ : τ 2 + 1 ≤ τ 1) {t : ℝ} (ht : t ≤ τ 2 + 1 / 8) :
    tripleAxis τ t = -1 := by
  have h1 : change τ t = 2 := if_pos (by linarith)
  rw [tripleAxis, h1]
  refine (turnAxis_of_le 2 (by linarith)).trans (congrArg (fun z : ℂ => -z) ?_)
  exact coe_root 0

/-- After the last change the direction rests. -/
theorem tripleAxis_of_ge (h₀ : τ 1 + 1 ≤ τ 0) {t : ℝ} (ht : τ 0 + 7 / 8 ≤ t) :
    tripleAxis τ t = -1 := by
  have h1 : change τ t = 0 := (if_neg (by linarith)).trans (if_neg (by linarith))
  rw [tripleAxis, h1]
  refine (turnAxis_of_ge 0 (by linarith)).trans (congrArg (fun z : ℂ => -z) ?_)
  exact coe_root 0

section

variable (h₁ : τ 2 + 1 ≤ τ 1) (h₀ : τ 1 + 1 ≤ τ 0)
include h₁ h₀

/-- Near each time the three changes are like the one at this time, if one change begins where the
one before has ended. -/
theorem eventually_change_eq {α : Type*} {F : Fin 3 → ℝ → α}
    (hF : ∀ (j : Fin 3) {s s' : ℝ}, 7 / 8 ≤ s → s' ≤ 1 / 8 → F (j + 1) s = F j s') (t : ℝ) :
    ∀ᶠ s in 𝓝 t, F (change τ s) (s - τ (change τ s)) = F (change τ t) (s - τ (change τ t)) := by
  have h2 {s : ℝ} (h : s < τ 1) : change τ s = 2 := if_pos h
  have h3 {s : ℝ} (h : τ 1 ≤ s) (h' : s < τ 0) : change τ s = 1 :=
    (if_neg h.not_gt).trans (if_pos h')
  have h4 {s : ℝ} (h : τ 0 ≤ s) : change τ s = 0 :=
    (if_neg (by linarith)).trans (if_neg h.not_gt)
  obtain h | h := lt_or_ge t (τ 1)
  · exact (gt_mem_nhds h).mono fun s hs => by rw [h2 h, h2 hs]
  obtain h' | h' := lt_or_ge t (τ 0)
  · rw [h3 h h']
    filter_upwards [gt_mem_nhds h', lt_mem_nhds (show τ 1 - 1 / 8 < t by linarith)] with s hs hs'
    obtain h5 | h5 := lt_or_ge s (τ 1)
    · rw [h2 h5]
      exact hF 1 (by linarith) (by linarith)
    · rw [h3 h5 hs]
  · rw [h4 h']
    refine (lt_mem_nhds (show τ 0 - 1 / 8 < t by linarith)).mono fun s hs => ?_
    obtain h5 | h5 := lt_or_ge s (τ 0)
    · rw [h3 (by linarith) h5]
      exact hF 0 (by linarith) (by linarith)
    · rw [h4 h5]

/-- Before and after the changes the direction rests. -/
theorem tripleAxis_of_notMem {t : ℝ} (ht : t ∉ Ioo (τ 2) (τ 0 + 1)) : tripleAxis τ t = -1 := by
  obtain h | h := not_and_or.1 ht
  · exact tripleAxis_of_le h₁ (by linarith)
  · exact tripleAxis_of_ge h₀ (by linarith)

/-- The direction in the middle of a change. -/
theorem tripleAxis_half (j : Fin 3) : tripleAxis τ (τ j + 1 / 2) = root (j + 2) / 2 := by
  have h : change τ (τ j + 1 / 2) = j := by
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by decide +revert
    · rw [change, if_neg (by linarith), if_neg (by linarith)]
    · rw [change, if_neg (by linarith), if_pos (by linarith)]
    · rw [change, if_pos (by linarith)]
  rw [tripleAxis, h, add_sub_cancel_left]
  refine (turnAxis_eq _ _).trans ?_
  rw [saddleTime_of_sq_le (by norm_num)]
  norm_num
  ring

/-- The direction is smooth. -/
theorem contDiff_tripleAxis : ContDiff ℝ ∞ (tripleAxis τ) := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  exact ((contDiff_turnAxis _).comp
    (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq
      (eventually_change_eq h₁ h₀ (F := fun j => turnAxis j)
        (fun j s s' hs hs' => (turnAxis_of_ge _ hs).trans (turnAxis_of_le j hs').symm) t)

/-- Near each time and place the matrices are those of the change at this time. -/
theorem eventually_tripleMap_eq (hh : IsSaddleRadius h) (x : ℝ × EuclideanSpace ℝ (Fin 3)) :
    tripleMap h τ =ᶠ[𝓝 x] fun y =>
      saddleMap h (change τ x.1) (y.1 - τ (change τ x.1), y.2) := by
  let F (j : Fin 3) (s : ℝ) (q : EuclideanSpace ℝ (Fin 3)) := saddleMap h j (s, q)
  have hF (j : Fin 3) {s s' : ℝ} (hs : 7 / 8 ≤ s) (hs' : s' ≤ 1 / 8) : F (j + 1) s = F j s' :=
    funext fun q => Prod.ext (congrArg₂ (fun (a : ℝ) (z : ℂ) => a * z)
      ((hh.eq_of_rest q (Or.inr hs)).trans (hh.eq_of_rest q (Or.inl hs')).symm)
      ((turnAxis_of_ge _ hs).trans (turnAxis_of_le j hs').symm)) rfl
  exact (continuous_fst.continuousAt.eventually (eventually_change_eq h₁ h₀ hF x.1)).mono
    fun y hy => congrFun hy y.2

/-- **The matrices are smooth** in time and place. -/
theorem contDiff_tripleMap (hh : IsSaddleRadius h) : ContDiff ℝ ∞ (tripleMap h τ) :=
  contDiff_iff_contDiffAt.2 fun x => ((contDiff_saddleMap hh _).comp ((contDiff_fst.sub
    contDiff_const).prodMk contDiff_snd)).contDiffAt.congr_of_eventuallyEq
      (eventually_tripleMap_eq h₁ h₀ hh x)

end

end FurtherProofs.SkeinTriangle
