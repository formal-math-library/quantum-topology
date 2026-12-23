/-
A weight of paths that drops when two crossing paths are joined crosswise.
-/
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.PathPlace

/-!
# A weight of paths

Two paths that cross are joined crosswise at the crossing.  By Ptolemy's inequality on the line the
product of their lengths drops, and the logarithm of the length, together with a multiple of the
number of letters, is an additive weight that also drops when a letter is taken out of each path.

* `FurtherProofs.QuiverAzumaya.cutLength`: the length of a path.
* `FurtherProofs.QuiverAzumaya.IsWeight`: a weight of paths that drops in these two cases.
* `FurtherProofs.QuiverAzumaya.ArePoints.exists_isWeight`: there is one.
-/

namespace FurtherProofs.QuiverAzumaya

theorem sub_eq_orderSign (x y : ℝ) : y - x = orderSign x y * |y - x| := by
  unfold orderSign
  split_ifs with h
  · rw [abs_of_pos (sub_pos.2 h)]; simp
  · rw [abs_of_nonpos (by linarith)]; simp

/-- Ptolemy's inequality: the chords from `x` to `z` and from `y` to `w` cross. -/
theorem abs_mul_lt_abs_mul {x y z w : ℝ} (hxy : x ≠ y) (hzw : z ≠ w) (hyz : y ≠ z) (hxw : x ≠ w)
    (h : orderSign x y + orderSign y z ≠ orderSign x w - orderSign z w) :
    |y - z| * |x - w| < |x - z| * |y - w| := by
  have e : orderSign y z * orderSign x w * (orderSign x y * orderSign z w) = 1 := by
    unfold orderSign at *
    grind
  have e' : (orderSign y z * orderSign x w * (orderSign x y * orderSign z w) : ℝ) = 1 := by
    exact_mod_cast e
  have h₁ : 0 < (z - y) * (w - x) * ((y - x) * (w - z)) := by
    have h₁ := abs_pos.2 (sub_ne_zero.2 hxy.symm)
    have h₂ := abs_pos.2 (sub_ne_zero.2 hzw.symm)
    have h₃ := abs_pos.2 (sub_ne_zero.2 hyz.symm)
    have h₄ := abs_pos.2 (sub_ne_zero.2 hxw.symm)
    have h₅ : 0 < |z - y| * |w - x| * (|y - x| * |w - z|) := by positivity
    rw [sub_eq_orderSign y z, sub_eq_orderSign x w, sub_eq_orderSign x y, sub_eq_orderSign z w]
    linear_combination h₅ - (|z - y| * |w - x| * (|y - x| * |w - z|)) * e'
  rw [← abs_mul, ← abs_mul, ← sq_lt_sq]
  nlinarith [sq_nonneg ((y - x) * (w - z))]

variable {L : Type*}

/-- The factor by which the letters of a path stretch the line at its place. -/
noncomputable def growth (i o : L → ℤ) (t : ℤ) : List L → ℝ
  | [] => 1
  | a :: g => growth i o t g * |place i o t g - o a|

theorem ArePlaced.growth_pos {i o : L → ℤ} {t : ℤ} (h : ArePlaced i o t) (g : List L) :
    0 < growth i o t g := by
  induction g with
  | nil => exact one_pos
  | cons a g ih => exact mul_pos ih (by linarith [h.two_thirds_le g a])

theorem ArePlaced.log_growth_cons {i o : L → ℤ} {t : ℤ} (h : ArePlaced i o t) (a : L)
    (g : List L) : Real.log (growth i o t g) - 1 / 2 ≤ Real.log (growth i o t (a :: g)) := by
  have h₁ := h.two_thirds_le g a
  have h₂ := Real.one_sub_inv_le_log_of_pos (x := |place i o t g - o a|) (by linarith)
  have h₃ : |place i o t g - o a|⁻¹ ≤ 3 / 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  rw [growth, Real.log_mul (h.growth_pos g).ne' (by linarith)]
  linarith

theorem ArePlaced.log_growth {i o : L → ℤ} {t : ℤ} (h : ArePlaced i o t) (g : List L) :
    -(1 / 2 : ℝ) * g.length ≤ Real.log (growth i o t g) := by
  induction g with
  | nil => simp [growth]
  | cons a g ih =>
    rw [List.length_cons]
    push_cast
    linarith [h.log_growth_cons a g]

/-- The length of a path that is cut into its past and its future. -/
noncomputable def cutLength (inn out : L → ℤ) (g f : List L) : ℝ :=
  growth inn out 0 g * growth out inn 1 f * |place inn out 0 g - place out inn 1 f|

/-- A weight of paths that drops when two paths that cross are joined crosswise, and when two paths
are joined crosswise at letters that are left out. -/
structure IsWeight (inn out : L → ℤ) (l : List L → ℝ) : Prop where
  length_le (p : List L) : (p.length : ℝ) ≤ l p
  cross {s s' : ℤ} {g g' f f' : List L} : g ≠ g' → f ≠ f' →
    leftExp inn out s g f g' ≠ rightExp inn out s' g f f' →
      l (g'.reverse ++ f) + l (g.reverse ++ f') < l (g.reverse ++ f) + l (g'.reverse ++ f')
  cut (g g' f f' : List L) (a b : L) :
    l (g'.reverse ++ f) + l (g.reverse ++ f') <
      l (g.reverse ++ a :: f) + l (g'.reverse ++ b :: f')

variable {inn out : L → ℤ} (h : ArePoints inn out)
include h

/-- The length does not depend on the place of the cut. -/
theorem ArePoints.cutLength_cons (a : L) (g f : List L) :
    cutLength inn out g (a :: f) = cutLength inn out (a :: g) f := by
  have h₁ := sub_ne_zero.2 (h.before.place_ne g a)
  have h₂ := sub_ne_zero.2 (h.after.place_ne f a)
  have e : |place out inn 1 f - inn a| *
      |place inn out 0 g - (out a - 1 / 9 / (place out inn 1 f - inn a))| =
      |place inn out 0 g - out a| *
        |inn a - 1 / 9 / (place inn out 0 g - out a) - place out inn 1 f| := by
    rw [← abs_mul, ← abs_mul, ← abs_neg]
    congr 1
    field_simp
    ring
  simp only [cutLength, growth, place]
  linear_combination growth inn out 0 g * growth out inn 1 f * e

theorem ArePoints.cutLength_reverse_append (g f : List L) :
    cutLength inn out [] (g.reverse ++ f) = cutLength inn out g f := by
  induction g generalizing f with
  | nil => rfl
  | cons a g ih => rw [List.reverse_cons, List.append_assoc, List.singleton_append, ih,
      h.cutLength_cons]

theorem ArePoints.cutLength_pos (g f : List L) : 0 < cutLength inn out g f :=
  mul_pos (mul_pos (h.before.growth_pos g) (h.after.growth_pos f)) (by linarith [h.third_le g f])

/-- The product of the lengths of two paths that cross drops when they are joined crosswise. -/
theorem ArePoints.cutLength_mul_lt {s s' : ℤ} {g g' f f' : List L} (hg : g ≠ g') (hf : f ≠ f')
    (hc : leftExp inn out s g f g' ≠ rightExp inn out s' g f f') :
    cutLength inn out g' f * cutLength inn out g f' <
      cutLength inn out g f * cutLength inn out g' f' := by
  rw [leftExp, rightExp, pathSign, pathSign, if_neg hg, if_neg hf] at hc
  have h₁ := mul_lt_mul_of_pos_left (abs_mul_lt_abs_mul (h.before.place_injective.ne hg)
    (h.after.place_injective.ne hf) (h.place_ne_place g' f) (h.place_ne_place g f') hc)
    (mul_pos (mul_pos (h.before.growth_pos g) (h.before.growth_pos g'))
      (mul_pos (h.after.growth_pos f) (h.after.growth_pos f')))
  simp only [cutLength]
  linarith

theorem ArePoints.log_cutLength (g f : List L) : Real.log (cutLength inn out g f) =
    Real.log (growth inn out 0 g) + Real.log (growth out inn 1 f) +
      Real.log |place inn out 0 g - place out inn 1 f| := by
  rw [cutLength, Real.log_mul (mul_pos (h.before.growth_pos g) (h.after.growth_pos f)).ne'
    (by linarith [h.third_le g f]), Real.log_mul (h.before.growth_pos g).ne'
    (h.after.growth_pos f).ne']

theorem ArePoints.neg_two_le_log (g f : List L) :
    -2 ≤ Real.log |place inn out 0 g - place out inn 1 f| := by
  have h₁ := h.third_le g f
  have h₂ := Real.one_sub_inv_le_log_of_pos (x := |place inn out 0 g - place out inn 1 f|)
    (by linarith)
  have h₃ : |place inn out 0 g - place out inn 1 f|⁻¹ ≤ 3 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  linarith

/-- The places of all paths in finitely many letters are bounded. -/
theorem ArePoints.exists_abs_sub_le [Finite L] :
    ∃ D : ℝ, ∀ g f, |place inn out 0 g - place out inn 1 f| ≤ D := by
  obtain ⟨M, hM⟩ := Finite.bddAbove_range fun a => |(inn a : ℝ)|
  obtain ⟨N, hN⟩ := Finite.bddAbove_range fun a => |(out a : ℝ)|
  have h₁ (g : List L) : |(tip inn 0 g : ℝ)| ≤ |M| := by
    cases g with
    | nil => simp [tip]
    | cons a g => exact (hM ⟨a, rfl⟩).trans (le_abs_self M)
  have h₂ (f : List L) : |(tip out 1 f : ℝ)| ≤ |N| + 1 := by
    cases f with
    | nil => simp [tip]
    | cons a f => exact (hN ⟨a, rfl⟩).trans ((le_abs_self N).trans (by linarith))
  refine ⟨|M| + |N| + 2, fun g f => ?_⟩
  have h₃ := abs_le.1 (h.before.abs_place_sub_tip g)
  have h₄ := abs_le.1 (h.after.abs_place_sub_tip f)
  have h₅ := abs_le.1 (h₁ g)
  have h₆ := abs_le.1 (h₂ f)
  rw [abs_le]
  constructor <;> linarith

/-- **A weight of paths** exists for finitely many letters. -/
theorem ArePoints.exists_isWeight [Finite L] : ∃ l : List L → ℝ, IsWeight inn out l := by
  obtain ⟨D, hD⟩ := h.exists_abs_sub_le
  have hup (g f : List L) : Real.log |place inn out 0 g - place out inn 1 f| ≤ D :=
    ((Real.log_le_sub_one_of_pos (by linarith [h.third_le g f])).trans
      (by linarith)).trans (hD g f)
  have hD₀ : 1 / 3 ≤ D := (h.third_le [] []).trans (hD [] [])
  refine ⟨fun p => (D + 4) * p.length + Real.log (cutLength inn out [] p), fun p => ?_,
    fun {s s' g g' f f'} hg hf hc => ?_, fun g g' f f' a b => ?_⟩
  · cases p with
    | nil => simp [cutLength, growth, place]
    | cons a f =>
      have h₁ := h.after.log_growth (a :: f)
      have h₂ := h.neg_two_le_log [] (a :: f)
      have h₃ : (1 : ℝ) ≤ (a :: f).length := by simp
      rw [h.log_cutLength, growth, Real.log_one]
      nlinarith
  · have h₁ := Real.log_lt_log (mul_pos (h.cutLength_pos _ _) (h.cutLength_pos _ _))
      (h.cutLength_mul_lt hg hf hc)
    rw [Real.log_mul (h.cutLength_pos _ _).ne' (h.cutLength_pos _ _).ne',
      Real.log_mul (h.cutLength_pos _ _).ne' (h.cutLength_pos _ _).ne'] at h₁
    simp only [h.cutLength_reverse_append, List.length_append, List.length_reverse, Nat.cast_add]
    linarith
  · simp only [h.cutLength_reverse_append, List.length_append, List.length_reverse, Nat.cast_add,
      List.length_cons, h.log_cutLength, Nat.cast_one]
    linarith [hup g' f, hup g f', h.neg_two_le_log g (a :: f), h.neg_two_le_log g' (b :: f'),
      h.after.log_growth_cons a f, h.after.log_growth_cons b f']

end FurtherProofs.QuiverAzumaya
