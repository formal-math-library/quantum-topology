/-
Separated intervals inside any family of intervals.
-/
import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.HigherFusion.Ribbon.Tube

/-!
# Separated intervals inside any family of intervals

Each interval of a smooth family of ordered intervals, whether these overlap or coincide, contains
a small interval such that the small ones are disjoint and in the same order.  They can be chosen
smoothly and compatibly with restriction of the parameter.  Combinations of families inside a
family stay inside it and combinations of separated families stay separated.

## Main definitions

* `HigherFusion.IsSeparatedFamily`: no two of the intervals meet at any parameter.
* `HigherFusion.IntervalsWithin I J`: every interval of `J` lies in that of `I`.
* `HigherFusion.shrunkFamily`: the small intervals.

## Main results

* `HigherFusion.isSeparatedFamily_shrunkFamily`, `HigherFusion.intervalsWithin_shrunkFamily`.
* `HigherFusion.shrunkFamily_spatial`: compatibility with restriction.
-/

open HigherBord

noncomputable section

namespace HigherFusion

variable {k l m : ℕ}

/-- No two intervals of the family meet at any parameter. -/
def IsSeparatedFamily (I : IntSimplex k l) : Prop :=
  ∀ i j, i < j → ∀ s, I.b i s < I.a j s

/-- Every interval of `J` lies in the interval of `I` with its index. -/
def IntervalsWithin (I J : IntSimplex k l) : Prop :=
  ∀ j s, I.a j s ≤ J.a j s ∧ J.b j s ≤ I.b j s

/-- A smooth nowhere vanishing function on an extended simplex has a smooth inverse. -/
theorem isSmooth_inv {g : ExtSimplex l → ℝ} (hg : ExtSimplex.IsSmooth g) (h0 : ∀ s, g s ≠ 0) :
    ExtSimplex.IsSmooth fun s => (g s)⁻¹ := by
  refine ⟨fun x => (g (retractToSimplex x))⁻¹,
    (hg.comp_curve (contDiff_retractToSimplex l)).inv fun x => h0 _, fun s => ?_⟩
  change (g (retractToSimplex s.1))⁻¹ = (g s)⁻¹
  rw [retractToSimplex_val]

/-- A finite sum of smooth functions is smooth. -/
theorem isSmooth_finsetSum {ι : Type*} (t : Finset ι) {g : ι → ExtSimplex l → ℝ}
    (hg : ∀ i, ExtSimplex.IsSmooth (g i)) : ExtSimplex.IsSmooth fun s => ∑ i ∈ t, g i s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using ExtSimplex.isSmooth_const (l := l) (0 : ℝ)
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hg i).add ih

/-- Half the width of the small intervals of a family. -/
def shrunkRadius (I : IntSimplex k l) (s : ExtSimplex l) : ℝ :=
  (∑ j, (I.b j s - I.a j s)⁻¹)⁻¹ * (8 * ((k : ℝ) + 1))⁻¹

/-- The radius of the small intervals is smooth. -/
theorem isSmooth_shrunkRadius (I : IntSimplex k l) :
    ExtSimplex.IsSmooth (shrunkRadius I) := by
  refine (isSmooth_inv (isSmooth_finsetSum _ fun j => isSmooth_inv
    ((I.smooth_b j).sub (I.smooth_a j)) fun s => (sub_pos.2 (I.lt j s)).ne') fun s => ?_).mul
    (ExtSimplex.isSmooth_const _)
  exact (Finset.sum_pos (fun j _ => inv_pos.2 (sub_pos.2 (I.lt j s)))
    Finset.univ_nonempty).ne'

/-- The radius of the small intervals is positive and fits many times into every interval. -/
theorem shrunkRadius_bounds (I : IntSimplex k l) (j : Fin (k + 1)) (s : ExtSimplex l) :
    0 < shrunkRadius I s ∧
      (8 * ((k : ℝ) + 1)) * shrunkRadius I s ≤ I.b j s - I.a j s := by
  have hsum : 0 < ∑ i, (I.b i s - I.a i s)⁻¹ :=
    Finset.sum_pos (fun i _ => inv_pos.2 (sub_pos.2 (I.lt i s))) Finset.univ_nonempty
  have hk : (0 : ℝ) < 8 * ((k : ℝ) + 1) := by positivity
  refine ⟨mul_pos (inv_pos.2 hsum) (inv_pos.2 hk), ?_⟩
  have e : (8 * ((k : ℝ) + 1)) * shrunkRadius I s = (∑ i, (I.b i s - I.a i s)⁻¹)⁻¹ := by
    unfold shrunkRadius
    field_simp
  rw [e]
  exact inv_le_of_inv_le₀ (sub_pos.2 (I.lt j s)) (Finset.single_le_sum
    (f := fun i => (I.b i s - I.a i s)⁻¹) (fun i _ => (inv_pos.2 (sub_pos.2 (I.lt i s))).le)
    (Finset.mem_univ j))

/-- The middle of the small interval: the middle of the interval, moved right by steps of four
radii. -/
def shrunkCentre (I : IntSimplex k l) (j : Fin (k + 1)) (s : ExtSimplex l) : ℝ :=
  (I.a j s + I.b j s) * (2⁻¹ : ℝ) + (4 * (j : ℕ) : ℝ) * shrunkRadius I s

/-- The middles of the small intervals are smooth. -/
theorem isSmooth_shrunkCentre (I : IntSimplex k l) (j : Fin (k + 1)) :
    ExtSimplex.IsSmooth (shrunkCentre I j) :=
  (((I.smooth_a j).add (I.smooth_b j)).mul (ExtSimplex.isSmooth_const _)).add
    ((ExtSimplex.isSmooth_const _).mul (isSmooth_shrunkRadius I))

/-- The middles of the small intervals increase by four radii at each step at least. -/
theorem shrunkCentre_add_le (I : IntSimplex k l) {i j : Fin (k + 1)} (h : i ≤ j)
    (s : ExtSimplex l) :
    shrunkCentre I i s + 4 * (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) * shrunkRadius I s ≤
      shrunkCentre I j s := by
  have ha := I.a_mono i j h s
  have hb := I.b_mono i j h s
  unfold shrunkCentre
  linarith [mul_add (shrunkRadius I s) (4 * ((i : ℕ) : ℝ)) (4 * (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)))]

/-- The small intervals inside a family. -/
def shrunkFamily (I : IntSimplex k l) : IntSimplex k l where
  a j s := shrunkCentre I j s - shrunkRadius I s
  b j s := shrunkCentre I j s + shrunkRadius I s
  smooth_a j := (isSmooth_shrunkCentre I j).sub (isSmooth_shrunkRadius I)
  smooth_b j := (isSmooth_shrunkCentre I j).add (isSmooth_shrunkRadius I)
  lt j s := by
    have := (shrunkRadius_bounds I j s).1
    linarith
  a_mono i j h s := by
    have hij : ((i : ℕ) : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_le.2 h
    have := mul_nonneg (mul_nonneg (zero_le_four (α := ℝ)) (sub_nonneg.2 hij))
      (shrunkRadius_bounds I j s).1.le
    linarith [shrunkCentre_add_le I h s]
  b_mono i j h s := by
    have hij : ((i : ℕ) : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_le.2 h
    have := mul_nonneg (mul_nonneg (zero_le_four (α := ℝ)) (sub_nonneg.2 hij))
      (shrunkRadius_bounds I j s).1.le
    linarith [shrunkCentre_add_le I h s]

/-- The small intervals do not meet. -/
theorem isSeparatedFamily_shrunkFamily (I : IntSimplex k l) :
    IsSeparatedFamily (shrunkFamily I) := by
  intro i j h s
  have hij : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast Fin.lt_def.1 h
  have hr := (shrunkRadius_bounds I j s).1
  have := mul_le_mul_of_nonneg_right
    (show (4 : ℝ) ≤ 4 * (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) by linarith) hr.le
  change shrunkCentre I i s + shrunkRadius I s < shrunkCentre I j s - shrunkRadius I s
  linarith [shrunkCentre_add_le I h.le s]

/-- The small intervals lie inside. -/
theorem intervalsWithin_shrunkFamily (I : IntSimplex k l) :
    IntervalsWithin I (shrunkFamily I) := by
  intro j s
  obtain ⟨hr, hb⟩ := shrunkRadius_bounds I j s
  have hj : ((j : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 (Nat.le_of_lt_succ j.isLt)
  have h0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 := mul_le_mul_of_nonneg_right hj hr.le
  have h2 := mul_nonneg h0 hr.le
  change I.a j s ≤ shrunkCentre I j s - shrunkRadius I s ∧
    shrunkCentre I j s + shrunkRadius I s ≤ I.b j s
  unfold shrunkCentre
  constructor <;> linarith

/-- The small intervals of a restricted family are the restricted small intervals. -/
theorem shrunkFamily_spatial (f : Fin (m + 1) → Fin (l + 1)) (I : IntSimplex k l) :
    shrunkFamily (I.spatial f) = (shrunkFamily I).spatial f :=
  IntSimplex.ext rfl rfl

/-- Every family lies in itself. -/
theorem intervalsWithin_refl (I : IntSimplex k l) : IntervalsWithin I I :=
  fun _ _ => ⟨le_rfl, le_rfl⟩

/-- Combinations of families inside a family are inside it. -/
theorem IntervalsWithin.conv {I J J' : IntSimplex k l} (h : IntervalsWithin I J)
    (h' : IntervalsWithin I J') (c : Fin (l + 1) → ℝ) :
    IntervalsWithin I (IntSimplex.conv c J J') := by
  intro j s
  have ht := Real.smoothTransition.nonneg (ExtSimplex.affine c s)
  have ht' := sub_nonneg.2 (Real.smoothTransition.le_one (ExtSimplex.affine c s))
  refine ⟨?_, ?_⟩
  · change _ ≤ (1 - Real.smoothTransition (ExtSimplex.affine c s)) * J.a j s +
      Real.smoothTransition (ExtSimplex.affine c s) * J'.a j s
    linarith [mul_le_mul_of_nonneg_left (h j s).1 ht', mul_le_mul_of_nonneg_left (h' j s).1 ht]
  · change (1 - Real.smoothTransition (ExtSimplex.affine c s)) * J.b j s +
      Real.smoothTransition (ExtSimplex.affine c s) * J'.b j s ≤ _
    linarith [mul_le_mul_of_nonneg_left (h j s).2 ht', mul_le_mul_of_nonneg_left (h' j s).2 ht]

/-- Combinations of separated families are separated. -/
theorem IsSeparatedFamily.conv {J J' : IntSimplex k l} (h : IsSeparatedFamily J)
    (h' : IsSeparatedFamily J') (c : Fin (l + 1) → ℝ) :
    IsSeparatedFamily (IntSimplex.conv c J J') := by
  intro i j hij s
  have ht := Real.smoothTransition.nonneg (ExtSimplex.affine c s)
  have ht' := sub_nonneg.2 (Real.smoothTransition.le_one (ExtSimplex.affine c s))
  change (1 - Real.smoothTransition (ExtSimplex.affine c s)) * J.b i s +
      Real.smoothTransition (ExtSimplex.affine c s) * J'.b i s <
    (1 - Real.smoothTransition (ExtSimplex.affine c s)) * J.a j s +
      Real.smoothTransition (ExtSimplex.affine c s) * J'.a j s
  rcases ht.eq_or_lt with e | e
  · rw [← e]
    linarith [h i j hij s]
  · linarith [mul_lt_mul_of_pos_left (h' i j hij s) e,
      mul_le_mul_of_nonneg_left (h i j hij s).le ht']

/-- Restriction of a separated family is separated. -/
theorem IsSeparatedFamily.spatial {I : IntSimplex k l} (h : IsSeparatedFamily I)
    (f : Fin (m + 1) → Fin (l + 1)) : IsSeparatedFamily (I.spatial f) :=
  fun i j hij s => h i j hij _

/-- An injective selection from a separated family is separated. -/
theorem IsSeparatedFamily.reindex {k' : ℕ} {I : IntSimplex k l} (h : IsSeparatedFamily I)
    (g : Fin (k' + 1) →o Fin (k + 1)) (hg : Function.Injective g) :
    IsSeparatedFamily (I.reindex g) :=
  fun _ _ hij s => h _ _ ((g.monotone hij.le).lt_of_ne fun e => hij.ne (hg e)) s

end HigherFusion
