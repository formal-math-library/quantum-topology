/-
A vertex of the real projective space is a nondegenerate base point.
-/
import Canon.Lemmas.AlgebraicTopology.ProjectiveSpace
import Canon.Lemmas.Topology.WellPointed

/-!
# Projective spaces are well-pointed

The real projective space of dimension `n` is the boundary of the cross-polytope with opposite
points identified.  The part of the boundary near the two vertices on the first axis contracts to
these vertices, by a deformation that is compatible with the antipodal map.

## Main results

* `Published3.MooreWedge.isWellPointed_projectiveSpace`.
-/

open AlgebraicTopology Topology Function
open scoped unitInterval

noncomputable section

namespace Published3.MooreWedge

variable (n : ℕ)

/-- The cut-off function, zero for `|s| ≤ 1 / 3` and one for `|s| ≥ 2 / 3`. -/
def cutoff (s : ℝ) : ℝ := max 0 (min 1 (3 * |s| - 1))

theorem cutoff_mem (s : ℝ) : 0 ≤ cutoff s ∧ cutoff s ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem cutoff_of_ge {s : ℝ} (h : 2 / 3 < |s|) : cutoff s = 1 := by
  rw [cutoff, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- The cut-off function with the sign of its argument. -/
def signedCutoff (s : ℝ) : ℝ := cutoff s * (s / max |s| (1 / 3))

theorem continuous_cutoff : Continuous cutoff := by
  unfold cutoff
  fun_prop

theorem continuous_signedCutoff : Continuous signedCutoff := by
  refine continuous_cutoff.mul (continuous_id.div (by fun_prop) fun s => ?_)
  positivity

theorem signedCutoff_neg (s : ℝ) : signedCutoff (-s) = -signedCutoff s := by
  simp [signedCutoff, cutoff, neg_div]

/-- Adding a nonnegative multiple of the signed cut-off adds the same multiple of the cut-off to
the absolute value. -/
theorem abs_add_signedCutoff (s : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    |s + c * signedCutoff s| = |s| + c * cutoff s := by
  rcases le_or_gt |s| (1 / 3) with h | h
  · have h0 : cutoff s = 0 := by
      rw [cutoff, min_eq_right (by linarith), max_eq_left (by linarith)]
    simp [signedCutoff, h0]
  · have hs : signedCutoff s = cutoff s * (s / |s|) := by rw [signedCutoff, max_eq_left h.le]
    have hs0 : |s| ≠ 0 := by linarith
    have e : s + c * signedCutoff s = s * (1 + c * cutoff s / |s|) := by
      rw [hs]
      field_simp
    have hp : 0 ≤ 1 + c * cutoff s / |s| := by
      have := (cutoff_mem s).1
      positivity
    rw [e, abs_mul, abs_of_nonneg hp]
    field_simp

/-- The deformation of the boundary of the cross-polytope. -/
def push (t : I) (v : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ := fun i =>
  if i = 0 then v 0 + (t * (1 - |v 0|)) * signedCutoff (v 0) else (1 - t * cutoff (v 0)) * v i

theorem sum_abs_succ {v : Fin (n + 1) → ℝ} (hv : ∑ i, |v i| = 1) :
    ∑ i : Fin n, |v i.succ| = 1 - |v 0| := by
  rw [Fin.sum_univ_succ] at hv
  linarith

theorem push_mem (t : I) {v : Fin (n + 1) → ℝ} (hv : ∑ i, |v i| = 1) :
    ∑ i, |push n t v i| = 1 := by
  have h0 : 0 ≤ 1 - |v 0| := sum_abs_succ n hv ▸ Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hc := cutoff_mem (v 0)
  have ht : 0 ≤ 1 - t * cutoff (v 0) := by nlinarith [t.2.1, t.2.2]
  rw [Fin.sum_univ_succ]
  have h1 : |push n t v 0| = |v 0| + (t * (1 - |v 0|)) * cutoff (v 0) :=
    abs_add_signedCutoff _ (mul_nonneg t.2.1 h0)
  have h2 : ∀ i : Fin n, |push n t v i.succ| = (1 - t * cutoff (v 0)) * |v i.succ| := fun i => by
    rw [push, if_neg (Fin.succ_ne_zero i), abs_mul, abs_of_nonneg ht]
  rw [h1, Finset.sum_congr rfl fun i _ => h2 i, ← Finset.mul_sum, sum_abs_succ n hv]
  ring

theorem push_neg (t : I) (v : Fin (n + 1) → ℝ) : push n t (-v) = -push n t v := by
  funext i
  by_cases h : i = 0
  · simp [push, h, signedCutoff_neg]
    ring
  · simp [push, h, cutoff]

/-- The deformation on the sphere. -/
def pushSphere : C(I × crossPolytopeSphere n, crossPolytopeSphere n) :=
  ⟨fun p => ⟨push n p.1 p.2, push_mem n p.1 p.2.2⟩, by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have h1 := continuous_signedCutoff
    have h2 := continuous_cutoff
    have hv : ∀ i, Continuous fun p : I × crossPolytopeSphere n => (p.2 : Fin (n + 1) → ℝ) i :=
      fun i => (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    have ht : Continuous fun p : I × crossPolytopeSphere n => (p.1 : ℝ) := by fun_prop
    by_cases hi : i = 0
    · simp only [push, hi, if_true]
      exact (hv 0).add ((ht.mul (continuous_const.sub (hv 0).abs)).mul (h1.comp (hv 0)))
    · simp only [push, hi, if_false]
      exact (continuous_const.sub (ht.mul (h2.comp (hv 0)))).mul (hv i)⟩

/-- The projection onto the projective space. -/
def toProjective : C(crossPolytopeSphere n, RealProjectiveSpace n) :=
  ⟨Quotient.mk _, continuous_quotient_mk'⟩

theorem toProjective_eq_iff {v w : crossPolytopeSphere n} : toProjective n v = toProjective n w ↔
    (v : Fin (n + 1) → ℝ) = w ∨ (v : Fin (n + 1) → ℝ) = -w := by
  refine (Quotient.eq (r := MulAction.orbitRel ℤˣ (crossPolytopeSphere n))).trans ?_
  rw [MulAction.orbitRel_apply]
  constructor
  · rintro ⟨g, rfl⟩
    rcases Int.units_eq_one_or g with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (RealProjectiveSpace.coe_neg_one_smul w)
  · rintro (h | h)
    · exact ⟨1, (one_smul ℤˣ w).trans (Subtype.ext h).symm⟩
    · exact ⟨-1, Subtype.ext ((RealProjectiveSpace.coe_neg_one_smul w).trans h.symm)⟩

theorem isQuotientMap_cylinder : IsQuotientMap (Prod.map id (toProjective n) :
    I × crossPolytopeSphere n → I × RealProjectiveSpace n) :=
  (IsOpenQuotientMap.id.prodMap MulAction.isOpenQuotientMap_quotientMk).isQuotientMap

theorem factorsThrough_pushSphere : FactorsThrough ((toProjective n).comp (pushSphere n))
    (Prod.map id (toProjective n)) := by
  rintro ⟨t, v⟩ ⟨t', w⟩ e
  obtain ⟨rfl, h⟩ : t = t' ∧ toProjective n v = toProjective n w := Prod.mk.inj e
  refine (toProjective_eq_iff n).2 ?_
  rcases (toProjective_eq_iff n).1 h with h | h
  · exact Or.inl (congrArg (push n t) h)
  · exact Or.inr ((congrArg (push n t) h).trans (push_neg n t _))

/-- The deformation of the projective space. -/
def pushProjective : C(I × RealProjectiveSpace n, RealProjectiveSpace n) :=
  (isQuotientMap_cylinder n).lift (f := ⟨Prod.map id (toProjective n), by fun_prop⟩)
    ((toProjective n).comp (pushSphere n)) (factorsThrough_pushSphere n)

theorem pushProjective_mk (t : I) (v : crossPolytopeSphere n) :
    pushProjective n (t, toProjective n v) = toProjective n (pushSphere n (t, v)) :=
  congrArg (fun f : C(I × crossPolytopeSphere n, RealProjectiveSpace n) => f (t, v))
    ((isQuotientMap_cylinder n).lift_comp (f := ⟨Prod.map id (toProjective n), by fun_prop⟩)
      ((toProjective n).comp (pushSphere n)) (factorsThrough_pushSphere n))

/-- The absolute value of the first coordinate. -/
def height : C(RealProjectiveSpace n, ℝ) :=
  ⟨Quotient.lift (fun v => |(v : Fin (n + 1) → ℝ) 0|) fun v w h => by
      rcases (toProjective_eq_iff n).1 (Quotient.sound h) with h | h
      · rw [h]
      · rw [h, Pi.neg_apply, abs_neg],
    Continuous.quotient_lift ((continuous_apply 0).comp continuous_subtype_val).abs _⟩

/-- The class of the vertices on the first axis. -/
def vertex : RealProjectiveSpace n :=
  toProjective n ⟨Pi.single 0 1, by
    rw [RealProjectiveSpace.mem_crossPolytopeSphere_iff, Fin.sum_univ_succ]
    simp⟩

theorem height_eq_one_iff (p : RealProjectiveSpace n) : height n p = 1 ↔ p = vertex n := by
  constructor
  · intro h
    induction p using Quotient.inductionOn with
    | h v =>
      have hv : |(v : Fin (n + 1) → ℝ) 0| = 1 := h
      have hs := sum_abs_succ n v.2
      rw [hv, sub_self, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _] at hs
      have hz : ∀ i : Fin n, (v : Fin (n + 1) → ℝ) i.succ = 0 := fun i =>
        abs_eq_zero.1 (hs i (Finset.mem_univ i))
      refine (toProjective_eq_iff n).2 ?_
      rcases (abs_eq zero_le_one).1 hv with h | h
      · refine Or.inl (funext fun i => ?_)
        refine Fin.cases (by simpa using h) (fun i => by simpa using hz i) i
      · refine Or.inr (funext fun i => ?_)
        refine Fin.cases (by simpa using h) (fun i => by simpa using hz i) i
  · rintro rfl
    change |(Pi.single 0 1 : Fin (n + 1) → ℝ) 0| = 1
    simp

/-- **A vertex of the projective space is a nondegenerate base point.** -/
theorem isWellPointed_projectiveSpace :
    (PointedTopCat.of (RealProjectiveSpace n) (vertex n)).IsWellPointed := by
  have hpush : ∀ (t : I) (p : RealProjectiveSpace n),
      height n (pushProjective n (t, p)) = height n p + t * (1 - height n p) *
        cutoff (height n p) := by
    intro t p
    induction p using Quotient.inductionOn with
    | h v =>
      refine (congrArg (height n) (pushProjective_mk n t v)).trans ?_
      have h0 : 0 ≤ 1 - |(v : Fin (n + 1) → ℝ) 0| :=
        sum_abs_succ n v.2 ▸ Finset.sum_nonneg fun _ _ => abs_nonneg _
      refine (abs_add_signedCutoff _ (mul_nonneg t.2.1 h0)).trans ?_
      change _ = |(v : Fin (n + 1) → ℝ) 0| + t * (1 - |(v : Fin (n + 1) → ℝ) 0|) *
        cutoff |(v : Fin (n + 1) → ℝ) 0|
      simp [cutoff]
  have hle : ∀ p : RealProjectiveSpace n, height n p ≤ 1 := by
    intro p
    induction p using Quotient.inductionOn with
    | h v =>
      have h0 : 0 ≤ 1 - |(v : Fin (n + 1) → ℝ) 0| :=
        sum_abs_succ n v.2 ▸ Finset.sum_nonneg fun _ _ => abs_nonneg _
      exact sub_nonneg.1 h0
  have hge : ∀ p : RealProjectiveSpace n, 0 ≤ height n p := by
    intro p
    induction p using Quotient.inductionOn with
    | h v => exact abs_nonneg _
  have hv : height n (vertex n) = 1 := (height_eq_one_iff n _).2 rfl
  have hc : ∀ p : RealProjectiveSpace n, 2 / 3 < height n p → cutoff (height n p) = 1 :=
    fun p hp => cutoff_of_ge (by rwa [abs_of_nonneg (hge p)])
  have hset : ({vertex n} : Set (RealProjectiveSpace n)) = height n ⁻¹' {1} :=
    Set.ext fun p => (height_eq_one_iff n p).symm
  refine ⟨?_, height n ⁻¹' Set.Ioi (2 / 3), pushProjective n,
    isOpen_Ioi.preimage (height n).continuous, ?_, fun p => ?_, fun t => ?_, fun t p hp => ?_,
    fun p hp => ?_⟩
  · exact (congrArg IsClosed hset).mpr (isClosed_singleton.preimage (height n).continuous)
  · change 2 / 3 < height n (vertex n)
    rw [hv]
    norm_num
  · induction p using Quotient.inductionOn with
    | h v =>
      refine (pushProjective_mk n 0 v).trans (congrArg (toProjective n) (Subtype.ext ?_))
      funext i
      by_cases hi : i = 0
      · subst hi
        simp [pushSphere, push]
      · simp [pushSphere, push, hi]
  · refine (height_eq_one_iff n _).1 ((hpush t (vertex n)).trans ?_)
    rw [hv]
    ring
  · have h : 2 / 3 < height n p := hp
    refine h.trans_le (le_of_le_of_eq ?_ (hpush t p).symm)
    exact le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg t.2.1 (sub_nonneg.2 (hle p))) (cutoff_mem _).1)
  · have h : 2 / 3 < height n p := hp
    refine (height_eq_one_iff n _).1 ((hpush 1 p).trans ?_)
    rw [hc p h]
    simp

end Published3.MooreWedge

end
