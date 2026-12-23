/-
The perturbations of the ends of a union of cylinders.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.Fields
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.Segment

/-!
# The perturbations of the ends of cylinders

On a union of cylinders the perturbations of the ends are those of the slices, with a weight which
vanishes between the ends.  So a family joins the equations with these perturbations linearly with
others whose weight is one far out.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.endWeight`: the weight.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.finsum_endTerm`: the perturbations
  of the ends.
* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.exists_segment_of_isOver`: the
  family.
-/

open scoped Manifold ContDiff
open Set Manifold
open Real (smoothTransition)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder

open InstantonKnot

/-- The weight of the perturbations of the ends on a cylinder.  The ends begin at the times `-r`
and `r`. -/
def endWeight (r t : ℝ) : ℝ := smoothTransition (-(t + r) - 1) + smoothTransition (t - r - 1)

section Weight

variable {r t : ℝ}

theorem contDiff_endWeight : ContDiff ℝ ∞ (endWeight r) :=
  (smoothTransition.contDiff.comp (by fun_prop)).add (smoothTransition.contDiff.comp (by fun_prop))

theorem endWeight_eq_zero (ht : |t| ≤ r + 1) : endWeight r t = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  rw [endWeight, smoothTransition.zero_of_nonpos (by linarith),
    smoothTransition.zero_of_nonpos (by linarith), add_zero]

variable (hr : 0 ≤ r)
include hr

theorem endWeight_eq_one (ht : r + 2 < |t|) : endWeight r t = 1 := by
  rcases lt_abs.1 ht with h1 | h1
  · rw [endWeight, smoothTransition.zero_of_nonpos (by linarith),
      smoothTransition.one_of_one_le (by linarith), zero_add]
  · rw [endWeight, smoothTransition.one_of_one_le (by linarith),
      smoothTransition.zero_of_nonpos (by linarith), add_zero]

theorem endWeight_mem_Icc : endWeight r t ∈ Icc 0 1 := by
  refine ⟨add_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _), ?_⟩
  rcases le_total t 0 with ht | ht
  · rw [endWeight, smoothTransition.zero_of_nonpos (x := t - r - 1) (by linarith), add_zero]
    exact smoothTransition.le_one _
  · rw [endWeight, smoothTransition.zero_of_nonpos (x := -(t + r) - 1) (by linarith), zero_add]
    exact smoothTransition.le_one _

end Weight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {ι : Type}
  {N : ι → SliceDatum} {W : S.Cobordism N N} {c : ∀ i, OpenPartialHomeomorph (ℝ × (N i).Slice) M}
  (h : W.IsCylinder c)

/-- The perturbation on a part of a cylinder, with another origin of the time. -/
private theorem term_eq_term (i : ι) {e : OpenPartialHomeomorph (ℝ × (N i).Slice) M} {J : Set ℝ}
    (hs : e.source = J ×ˢ univ) (hp : (N i).spinc.plus.IsIdentification S.plus e)
    (hm : (N i).spinc.minus.IsIdentification S.minus e) {s : ℝ}
    (he : ∀ t ∈ J, ∀ y, e (t, y) = c i (t + s, y)) {w w' : ℝ → ℝ}
    (hw : ∀ t ∈ J, w t = w' (t + s)) (hw' : ∀ t ∉ J, w' (t + s) = 0) (v : M → PairSpace) (x : M) :
    (⟨N i, J, e, hs, hp, hm⟩ : S.Neck).term w v x = (h.neck i).term w' v x := by
  by_cases hx : x ∈ e.target
  · obtain ⟨⟨t, y⟩, hty, rfl⟩ : ∃ p ∈ e.source, e p = x := ⟨_, e.map_target hx, e.right_inv hx⟩
    have ht : t ∈ J := (hs.le hty).1
    have h1 : (⟨N i, J, e, hs, hp, hm⟩ : S.Neck).slice v t = (h.neck i).slice v (t + s) :=
      (Neck.time_slice_eq ⟨N i, J, e, hs, hp, hm⟩ (c := fun _ => (h.neck i).time v (t + s))
        (z := fun _ => (h.neck i).slice v (t + s)) fun y => (congrArg v (he t ht y)).trans
          ((h.neck i).toPath_time_slice v (t + s, y)).symm).2
    have h2 := (c i).map_source (h.mem_source i (t + s, y))
    rw [← he t ht y] at h2
    refine (if_pos hx).trans (.trans ?_ (if_pos h2).symm)
    have h3 : (h.neck i).map.symm (e (t, y)) = (t + s, y) :=
      (congrArg _ (he t ht y)).trans ((c i).left_inv (h.mem_source i _))
    rw [h3, show Neck.map ⟨N i, J, e, hs, hp, hm⟩ = e from rfl, e.left_inv hty, hw t ht]
    exact congrArg (fun x => w' (t + s) • (N i).pathEquiv (0, fun _ => (N i).perturbation x) (0, y))
      h1
  · refine (if_neg hx).trans ?_
    by_cases h2 : x ∈ (c i).target
    · refine .trans ?_ (if_pos h2).symm
      have h3 : ((c i).symm x).1 - s ∉ J := fun h3 => hx ?_
      · have h4 := hw' _ h3
        rw [sub_add_cancel] at h4
        rw [show w' ((h.neck i).map.symm x).1 = 0 from h4, zero_smul]
      · have h4 := he _ h3 ((c i).symm x).2
        rw [sub_add_cancel, Prod.mk.eta, (c i).right_inv h2] at h4
        exact h4 ▸ e.map_source (hs.ge ⟨h3, mem_univ _⟩)
    · exact (if_neg h2).symm

include h in
/-- The ends are disjoint, so the times on them are shifted outwards. -/
private theorem exists_nonneg_shift : ∃ r ≥ 0, ∀ i p,
    (p.1 < 0 → W.map (.inl i) p = c i (p.1 - r, p.2)) ∧
      (0 < p.1 → W.map (.inr i) p = c i (p.1 + r, p.2)) := by
  obtain ⟨r, hr⟩ := h.exists_shift
  refine (isEmpty_or_nonempty ι).elim (fun _ => ⟨0, le_rfl, isEmptyElim⟩) fun ⟨i⟩ => ⟨r, ?_, hr⟩
  by_contra! h0
  obtain ⟨y⟩ : Nonempty (N i).Slice := inferInstance
  have h1 := (hr i (r, y)).1 h0
  have h2 := (hr i (-r, y)).2 (neg_pos.2 h0)
  rw [sub_self] at h1
  rw [neg_add_cancel] at h2
  have h3 := (W.map (.inl i)).map_source ((W.mem_source_map (.inl i) (r, y)).2
    ((neg_pos.2 h0).trans_eq (neg_one_mul r).symm))
  have h4 := (W.map (.inr i)).map_source ((W.mem_source_map (.inr i) (-r, y)).2
    ((neg_pos.2 h0).trans_eq (one_mul _).symm))
  exact disjoint_left.1 (W.isEndSystem.disjoint Sum.inl_ne_inr) h3 (h1.trans h2.symm ▸ h4)

/-- **The perturbations of the ends** are those of the cylinders with a weight. -/
theorem finsum_endTerm [Fintype ι] {r : ℝ} (hr : ∀ i p,
    (p.1 < 0 → W.map (.inl i) p = c i (p.1 - r, p.2)) ∧
      (0 < p.1 → W.map (.inr i) p = c i (p.1 + r, p.2))) (v : M → PairSpace) (x : M) :
    ∑ᶠ k, (W.endTerm k).term (W.endTerm k).weight v x =
      ∑ i, (h.neck i).term (endWeight r) v x := by
  rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := h.term_sub i (endWeight r) (fun t => smoothTransition (t - r - 1)) v x
  simp only [endWeight, add_sub_cancel_right] at h1
  refine (congrArg₂ (· + ·) ?_ ?_).trans (eq_sub_iff_add_eq.1 h1)
  · refine h.term_eq_term i _ _ _ (s := -r) (fun t ht y => ?_) (fun t _ => ?_) (fun t ht => ?_) _ _
    · exact ((hr i (t, y)).1 (neg_pos.1 (ht.trans_eq (neg_one_mul t)))).trans
        (by rw [sub_eq_add_neg])
    · exact congrArg smoothTransition (by simp)
    · have h1 : -1 * t ≤ 0 := not_lt.1 fun h1 => ht h1
      exact smoothTransition.zero_of_nonpos (by linarith)
  · refine h.term_eq_term i _ _ _ (s := r) (fun t ht y => ?_) (fun t _ => ?_) (fun t ht => ?_) _ _
    · exact (hr i (t, y)).2 (ht.trans_eq (one_mul t))
    · exact congrArg smoothTransition (by simp)
    · have h1 : 1 * t ≤ 0 := not_lt.1 fun h1 => ht h1
      exact smoothTransition.zero_of_nonpos (by linarith)

/-- **A segment of families** joins equations with the perturbations of the ends with others for the
metric of the cylinders, whose weight is one far out.  No perturbation acts at times of size at most
one at which this weight is zero. -/
theorem exists_segment_of_isOver [Fintype ι] [T2Space M] {P P' : S.Family Unit} (hP : P.IsOver W)
    (hP1 : P.metric () = 1) (hPn : ∀ m, ∃ k, P.neckTerm m = W.endTerm k) {w : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) {R : ℝ} (hw1 : ∀ t, R < |t| → w t = 1) (hP'1 : P'.metric () = 1)
    (hP' : ∀ v x, P'.term () v x = P'.form () x + ∑ i, (h.neck i).term w v x) :
    ∃ Q : S.Family ℝ, h.IsOn Q ∧ Q.AgreesAt 0 P () ∧ Q.AgreesAt 1 P' () ∧
      (∀ s v x, Q.term s v x = (1 - s) • P.term () v x + s • P'.term () v x) ∧
        ∀ m t, |t| ≤ 1 → w t = 0 → (Q.neckTerm m).weight t = 0 := by
  obtain ⟨r, hr0, hr⟩ := h.exists_nonneg_shift
  obtain ⟨Q, hQ, h3, h4⟩ := h.exists_segment (P := P) (P' := P') (R := max (r + 2) R)
    contDiff_endWeight hw (fun t ht => endWeight_eq_one hr0 ((le_max_left _ _).trans_lt ht))
    (fun t ht => hw1 t ((le_max_right _ _).trans_lt ht))
    (fun v x => (hP.term_eq (fun m hm => absurd (hPn m) (not_exists.2 hm)) v x).trans
      (by rw [h.finsum_endTerm hr])) hP'
  refine ⟨Q, hQ, ⟨(hQ.metric_eq_one 0).trans hP1.symm, funext₂ fun v x => ?_⟩,
    ⟨(hQ.metric_eq_one 1).trans hP'1.symm, funext₂ fun v x => ?_⟩, h3,
      fun m t ht => h4 m t (endWeight_eq_zero (by linarith))⟩
  · rw [h3, sub_zero, one_smul, zero_smul, add_zero]
  · rw [h3, sub_self, one_smul, zero_smul, zero_add]

end FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder
