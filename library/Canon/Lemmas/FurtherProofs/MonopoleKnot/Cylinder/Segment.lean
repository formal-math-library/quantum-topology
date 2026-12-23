/-
Segments between perturbations of a union of cylinders.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.Families
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.Families

/-!
# Segments between perturbations of cylinders

On a union of cylinders the perturbations of the slices may act with different weights.  If two
weights are one far out, a family joins the equations linearly.  It consists of perturbations of the
slices and of self-dual forms.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.exists_segment`: the family.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {ι : Type}
  {N : ι → SliceDatum} {W : S.Cobordism N N} {c : ∀ i, OpenPartialHomeomorph (ℝ × (N i).Slice) M}
  (h : W.IsCylinder c)

/-- The perturbation with the difference of two weights. -/
theorem term_sub (i : ι) (w w' : ℝ → ℝ) (v : M → PairSpace) (x : M) :
    (h.neck i).term (fun t => w t - w' t) v x = (h.neck i).term w v x - (h.neck i).term w' v x := by
  unfold Neck.term
  split_ifs
  · rw [sub_smul]
  · rw [sub_zero]

/-- The perturbations of the data with a weight, as a sum over the cylinders. -/
theorem family_term_eq_sum [Fintype ι] {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (l : Λ) (v : M → PairSpace) (x : M) :
    (h.family Λ hw).term l v x = ∑ i, (h.neck i).term w v x :=
  (zero_add _).trans (Finset.sum_congr rfl fun _ _ => one_smul ℝ _)

/-- **A segment of families** joins equations for the metric of the cylinders whose weights are one
far out.  No perturbation acts at times at which both weights are zero. -/
theorem exists_segment [Fintype ι] [T2Space M] {P P' : S.Family Unit} {w w' : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hw' : ContDiff ℝ ∞ w') {R : ℝ} (hR : ∀ t, R < |t| → w t = 1)
    (hR' : ∀ t, R < |t| → w' t = 1)
    (hP : ∀ v x, P.term () v x = P.form () x + ∑ i, (h.neck i).term w v x)
    (hP' : ∀ v x, P'.term () v x = P'.form () x + ∑ i, (h.neck i).term w' v x) :
    ∃ Q : S.Family ℝ, h.IsOn Q ∧
      (∀ s v x, Q.term s v x = (1 - s) • P.term () v x + s • P'.term () v x) ∧
        ∀ m t, w t = 0 → w' t = 0 → (Q.neckTerm m).weight t = 0 := by
  have hc (i : ι) : HasCompactSupport (h.term i (hw'.sub hw)).weight := by
    refine .intro (isCompact_Icc (a := -R) (b := R)) fun t ht => ?_
    have h1 := not_le.1 fun h1 => ht (abs_le.1 h1)
    exact sub_eq_zero.2 ((hR' t h1).trans (hR t h1).symm)
  have h1 := (h.isOn_family (Λ := ℝ) hw hR).addTerms hc (fun i => ⟨i, Neck.isPerturbation_refl _⟩)
    (fun _ => (h.family Unit hw).isForm_form ()) (b := fun _ s => s) fun _ => contDiff_id
  refine ⟨_, (h1.addForm (b := fun s => 1 - s) (by fun_prop) (P.isForm_form ())).addForm
    (b := fun s => s) contDiff_id (P'.isForm_form ()), fun s v x => ?_, ?_⟩
  · have h2 (i : ι) : (h.term i (hw'.sub hw)).term (h.term i (hw'.sub hw)).weight v x =
        (h.neck i).term w' v x - (h.neck i).term w v x := h.term_sub i w' w v x
    rw [Family.addForm_term, Family.addForm_term, Family.addTerms_term, hP, hP',
      family_term_eq_sum]
    simp only [h2, family_form, Pi.zero_apply, zero_add, ← Finset.smul_sum,
      Finset.sum_sub_distrib]
    module
  · rintro (i | i) t h2 h3
    · exact h2
    · exact (congrArg₂ (· - ·) h3 h2).trans (sub_zero 0)

end FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder
