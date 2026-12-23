/-
The growth of perturbations of a slab on a union of cylinders.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.Energy
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.Fields
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.Segment

/-!
# Perturbations of a slab

On a union of cylinders we consider perturbations of the slices and self-dual forms which act only
for some time.  They have linear growth.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.exists_hasGrowth`: single
  perturbations.
* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.hasGrowth_family`: the difference
  of a weight from one.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {ι : Type}
  {N : ι → SliceDatum} {W : S.Cobordism N N} {c : ∀ i, OpenPartialHomeomorph (ℝ × (N i).Slice) M}
  (h : W.IsCylinder c) {s t : ℝ} {η : M → PairSpace} (hη : S.IsForm η)
include hη

/-- Self-dual forms with support in a slab have linear growth. -/
theorem exists_hasGrowth_of_isForm (hη' : tsupport η ⊆ ⋃ i, c i '' Icc s t ×ˢ univ) (i : ι) :
    ∃ B, (h.neck i).HasGrowth (fun _ => η) (Icc s t) B := by
  refine Neck.exists_hasGrowth_of_isForm rfl hη isCompact_Icc fun u hu y => ?_
  refine image_eq_zero_of_notMem_tsupport fun hu' => hu ?_
  obtain ⟨j, p, hp, hpu⟩ := mem_iUnion.1 (hη' hu')
  obtain rfl : i = j := h.disjoint.eq (not_disjoint_iff.2 ⟨_, (c i).map_source
    (h.mem_source i (u, y)), hpu ▸ (c j).map_source (h.mem_source j p)⟩)
  exact mem_of_eq_of_mem
    (congrArg Prod.fst ((c i).injOn (h.mem_source i p) (h.mem_source i (u, y)) hpu)).symm hp.1

variable [Fintype ι]

/-- **The perturbations of a slab** have linear growth. -/
theorem exists_hasGrowth (hη' : tsupport η ⊆ ⋃ i, c i '' Icc s t ×ˢ univ) {R : S.NeckTerm}
    (hR : tsupport R.weight ⊆ Icc s t) (hR' : ∃ i, (h.neck i).IsPerturbation R.toNeck) :
    ∃ B, 0 ≤ B ∧ ∀ i, (h.neck i).HasGrowth (fun v x => η x + R.term R.weight v x) (Icc s t) B := by
  have h1 (i : ι) : ∃ B, (h.neck i).HasGrowth (R.term R.weight) (Icc s t) B := by
    obtain ⟨j, q, hq, hj⟩ := hR'
    rw [show R.term R.weight = ((h.neck j).perturb hq).term R.weight from
      congrArg (fun N : S.Neck => N.term R.weight) hj]
    by_cases hij : i = j
    · subst hij
      obtain ⟨B, hB⟩ := hq.linear_bound
      obtain ⟨C, hC⟩ := (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        ((subset_tsupport _).trans hR)).exists_bound_of_continuous R.contDiff_weight.continuous
      exact ⟨C * B, Neck.hasGrowth_term rfl hq hB hC fun u hu =>
        image_eq_zero_of_notMem_tsupport fun hu' => hu (hR hu')⟩
    · exact ⟨0, Neck.hasGrowth_of_eq_zero fun v p => if_neg fun hp =>
        disjoint_left.1 (h.disjoint hij) ((c i).map_source (h.mem_source i p)) hp⟩
  choose B hB using h.exists_hasGrowth_of_isForm hη hη'
  choose B' hB' using h1
  refine ⟨∑ i, |B i + B' i|, by positivity, fun i => ((hB i).add (hB' i)).mono ?_⟩
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |B i + B' i|)
    (fun i _ => abs_nonneg _) (Finset.mem_univ i))

/-- **The perturbations with a weight** differ from those of the data by terms of linear growth. -/
theorem hasGrowth_family {i : ι} {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) {J : Set ℝ}
    (hw1 : ∀ t, |w t - 1| ≤ 1) (hJ : ∀ t ∉ J, w t = 1) {b : Unit → ℝ} (hb : ContDiff ℝ ∞ b)
    {A B : ℝ} (hA : (h.neck i).HasGrowth (fun _ => η) J A)
    (hB : ∀ x, IsSmoothField x → fieldNorm (N i).frame 0 ((N i).perturbation x) ≤
      B * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume (N i).frame) + 1)) :
    (h.neck i).HasGrowth (fun v x => ((h.family Unit hw).addForm hb hη).term () v x -
      (h.neck i).term 1 v x) J (B + |b ()| * A) := by
  have h1 : (h.neck i).HasGrowth ((h.neck i).term fun t => w t - (1 : ℝ → ℝ) t) J (1 * B) :=
    Neck.hasGrowth_term rfl (N i).isTame hB hw1 fun t ht => sub_eq_zero.2 (hJ t ht)
  rw [one_mul] at h1
  refine (h1.add (hA.const_smul (b ()))).congr fun v p => ?_
  have h2 := h.family_term hw () v ((c i).map_source (h.mem_source i p))
  have h3 := h.term_sub i w 1 v (c i p)
  refine (congrArg (· - (h.neck i).term 1 v (c i p)) ((Family.addForm_term _ _ _ _ _ _).trans
    (congrArg (· + b () • η (c i p)) h2))).trans ?_
  exact (add_sub_right_comm _ _ _).trans (congrArg (· + b () • η (c i p)) h3.symm)

end FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder
