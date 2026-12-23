/-
Perturbations on unions of cylinders which vanish on a slab.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.Fields
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.HasNecks

/-!
# Slabs without perturbations

The cylinders are the necks on which the perturbations of their slices act.  If these vanish for a
short time, there is room for self-dual forms on each of the cylinders.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.IsOn.hasNecks`: the necks.
* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.IsOn.exists_isCompact_disjoint`: a
  slab without perturbations.
-/

open scoped Manifold ContDiff
open Set Manifold Function

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.IsOn

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {ι : Type}
  {N : ι → SliceDatum} {W : S.Cobordism N N} {c : ∀ i, OpenPartialHomeomorph (ℝ × (N i).Slice) M}
  {h : W.IsCylinder c} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : S.Family Λ}
  (hP : h.IsOn P)
include hP

/-- **The cylinders are the necks** of the families. -/
theorem hasNecks : P.HasNecks W where
  toIsCylindrical := hP.isCylindrical
  exists_isNeckSystem l := ⟨ι, _, _, _, hP.isNeckSystem l⟩

/-- **A slab without perturbations** on each of the cylinders. -/
theorem exists_isCompact_disjoint [Finite ι] {a b : ℝ} (hab : a < b)
    (hw : ∀ m, ∀ t ∈ Ioo a b, (P.neckTerm m).weight t = 0) :
    ∃ K, IsCompact K ∧ K ⊆ ⋃ i, c i '' Ioo a b ×ˢ univ ∧
      (∀ m, Disjoint K (P.neckTerm m).support) ∧
        ∀ U : Set M, IsClopen U → U.Nonempty → (U ∩ interior K).Nonempty := by
  obtain ⟨a', ha, hab'⟩ := exists_between hab
  obtain ⟨b', hab', hb⟩ := exists_between hab'
  have h1 (i : ι) : c i '' Icc a' b' ×ˢ univ ⊆ ⋃ i, c i '' Icc a' b' ×ˢ univ :=
    subset_iUnion (fun i => c i '' Icc a' b' ×ˢ univ) i
  refine ⟨⋃ i, c i '' Icc a' b' ×ˢ univ, isCompact_iUnion fun i => ?_, iUnion_mono fun i =>
    image_mono (prod_mono_left (Icc_subset_Ioo ha hb)), fun m => ?_, fun U hU ⟨x, hx⟩ => ?_⟩
  · exact (isCompact_Icc.prod isCompact_univ).image_of_continuousOn
      ((c i).continuousOn.mono fun p _ => h.mem_source i p)
  · obtain ⟨j, hj⟩ := hP.exists_isPerturbation m
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨i, ⟨t, y⟩, ⟨ht, -⟩, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨h2, h3⟩ := hj.mem_support_iff.1 hx'
    obtain rfl := h.disjoint.eq
      (not_disjoint_iff.2 ⟨_, (c i).map_source (h.mem_source i (t, y)), h2⟩)
    rw [show (h.neck i).map.symm (c i (t, y)) = (t, y) from (c i).left_inv (h.mem_source i _)] at h3
    refine notMem_tsupport_iff_eventuallyEq.2 ?_ h3
    filter_upwards [isOpen_Ioo.mem_nhds (Icc_subset_Ioo ha hb ht)] using hw m
  · obtain ⟨i, ⟨t, y⟩, rfl⟩ := h.exists_eq x
    obtain ⟨s, hs⟩ := exists_between hab'
    refine ⟨c i (s, y), ?_, interior_mono (h1 i) ?_⟩
    · have h2 : IsPreconnected (c i '' univ) :=
        isPreconnected_univ.image _ ((c i).continuousOn.mono fun p _ => h.mem_source i p)
      exact h2.subset_isClopen hU ⟨_, ⟨(t, y), mem_univ _, rfl⟩, hx⟩ ⟨(s, y), mem_univ _, rfl⟩
    · refine interior_maximal (image_mono (prod_mono_left Ioo_subset_Icc_self)) ?_
        ⟨(s, y), ⟨hs, mem_univ _⟩, rfl⟩
      exact (c i).isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_univ)
        fun p _ => h.mem_source i p

end FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.IsOn
