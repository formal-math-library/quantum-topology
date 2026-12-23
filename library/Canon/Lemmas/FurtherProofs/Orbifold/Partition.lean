/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Geometry/Manifold/PartitionOfUnity.lean
  Copyright (c) 2021 Yury Kudryashov. Authors: Yury Kudryashov
-/
/-
Smooth functions on orbifolds: bump functions and partitions of unity.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Space
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Partitions of unity on orbifolds

A smooth function with small support on the manifold over an orbifold gives a smooth function on the
orbifold: its sum over the moves.  So there are bump functions and partitions of unity, as on a
manifold.

## Main results

* `FurtherProofs.Orbifold.exists_isSmoothFunction_zero_one_nhds`: smooth functions separate closed
  sets.
* `FurtherProofs.Orbifold.exists_smoothPartition`: partitions of unity.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

namespace OrbifoldSpace

/-- Points over the same point have neighbourhoods which correspond. -/
theorem exists_between {y z : Cover I X} (h : proj y = proj z) :
    ∃ g : OpenPartialHomeomorph (Cover I X) (Cover I X), y ∈ g.source ∧ g y = z ∧
      ContMDiffOn I I ∞ g g.source ∧ ∀ u ∈ g.source, proj (g u) = proj u := by
  have hy := (move (base y)).map_source (lift_mem_source y)
  have h1 := (move (base y)).left_inv (lift_mem_source y)
  rw [move_base] at hy h1
  refine ⟨(move (base y)).symm.trans (move (base z)), ?_, ?_, ?_, fun u hu => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨hy, ?_⟩
    rw [mem_preimage, h1, h]
    exact lift_mem_source z
  · rw [OpenPartialHomeomorph.trans_apply, h1, h, move_base]
  · rw [OpenPartialHomeomorph.trans_source]
    exact (contMDiffOn_move (base z)).comp
      ((contMDiffOn_move_symm (base y)).mono inter_subset_left) fun u hu => hu.2
  · rw [OpenPartialHomeomorph.trans_source] at hu
    rw [OpenPartialHomeomorph.trans_apply, proj_move _ hu.2]
    conv_rhs => rw [← (move (base y)).right_inv hu.1]
    exact (proj_move _ ((move (base y)).map_target hu.1)).symm

variable (I X) in
theorem isOpenQuotientMap_proj : IsOpenQuotientMap (proj : Cover I X → X) :=
  ⟨fun x => ⟨lift x, proj_lift x⟩, continuous_proj, isOpenMap_proj⟩

theorem locallyCompactSpace_quotient (I : ModelWithCorners ℝ E H) (X : Type*) [TopologicalSpace X]
    [OrbifoldSpace I X] : LocallyCompactSpace X :=
  have : LocallyCompactSpace (Cover I X) := Manifold.locallyCompact_of_finiteDimensional I
  (isOpenQuotientMap_proj I X).locallyCompactSpace

theorem sigmaCompactSpace_quotient (I : ModelWithCorners ℝ E H) (X : Type*) [TopologicalSpace X]
    [OrbifoldSpace I X] : SigmaCompactSpace X := ⟨by
  rw [← (isOpenQuotientMap_proj I X).surjective.range_eq]
  exact isSigmaCompact_range continuous_proj⟩

end OrbifoldSpace

open OrbifoldSpace

theorem IsSmoothFunction.continuous {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : X → V}
    (hf : IsSmoothFunction I f) : Continuous f :=
  (isOpenQuotientMap_proj I X).isQuotientMap.continuous_iff.2 (ContMDiff.continuous hf)

variable [I.Boundaryless]

/-- A function with small support on the manifold has a sum over the fibres, which is smooth. -/
private theorem exists_sum [T2Space X] (y : Cover I X) : ∃ W, IsOpen W ∧ y ∈ W ∧
    ∀ ψ : Cover I X → ℝ, ContMDiff I 𝓘(ℝ) ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ W → 0 ≤ ψ →
      ∃ f : X → ℝ, IsSmoothFunction I f ∧ 0 ≤ f ∧ (∀ u, ψ u ≤ f (proj u)) ∧
        support f ⊆ proj '' support ψ := by
  obtain ⟨W, hW, hyW, s, h1, h2, h3⟩ := exists_orbit y
  refine ⟨W, hW, hyW, fun ψ hψ hc hs h0 => ?_⟩
  have hcont (m) (hm : m ∈ s) : ContinuousOn (move m) W := (move m).continuousOn.mono (h1 m hm).1
  set Ψ : Cover I X → ℝ := fun u => ∑ m ∈ s, ψ (move m u) with hΨ
  have hsm : ContMDiffOn I 𝓘(ℝ) ∞ Ψ W := contMDiffOn_finsetSum fun m hm =>
    hψ.comp_contMDiffOn ((contMDiffOn_move m).mono (h1 m hm).1)
  -- over regular points it is the sum over the fibre
  have hfib {u : Cover I X} (hu : u ∈ W ∩ regular) :
      Ψ u = ∑ᶠ v ∈ W ∩ proj ⁻¹' {proj u}, ψ v := by
    have h4 : W ∩ proj ⁻¹' {proj u} = ((fun m => move m u) '' s : Set (Cover I X)) := by
      refine (h2 u hu.1).antisymm ?_
      rintro _ ⟨m, hm, rfl⟩
      exact ⟨(h1 m hm).2 hu.1, proj_move m ((h1 m hm).1 hu.1)⟩
    rw [h4, finsum_mem_image (h3 u hu), finsum_mem_coe_finset]
  have hΨ2 {u v : Cover I X} (hu : u ∈ W) (hv : v ∈ W) (h : proj u = proj v) : Ψ u = Ψ v := by
    obtain ⟨m, hm, hmu⟩ := h2 u hu ⟨hv, h.symm⟩
    have h5 : EqOn Ψ (Ψ ∘ move m) (W ∩ regular) := fun w hw => by
      have hw' : move m w ∈ W ∩ regular :=
        ⟨(h1 m hm).2 hw.1, (move_mem_regular_iff m ((h1 m hm).1 hw.1)).2 hw.2⟩
      rw [comp_apply, hfib hw, hfib hw', proj_move m ((h1 m hm).1 hw.1)]
    have h6 : EqOn Ψ (Ψ ∘ move m) W := h5.of_subset_closure hsm.continuousOn
      (hsm.continuousOn.comp (hcont m hm) (h1 m hm).2) inter_subset_left
      (dense_regular.open_subset_closure_inter hW)
    rw [h6 hu, comp_apply]
    exact congrArg Ψ hmu
  classical
  set f : X → ℝ := fun x => if h : ∃ u ∈ W, proj u = x then Ψ h.choose else 0 with hf
  have hfW {u : Cover I X} (hu : u ∈ W) : f (proj u) = Ψ u := by
    have h : ∃ v ∈ W, proj v = proj u := ⟨u, hu, rfl⟩
    exact (dif_pos h).trans (hΨ2 h.choose_spec.1 hu h.choose_spec.2)
  have h0f : 0 ≤ f := fun x => by
    rw [hf]
    dsimp only
    split_ifs
    exacts [Finset.sum_nonneg fun m _ => h0 _, le_rfl]
  have hsupp : support f ⊆ proj '' support ψ := fun x hx => by
    have h : ∃ u ∈ W, proj u = x := by
      by_contra h
      exact hx (dif_neg h)
    obtain ⟨u, hu, rfl⟩ := h
    rw [mem_support, hfW hu] at hx
    obtain ⟨m, hm, hm'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    exact ⟨move m u, hm', proj_move m ((h1 m hm).1 hu)⟩
  refine ⟨f, fun z => ?_, h0f, fun u => ?_, hsupp⟩
  · by_cases hz : ∃ u ∈ W, proj u = proj z
    · obtain ⟨u, hu, huz⟩ := hz
      obtain ⟨g, hg, hgz, hgs, hgp⟩ := exists_between huz.symm
      have h7 : f ∘ proj =ᶠ[𝓝 z] Ψ ∘ g := by
        have h8 : ∀ᶠ w in 𝓝 z, g w ∈ W :=
          (g.continuousAt hg).eventually_mem (hW.mem_nhds (hgz ▸ hu))
        filter_upwards [h8, g.open_source.mem_nhds hg] with w hw hw'
        rw [comp_apply, comp_apply, ← hfW hw, hgp w hw']
      refine ContMDiffAt.congr_of_eventuallyEq ?_ h7
      exact ContMDiffAt.comp z (hsm.contMDiffAt (hW.mem_nhds (hgz ▸ hu)))
        (hgs.contMDiffAt (g.open_source.mem_nhds hg))
    · have h9 : IsClosed (proj '' tsupport ψ) := (hc.isCompact.image continuous_proj).isClosed
      have h10 : proj z ∉ proj '' tsupport ψ := by
        rintro ⟨u, hu, huz⟩
        exact hz ⟨u, hs hu, huz⟩
      refine ContMDiffAt.congr_of_eventuallyEq (contMDiffAt_const (c := 0)) ?_
      filter_upwards [continuous_proj.continuousAt.eventually_mem (h9.isOpen_compl.mem_nhds h10)]
        with w hw
      exact notMem_support.1 fun h => hw (image_mono (subset_tsupport ψ) (hsupp h))
  · by_cases hu : u ∈ W
    · obtain ⟨m, hm, hmu⟩ := h2 u hu ⟨hu, rfl⟩
      rw [hfW hu]
      calc ψ u = ψ (move m u) := (congrArg ψ hmu).symm
        _ ≤ Ψ u := Finset.single_le_sum (f := fun m => ψ (move m u)) (fun m _ => h0 _) hm
    · rw [notMem_support.1 fun h => hu (hs (subset_tsupport ψ h))]
      exact h0f _

variable [T2Space X]

private theorem exists_pos_at {x : X} {U : Set X} (hU : U ∈ 𝓝 x) : ∃ f : X → ℝ,
    IsSmoothFunction I f ∧ 0 ≤ f ∧ 0 < f x ∧ support f ⊆ U := by
  obtain ⟨W, hW, hxW, h⟩ := exists_sum (I := I) (lift x)
  have h1 : W ∩ proj ⁻¹' U ∈ 𝓝 (lift x) := by
    refine inter_mem (hW.mem_nhds hxW) (continuous_proj.continuousAt ?_)
    rwa [proj_lift]
  obtain ⟨ψ, -, hψ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) (lift x)).mem_iff.1 h1
  obtain ⟨f, hf, h0, hle, hs⟩ := h ψ ψ.contMDiff ψ.hasCompactSupport
    (hψ.trans inter_subset_left) fun _ => ψ.nonneg
  refine ⟨f, hf, h0, ?_, hs.trans ?_⟩
  · have h2 := hle (lift x)
    rw [ψ.eq_one, proj_lift] at h2
    exact zero_lt_one.trans_le h2
  · rintro _ ⟨u, hu, rfl⟩
    exact (hψ (subset_tsupport _ hu)).2

private theorem exists_pos_on {s U : Set X} (hs : IsClosed s) (hU : IsOpen U) (h : s ⊆ U) :
    ∃ f : X → ℝ, IsSmoothFunction I f ∧ 0 ≤ f ∧ (∀ x ∈ s, 0 < f x) ∧ support f ⊆ U := by
  have : LocallyCompactSpace X := locallyCompactSpace_quotient I X
  have : SigmaCompactSpace X := sigmaCompactSpace_quotient I X
  have hB (x : X) (hx : x ∈ s) : (𝓝 x).HasBasis (fun f : X → ℝ =>
      IsSmoothFunction I f ∧ 0 ≤ f ∧ 0 < f x ∧ support f ⊆ U) support := by
    refine ⟨fun V => ⟨fun hV => ?_, fun ⟨f, hf, hfV⟩ => mem_of_superset ?_ hfV⟩⟩
    · obtain ⟨f, h1, h2, h3, h4⟩ := exists_pos_at (I := I) (inter_mem hV (hU.mem_nhds (h hx)))
      exact ⟨f, ⟨h1, h2, h3, h4.trans inter_subset_right⟩, h4.trans inter_subset_left⟩
    · exact hf.1.continuous.isOpen_support.mem_nhds hf.2.2.1.ne'
  obtain ⟨ι, c, f, hf, hcov, hfin⟩ :=
    refinement_of_locallyCompact_sigmaCompact_of_nhds_basis_set hs hB
  have hnn (i x) : 0 ≤ f i x := (hf i).2.2.1 x
  refine ⟨fun x => ∑ᶠ i, f i x, ?_, fun x => finsum_nonneg fun i => hnn i x, fun x hx => ?_,
    fun x hx => ?_⟩
  · exact contMDiff_finsum (fun i => (hf i).2.1) (hfin.preimage_continuous continuous_proj)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hx)
    exact ((hnn i x).lt_of_ne' hi).trans_le
      (single_le_finsum i (hfin.point_finite x) fun j => hnn j x)
  · by_contra h1
    exact hx (finsum_eq_zero_of_forall_eq_zero fun i =>
      notMem_support.1 fun h2 => h1 ((hf i).2.2.2.2 h2))

variable (I) in
/-- **Smooth functions separate closed sets.** -/
theorem exists_isSmoothFunction_zero_one_nhds {s t : Set X} (hs : IsClosed s) (ht : IsClosed t)
    (hd : Disjoint s t) : ∃ f : X → ℝ, IsSmoothFunction I f ∧ (∀ᶠ x in 𝓝ˢ s, f x = 0) ∧
      (∀ᶠ x in 𝓝ˢ t, f x = 1) ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1 := by
  have : LocallyCompactSpace X := locallyCompactSpace_quotient I X
  have : SigmaCompactSpace X := sigmaCompactSpace_quotient I X
  obtain ⟨U, hU, htU, hUs⟩ := normal_exists_closure_subset ht hs.isOpen_compl
    (subset_compl_iff_disjoint_left.2 hd)
  obtain ⟨V, hV, htV, hVU⟩ := normal_exists_closure_subset ht hU htU
  obtain ⟨W, hW, htW, hWV⟩ := normal_exists_closure_subset ht hV htV
  obtain ⟨p, hp, hp0, hp1, hpU⟩ := exists_pos_on (I := I) isClosed_closure hU hVU
  obtain ⟨q, hq, hq0, hq1, hqW⟩ := exists_pos_on (I := I) hV.isClosed_compl
    isClosed_closure.isOpen_compl (compl_subset_compl.2 hWV)
  have h1 (x) : 0 < p x + q x := by
    by_cases hx : x ∈ V
    exacts [add_pos_of_pos_of_nonneg (hp1 x (subset_closure hx)) (hq0 x),
      add_pos_of_nonneg_of_pos (hp0 x) (hq1 x hx)]
  refine ⟨fun x => p x / (p x + q x), ContMDiff.div₀ hp (ContMDiff.add hp hq) fun x => (h1 _).ne',
    ?_, ?_, fun x => ⟨div_nonneg (hp0 x) (h1 x).le, div_le_one_of_le₀
      (le_add_of_nonneg_right (hq0 x)) (h1 x).le⟩⟩
  · filter_upwards [isClosed_closure.isOpen_compl.mem_nhdsSet.2 (subset_compl_comm.1 hUs)]
      with x hx
    rw [notMem_support.1 fun h => hx (subset_closure (hpU h)), zero_div]
  · filter_upwards [hW.mem_nhdsSet.2 htW] with x hx
    rw [notMem_support.1 fun h => hqW h (subset_closure hx), add_zero, div_self]
    exact (hp1 x (subset_closure (hWV (subset_closure hx)))).ne'

variable (I) in
/-- **Bump functions.** -/
theorem exists_isSmoothFunction_one_nhds {s t : Set X} (hs : IsClosed s) (hd : s ⊆ interior t) :
    ∃ f : X → ℝ, IsSmoothFunction I f ∧ (∀ᶠ x in 𝓝ˢ s, f x = 1) ∧ (∀ x ∉ t, f x = 0) ∧
      ∀ x, f x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨f, hf, h0, h1, h⟩ := exists_isSmoothFunction_zero_one_nhds I
    isOpen_interior.isClosed_compl hs (disjoint_compl_left_iff_subset.2 hd)
  exact ⟨f, hf, h1, fun x hx => h0.self_of_nhdsSet x fun h => hx (interior_subset h), h⟩

variable (I) in
/-- **Partitions of unity.** -/
theorem exists_smoothPartition {ι : Type*} {s : Set X} (hs : IsClosed s) (U : ι → Set X)
    (ho : ∀ i, IsOpen (U i)) (hU : s ⊆ ⋃ i, U i) : ∃ ρ : PartitionOfUnity ι X s,
      (∀ i, IsSmoothFunction I (ρ i)) ∧ ρ.IsSubordinate U := by
  have : LocallyCompactSpace X := locallyCompactSpace_quotient I X
  have : SigmaCompactSpace X := sigmaCompactSpace_quotient I X
  obtain ⟨f, hf, hfU⟩ := BumpCovering.exists_isSubordinate_of_prop (IsSmoothFunction I)
    (fun s t hs ht hd => by
      obtain ⟨f, hf, h0, h1, h⟩ := exists_isSmoothFunction_zero_one_nhds I hs ht hd
      exact ⟨⟨f, hf.continuous⟩, hf, h0.self_of_nhdsSet, h1.self_of_nhdsSet, h⟩) hs U ho hU
  refine ⟨f.toPartitionOfUnity, fun i => ?_, hfU.toPartitionOfUnity⟩
  refine ContMDiff.mul (hf i) (contMDiff_finprod_cond (fun j _ => contMDiff_const.sub (hf j)) ?_)
  simp only [mulSupport_one_sub]
  exact f.locallyFinite.preimage_continuous continuous_proj

end FurtherProofs.Orbifold
