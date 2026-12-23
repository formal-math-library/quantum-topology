/-
The link and the curve of a marking are slight.
-/
import Canon.AlgebraicTopology.InstantonFloer.Singular.Category
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Bifold
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Connected

/-!
# The link and the curve of a marking

Off the link a bifold of dimension three is a manifold, in which the curve of a marking has
codimension two.

## Main results

* `FurtherProofs.Orbifold.Official.isSlight_of_forall_exists`: sets of codimension two in a bifold
  and its singular points.
* `FurtherProofs.Orbifold.Official.isSlight_of_isLinkLocus`: the link and the curve have
  codimension two.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb
open FurtherProofs.Orbifold.OrbifoldSpace

noncomputable section

namespace FurtherProofs.Orbifold.Official

section Point

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [LindelofSpace M] [T2Space M] {S : Set M} {A : BifoldAtlas n I M S}

/-- The point of the bifold below a point of the manifold over it. -/
private def point (y : Over A) : M := A.chart y.index y.coord

private theorem mem_regular_iff_point {y : Over A} :
    y ∈ (regular : Set (Over A)) ↔ point y ∉ S := by
  rw [mem_regular_iff, point, A.chart_mem_iff _ _ y.coord_mem, not_not]

/-- At the regular points the manifold over a bifold is the manifold itself. -/
private theorem isLocalDiffeomorphAt_point [CompleteSpace E] [IsManifold I ∞ M] {y : Over A}
    (hy : y ∈ (regular : Set (Over A))) :
    IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) I ∞ (point (A := A)) y := by
  rw [mem_regular_iff] at hy
  have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) I ∞ (A.chart y.index) y.coord :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.eventually_of_mem
        (((A.isOpen_domain _).inter (GaugeAnalysis.isOpen_setOf_isFree _)).mem_nhds ⟨y.coord_mem, hy⟩)
          fun x hx => A.contMDiffAt_chart _ x hx.1 hx.2) (A.bijective_mfderiv _ _ y.coord_mem hy)
  have h3 : IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ (Over.coord (A := A)) y :=
    ⟨(Over.diffeomorph A y.index).symm, rfl, fun _ _ => rfl⟩
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (h3.comp I M h2) ?_
  filter_upwards [(Over.isOpen_index_eq y.index).mem_nhds rfl] with z hz
  rw [Function.comp_apply, ← hz, point]

/-- **Sets of codimension two** in a bifold, with the singular points.  Off the singular points this
is seen near each point. -/
theorem isSlight_of_forall_exists [CompleteSpace E] [IsManifold I ∞ M] (A : BifoldAtlas n I M S)
    (hn : 2 ≤ n) {C : Set M} (hC : IsClosed C)
    (h : ∀ m ∈ C \ S, ∃ W ∈ 𝓝 m, ∃ (O D : Set (Coord n)) (g : Coord n → M), IsOpen O ∧ D ⊆ O ∧
      ContMDiffOn 𝓘(ℝ, Coord n) I ∞ g O ∧ W ∩ C ⊆ g '' D ∧ dimH D + 2 ≤ n) :
    IsSlight 𝓘(ℝ, Coord n) (proj ⁻¹' ((S ∪ C)ᶜ : Set (Bifold A)) :
      Set (Cover 𝓘(ℝ, Coord n) (Bifold A)))ᶜ := by
  have h1 : (proj ⁻¹' ((S ∪ C)ᶜ : Set (Bifold A)) : Set (Over A))ᶜ =
      regularᶜ ∪ point ⁻¹' C := by
    ext y
    rw [mem_union, mem_compl_iff, mem_compl_iff, mem_regular_iff_point, not_not]
    exact not_not
  have h2 : (regularᶜ ∪ point ⁻¹' C : Set (Over A)) = regularᶜ ∪ (point ⁻¹' C ∩ regular) := by
    rw [union_inter_distrib_left, compl_union_self, inter_univ]
  have h3 := isSlight_compl_regular A hn
  have h4 : Continuous (point (A := A)) :=
    continuous_proj (I := 𝓘(ℝ, Coord n)) (X := Bifold A)
  refine ⟨?_, fun x => ?_⟩
  · rw [h1]
    exact h3.isClosed.union (hC.preimage h4)
  · rw [h1, h2, inter_union_distrib_left, image_union, dimH_union, ← max_add_add_right]
    refine max_le (h3.dimH_add_two_le x) (dimH_image_add_two_le (by simpa using hn)
      (fun y hy => ?_) x)
    obtain ⟨W, hW, O, D, g, hO, hD, hg, hWD, hd⟩ :=
      h (point y) ⟨hy.1, mem_regular_iff_point.1 hy.2⟩
    obtain ⟨Φ, hyΦ, hΦ⟩ := isLocalDiffeomorphAt_point hy.2
    refine ⟨Φ.source ∩ point ⁻¹' W, inter_mem (Φ.open_source.mem_nhds hyΦ)
      (h4.continuousAt.preimage_mem_nhds hW), O ∩ g ⁻¹' Φ.target, D ∩ g ⁻¹' Φ.target, Φ.symm ∘ g,
        hg.continuousOn.isOpen_inter_preimage hO Φ.open_target, inter_subset_inter_left _ hD,
          (Φ.symm.contMDiffOn.comp (hg.mono inter_subset_left) inter_subset_right).of_le (by simp),
            ?_, ?_⟩
    · rintro z ⟨⟨hzΦ, hzW⟩, hz, -⟩
      obtain ⟨e, he, h5⟩ := hWD ⟨hzW, hz⟩
      have h6 : g e = Φ z := h5.trans (hΦ hzΦ)
      refine ⟨e, ⟨he, ?_⟩, ?_⟩
      · rw [mem_preimage, h6]
        exact Φ.map_source hzΦ
      · rw [Function.comp_apply, h6]
        exact Φ.left_inv hzΦ
    · rw [finrank_euclideanSpace_fin]
      exact (add_le_add_left (dimH_mono inter_subset_left) 2).trans hd

end Point

/-- The coordinate axis has dimension one. -/
private theorem dimH_axis_le : dimH {z : Coord 3 | z 1 = 0 ∧ z 2 = 0} ≤ 1 := by
  have h : ContDiff ℝ 1 fun t : ℝ => EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 3) t :=
    contDiff_piLp' 2 fun i => by
      simp only [PiLp.single_apply]
      split_ifs
      exacts [contDiff_id, contDiff_const]
  have h1 : {z : Coord 3 | z 1 = 0 ∧ z 2 = 0} ⊆
      range fun t : ℝ => EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 3) t := fun z hz => by
    refine ⟨z 0, PiLp.ext fun i => ?_⟩
    fin_cases i
    · simp
    · simpa using hz.1.symm
    · simpa using hz.2.symm
  exact (dimH_mono h1).trans (h.dimH_range_le.trans (by simp))

/-- **The link and the curve of a marking** have codimension two. -/
theorem isSlight_of_isLinkLocus {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [LindelofSpace Y]
    {K C : Set Y} (A : BifoldAtlas 3 (𝓡 3) Y K) (hC : InstantonFloer.IsLinkLocus K C) :
    IsSlight (𝓡 3) (proj ⁻¹' ((K ∪ C)ᶜ : Set (Bifold A)) : Set (Cover (𝓡 3) (Bifold A)))ᶜ := by
  refine isSlight_of_forall_exists A (by norm_num) hC.1 fun m hm => ?_
  obtain ⟨φ, hφ, hmφ, hφC⟩ := hC.2.1 m hm
  refine ⟨φ.source, φ.open_source.mem_nhds hmφ, φ.target, φ.target ∩ {z | z 1 = 0 ∧ z 2 = 0},
    φ.symm, φ.open_target, inter_subset_left, contMDiffOn_symm_of_mem_maximalAtlas hφ,
      fun z hz => ⟨φ z, ⟨φ.map_source hz.1, (hφC _ hz.1).1 hz.2⟩, φ.left_inv hz.1⟩, ?_⟩
  refine (add_le_add_left ((dimH_mono inter_subset_right).trans dimH_axis_le) 2).trans ?_
  norm_num

end FurtherProofs.Orbifold.Official
