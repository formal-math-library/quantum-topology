/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Gauge.FlatHolonomy.HalfSpaceLift
import Canon.Lemmas.Manifold.InteriorInfinite
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Flat connections over manifolds with boundary have horizontal sections

Near an interior or boundary point a chart turns the horizontal lifts over a vector space or a
half-space into a horizontal section; at the boundary its velocities are killed by continuity.

## Main definition

* `ModelWithCorners.NoCorners`: the models of manifolds with or without boundary.

## Main results

* `PrincipalBundle.isHorizontalSection_of_dense`: it suffices to know the velocities over a dense
  set.
* `PrincipalBundle.exists_isHorizontalSection`: a horizontal section through every point.
-/

open Bundle MulOpposite Set Filter Topology
open scoped Manifold ContDiff

universe u

noncomputable section

/-- The range of the model is a half-space or the whole vector space: the manifolds with this model
have no corners. -/
class ModelWithCorners.NoCorners {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) : Prop where
  /-- The range is a half-space, or the whole space if `ℓ = 0`. -/
  exists_range_eq : ∃ ℓ : E →L[ℝ] ℝ, range I = {y | 0 ≤ ℓ y}

instance {n : ℕ} [NeZero n] : (𝓡∂ n).NoCorners :=
  ⟨EuclideanSpace.proj (0 : Fin n), range_modelWithCornersEuclideanHalfSpace n⟩

instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless] : I.NoCorners :=
  ⟨0, by simp [I.range_eq_univ]⟩

namespace PrincipalBundle

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M] {P : PrincipalBundle.{u} G M} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth IM I I'} {Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G}

/-- A smooth section whose velocities over a dense set the connection kills is horizontal. -/
theorem isHorizontalSection_of_dense (hΘ : P.IsConnection I I' hP Θ) {U D : Set M} {s : M → P.E}
    (hU : IsOpen U) (hs : ContMDiffOn IM I' ∞ s U) (hp : ∀ y ∈ U, P.proj (s y) = y)
    (hD : Dense D) (h : ∀ y ∈ U ∩ D, ∀ v, Θ (s y) (mfderiv IM I' s y v) = 0) :
    IsHorizontalSection IM I' Θ U s := by
  refine ⟨hU, hs, hp, fun y hy v => ?_⟩
  have h1 : ContMDiffOn IM.tangent 𝓘(ℝ, E) ∞ (fun z : TangentBundle IM M =>
      @id E (Θ (s z.1) (mfderivWithin IM I' s U z.1 z.2))) (TotalSpace.proj ⁻¹' U) :=
    hΘ.contMDiff.comp_contMDiffOn (hs.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hU.uniqueMDiffOn)
  have hUo : IsOpen (TotalSpace.proj ⁻¹' U : Set (TangentBundle IM M)) :=
    hU.preimage (FiberBundle.continuous_proj EM (TangentSpace IM (M := M)))
  have hDd : Dense (TotalSpace.proj ⁻¹' D : Set (TangentBundle IM M)) :=
    hD.preimage (FiberBundle.isOpenMap_proj EM (TangentSpace IM (M := M)))
  have h2 : EqOn (fun z : TangentBundle IM M =>
      @id E (Θ (s z.1) (mfderivWithin IM I' s U z.1 z.2))) (fun _ => 0)
      (TotalSpace.proj ⁻¹' U) := by
    refine EqOn.of_subset_closure (s := TotalSpace.proj ⁻¹' U ∩ TotalSpace.proj ⁻¹' D)
      (fun z hz => ?_) h1.continuousOn continuousOn_const inter_subset_left
      (hDd.open_subset_closure_inter hUo)
    rw [mfderivWithin_of_isOpen hU hz.1]
    exact h _ hz _
  have h3 := h2 (show (⟨y, v⟩ : TangentBundle IM M) ∈ TotalSpace.proj ⁻¹' U from hy)
  dsimp only at h3
  rwa [mfderivWithin_of_isOpen hU hy] at h3

variable [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G]

/-- A smooth map from a half-space or a vector space to the total space becomes horizontal inside
after multiplication by a smooth map to the group. -/
theorem exists_horizontal_gauge_range {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N]
    [FiniteDimensional ℝ N] (hΘ : Θ ∈ P.flatConnections I I' hP) (ℓ : N →L[ℝ] ℝ) {σ : N → P.E}
    (hσ : ContMDiffOn 𝓘(ℝ, N) I' ∞ σ {u | 0 ≤ ℓ u}) :
    ∃ h : N → G, ContMDiffOn 𝓘(ℝ, N) I ∞ h {u | 0 ≤ ℓ u} ∧ ∀ u ∈ interior {u | 0 ≤ ℓ u}, ∀ w,
      Θ (op (h u) • σ u) (mfderiv 𝓘(ℝ, N) I' (fun u => op (h u) • σ u) u w) = 0 := by
  have : LieGroup I (minSmoothness ℝ 3) G := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact LieGroup.of_le (I := I) (n := ∞) (WithTop.coe_le_coe.2 le_top)
  by_cases hℓ : ℓ = 0
  · obtain ⟨g, hg, -, hgh⟩ := exists_horizontal_gauge (V := ℝ) (hP := hP) (Θ := fun _ => Θ)
      (fun _ => hΘ.1) (hΘ.1.contMDiff.comp contMDiff_snd) (fun _ => hΘ.2)
      (ψ := σ) (contMDiffOn_univ.1 (by simpa [hℓ] using hσ))
    exact ⟨fun u => g (0, u), (hg.comp (contDiff_const.prodMk contDiff_id).contMDiff).contMDiffOn,
      fun u _ w => hgh 0 u w⟩
  · obtain ⟨e, he⟩ := DFunLike.ne_iff.1 hℓ
    have he' : ℓ ((ℓ e)⁻¹ • e) = 1 := by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ he]
    obtain ⟨h, hh, hhor⟩ := exists_horizontal_gauge_halfSpace hΘ.1 hΘ.2 ℓ he' hσ
    refine ⟨h, hh.mono fun u (hu : 0 ≤ ℓ u) => neg_one_lt_zero.trans_le hu, fun u hu => hhor u ?_⟩
    have h2 : interior {y | 0 ≤ ℓ y} = ℓ ⁻¹' interior (Ici 0) :=
      ℓ.interior_preimage (fun r => ⟨r • (ℓ e)⁻¹ • e, by rw [map_smul, he', smul_eq_mul, mul_one]⟩)
        (Ici 0)
    rw [h2, interior_Ici] at hu
    exact hu

/-- **Horizontal sections.**  A flat connection over a manifold with or without boundary has a
horizontal section through every point of the total space. -/
theorem exists_isHorizontalSection {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N]
    [FiniteDimensional ℝ N] {J : ModelWithCorners ℝ N HM} [J.NoCorners] [IsManifold J ∞ M]
    {hP : P.IsSmooth J I I'} (hΘ : Θ ∈ P.flatConnections I I' hP) (q₀ : P.E) :
    ∃ U s, IsHorizontalSection J I' Θ U s ∧ P.proj q₀ ∈ U ∧ IsPreconnected U ∧
      s (P.proj q₀) = q₀ := by
  obtain ⟨ℓ, hJ⟩ := ModelWithCorners.NoCorners.exists_range_eq (I := J)
  set x₀ := P.proj q₀ with hx₀
  obtain ⟨t, hxt, -, -, htsymm⟩ := hP.exists_trivialization x₀
  set φ := extChartAt J x₀ with hφ
  set c := φ x₀ with hc
  have hcr : 0 ≤ ℓ c := by
    have : c ∈ range J := mem_range_self _
    rwa [hJ] at this
  have hA : φ.target ∩ φ.symm ⁻¹' t.baseSet ∈ 𝓝[range J] c :=
    inter_mem (extChartAt_target_mem_nhdsWithin x₀)
      (mem_nhdsWithin_of_mem_nhds ((continuousAt_extChartAt_symm x₀).preimage_mem_nhds
        (by rw [extChartAt_to_inv]; exact t.open_baseSet.mem_nhds hxt)))
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhdsWithin_iff.1 hA
  let b : ContDiffBump c := ⟨R / 2, 3 * R / 4, half_pos hR, by linarith⟩
  set k : N → N := fun u => c + b u • (u - c) with hk
  have hks : ContDiff ℝ ∞ k :=
    contDiff_const.add (b.contDiff.smul (contDiff_id.sub contDiff_const))
  have hkA : ∀ u ∈ {y | 0 ≤ ℓ y}, k u ∈ φ.target ∩ φ.symm ⁻¹' t.baseSet := by
    intro u (hu : 0 ≤ ℓ u)
    refine hball ⟨?_, ?_⟩
    · rw [Metric.mem_ball, hk, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg b.nonneg]
      by_cases hu : ‖u - c‖ < R
      · exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans_lt hu
      · rw [b.zero_of_le_dist (by
          rw [dist_eq_norm]
          show 3 * R / 4 ≤ _
          linarith [not_lt.1 hu]), zero_mul]
        exact hR
    · rw [hJ]
      show 0 ≤ ℓ (c + b u • (u - c))
      have h1 : ℓ (c + b u • (u - c)) = (1 - b u) * ℓ c + b u * ℓ u := by
        simp only [map_add, map_smul, map_sub, smul_eq_mul]
        ring
      rw [h1]
      exact add_nonneg (mul_nonneg (sub_nonneg.2 b.le_one) hcr) (mul_nonneg b.nonneg hu)
  have hk1 : ∀ u ∈ Metric.ball c (R / 2), k u = u := fun u hu => by
    show c + b u • (u - c) = u
    rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hu), one_smul, add_sub_cancel]
  set σ : N → P.E := fun u => t.toOpenPartialHomeomorph.symm (φ.symm (k u), 1) with hσdef
  have hσ : ContMDiffOn 𝓘(ℝ, N) I' ∞ σ {y | 0 ≤ ℓ y} :=
    htsymm.comp (((contMDiffOn_extChartAt_symm x₀).comp hks.contMDiff.contMDiffOn
      fun u hu => (hkA u hu).1).prodMk contMDiffOn_const) fun u hu => t.mem_target.2 (hkA u hu).2
  obtain ⟨h, hh, hhor⟩ := exists_horizontal_gauge_range hΘ ℓ hσ
  set F : N → P.E := fun u => op (h u) • σ u with hF
  set U := φ.source ∩ φ ⁻¹' Metric.ball c (R / 2) with hU
  have hUo : IsOpen U := isOpen_extChartAt_preimage' x₀ Metric.isOpen_ball
  have hφm : ∀ y, φ y ∈ {y | 0 ≤ ℓ y} := fun y => by
    rw [← hJ]
    exact mem_range_self _
  have hxU : x₀ ∈ U := ⟨mem_extChartAt_source x₀, Metric.mem_ball_self (half_pos hR)⟩
  have hFs : ContMDiffOn 𝓘(ℝ, N) I' ∞ F {y | 0 ≤ ℓ y} := hP.contMDiff_smul.comp_contMDiffOn
    (hσ.prodMk hh)
  have hφs : ContMDiffOn J 𝓘(ℝ, N) ∞ φ U :=
    (contMDiffOn_extChartAt (I := J) (n := ∞) (x := x₀)).mono fun y hy => by
      rw [← extChartAt_source J]
      exact hy.1
  have hFp : ∀ y ∈ U, P.proj (F (φ y)) = y := fun y hy => by
    rw [P.proj_smul, t.proj_symm_apply' (hkA _ (hφm y)).2, hk1 _ hy.2, φ.left_inv hy.1]
  have hs : IsHorizontalSection J I' Θ U fun y => F (φ y) := by
    refine isHorizontalSection_of_dense hΘ.1 hUo (hFs.comp hφs fun y _ => hφm y) hFp
      (J.dense_interior (M := M)) fun y hy v => ?_
    have hint : φ y ∈ interior {u | 0 ≤ ℓ u} := hJ ▸ interior_mono
      (extChartAt_target_subset_range x₀) ((J.isInteriorPoint_iff_of_mem_atlas one_ne_zero
        (chart_mem_atlas HM x₀) (by rw [← extChartAt_source J]; exact hy.1.1)).1 hy.2)
    have e1 := mfderiv_comp_apply_of_eq (g := F) (f := φ) y
      ((hFs.contMDiffAt (mem_interior_iff_mem_nhds.1 hint)).mdifferentiableAt (by simp))
      ((hφs.contMDiffAt (hUo.mem_nhds hy.1)).mdifferentiableAt (by simp)) rfl v
    exact (congrArg (Θ (F (φ y))) e1).trans (hhor _ hint _)
  obtain ⟨d, hd⟩ := P.exists_smul_eq (p := F (φ x₀)) (q := q₀) (hFp x₀ hxU)
  refine ⟨U, fun y => op d • F (φ y), hs.smul hΘ.1 d, hxU, ?_, hd⟩
  have hsub : Metric.ball c (R / 2) ∩ range J ⊆ φ.target := fun z hz =>
    (hball ⟨Metric.ball_subset_ball (by linarith) hz.1, hz.2⟩).1
  have hUeq : U = φ.symm '' (Metric.ball c (R / 2) ∩ range J) := by
    rw [φ.symm_image_eq_source_inter_preimage hsub, preimage_inter,
      eq_univ_of_forall (s := φ ⁻¹' range J) fun y => mem_range_self _, inter_univ]
  rw [hUeq]
  exact ((convex_ball c (R / 2)).inter J.convex_range).isPreconnected.image _
    ((continuousOn_extChartAt_symm x₀).mono hsub)

end PrincipalBundle
