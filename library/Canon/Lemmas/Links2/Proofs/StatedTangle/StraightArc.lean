/-
Straight arcs in the model triangle, and the generators of the bigon.
-/
import Canon.Lemmas.Links2.Proofs.PlanarSurface.Disc
import Canon.Lemmas.Links2.Proofs.StatedTangle.VerticalArc
import Canon.Lemmas.Skein.BigonTriangleTriangulation
import Canon.Lemmas.Skein.MullerEmbedding
import Canon.Lemmas.Skein.VerticalArcOrder
import Canon.Other.Proofs.Lemmas.Manifold.SmoothDisc.Curves
import Canon.Other.Proofs.Lemmas.Skein.StripModel.StraightArc
import Canon.Skein.BigonGenerator

/-!
# Straight arcs in the model triangle

The model triangle of the proofs is a disc without three points of its boundary. In coordinates it
is the strip `[0, 1] × ℝ` without the point `(1, 0)`, and a straight arc crosses it at a place
`y ≠ 0`. The official bigon, the whole strip, embeds in the triangle around each of the two corners
that are cut off in this way, and the straight arcs are the arcs `α^{νμ}` of the bigon.

## Main results

* `Published2.Links.StatedTangle.isMarkedEmbedding_corner`: the embedding of the bigon.
* `Published2.Links.StatedTangle.represents_straightArc`: straight arcs are generators of the bigon.
-/

noncomputable section

open Set Module Canon Canon.Skein Skein Skein.MarkedBridge
open Canon.Skein.StripModel (surface pointAt coordAt stripSet straightArc planeSwap)
open Canon.Skein.Bigon (stripPlane stripVelocity)
open scoped Manifold ContDiff

namespace Published2.Links.StatedTangle

variable {y : ℝ}

/-- The bigon around a corner of the model triangle, in the plane of the disc. -/
def cornerPicture (y : ℝ) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planeSwap (stripPlane q.1 (y * Real.exp (-(y * q.2))))

/-- This map is smooth. -/
theorem contDiff_cornerPicture : ContDiff ℝ ∞ (cornerPicture y) := by
  have hu : ContDiff ℝ ∞ fun q : ℝ × ℝ => y * Real.exp (-(y * q.2)) := by fun_prop
  have hs := Canon.Skein.Bigon.contDiff_stripScale.comp hu
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => 2 * q.1 - 1 := by fun_prop
  exact contDiff_iff_contDiffAt.2 fun q => Canon.contDiffAt_planePoint
    (hu.mul hs).contDiffAt (h1.mul hs).contDiffAt

/-- This map preserves orientation. -/
theorem preserves_cornerPicture (hy : y ≠ 0) :
    (Manifold3.realLine.prod Manifold3.realLine).Preserves (Manifold.Orientation.euclidean 2)
      (cornerPicture y) := by
  intro q
  set u := y * Real.exp (-(y * q.2)) with hu
  have hm : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 2) (cornerPicture y) q =
      fderiv ℝ (cornerPicture y) q := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact mfderiv_eq_fderiv
  have key (v : ℝ × ℝ) : fderiv ℝ (cornerPicture y) q v =
      planeSwap (stripVelocity q.1 u v.1 (-(y * u) * v.2)) := by
    have h1 : HasDerivAt (fun t : ℝ => q.1 + t * v.1) v.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add q.1
    have h2 : HasDerivAt (fun t : ℝ => q.2 + t * v.2) v.2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add q.2
    have h4 := Canon.Skein.Bigon.hasDerivAt_stripPlane h1 ((h2.const_mul y).neg.exp.const_mul y)
    have h5 := SmoothDisc.hasDerivAt_planePoint
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 h4)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 h4)
    refine ((((contDiff_cornerPicture (y := y)).differentiable (by simp) q).hasFDerivAt
      |>.comp_hasDerivAt_of_eq (0 : ℝ) (h1.prodMk h2) (by simp)).unique h5).trans ?_
    have e : y * (Real.exp (-(y * q.2)) * -(y * v.2)) = -(y * u) * v.2 := by
      rw [hu]
      ring
    simp only [Pi.neg_apply, zero_mul, add_zero, e]
    rfl
  have hs := Canon.Skein.Bigon.stripScale_pos u
  have hyu : 0 < y * u := by
    rw [hu, ← mul_assoc]
    exact mul_pos (mul_self_pos.2 hy) (Real.exp_pos _)
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 2) (by simp)
    finrank_euclideanSpace_fin (Basis.finTwoProd ℝ) (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (Manifold.prod_realLine_toFun _) (Basis.orientation_reindex _ _).symm ?_
  have hdet : 0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det fun i =>
      fderiv ℝ (cornerPicture y) q (Basis.finTwoProd ℝ i) := by
    rw [Basis.det_apply, Matrix.det_fin_two]
    simp [Basis.toMatrix_apply, key, planeSwap, stripVelocity]
    positivity
  exact hm ▸ hdet

/-- The bigon as a part of the model triangle: a point of the strip goes to the point at the same
level and at a place with the sign of `y`, which is the place `y` for the points `(x, 0)`. -/
def corner (y : ℝ) (p : Icc (0 : ℝ) 1 × ℝ) : (surface false).punctured :=
  (pointAt false (p.1, y * Real.exp (-(y * p.2)), 0)).1

/-- The coordinates of a point of the bigon in the triangle occur there. -/
theorem mem_stripSet_corner (hy : y ≠ 0) (p : Icc (0 : ℝ) 1 × ℝ) (h : ℝ) :
    ((p.1 : ℝ), y * Real.exp (-(y * p.2)), h) ∈ stripSet false :=
  ⟨p.1.2, fun _ => mul_ne_zero hy (Real.exp_ne_zero _), by simp⟩

/-- The coordinates of a point of the bigon in the triangle. -/
theorem coordAt_corner (hy : y ≠ 0) (p : Icc (0 : ℝ) 1 × ℝ) (h : ℝ) :
    coordAt false (corner y p, h) = ((p.1 : ℝ), y * Real.exp (-(y * p.2)), h) :=
  StripModel.coordAt_pointAt (mem_stripSet_corner hy p h)

/-- The embedding of the bigon is smooth. -/
theorem contMDiff_corner (hy : y ≠ 0) :
    ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (corner y) := by
  refine contMDiff_fst.comp ((StripModel.contMDiffOn_pointAt false).comp_contMDiff ?_
    fun p => mem_stripSet_corner hy p 0)
  have h2 : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      fun p : Icc (0 : ℝ) 1 × ℝ => (y * Real.exp (-(y * p.2)), (0 : ℝ)) :=
    (show ContDiff ℝ ∞ fun s : ℝ => (y * Real.exp (-(y * s)), (0 : ℝ)) by fun_prop).contMDiff.comp
      contMDiff_snd
  exact (contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk_space h2

/-- The bigon in the triangle as a subset of the plane. -/
theorem val_corner (hy : y ≠ 0) (p : Icc (0 : ℝ) 1 × ℝ) :
    SmoothDisc.val (corner y p).1 = cornerPicture y (p.1, p.2) :=
  (congrArg SmoothDisc.val (StripModel.pointAt_fst_val (mem_stripSet_corner hy p 0))).trans
    (StripModel.val_discSwap_stripPoint (mem_stripSet_corner hy p 0).1)

/-- The inclusion of an open part of the disc in the plane preserves orientation. -/
theorem preserves_val_opens (U : TopologicalSpace.Opens SmoothDisc) :
    (Manifold.Orientation.ofOther (SmoothDisc.orientation.restrict U)).Preserves
      (Manifold.Orientation.euclidean 2) (fun z => SmoothDisc.val z.1) ∧
      MDifferentiable (𝓡∂ 2) (𝓡 2) fun z : U => SmoothDisc.val z.1 := by
  have hv : MDifferentiable (𝓡∂ 2) (𝓡 2) SmoothDisc.val :=
    Canon.Skein.Bigon.contMDiff_discVal.mdifferentiable (by simp)
  have hs : MDifferentiable (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : U → SmoothDisc) :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp)
  refine ⟨fun z => ?_, hv.comp hs⟩
  exact Manifold.Orientation.PreservesAt.comp (PlanarSurface.preserves_val z.1)
    ((Manifold.Orientation.preserves_ofOther_iff _ _ _).2
      (SmoothDisc.orientation.isOrientationPreserving_restrict U) z) (hv _) (hs _)

/-- The embedding of the bigon preserves orientation. -/
theorem preserves_corner (hy : y ≠ 0) : Skein.Bigon.orientation.Preserves
    (Manifold.Orientation.ofOther (surface false).puncturedOrientation) (corner y) := by
  have hval : MDifferentiable (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) :=
    (contMDiff_subtypeVal_Icc (n := 1)).mdifferentiable one_ne_zero
  have h1 : Skein.Bigon.orientation.Preserves (Manifold3.realLine.prod Manifold3.realLine)
      (Prod.map (Subtype.val : Icc (0 : ℝ) 1 → ℝ) (id : ℝ → ℝ)) :=
    Manifold.Orientation.Preserves.prodMap Manifold.Orientation.preserves_subtypeVal_icc
      (fun t => Manifold.Orientation.preservesAt_id _ t) hval mdifferentiable_id
  have hU := preserves_val_opens (surface false).punctured
  refine Manifold.Orientation.preserves_of_comp_eq h1 hU.1
    (preserves_cornerPicture hy) (hval.prodMap mdifferentiable_id) hU.2 ?_
    ((contMDiff_corner hy).mdifferentiable (by simp)) fun p => val_corner hy p
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact contDiff_cornerPicture.contMDiff.mdifferentiable (by simp)

/-- The embedding of the bigon sends exactly the boundary points to boundary points. -/
theorem mem_boundary_corner_iff (hy : y ≠ 0) (p : Icc (0 : ℝ) 1 × ℝ) :
    corner y p ∈ (𝓡∂ 2).boundary (surface false).punctured ↔
      p ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := by
  refine (StripModel.isBoundaryPoint_iff (q := (corner y p, (0 : ℝ)))).trans ?_
  rw [coordAt_corner hy, mem_boundary_strip_iff]

/-- **The bigon embeds in the model triangle around a corner**: the embedding preserves orientation
and sends the two edges to different edges. -/
theorem isMarkedEmbedding_corner (hy : y ≠ 0) : IsMarkedEmbedding Skein.Bigon.orientation
    (Manifold.Orientation.ofOther (surface false).puncturedOrientation)
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
    ((𝓡∂ 2).boundary (surface false).punctured) (corner y) where
  contMDiff := contMDiff_corner hy
  injective p q h := by
    have e := congrArg (fun z => coordAt false (z, (0 : ℝ))) h
    simp only [coordAt_corner hy, Prod.mk.injEq, and_true] at e
    refine Prod.ext (Subtype.ext e.1) ?_
    simpa [hy] using e.2
  preserves := preserves_corner hy
  boundary p := (mem_boundary_corner_iff hy p).2
  mapsTo p := (mem_boundary_corner_iff hy p).2
  component p hp q hq h := by
    have hl : Continuous fun z : (surface false).punctured => (coordAt false (z, (0 : ℝ))).1 :=
      continuous_fst.comp ((StripModel.contMDiff_coordAt false).continuous.comp
        (continuous_id.prodMk continuous_const))
    have hmem {r : Icc (0 : ℝ) 1 × ℝ} (hr : r ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary _) :
        (r.1 : ℝ) ∈ (fun z => (coordAt false (z, (0 : ℝ))).1) '' connectedComponentIn
          ((𝓡∂ 2).boundary (surface false).punctured) (corner y r) :=
      ⟨_, mem_connectedComponentIn ((mem_boundary_corner_iff hy r).2 hr),
        congrArg Prod.fst (coordAt_corner hy r 0)⟩
    have hc := isPreconnected_connectedComponentIn (F := (𝓡∂ 2).boundary (surface false).punctured)
      (x := corner y p) |>.image _ hl.continuousOn
    have h2 : (fun z => (coordAt false (z, (0 : ℝ))).1) '' connectedComponentIn
        ((𝓡∂ 2).boundary (surface false).punctured) (corner y p) ⊆ {0, 1} := by
      rintro _ ⟨z, hz, rfl⟩
      have hz' := connectedComponentIn_subset _ _ hz
      exact StripModel.isBoundaryPoint_iff.1 hz'
    have hpq : p.1 = q.1 := by
      by_contra hne
      exact hc.infinite_of_nontrivial ⟨_, hmem hp, _, h ▸ hmem hq, fun e => hne (Subtype.ext e)⟩
        ((toFinite {0, 1}).subset h2)
    refine connectedComponentIn_eq ((isPreconnected_singleton.prod isPreconnected_univ
      |>.subset_connectedComponentIn (s := {p.1} ×ˢ univ) ⟨rfl, mem_univ _⟩ ?_)
        ⟨hpq.symm, mem_univ _⟩)
    rintro z ⟨hz, -⟩
    rw [mem_boundary_strip_iff] at hp ⊢
    rwa [show z.1 = p.1 from hz]

/-- Vertical bands across the bigon, whose height is a linear function. -/
theorem isTangleParam_path (a b : ℝ) : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) (fun i : Fin 0 => i.elim0)
    fun _ : Fin 1 => verticalBand (Skein.Bigon.path 0) (fun t => a + b * t) (1 / 4) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  exact isTangleParam_verticalArc _ (Skein.Bigon.contMDiffOn_path 0)
    (fun t ht => Skein.Bigon.mfderivWithin_path_ne_zero 0 ht) (by fun_prop) (by norm_num)
    (fun t ht t' ht' h => (Skein.Bigon.path_eq ht ht' h).2)
    (fun t ht => Skein.Bigon.path_mem_boundary_iff 0 ht)
    ((Skein.Bigon.path_mem_boundary_iff 0 h0).2 (.inl rfl))
    ((Skein.Bigon.path_mem_boundary_iff 0 h1).2 (.inr rfl)) fun h => absurd h
      (Skein.Bigon.connectedComponentIn_boundary_ne (Skein.Bigon.path_fst_coe 0 h0)
        (Skein.Bigon.path_fst_coe 0 h1))

/-- The arc `α^{νμ}` of the bigon as a band. -/
theorem alpha_tangle_eq (ν μ : ℤˣ) :
    Skein.Bigon.alpha.tangle ν μ = arcTangle (isTangleParam_path 0 0) ν μ := by
  have hI (q : Icc (0 : ℝ) 1 × ℝ) (h : q.2 = 0) : q = Skein.Bigon.path 0 q.1 :=
    Prod.ext (projIcc_val zero_le_one q.1).symm h
  refine Subtype.ext (Prod.ext ?_ (funext fun l => Set.ext fun q => ?_))
  · rw [arcTangle_bands, image_verticalBand_bandRect _ _ (by norm_num)]
    ext q
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨q.1.1, q.1.1.2, hI _ h1, by simpa using h2⟩
    · rintro ⟨t, -, h1, h2⟩
      exact ⟨congrArg Prod.snd h1, by simpa using h2⟩
  · rw [mem_arcTangle_ends]
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have hs' {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (t : ℝ) : |0 + 0 * t + 1 / 4 * s| ≤ 1 / 4 :=
      abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    constructor
    · rintro ⟨h2, h3, h⟩
      refine ⟨4 * q.2, ⟨by linarith [(abs_le.1 h3).1], by linarith [(abs_le.1 h3).2]⟩,
        h.imp (fun h => ⟨h.2, ?_⟩) fun h => ⟨h.2, ?_⟩⟩
      · exact Prod.ext ((hI _ h2).trans (by rw [h.1]; rfl)).symm (by simp [verticalBand_apply])
      · exact Prod.ext ((hI _ h2).trans (by rw [h.1]; rfl)).symm (by simp [verticalBand_apply])
    · rintro ⟨s, hs, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
      · exact ⟨rfl, hs' hs 0, .inl ⟨Skein.Bigon.path_fst_coe 0 h0, h⟩⟩
      · exact ⟨rfl, hs' hs 1, .inr ⟨Skein.Bigon.path_fst_coe 0 h1, h⟩⟩

/-- **Straight arcs are the generators of the bigon.** At every place `y ≠ 0` and for all states `ν`
and `μ`, the straight arc of the proofs with these states is up to isotopy the arc `α^{νμ}` of the
official bigon, embedded in the model triangle around a corner. -/
theorem represents_straightArc (hy : y ≠ 0) (ν μ : ℤˣ) : Represents (straightArc hy ν μ)
    ((Skein.Bigon.alpha.tangle ν μ).mapEmbedding (isMarkedEmbedding_corner hy)) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hiso : StatedTangle.IsotopicB (arcTangle (isTangleParam_path (1 / 3) (1 / 3)) ν μ)
      (Skein.Bigon.alpha.tangle ν μ) := by
    rw [alpha_tangle_eq]
    refine KRel.isotopicB_equivalence.eqvGen_iff.1 (Quot.eqvGen_exact
      (class_arcTangle_verticalBand_eq_of_order (isTangleParam_path (1 / 3) (1 / 3))
        (isTangleParam_path 0 0) (fun t ht t' ht' hne h => ?_) (fun h => ?_) ν μ))
    · exact absurd (Skein.Bigon.path_eq ht ht' h).2 hne
    · exact absurd h (Skein.Bigon.connectedComponentIn_boundary_ne (Skein.Bigon.path_fst_coe 0 h0)
        (Skein.Bigon.path_fst_coe 0 h1))
  have hp := (isMarkedEmbedding_corner hy).isTangleParam (isTangleParam_path (1 / 3) (1 / 3))
  refine ⟨_, _, .refl _, ⟨_, _, hp, StatedTangle.mapEmbedding_eq_of_eq _ rfl, fun i => i.elim0,
    fun j t ht => ?_⟩, hiso.mapEmbedding (isMarkedEmbedding_corner hy)⟩
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (Prod.map (corner y) id ∘
      verticalBand (Skein.Bigon.path 0) (fun t => 1 / 3 + 1 / 3 * t) (1 / 4)) (Icc 0 1 ×ˢ univ) :=
    (isMarkedEmbedding_corner hy).contMDiff_prodMap.comp_contMDiffOn
      (contMDiffOn_curve_height (D := Icc 0 1) (fun p hp => hp.1) (Skein.Bigon.contMDiffOn_path 0)
        (by fun_prop))
  refine follows_of_smul (k := 4) (by norm_num) ?_ ?_ (linearIndependent_pair_of_injective
    (v := (1, 0)) (w := (0, 1)) (hp.1.2.2.1 j (t, 0) ⟨ht, by norm_num⟩) (by simp))
  · refine Prod.ext ?_ ?_
    · show (pointAt false (t, y, 0)).1 =
        (pointAt false ((Skein.Bigon.path 0 t).1, y * Real.exp (-(y * 0)), 0)).1
      rw [Skein.Bigon.path_fst_coe 0 ht]
      simp
    · show 1 / 3 + t / 3 = 1 / 3 + 1 / 3 * t + 1 / 4 * 0
      ring
  · refine Eq.trans (StripModel.pointDeriv_vertical ⟨ht, fun _ => hy, by simp⟩ 1) ?_
    refine Eq.trans ?_ (congrArg (fun v : Vec3 => (4 : ℝ) • v)
      (bandAcross_of_vertical hsm ht fun _ => rfl).symm)
    simp [verticalBand_apply]

end Published2.Links.StatedTangle
