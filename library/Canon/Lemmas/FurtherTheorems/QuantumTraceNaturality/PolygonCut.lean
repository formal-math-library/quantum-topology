/-
An ideal polygon is cut along its middle line into a bigon and itself.
-/
import Canon.Lemmas.FurtherTheory.CornerGeneration.Gluing
import Canon.Lemmas.FurtherTheorems.QuantumTraceNaturality.StripGeneration
import Canon.Lemmas.Skein.NotchedStrip.Halves

/-!
# The cut of a polygon

A surface that is diffeomorphic to the strip `[0, 1] × ℝ` without a closed set of points of its
right edge has the coordinates of this strip.  Its middle line cuts it into the bigon and a copy of
itself, and so the straight arcs generate its stated `SLₙ` skein algebra.

## Main results

* `FurtherTheorems.QuantumTraceNaturality.isStrip_of_diffeomorph`: the coordinates.
* `FurtherTheorems.QuantumTraceNaturality.isStripCut_polygonCut`: the cut.
* `FurtherTheorems.QuantumTraceNaturality.adjoin_stripArcs_eq_top_of_diffeomorph`: the generators.
-/

open scoped Manifold ContDiff
open Set Surface

noncomputable section

namespace FurtherTheorems.QuantumTraceNaturality

open Skein Skein.NotchedStrip FurtherTheory.CornerGeneration

variable {N : TopologicalSpace.Closeds ℝ}

/-- The inverse of the coordinates of a surface that is diffeomorphic to a strip without points. -/
def notchedPoint {Q : Type*} (e : surface N → Q) (q : ℝ × ℝ) : Q :=
  e (toSurface N (projIcc 0 1 zero_le_one q.1, q.2))

/-- A surface that is diffeomorphic to a strip without points has the coordinates of the strip. -/
theorem isStrip_of_diffeomorph {Q : Type*} [TopologicalSpace Q]
    [ChartedSpace (EuclideanHalfSpace 2) Q] [IsManifold (𝓡∂ 2) ∞ Q]
    (e : surface N ≃ₘ^∞⟮(𝓡∂ 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ Q) :
    IsStrip (N : Set ℝ) (fun z => ((e.symm z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ))
      (fun z => (e.symm z : Icc (0 : ℝ) 1 × ℝ).2) (notchedPoint e) := by
  have hm : ∀ q ∈ stripRegion (N : Set ℝ), (projIcc 0 1 zero_le_one q.1, q.2) ∈ surface N :=
    fun q hq => by
      rw [mem_surface_iff, projIcc_of_mem _ hq.1]
      exact hq.2
  refine ⟨(contMDiff_subtypeVal_Icc.comp contMDiff_fst).comp
    (contMDiff_subtype_val.comp e.symm.contMDiff),
    contMDiff_snd.comp (contMDiff_subtype_val.comp e.symm.contMDiff),
    e.contMDiff.comp_contMDiffOn (contMDiffOn_toSurface_comp (ContMDiffOn.prodMk ?_ ?_) hm),
    fun z => ⟨(e.symm z : Icc (0 : ℝ) 1 × ℝ).1.2, (mem_surface_iff _).1 (e.symm z).2⟩,
    fun z => ?_, fun q hq => ?_, fun q hq => ?_, fun z => ?_⟩
  · exact contMDiffOn_projIcc.comp contDiff_fst.contMDiff.contMDiffOn fun q hq => hq.1
  · exact contDiff_snd.contMDiff.contMDiffOn
  · rw [notchedPoint, projIcc_val]
    have h : toSurface N (e.symm z : Icc (0 : ℝ) 1 × ℝ) = e.symm z :=
      Subtype.ext (coe_toSurface (e.symm z).2)
    exact (congrArg e h).trans (e.apply_symm_apply z)
  · rw [notchedPoint, Diffeomorph.symm_apply_apply, coe_toSurface (hm q hq), projIcc_of_mem _ hq.1]
  · rw [notchedPoint, Diffeomorph.symm_apply_apply, coe_toSurface (hm q hq)]
  · rw [← mem_boundary_iff, ← e.image_boundary (by simp)]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rwa [Diffeomorph.symm_apply_apply]
    · exact fun h => ⟨_, h, e.apply_symm_apply z⟩

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace (EuclideanHalfSpace 2) Q]
  [IsManifold (𝓡∂ 2) ∞ Q] {o : Manifold.Orientation (𝓡∂ 2) Q}

/-- The cut of a polygon along its middle line. -/
def polygonCut (e : surface N ≃ₘ^∞⟮(𝓡∂ 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ Q) : Bigon ⊕ Q → Q :=
  e ∘ Sum.elim (halfLeft N) (halfRight N) ∘ (Diffeomorph.sumCongrModel bigonDiffeomorph e).symm

/-- **A polygon is glued from the bigon and itself.** -/
theorem isEdgeGluing_polygonCut (e : surface N ≃ₘ^∞⟮(𝓡∂ 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ Q)
    (he : (orientation N).Preserves o e) (hQ : IsPuncturedBordered o) :
    IsEdgeGluing (bigonOrientation.sum o) o
      (Sum.inl '' {z : Bigon | ((bigonDiffeomorph.symm z).1 : ℝ) = 1})
      (Sum.inr '' {z : Q | ((e.symm z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0}) (polygonCut e) := by
  have hbd : (𝓡∂ 2).boundary (Bigon ⊕ Q) =
      Sum.inl '' (𝓡∂ 2).boundary Bigon ∪ Sum.inr '' (𝓡∂ 2).boundary Q :=
    ModelWithCorners.boundary_disjointUnion
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : surface N, p₀ ∈ leftEdge N :=
    ⟨⟨(⟨0, left_mem_Icc.2 zero_le_one⟩, 0), (mem_surface_iff _).2 fun h => absurd h zero_ne_one⟩,
      rfl⟩
  have h1 : bigonDiffeomorph IsCoordinates.rightPoint ∈ (𝓡∂ 2).boundary Bigon :=
    (isStrip_bigon.boundary_iff _).2 (Or.inr (by
      rw [Diffeomorph.symm_apply_apply]
      rfl))
  have h0 : e p₀ ∈ (𝓡∂ 2).boundary Q :=
    e.image_boundary (by simp) ▸ mem_image_of_mem e (leftEdge_subset_boundary hp₀)
  have hleft : {z : Q | ((e.symm z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0} =
      connectedComponentIn ((𝓡∂ 2).boundary Q) (e p₀) := by
    rw [← e.image_boundary (by simp)]
    refine Eq.trans ?_ (e.toHomeomorph.image_connectedComponentIn (leftEdge_subset_boundary hp₀))
    rw [connectedComponentIn_boundary_eq_leftEdge hp₀, Homeomorph.image_eq_preimage_symm]
    rfl
  have hl : ∀ z : Bigon, polygonCut e (Sum.inl z) = e (halfLeft N (bigonDiffeomorph.symm z)) :=
    fun _ => rfl
  have hr : ∀ z : Q, polygonCut e (Sum.inr z) = e (halfRight N (e.symm z)) := fun _ => rfl
  have hli : Function.Injective fun z => polygonCut e (Sum.inl z) := fun z z' h =>
    bigonDiffeomorph.symm.injective (injective_halfLeft (e.injective h))
  have hri : Function.Injective fun z => polygonCut e (Sum.inr z) := fun z z' h =>
    e.symm.injective (injective_halfRight (e.injective h))
  have hlr : ∀ z z', polygonCut e (Sum.inl z) = polygonCut e (Sum.inr z') →
      ((bigonDiffeomorph.symm z).1 : ℝ) = 1 ∧ ((e.symm z' : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0 := by
    intro z z' h
    have h' : halfLeft N (bigonDiffeomorph.symm z) = halfRight N (e.symm z') := e.injective h
    have hm := halfLeft_mem_midLine_of_eq_halfRight h'
    refine ⟨(halfLeft_mem_midLine_iff _).1 hm, ?_⟩
    rw [h'] at hm
    exact (halfRight_mem_midLine_iff _).1 hm
  have hc : ContMDiff (𝓡∂ 2) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ (Sum.elim (halfLeft N) (halfRight N) ∘
      (Diffeomorph.sumCongrModel bigonDiffeomorph e).symm) :=
    contMDiff_sumElim_half.comp (Diffeomorph.sumCongrModel bigonDiffeomorph e).symm.contMDiff
  refine ⟨⟨Sum.inl (bigonDiffeomorph IsCoordinates.rightPoint), ?_, ?_⟩, ⟨Sum.inr (e p₀), ?_, ?_⟩,
    fun hab => ?_, e.contMDiff.comp hc, fun z => ?_, ?_, ?_, ?_, ?_, ?_, Bigon ⊕ Q, inferInstance,
    inferInstance, inferInstance, _, Diffeomorph.refl _ _ _,
    isPuncturedBordered_sum isPuncturedBordered_bigon hQ,
    fun x => Manifold.Orientation.preservesAt_id _ x⟩
  · rw [hbd]
    exact Or.inl ⟨_, h1, rfl⟩
  · rw [hbd, connectedComponentIn_inl h1, IsCoordinates.right_eq_connectedComponentIn]
  · rw [hbd]
    exact Or.inr ⟨_, h0, rfl⟩
  · rw [hbd, connectedComponentIn_inr h0, hleft]
  · have hm : Sum.inr (e p₀) ∈ (Sum.inr '' {z : Q | ((e.symm z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0} :
        Set (Bigon ⊕ Q)) := ⟨_, hleft ▸ mem_connectedComponentIn h0, rfl⟩
    rw [← hab] at hm
    obtain ⟨_, -, h⟩ := hm
    cases h
  · have hs : (Skein.Bigon.orientation.sum (orientation N)).Preserves (bigonOrientation.sum o)
        (Diffeomorph.sumCongrModel bigonDiffeomorph e) := preserves_bigonDiffeomorph.sumMap he
    have ho := Manifold.Orientation.PreservesAt.comp
      (g := Sum.elim (halfLeft N) (halfRight N))
      (f := (Diffeomorph.sumCongrModel bigonDiffeomorph e).symm)
      (preserves_sumElim_half _) (hs.diffeomorph_symm z)
      (contMDiff_sumElim_half.mdifferentiable (by simp) _)
      ((Diffeomorph.sumCongrModel bigonDiffeomorph e).symm.contMDiff.mdifferentiable (by simp) _)
    exact (he _).comp ho (e.contMDiff.mdifferentiable (by simp) _)
      (hc.mdifferentiable (by simp) _)
  · exact e.toHomeomorph.isQuotientMap.comp
      ((sumElim_boundarySelfGluing isBoundaryGluing_half).1.comp
        (Diffeomorph.sumCongrModel bigonDiffeomorph e).symm.toHomeomorph.isQuotientMap)
  · ext w
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have hm : halfLeft N (bigonDiffeomorph.symm z) ∈ midLine N :=
        (halfLeft_mem_midLine_iff _).2 hz
      rw [← halfRight_image_eq_midLine] at hm
      obtain ⟨p, hp, hpz⟩ := hm
      refine ⟨Sum.inr (e p), ⟨e p, ?_, rfl⟩, ?_⟩
      · rw [mem_ofPred_eq, Diffeomorph.symm_apply_apply]
        exact hp
      · rw [hr, hl, Diffeomorph.symm_apply_apply, hpz]
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have hm : halfRight N (e.symm z) ∈ midLine N := (halfRight_mem_midLine_iff _).2 hz
      rw [← halfLeft_image_eq_midLine] at hm
      obtain ⟨p, hp, hpz⟩ := hm
      refine ⟨Sum.inl (bigonDiffeomorph p), ⟨bigonDiffeomorph p, ?_, rfl⟩, ?_⟩
      · rw [mem_ofPred_eq, Diffeomorph.symm_apply_apply]
        exact hp
      · rw [hr, hl, Diffeomorph.symm_apply_apply, hpz]
  · rintro _ ⟨z, -, rfl⟩ _ ⟨z', -, rfl⟩ h
    exact congrArg Sum.inl (hli h)
  · rintro _ ⟨z, -, rfl⟩ _ ⟨z', -, rfl⟩ h
    exact congrArg Sum.inr (hri h)
  · rintro (z | z) (z' | z') h
    · exact Or.inl (congrArg Sum.inl (hli h))
    · exact Or.inr (Or.inl ⟨⟨z, (hlr z z' h).1, rfl⟩, ⟨z', (hlr z z' h).2, rfl⟩⟩)
    · exact Or.inr (Or.inr ⟨⟨z, (hlr z' z h.symm).2, rfl⟩, ⟨z', (hlr z' z h.symm).1, rfl⟩⟩)
    · exact Or.inl (congrArg Sum.inr (hri h))

/-- **A polygon is cut along its middle line into the bigon and itself.** -/
theorem isStripCut_polygonCut [Nonempty Q]
    (e : surface N ≃ₘ^∞⟮(𝓡∂ 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ Q) (he : (orientation N).Preserves o e)
    (hQ : IsPuncturedBordered o) :
    IsStripCut (N : Set ℝ) bigonOrientation o (bigonOrientation.sum o)
      (fun z : Bigon => ((bigonDiffeomorph.symm z).1 : ℝ)) (fun z => (bigonDiffeomorph.symm z).2)
      (fun q => bigonDiffeomorph (projIcc 0 1 zero_le_one q.1, q.2))
      (fun z => ((e.symm z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ))
      (fun z => (e.symm z : Icc (0 : ℝ) 1 × ℝ).2) (notchedPoint e) Sum.inl
      (Sum.elim id fun _ => Classical.arbitrary Bigon) Sum.inr
      (Sum.elim (fun _ => Classical.arbitrary Q) id) (polygonCut e) where
  bigon := isStrip_bigon
  polygon := isStrip_of_diffeomorph e
  left := isSummand_inl _ _
  right := isSummand_inr _ _
  disjoint := isCompl_range_inl_range_inr.disjoint
  union := range_inl_union_range_inr
  isEdgeGluing := isEdgeGluing_polygonCut e he hQ
  pr_left z := by
    have h : e.symm (polygonCut e (Sum.inl z)) = halfLeft N (bigonDiffeomorph.symm z) :=
      e.symm_apply_apply _
    rw [h, coe_halfLeft, Skein.Bigon.half_zero_fst]
    exact ⟨rfl, rfl⟩
  pr_right z := by
    have h : e.symm (polygonCut e (Sum.inr z)) = halfRight N (e.symm z) := e.symm_apply_apply _
    rw [h, coe_halfRight, Skein.Bigon.half_one_fst, add_comm]
    exact ⟨rfl, rfl⟩

/-- There is a triangular functional on the skein algebra of the bigon. -/
theorem exists_isTriangular_bigon {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) (w : Rˣ) :
    ∃ ψ : StatedSLnSkein n bigonOrientation R (w ^ n) →ₗ[R]
        FockGoncharovTorus R w ModelTriangle.triangulation.{0} n,
      IsTriangular bigonOrientation (fun z : Bigon => ((bigonDiffeomorph.symm z).1 : ℝ))
        (fun z => (bigonDiffeomorph.symm z).2)
        (fun q => bigonDiffeomorph (projIcc 0 1 zero_le_one q.1, q.2)) ψ := by
  obtain ⟨e, he⟩ := exists_isCoordinates
  have : NeZero n := ⟨by omega⟩
  obtain ⟨ε, hε, -⟩ := SLnCounit.exists_isEvaluation (R := R) (w ^ n) hn
  obtain ⟨-, -, φ, -, -, hφ⟩ := SLnTriangle.exists_isSLnTriangleMap.{0} hn w hε
  have hc : ContMDiff (𝓡∂ 2) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞
      (IsCoordinates.corner ∘ bigonDiffeomorph.symm) :=
    IsCoordinates.contMDiff_corner.comp bigonDiffeomorph.symm.contMDiff
  refine exists_isTriangular (oB := bigonOrientation) (pr := IsCoordinates.cut e)
    (χ := fun z => e (IsCoordinates.corner (bigonDiffeomorph.symm z)))
    ⟨isStrip_bigon, IsCoordinates.isStrip e, ModelTriangle.isSmooth_triangulation, he.mem_left_iff,
      he.mem_lower_iff, he.mem_upper_iff, he.isEdgeGluing_cut, fun z => ?_, fun z => ?_,
      e.contMDiff.comp hc, fun z => ?_, fun z => ?_⟩ hφ
  · have h : e.symm (IsCoordinates.cut e (Sum.inl z)) =
        BigonTriangle.halfLeft (bigonDiffeomorph.symm z) := e.symm_apply_apply _
    rw [h, BigonTriangle.coe_halfLeft, Skein.Bigon.half_zero_fst]
    exact ⟨rfl, rfl⟩
  · have h : e.symm (IsCoordinates.cut e (Sum.inr z)) = BigonTriangle.halfRight (e.symm z) :=
      e.symm_apply_apply _
    rw [h, BigonTriangle.coe_halfRight, Skein.Bigon.half_one_fst, add_comm]
    exact ⟨rfl, rfl⟩
  · exact (he.preserves _).comp (Manifold.Orientation.PreservesAt.comp
      (g := IsCoordinates.corner) (f := bigonDiffeomorph.symm) (IsCoordinates.preserves_corner _)
      (preserves_bigonDiffeomorph.diffeomorph_symm z)
      (IsCoordinates.contMDiff_corner.mdifferentiable (by simp) _)
      (bigonDiffeomorph.symm.contMDiff.mdifferentiable (by simp) _))
      (e.contMDiff.mdifferentiable (by simp) _) (hc.mdifferentiable (by simp) _)
  · rw [Diffeomorph.symm_apply_apply]
    exact ⟨rfl, rfl⟩

/-- **The straight arcs generate the stated `SLₙ` skein algebra** of a punctured bordered surface
that is diffeomorphic to a strip without a closed set of points of its right edge. -/
theorem adjoin_stripArcs_eq_top_of_diffeomorph {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (w : Rˣ) (e : surface N ≃ₘ^∞⟮(𝓡∂ 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ Q) (he : (orientation N).Preserves o e)
    (hQ : IsPuncturedBordered o) :
    Algebra.adjoin R (stripArcs n o (w ^ n) (N : Set ℝ) (notchedPoint e)) = ⊤ := by
  have : Nonempty Q := ⟨e (Classical.arbitrary _)⟩
  obtain ⟨ψ, hψ⟩ := exists_isTriangular_bigon (R := R) hn w
  exact (isStripCut_polygonCut e he hQ).adjoin_stripArcs_eq_top N.isClosed hn hψ

end FurtherTheorems.QuantumTraceNaturality
