/-
The model triangle in the coordinates of a strip, cut along its middle line.
-/
import Canon.Lemmas.FurtherTheory.CornerGeneration.Bigon
import Canon.Lemmas.FurtherTheory.CornerGeneration.Strip
import Canon.Lemmas.Manifold.Sum
import Canon.Lemmas.Skein.BigonTriangleHalves
import Canon.Lemmas.Skein.BigonTriangleTriangulation
import Canon.Lemmas.Surface.IdealRealization.PuncturedBorderedBoundary
import Canon.Lemmas.Surface.ModelTriangle
import Canon.Lemmas.Surface.PuncturedBorderedSum
import Canon.Lemmas.Surface.TriangleDiffeomorph

/-!
# The model triangle cut into a bigon and itself

The model triangle has the coordinates of the strip `[0, 1] × ℝ` without the point `(1, 1/2)`.
Its middle line cuts it into the bigon `[0, 1] × ℝ` and a copy of itself, and the bigon embeds in
the corner between the left edge and the upper right edge.

## Main statements

* `FurtherTheory.CornerGeneration.exists_isCoordinates`: the coordinates of the triangle.
* `FurtherTheory.CornerGeneration.IsCoordinates.isEdgeGluing_cut`: the cut along the middle line.
* `FurtherTheory.CornerGeneration.exists_isTriangleCut`: all these maps together.
-/

open scoped Manifold ContDiff
open Set Surface

noncomputable section

namespace FurtherTheory.CornerGeneration

open Skein

/-! ### The edges of the strip without a point -/

/-- The points of the triangle over the lower right edge, the upper right edge and the left
edge. -/
theorem coords_toFace_of_side (x : idealTriangle) {k : Fin 3} (h : (x : Fin 3 → ℝ) (k + 2) = 0) :
    (k = 0 → BigonTriangle.faceX x = 1 ∧ BigonTriangle.faceY x < 1 / 2) ∧
      (k = 1 → BigonTriangle.faceX x = 1 ∧ 1 / 2 < BigonTriangle.faceY x) ∧
      (k = 2 → BigonTriangle.faceX x = 0) := by
  have hD := BigonTriangle.one_sub_faceSq_sq_pos x.2
  have h0 := idealTriangle_nonneg x.2 0
  have h2 := idealTriangle_nonneg x.2 2
  have h1' := idealTriangle_lt_one x.2 1
  have hs := BigonTriangle.sum_eq_one x.2
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    have hx : (x : Fin 3 → ℝ) 2 = 0 := h
    have hp : 0 < (x : Fin 3 → ℝ) 0 := by linarith
    refine ⟨by simp [BigonTriangle.faceX, hx], ?_⟩
    have hn : BigonTriangle.faceSq x < 0 := by
      rw [BigonTriangle.faceSq, hx]
      nlinarith
    rw [BigonTriangle.faceY]
    linarith [div_neg_of_neg_of_pos hn hD]
  · rintro rfl
    have hx : (x : Fin 3 → ℝ) 0 = 0 := h
    have hp : 0 < (x : Fin 3 → ℝ) 2 := by linarith
    refine ⟨by simp [BigonTriangle.faceX, hx], ?_⟩
    have hn : 0 < BigonTriangle.faceSq x := by
      rw [BigonTriangle.faceSq, hx]
      nlinarith
    rw [BigonTriangle.faceY]
    linarith [div_pos hn hD]
  · rintro rfl
    have hx : (x : Fin 3 → ℝ) 1 = 0 := h
    have hxs : (x : Fin 3 → ℝ) 0 = 1 - (x : Fin 3 → ℝ) 2 := by linarith
    rw [BigonTriangle.faceX, sub_eq_zero, eq_comm, div_eq_one_iff_eq hD.ne', BigonTriangle.faceSq,
      hxs]
    ring

/-! ### The coordinates of the bigon -/

/-- The bigon has the coordinates of the strip. -/
theorem isStrip_bigon : IsStrip ∅ (fun z : Bigon => ((bigonDiffeomorph.symm z).1 : ℝ))
    (fun z => (bigonDiffeomorph.symm z).2)
    fun q => bigonDiffeomorph (projIcc 0 1 zero_le_one q.1, q.2) where
  contMDiff_fst :=
    (contMDiff_subtypeVal_Icc.comp contMDiff_fst).comp bigonDiffeomorph.symm.contMDiff
  contMDiff_snd := contMDiff_snd.comp bigonDiffeomorph.symm.contMDiff
  contMDiffOn_point := by
    refine bigonDiffeomorph.contMDiff.comp_contMDiffOn (ContMDiffOn.prodMk ?_ ?_)
    · exact contMDiffOn_projIcc.comp contDiff_fst.contMDiff.contMDiffOn fun q hq => hq.1
    · exact contDiff_snd.contMDiff.contMDiffOn
  mem_region z := ⟨(bigonDiffeomorph.symm z).1.2, fun _ => notMem_empty _⟩
  point_coord z := by
    rw [projIcc_val]
    exact bigonDiffeomorph.apply_symm_apply z
  fst_point q hq := by
    rw [Diffeomorph.symm_apply_apply, projIcc_of_mem _ hq.1]
  snd_point q hq := by
    rw [Diffeomorph.symm_apply_apply]
  boundary_iff z := by
    rw [← mem_boundary_strip_iff, ← bigonDiffeomorph.image_boundary (by simp)]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rwa [Diffeomorph.symm_apply_apply]
    · exact fun h => ⟨_, h, bigonDiffeomorph.apply_symm_apply z⟩

/-! ### The coordinates of the triangle -/

/-- A diffeomorphism of the strip without a point onto the model triangle which matches the
barycentric coordinates. -/
structure IsCoordinates (e : BigonTriangle.surface ≃ₘ^∞⟮(𝓡∂ 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯
    ModelTriangle.{0}) : Prop where
  preserves : BigonTriangle.orientation.Preserves ModelTriangle.orientation e
  faceMap : ∀ x : idealTriangle,
    e (BigonTriangle.toFace x) = ModelTriangle.triangulation.faceMap () x

/-- There are such coordinates. -/
theorem exists_isCoordinates : ∃ e, IsCoordinates e := by
  obtain ⟨α, β, hβα, hαβ, hα, hβ, hαo, -, hαf, -⟩ :=
    BigonTriangle.isSmooth_triangulation.exists_inverse_pair
      ModelTriangle.isSmooth_triangulation.{0} () (fun _ _ h => h) () fun _ _ h => h
  exact ⟨⟨⟨α, β, hβα, hαβ⟩, hα, hβ⟩, hαo, hαf⟩

namespace IsCoordinates

variable {e : BigonTriangle.surface ≃ₘ^∞⟮(𝓡∂ 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ ModelTriangle.{0}}

/-- The triangle has the coordinates of the strip without a point. -/
theorem isStrip (e : BigonTriangle.surface ≃ₘ^∞⟮(𝓡∂ 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ ModelTriangle.{0}) :
    IsStrip {1 / 2} (fun z => ((e.symm z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ))
      (fun z => (e.symm z : Icc (0 : ℝ) 1 × ℝ).2)
      fun q => e (BigonTriangle.toSurface (projIcc 0 1 zero_le_one q.1, q.2)) where
  contMDiff_fst := (contMDiff_subtypeVal_Icc.comp contMDiff_fst).comp
    (contMDiff_subtype_val.comp e.symm.contMDiff)
  contMDiff_snd := contMDiff_snd.comp (contMDiff_subtype_val.comp e.symm.contMDiff)
  contMDiffOn_point := by
    refine e.contMDiff.comp_contMDiffOn (BigonTriangle.contMDiffOn_toSurface_comp
      (ContMDiffOn.prodMk ?_ ?_) fun q hq => ?_)
    · exact contMDiffOn_projIcc.comp contDiff_fst.contMDiff.contMDiffOn fun q hq => hq.1
    · exact contDiff_snd.contMDiff.contMDiffOn
    · rw [BigonTriangle.mem_surface_iff, projIcc_of_mem _ hq.1]
      exact hq.2
  mem_region z := ⟨(e.symm z : Icc (0 : ℝ) 1 × ℝ).1.2, (BigonTriangle.mem_surface_iff _).1
    (e.symm z).2⟩
  point_coord z := by
    rw [projIcc_val]
    have h : BigonTriangle.toSurface (e.symm z : Icc (0 : ℝ) 1 × ℝ) = e.symm z :=
      Subtype.ext (BigonTriangle.coe_toSurface (e.symm z).2)
    exact (congrArg e h).trans (e.apply_symm_apply z)
  fst_point q hq := by
    have hm : (projIcc 0 1 zero_le_one q.1, q.2) ∈ BigonTriangle.surface := by
      rw [BigonTriangle.mem_surface_iff, projIcc_of_mem _ hq.1]
      exact hq.2
    rw [Diffeomorph.symm_apply_apply, BigonTriangle.coe_toSurface hm, projIcc_of_mem _ hq.1]
  snd_point q hq := by
    have hm : (projIcc 0 1 zero_le_one q.1, q.2) ∈ BigonTriangle.surface := by
      rw [BigonTriangle.mem_surface_iff, projIcc_of_mem _ hq.1]
      exact hq.2
    rw [Diffeomorph.symm_apply_apply, BigonTriangle.coe_toSurface hm]
  boundary_iff z := by
    rw [← BigonTriangle.mem_boundary_iff, ← e.image_boundary (by simp)]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rwa [Diffeomorph.symm_apply_apply]
    · exact fun h => ⟨_, h, e.apply_symm_apply z⟩

/-- An edge of the triangle consists of the points whose coordinates lie on the corresponding edge
of the strip. -/
theorem mem_edgeSet (he : IsCoordinates e) {z : ModelTriangle.{0}} {k : Fin 3}
    (h : e.symm z ∈ BigonTriangle.triangulation.edgeSet k) :
    z ∈ ModelTriangle.triangulation.edgeSet k := by
  obtain ⟨f, l, x, hl, hx, hz⟩ := h
  refine ⟨(), l, x, hl, hx, ?_⟩
  rw [← he.faceMap, ← e.apply_symm_apply z, ← hz]
  rfl

/-- The coordinates of the points of an edge. -/
theorem coords_of_mem_edgeSet (he : IsCoordinates e) {z : ModelTriangle.{0}} {k : Fin 3}
    (h : z ∈ ModelTriangle.triangulation.edgeSet k) :
    ∃ x : idealTriangle, (x : Fin 3 → ℝ) (k + 2) = 0 ∧
      ((e.symm z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = BigonTriangle.faceX x ∧
      (e.symm z : Icc (0 : ℝ) 1 × ℝ).2 = BigonTriangle.faceY x := by
  obtain ⟨f, l, x, rfl, hx, rfl⟩ := h
  refine ⟨x, hx, ?_⟩
  rw [← he.faceMap, Diffeomorph.symm_apply_apply]
  exact ⟨rfl, rfl⟩

/-- The left edge of the triangle. -/
theorem mem_left_iff (he : IsCoordinates e) (z : ModelTriangle.{0}) :
    z ∈ ModelTriangle.triangulation.edgeSet 2 ↔ ((e.symm z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0 := by
  refine ⟨fun h => ?_, fun h => he.mem_edgeSet (BigonTriangle.mem_edgeSet_two h)⟩
  obtain ⟨x, hx, h1, -⟩ := he.coords_of_mem_edgeSet h
  rw [h1]
  exact (coords_toFace_of_side x hx).2.2 rfl

/-- The lower right edge of the triangle. -/
theorem mem_lower_iff (he : IsCoordinates e) (z : ModelTriangle.{0}) :
    z ∈ ModelTriangle.triangulation.edgeSet 0 ↔ ((e.symm z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 ∧
      (e.symm z : Icc (0 : ℝ) 1 × ℝ).2 < 1 / 2 := by
  refine ⟨fun h => ?_, fun h => he.mem_edgeSet (BigonTriangle.mem_edgeSet_zero h.1 h.2)⟩
  obtain ⟨x, hx, h1, h2⟩ := he.coords_of_mem_edgeSet h
  rw [h1, h2]
  exact (coords_toFace_of_side x hx).1 rfl

/-- The upper right edge of the triangle. -/
theorem mem_upper_iff (he : IsCoordinates e) (z : ModelTriangle.{0}) :
    z ∈ ModelTriangle.triangulation.edgeSet 1 ↔ ((e.symm z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 ∧
      1 / 2 < (e.symm z : Icc (0 : ℝ) 1 × ℝ).2 := by
  refine ⟨fun h => ?_, fun h => he.mem_edgeSet (BigonTriangle.mem_edgeSet_one h.1 h.2)⟩
  obtain ⟨x, hx, h1, h2⟩ := he.coords_of_mem_edgeSet h
  rw [h1, h2]
  exact (coords_toFace_of_side x hx).2.1 rfl

/-- The cut of the triangle along its middle line. -/
def cut (e : BigonTriangle.surface ≃ₘ^∞⟮(𝓡∂ 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ ModelTriangle.{0}) :
    Bigon ⊕ ModelTriangle.{0} → ModelTriangle.{0} :=
  e ∘ Sum.elim BigonTriangle.halfLeft BigonTriangle.halfRight ∘
    (Diffeomorph.sumCongrModel bigonDiffeomorph e).symm

/-- The point `(1, 0)` of the right edge of the strip. -/
def rightPoint : Icc (0 : ℝ) 1 × ℝ :=
  (⟨1, right_mem_Icc.2 zero_le_one⟩, 0)

/-- The point `(0, 0)` of the left edge of the triangle. -/
def leftPoint : BigonTriangle.surface :=
  ⟨(⟨0, left_mem_Icc.2 zero_le_one⟩, 0),
    (BigonTriangle.mem_surface_iff _).2 fun h => absurd h zero_ne_one⟩

/-- The right edge of the bigon is a boundary edge. -/
theorem right_eq_connectedComponentIn :
    {z : Bigon | ((bigonDiffeomorph.symm z).1 : ℝ) = 1} =
      connectedComponentIn ((𝓡∂ 2).boundary Bigon) (bigonDiffeomorph rightPoint) := by
  have h : rightPoint ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
    (mem_boundary_strip_iff _).2 (Or.inr rfl)
  rw [← bigonDiffeomorph.image_boundary (by simp)]
  refine Eq.trans ?_ (bigonDiffeomorph.toHomeomorph.image_connectedComponentIn h)
  rw [connectedComponentIn_boundary_strip h, Homeomorph.image_eq_preimage_symm]
  rfl

/-- The left edge of the triangle is a boundary edge. -/
theorem left_eq_connectedComponentIn :
    {z : ModelTriangle.{0} | ((e.symm z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0} =
      connectedComponentIn ((𝓡∂ 2).boundary ModelTriangle.{0}) (e leftPoint) := by
  have h0 : leftPoint ∈ BigonTriangle.leftEdge := rfl
  have h := BigonTriangle.leftEdge_subset_boundary h0
  rw [← e.image_boundary (by simp)]
  refine Eq.trans ?_ (e.toHomeomorph.image_connectedComponentIn h)
  rw [BigonTriangle.connectedComponentIn_boundary_eq_leftEdge h0,
    Homeomorph.image_eq_preimage_symm]
  rfl

/-- **The model triangle is glued from the bigon and itself.** -/
theorem isEdgeGluing_cut (he : IsCoordinates e) :
    IsEdgeGluing (bigonOrientation.sum ModelTriangle.orientation) ModelTriangle.orientation
      (Sum.inl '' {z : Bigon | ((bigonDiffeomorph.symm z).1 : ℝ) = 1})
      (Sum.inr '' {z : ModelTriangle.{0} | ((e.symm z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0})
      (cut e) := by
  have hbd : (𝓡∂ 2).boundary (Bigon ⊕ ModelTriangle.{0}) =
      Sum.inl '' (𝓡∂ 2).boundary Bigon ∪ Sum.inr '' (𝓡∂ 2).boundary ModelTriangle.{0} :=
    ModelWithCorners.boundary_disjointUnion
  have h1 : bigonDiffeomorph rightPoint ∈ (𝓡∂ 2).boundary Bigon :=
    (isStrip_bigon.boundary_iff _).2 (Or.inr (by
      rw [Diffeomorph.symm_apply_apply]
      rfl))
  have h0 : e leftPoint ∈ (𝓡∂ 2).boundary ModelTriangle.{0} :=
    ((isStrip e).boundary_iff _).2 (Or.inl (by
      rw [Diffeomorph.symm_apply_apply]
      rfl))
  have hl : ∀ z : Bigon, cut e (Sum.inl z) = e (BigonTriangle.halfLeft (bigonDiffeomorph.symm z)) :=
    fun _ => rfl
  have hr : ∀ z : ModelTriangle.{0}, cut e (Sum.inr z) = e (BigonTriangle.halfRight (e.symm z)) :=
    fun _ => rfl
  have hli : Function.Injective fun z => cut e (Sum.inl z) := fun z z' h =>
    bigonDiffeomorph.symm.injective (BigonTriangle.injective_halfLeft (e.injective h))
  have hri : Function.Injective fun z => cut e (Sum.inr z) := fun z z' h =>
    e.symm.injective (BigonTriangle.injective_halfRight (e.injective h))
  have hlr : ∀ z z', cut e (Sum.inl z) = cut e (Sum.inr z') →
      ((bigonDiffeomorph.symm z).1 : ℝ) = 1 ∧ ((e.symm z' : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0 := by
    intro z z' h
    have h' : BigonTriangle.halfLeft (bigonDiffeomorph.symm z) =
      BigonTriangle.halfRight (e.symm z') := e.injective h
    have hm := BigonTriangle.halfLeft_mem_midLine_of_eq_halfRight h'
    refine ⟨(BigonTriangle.halfLeft_mem_midLine_iff _).1 hm, ?_⟩
    rw [h'] at hm
    exact (BigonTriangle.halfRight_mem_midLine_iff _).1 hm
  refine ⟨⟨Sum.inl (bigonDiffeomorph rightPoint), ?_, ?_⟩, ⟨Sum.inr (e leftPoint), ?_, ?_⟩, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, Bigon ⊕ ModelTriangle.{0}, inferInstance, inferInstance,
    inferInstance, _, Diffeomorph.refl _ _ _, isPuncturedBordered_sum isPuncturedBordered_bigon
      IdealRealization.isPuncturedBordered_of_sideLeTwo,
    fun x => Manifold.Orientation.preservesAt_id _ x⟩
  · rw [hbd]
    exact Or.inl ⟨_, h1, rfl⟩
  · rw [hbd, connectedComponentIn_inl h1, right_eq_connectedComponentIn]
  · rw [hbd]
    exact Or.inr ⟨_, h0, rfl⟩
  · rw [hbd, connectedComponentIn_inr h0, left_eq_connectedComponentIn]
  · intro hab
    have hm : Sum.inl (bigonDiffeomorph rightPoint) ∈
        (Sum.inl '' {z : Bigon | ((bigonDiffeomorph.symm z).1 : ℝ) = 1} :
          Set (Bigon ⊕ ModelTriangle.{0})) :=
      ⟨_, by
        rw [right_eq_connectedComponentIn]
        exact mem_connectedComponentIn h1, rfl⟩
    rw [hab] at hm
    obtain ⟨_, -, h⟩ := hm
    cases h
  · exact e.contMDiff.comp (BigonTriangle.contMDiff_sumElim_half.comp
      (Diffeomorph.sumCongrModel bigonDiffeomorph e).symm.contMDiff)
  · have hs : (Skein.Bigon.orientation.sum BigonTriangle.orientation).Preserves
        (bigonOrientation.sum ModelTriangle.orientation)
        (Diffeomorph.sumCongrModel bigonDiffeomorph e) :=
      preserves_bigonDiffeomorph.sumMap he.preserves
    have hs' : (bigonOrientation.sum ModelTriangle.orientation).Preserves
        (Skein.Bigon.orientation.sum BigonTriangle.orientation)
        (Diffeomorph.sumCongrModel bigonDiffeomorph e).symm := hs.diffeomorph_symm
    have hc : ContMDiff (𝓡∂ 2) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞
        (Sum.elim BigonTriangle.halfLeft BigonTriangle.halfRight ∘
          (Diffeomorph.sumCongrModel bigonDiffeomorph e).symm) :=
      BigonTriangle.contMDiff_sumElim_half.comp
        (Diffeomorph.sumCongrModel bigonDiffeomorph e).symm.contMDiff
    have ho : (bigonOrientation.sum ModelTriangle.orientation).Preserves BigonTriangle.orientation
        (Sum.elim BigonTriangle.halfLeft BigonTriangle.halfRight ∘
          (Diffeomorph.sumCongrModel bigonDiffeomorph e).symm) :=
      fun z => Manifold.Orientation.PreservesAt.comp
        (g := Sum.elim BigonTriangle.halfLeft BigonTriangle.halfRight)
        (f := (Diffeomorph.sumCongrModel bigonDiffeomorph e).symm)
        (BigonTriangle.preserves_sumElim_half _) (hs' z)
        (BigonTriangle.contMDiff_sumElim_half.mdifferentiable (by simp) _)
        ((Diffeomorph.sumCongrModel bigonDiffeomorph e).symm.contMDiff.mdifferentiable (by simp) _)
    exact fun z => (he.preserves _).comp (ho z) (e.contMDiff.mdifferentiable (by simp) _)
      (hc.mdifferentiable (by simp) _)
  · exact e.toHomeomorph.isQuotientMap.comp
      ((sumElim_boundarySelfGluing BigonTriangle.isBoundaryGluing_half).1.comp
        (Diffeomorph.sumCongrModel bigonDiffeomorph e).symm.toHomeomorph.isQuotientMap)
  · ext w
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have hm : BigonTriangle.halfLeft (bigonDiffeomorph.symm z) ∈ BigonTriangle.midLine :=
        (BigonTriangle.halfLeft_mem_midLine_iff _).2 hz
      rw [← BigonTriangle.halfRight_image_eq_midLine] at hm
      obtain ⟨p, hp, hpz⟩ := hm
      refine ⟨Sum.inr (e p), ⟨e p, ?_, rfl⟩, ?_⟩
      · rw [mem_ofPred_eq, Diffeomorph.symm_apply_apply]
        exact hp
      · rw [hr, hl, Diffeomorph.symm_apply_apply, hpz]
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have hm : BigonTriangle.halfRight (e.symm z) ∈ BigonTriangle.midLine :=
        (BigonTriangle.halfRight_mem_midLine_iff _).2 hz
      rw [← BigonTriangle.halfLeft_image_eq_midLine] at hm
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

/-- The bigon in the corner of the strip without a point above this point. -/
def corner (p : Icc (0 : ℝ) 1 × ℝ) : BigonTriangle.surface :=
  ⟨(p.1, 1 / 2 + Real.exp p.2), (BigonTriangle.mem_surface_iff _).2 fun _ =>
    (lt_add_of_pos_right _ (Real.exp_pos _)).ne'⟩

/-- The corner map is smooth. -/
theorem contMDiff_corner :
    ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ corner := by
  refine (ContMDiff.subtypeVal_comp_iff BigonTriangle.surface corner).1 ?_
  exact contMDiff_fst.prodMk
    ((contDiff_const.add Real.contDiff_exp).contMDiff.comp contMDiff_snd)

/-- The corner map preserves the orientation. -/
theorem preserves_corner :
    Skein.Bigon.orientation.Preserves BigonTriangle.orientation corner := by
  intro p
  refine preservesAt_restrictOpens_of_comp ((contMDiff_corner p).mdifferentiableAt (by simp)) ?_
  have hd : HasDerivAt (fun y : ℝ => 1 / 2 + Real.exp y) (Real.exp p.2) p.2 :=
    (Real.hasDerivAt_exp p.2).const_add _
  exact (Manifold.Orientation.preservesAt_id _ p.1).prodMap
    (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos hd (Real.exp_pos _) _)
    mdifferentiableAt_id hd.differentiableAt.mdifferentiableAt

end IsCoordinates

/-- **The model triangle is cut into a bigon and itself.**  The model triangle has the coordinates
of the strip `[0, 1] × ℝ` without the point `(1, 1/2)`; its middle line cuts it into the strip and
a copy of itself, and the strip embeds in the corner above the point. -/
theorem exists_isTriangleCut : ∃ (B : Type) (_ : TopologicalSpace B)
    (_ : ChartedSpace (EuclideanHalfSpace 2) B) (_ : IsManifold (𝓡∂ 2) ∞ B)
    (oB : Manifold.Orientation (𝓡∂ 2) B) (XB YB : B → ℝ) (PB : ℝ × ℝ → B)
    (XT YT : ModelTriangle.{0} → ℝ) (PT : ℝ × ℝ → ModelTriangle.{0})
    (pr : B ⊕ ModelTriangle.{0} → ModelTriangle.{0}) (χ : B → ModelTriangle.{0}),
    IsTriangleCut oB ModelTriangle.orientation ModelTriangle.triangulation XB YB PB XT YT PT pr
      χ := by
  obtain ⟨e, he⟩ := exists_isCoordinates
  refine ⟨Bigon, inferInstance, inferInstance, inferInstance, bigonOrientation, _, _, _, _, _, _,
    IsCoordinates.cut e, fun z => e (IsCoordinates.corner (bigonDiffeomorph.symm z)), isStrip_bigon,
    IsCoordinates.isStrip e, ModelTriangle.isSmooth_triangulation, he.mem_left_iff,
    he.mem_lower_iff, he.mem_upper_iff, he.isEdgeGluing_cut, fun z => ?_, fun z => ?_, ?_, ?_,
    fun z => ?_⟩
  · have h : e.symm (IsCoordinates.cut e (Sum.inl z)) =
        BigonTriangle.halfLeft (bigonDiffeomorph.symm z) := e.symm_apply_apply _
    rw [h, BigonTriangle.coe_halfLeft, Skein.Bigon.half_zero_fst]
    exact ⟨rfl, rfl⟩
  · have h : e.symm (IsCoordinates.cut e (Sum.inr z)) = BigonTriangle.halfRight (e.symm z) :=
      e.symm_apply_apply _
    rw [h, BigonTriangle.coe_halfRight, Skein.Bigon.half_one_fst, add_comm]
    exact ⟨rfl, rfl⟩
  · exact e.contMDiff.comp (IsCoordinates.contMDiff_corner.comp bigonDiffeomorph.symm.contMDiff)
  · have hc : ContMDiff (𝓡∂ 2) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞
        (IsCoordinates.corner ∘ bigonDiffeomorph.symm) :=
      IsCoordinates.contMDiff_corner.comp bigonDiffeomorph.symm.contMDiff
    exact fun z => (he.preserves _).comp (Manifold.Orientation.PreservesAt.comp
      (g := IsCoordinates.corner) (f := bigonDiffeomorph.symm) (IsCoordinates.preserves_corner _)
      (preserves_bigonDiffeomorph.diffeomorph_symm z)
      (IsCoordinates.contMDiff_corner.mdifferentiable (by simp) _)
      (bigonDiffeomorph.symm.contMDiff.mdifferentiable (by simp) _))
      (e.contMDiff.mdifferentiable (by simp) _) (hc.mdifferentiable (by simp) _)
  · rw [Diffeomorph.symm_apply_apply]
    exact ⟨rfl, rfl⟩

end FurtherTheory.CornerGeneration
