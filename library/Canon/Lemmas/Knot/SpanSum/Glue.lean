/-
The boundary sum of two two-sided spanning surfaces in sum position.
-/
import Canon.Lemmas.Knot.OrientedSpan
import Canon.Lemmas.Knot.PlaneDisc
import Canon.Lemmas.Knot.SeifertBoundary
import Canon.Lemmas.Knot.SeifertMatrixDisc
import Canon.Lemmas.Knot.SeifertNormal
import Canon.Lemmas.Knot.SumPosition
import Canon.Lemmas.Knot.SurfaceLocal
import Canon.Lemmas.Topology.BruschlinskyUnion

/-!
# The boundary sum of two spanning surfaces

Let the knots `k₁`, `k₂`, `k` of `ℝ³` be in sum position (`Knot.IsSumPosition`): `k₁` contains
the right half and `k₂` the left half of the unit circle of the plane `z = 0`, and `k` is made
of the part of `k₁` in the half-space `x ≤ 0` and the part of `k₂` in the half-space `x ≥ 0`.
Let `G₁` and `G₂` be two-sided spanning surfaces of `k₁` and `k₂` which agree with the flat
unit disc of the plane `z = 0` near the plane `x = 0`, on the side of the shared half circle.
Then the part of `G₁` in `x ≤ 0` and the part of `G₂` in `x ≥ 0` fit together along the segment
from `(0, -1, 0)` to `(0, 1, 0)` to a two-sided spanning surface of `k`, the *boundary sum* of
`G₁` and `G₂`, and the classes of maps to the circle on it are the pairs of classes on `G₁` and
on `G₂`.

## Main statements

* `Knot.inter_eq_planeCircle_inter_of_flat`: where a surface with boundary curve agrees with the
  flat unit disc, its boundary curve agrees with the unit circle.
* `Knot.isSurface_union_of_isSumPosition`: the boundary sum is a smooth surface with boundary
  curve `k`.
* `Knot.nonempty_linearEquiv_H1_union_of_flat`: the Bruschlinsky group of the boundary sum is the
  product of those of the two surfaces.
* `Knot.IsOrientedSpan.exists_normal_eq_single_of_convex`: on a flat convex piece of a two-sided
  spanning surface the normal field may be taken to be the vertical unit vector.
* `Knot.IsSumPosition.exists_isOrientedSpan_glue`: the boundary sum is a two-sided spanning
  surface of `k`, with the Bruschlinsky group of the product.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

/-! ### The boundary curve near a flat piece -/

/-- **The boundary curve near a flat piece of a surface.**  If a set `F` of `ℝ³` is a smooth
surface with boundary curve `C`, and agrees on an open set `U` with the flat unit disc of the
plane `z = 0`, then `C` agrees on `U` with the unit circle of that plane. -/
theorem inter_eq_planeCircle_inter_of_flat {F C U : Set (EuclideanSpace ℝ (Fin 3))}
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    (hU : IsOpen U) (hflat : F ∩ U = planeDisc ∩ U) : C ∩ U = planeCircle ∩ U := by
  apply Subset.antisymm
  · rintro p ⟨hpC, hpU⟩
    have hpF : p ∈ F ∩ U := ⟨(hedge p hpC).mem hpC, hpU⟩
    rw [hflat] at hpF
    refine ⟨⟨?_, hpF.1.1⟩, hpU⟩
    by_contra hne
    have hlt : p 0 ^ 2 + p 1 ^ 2 < 1 := lt_of_le_of_ne hpF.1.2 hne
    have hV : IsOpen (U ∩ {x : EuclideanSpace ℝ (Fin 3) | x 0 ^ 2 + x 1 ^ 2 < 1}) :=
      hU.inter (isOpen_lt (by fun_prop) continuous_const)
    have hs : IsSurfaceAt F p := by
      refine exists_chart_image_of_eq_plane hV ⟨hpU, hlt⟩ ?_
      ext x
      constructor
      · rintro ⟨hxF, hxU, hx1⟩
        have hx : x ∈ F ∩ U := ⟨hxF, hxU⟩
        rw [hflat] at hx
        exact ⟨hx.1.1, hxU, hx1⟩
      · rintro ⟨hx2, hxU, hx1⟩
        have hx : x ∈ F ∩ U := by
          rw [hflat]
          exact ⟨⟨hx2, le_of_lt hx1⟩, hxU⟩
        exact ⟨hx.1, hxU, hx1⟩
    exact hs.not_isSurfaceWithEdgeAt hpC (hedge p hpC)
  · rintro p ⟨⟨hp1, hp2⟩, hpU⟩
    refine ⟨?_, hpU⟩
    have hpF : p ∈ F ∩ U := by
      rw [hflat]
      exact ⟨⟨hp2, hp1.le⟩, hpU⟩
    by_contra hpC
    have hs : IsSurfaceAt F p := hint p ⟨hpF.1, hpC⟩
    have he : IsSurfaceWithEdgeAt F planeCircle p :=
      exists_chart_image_of_eq_disc hU hpU (by rw [hp1]; exact one_ne_zero) hflat rfl
    exact hs.not_isSurfaceWithEdgeAt (⟨hp1, hp2⟩ : p ∈ planeCircle) he

/-! ### The seam -/

/-- On the open half-space `x < 0`, the union of the part of `A` in `x ≤ 0` and the part of `B`
in `x ≥ 0` agrees with `A`. -/
theorem inter_neg_eq_union_inter (A B : Set (EuclideanSpace ℝ (Fin 3))) :
    A ∩ {q | q 0 < 0} = (A ∩ {q | q 0 ≤ 0} ∪ B ∩ {q | 0 ≤ q 0}) ∩ {q | q 0 < 0} := by
  ext x
  simp only [mem_inter_iff, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨hxA, hx⟩
    exact ⟨Or.inl ⟨hxA, hx.le⟩, hx⟩
  · rintro ⟨⟨hxA, -⟩ | ⟨-, hx'⟩, hx⟩
    · exact ⟨hxA, hx⟩
    · exact absurd hx' (not_le.2 hx)

/-- On the open half-space `x > 0`, the union of the part of `A` in `x ≤ 0` and the part of `B`
in `x ≥ 0` agrees with `B`. -/
theorem inter_pos_eq_union_inter (A B : Set (EuclideanSpace ℝ (Fin 3))) :
    B ∩ {q | 0 < q 0} = (A ∩ {q | q 0 ≤ 0} ∪ B ∩ {q | 0 ≤ q 0}) ∩ {q | 0 < q 0} := by
  ext x
  simp only [mem_inter_iff, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨hxB, hx⟩
    exact ⟨Or.inr ⟨hxB, hx.le⟩, hx⟩
  · rintro ⟨⟨-, hx'⟩ | ⟨hxB, -⟩, hx⟩
    · exact absurd hx' (not_le.2 hx)
    · exact ⟨hxB, hx⟩

/-- If `A` agrees with `D` on the half-space `x > -η` and `B` agrees with `D` on the half-space
`x < η`, then on the slab `-η < x < η` the union of the part of `A` in `x ≤ 0` and the part of
`B` in `x ≥ 0` agrees with `D`. -/
theorem union_inter_slab_eq {A B D : Set (EuclideanSpace ℝ (Fin 3))} {η : ℝ}
    (h₁ : A ∩ {q | -η < q 0} = D ∩ {q | -η < q 0}) (h₂ : B ∩ {q | q 0 < η} = D ∩ {q | q 0 < η}) :
    (A ∩ {q | q 0 ≤ 0} ∪ B ∩ {q | 0 ≤ q 0}) ∩ {q | -η < q 0 ∧ q 0 < η} =
      D ∩ {q | -η < q 0 ∧ q 0 < η} := by
  ext x
  constructor
  · rintro ⟨hxG | hxG, hx⟩
    · have hx' : x ∈ A ∩ {q | -η < q 0} := ⟨hxG.1, hx.1⟩
      rw [h₁] at hx'
      exact ⟨hx'.1, hx⟩
    · have hx' : x ∈ B ∩ {q | q 0 < η} := ⟨hxG.1, hx.2⟩
      rw [h₂] at hx'
      exact ⟨hx'.1, hx⟩
  · rintro ⟨hxD, hx⟩
    refine ⟨?_, hx⟩
    rcases le_total (x 0) 0 with h | h
    · have hx' : x ∈ A ∩ {q | -η < q 0} := by
        rw [h₁]
        exact ⟨hxD, hx.1⟩
      exact Or.inl ⟨hx'.1, h⟩
    · have hx' : x ∈ B ∩ {q | q 0 < η} := by
        rw [h₂]
        exact ⟨hxD, hx.2⟩
      exact Or.inr ⟨hx'.1, h⟩

/-- **The boundary sum of two surfaces is a smooth surface.**  Let the knots `k₁`, `k₂`, `k` of
`ℝ³` be in sum position, and let `F₁` and `F₂` be smooth surfaces with boundary curves `k₁` and
`k₂` which agree with the flat unit disc of the plane `z = 0`, the first on the half-space
`x > -η` and the second on the half-space `x < η`.  Then the union of the part of `F₁` in
`x ≤ 0` and the part of `F₂` in `x ≥ 0` is, near each of its points off `k`, a smooth surface
without boundary, and near each point of `k` a smooth surface with boundary curve `k`. -/
theorem isSurface_union_of_isSumPosition
    {k₁ k₂ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hs : IsSumPosition (k₁ 0) (k₂ 0) (k 0)) {F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hint₁ : ∀ p ∈ F₁ \ k₁.carrier, IsSurfaceAt F₁ p)
    (hedge₁ : ∀ p ∈ k₁.carrier, IsSurfaceWithEdgeAt F₁ k₁.carrier p)
    (hint₂ : ∀ p ∈ F₂ \ k₂.carrier, IsSurfaceAt F₂ p)
    (hedge₂ : ∀ p ∈ k₂.carrier, IsSurfaceWithEdgeAt F₂ k₂.carrier p) {η : ℝ} (hη : 0 < η)
    (h₁ : F₁ ∩ {q | -η < q 0} = planeDisc ∩ {q | -η < q 0})
    (h₂ : F₂ ∩ {q | q 0 < η} = planeDisc ∩ {q | q 0 < η}) :
    (∀ p ∈ (F₁ ∩ {q | q 0 ≤ 0} ∪ F₂ ∩ {q | 0 ≤ q 0}) \ k.carrier,
      IsSurfaceAt (F₁ ∩ {q | q 0 ≤ 0} ∪ F₂ ∩ {q | 0 ≤ q 0}) p) ∧
    ∀ p ∈ k.carrier,
      IsSurfaceWithEdgeAt (F₁ ∩ {q | q 0 ≤ 0} ∪ F₂ ∩ {q | 0 ≤ q 0}) k.carrier p := by
  set G : Set (EuclideanSpace ℝ (Fin 3)) := F₁ ∩ {q | q 0 ≤ 0} ∪ F₂ ∩ {q | 0 ≤ q 0} with hG
  have hcar : ∀ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, L.carrier = range (L 0) := by
    intro L
    ext x
    simp only [Link.mem_carrier, mem_range]
    constructor
    · rintro ⟨i, t, rfl⟩
      exact ⟨t, by rw [Subsingleton.elim i 0]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨0, t, rfl⟩
  have hk : k.carrier = k₁.carrier ∩ {p | p 0 ≤ 0} ∪ k₂.carrier ∩ {p | 0 ≤ p 0} := by
    rw [hcar k, hcar k₁, hcar k₂]
    exact hs.range_eq
  have hx0 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 0 := by fun_prop
  have hUm : IsOpen {q : EuclideanSpace ℝ (Fin 3) | q 0 < 0} := isOpen_lt hx0 continuous_const
  have hUp : IsOpen {q : EuclideanSpace ℝ (Fin 3) | 0 < q 0} := isOpen_lt continuous_const hx0
  have hU0 : IsOpen {q : EuclideanSpace ℝ (Fin 3) | -η < q 0 ∧ q 0 < η} :=
    (isOpen_lt continuous_const hx0).inter (isOpen_lt hx0 continuous_const)
  have hU₁ : IsOpen {q : EuclideanSpace ℝ (Fin 3) | -η < q 0} := isOpen_lt continuous_const hx0
  have hU₂ : IsOpen {q : EuclideanSpace ℝ (Fin 3) | q 0 < η} := isOpen_lt hx0 continuous_const
  -- the surface and the knot on the left, on the right and near the plane `x = 0`
  have hGm : F₁ ∩ {q | q 0 < 0} = G ∩ {q | q 0 < 0} := inter_neg_eq_union_inter F₁ F₂
  have hCm : k₁.carrier ∩ {q | q 0 < 0} = k.carrier ∩ {q | q 0 < 0} := by
    rw [hk]
    exact inter_neg_eq_union_inter _ _
  have hGp : F₂ ∩ {q | 0 < q 0} = G ∩ {q | 0 < q 0} := inter_pos_eq_union_inter F₁ F₂
  have hCp : k₂.carrier ∩ {q | 0 < q 0} = k.carrier ∩ {q | 0 < q 0} := by
    rw [hk]
    exact inter_pos_eq_union_inter _ _
  have hG0 : G ∩ {q | -η < q 0 ∧ q 0 < η} = planeDisc ∩ {q | -η < q 0 ∧ q 0 < η} :=
    union_inter_slab_eq h₁ h₂
  have hC0 : k.carrier ∩ {q | -η < q 0 ∧ q 0 < η} =
      planeCircle ∩ {q | -η < q 0 ∧ q 0 < η} := by
    rw [hk]
    exact union_inter_slab_eq (inter_eq_planeCircle_inter_of_flat hint₁ hedge₁ hU₁ h₁)
      (inter_eq_planeCircle_inter_of_flat hint₂ hedge₂ hU₂ h₂)
  constructor
  · rintro p ⟨hpG, hpk⟩
    rcases lt_trichotomy (p 0) 0 with h | h | h
    · have hpF : p ∈ F₁ ∩ {q | q 0 < 0} := by
        rw [hGm]
        exact ⟨hpG, h⟩
      have hpk₁ : p ∉ k₁.carrier := by
        intro hc
        have hc' : p ∈ k₁.carrier ∩ {q | q 0 < 0} := ⟨hc, h⟩
        rw [hCm] at hc'
        exact hpk hc'.1
      exact (hint₁ p ⟨hpF.1, hpk₁⟩).of_inter_eq hUm h hGm
    · have hp0 : p ∈ {q : EuclideanSpace ℝ (Fin 3) | -η < q 0 ∧ q 0 < η} := by
        rw [mem_ofPred_eq, h]
        exact ⟨by linarith, hη⟩
      have hpD : p ∈ G ∩ {q | -η < q 0 ∧ q 0 < η} := ⟨hpG, hp0⟩
      rw [hG0] at hpD
      have hlt : p 0 ^ 2 + p 1 ^ 2 < 1 := by
        refine lt_of_le_of_ne hpD.1.2 fun hne => hpk ?_
        have : p ∈ k.carrier ∩ {q | -η < q 0 ∧ q 0 < η} := by
          rw [hC0]
          exact ⟨⟨hne, hpD.1.1⟩, hp0⟩
        exact this.1
      have hV : IsOpen ({q : EuclideanSpace ℝ (Fin 3) | -η < q 0 ∧ q 0 < η} ∩
          {x : EuclideanSpace ℝ (Fin 3) | x 0 ^ 2 + x 1 ^ 2 < 1}) :=
        hU0.inter (isOpen_lt (by fun_prop) continuous_const)
      refine exists_chart_image_of_eq_plane hV ⟨hp0, hlt⟩ ?_
      ext x
      constructor
      · rintro ⟨hxG, hxU, hx1⟩
        have hx : x ∈ G ∩ {q | -η < q 0 ∧ q 0 < η} := ⟨hxG, hxU⟩
        rw [hG0] at hx
        exact ⟨hx.1.1, hxU, hx1⟩
      · rintro ⟨hx2, hxU, hx1⟩
        have hx : x ∈ G ∩ {q | -η < q 0 ∧ q 0 < η} := by
          rw [hG0]
          exact ⟨⟨hx2, le_of_lt hx1⟩, hxU⟩
        exact ⟨hx.1, hxU, hx1⟩
    · have hpF : p ∈ F₂ ∩ {q | 0 < q 0} := by
        rw [hGp]
        exact ⟨hpG, h⟩
      have hpk₂ : p ∉ k₂.carrier := by
        intro hc
        have hc' : p ∈ k₂.carrier ∩ {q | 0 < q 0} := ⟨hc, h⟩
        rw [hCp] at hc'
        exact hpk hc'.1
      exact (hint₂ p ⟨hpF.1, hpk₂⟩).of_inter_eq hUp h hGp
  · intro p hpk
    rcases lt_trichotomy (p 0) 0 with h | h | h
    · have hpk₁ : p ∈ k₁.carrier ∩ {q | q 0 < 0} := by
        rw [hCm]
        exact ⟨hpk, h⟩
      exact (hedge₁ p hpk₁.1).of_inter_eq hUm h hGm hCm
    · have hp0 : p ∈ {q : EuclideanSpace ℝ (Fin 3) | -η < q 0 ∧ q 0 < η} := by
        rw [mem_ofPred_eq, h]
        exact ⟨by linarith, hη⟩
      have hpC : p ∈ k.carrier ∩ {q | -η < q 0 ∧ q 0 < η} := ⟨hpk, hp0⟩
      rw [hC0] at hpC
      exact exists_chart_image_of_eq_disc hU0 hp0 (by rw [hpC.1.1]; exact one_ne_zero) hG0 hC0
    · have hpk₂ : p ∈ k₂.carrier ∩ {q | 0 < q 0} := by
        rw [hCp]
        exact ⟨hpk, h⟩
      exact (hedge₂ p hpk₂.1).of_inter_eq hUp h hGp hCp

/-! ### The topology of the boundary sum -/

section BoundarySum

variable {F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3))} {η : ℝ}

/-- A set which agrees with the flat unit disc on the half-space `x > -η` contains, of the
points of that half-space, exactly those of the disc. -/
theorem mem_iff_of_flat_right (h₁ : F₁ ∩ {q | -η < q 0} = planeDisc ∩ {q | -η < q 0})
    {x : EuclideanSpace ℝ (Fin 3)} (hx : -η < x 0) : x ∈ F₁ ↔ x ∈ planeDisc := by
  constructor
  · intro hxF
    have h : x ∈ F₁ ∩ {q | -η < q 0} := ⟨hxF, hx⟩
    rw [h₁] at h
    exact h.1
  · intro hxD
    have h : x ∈ F₁ ∩ {q | -η < q 0} := by
      rw [h₁]
      exact ⟨hxD, hx⟩
    exact h.1

/-- A set which agrees with the flat unit disc on the half-space `x < η` contains, of the points
of that half-space, exactly those of the disc. -/
theorem mem_iff_of_flat_left (h₂ : F₂ ∩ {q | q 0 < η} = planeDisc ∩ {q | q 0 < η})
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x 0 < η) : x ∈ F₂ ↔ x ∈ planeDisc := by
  constructor
  · intro hxF
    have h : x ∈ F₂ ∩ {q | q 0 < η} := ⟨hxF, hx⟩
    rw [h₂] at h
    exact h.1
  · intro hxD
    have h : x ∈ F₂ ∩ {q | q 0 < η} := by
      rw [h₂]
      exact ⟨hxD, hx⟩
    exact h.1

/-- **The Bruschlinsky group of a boundary sum.**  Let `F₁` and `F₂` be compact subsets of `ℝ³`
which agree with the flat unit disc of the plane `z = 0`, the first on the half-space `x > -η`
and the second on the half-space `x < η`.  Then the classes of maps to the circle on the union
of the part of `F₁` in `x ≤ 0` and the part of `F₂` in `x ≥ 0` are the pairs of classes on
`F₁` and on `F₂`: the two parts meet in a segment, and each `Fᵢ` is its part with a half-disc
attached along that segment. -/
theorem nonempty_linearEquiv_H1_union_of_flat (hk₁ : IsCompact F₁) (hk₂ : IsCompact F₂)
    (hη : 0 < η) (h₁ : F₁ ∩ {q | -η < q 0} = planeDisc ∩ {q | -η < q 0})
    (h₂ : F₂ ∩ {q | q 0 < η} = planeDisc ∩ {q | q 0 < η}) :
    Nonempty (Bruschlinsky.H1 ↥(F₁ ∩ {q | q 0 ≤ 0} ∪ F₂ ∩ {q | 0 ≤ q 0}) ≃ₗ[ℤ]
      Bruschlinsky.H1 ↥F₁ × Bruschlinsky.H1 ↥F₂) := by
  have hx0 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 0 := by fun_prop
  have hL : IsClosed {q : EuclideanSpace ℝ (Fin 3) | q 0 ≤ 0} :=
    isClosed_le hx0 continuous_const
  have hR : IsClosed {q : EuclideanSpace ℝ (Fin 3) | 0 ≤ q 0} :=
    isClosed_le continuous_const hx0
  -- the two half-discs and the segment along which the pieces meet
  have hcR : Convex ℝ {q : EuclideanSpace ℝ (Fin 3) | 0 ≤ q 0} :=
    convex_halfSpace_ge (EuclideanSpace.proj (0 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap.isLinear 0
  have hDm : Convex ℝ (planeDisc ∩ {q | q 0 ≤ 0}) :=
    convex_planeDisc.inter (convex_halfSpace_le (EuclideanSpace.proj (0 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap.isLinear 0)
  have hDp : Convex ℝ (planeDisc ∩ {q | 0 ≤ q 0}) := convex_planeDisc.inter hcR
  have hJconv : Convex ℝ ((planeDisc ∩ {q | q 0 ≤ 0}) ∩ {q | 0 ≤ q 0}) := hDm.inter hcR
  have h0L : (0 : EuclideanSpace ℝ (Fin 3)) ∈ {q : EuclideanSpace ℝ (Fin 3) | q 0 ≤ 0} :=
    le_of_eq (rfl : ((0 : EuclideanSpace ℝ (Fin 3)) 0 : ℝ) = 0)
  have h0R : (0 : EuclideanSpace ℝ (Fin 3)) ∈ {q : EuclideanSpace ℝ (Fin 3) | 0 ≤ q 0} :=
    le_of_eq (rfl : (0 : ℝ) = (0 : EuclideanSpace ℝ (Fin 3)) 0)
  have h0m : (0 : EuclideanSpace ℝ (Fin 3)) ∈ planeDisc ∩ {q | q 0 ≤ 0} :=
    ⟨zero_mem_planeDisc, h0L⟩
  have h0p : (0 : EuclideanSpace ℝ (Fin 3)) ∈ planeDisc ∩ {q | 0 ≤ q 0} :=
    ⟨zero_mem_planeDisc, h0R⟩
  have h0J : (0 : EuclideanSpace ℝ (Fin 3)) ∈ (planeDisc ∩ {q | q 0 ≤ 0}) ∩ {q | 0 ≤ q 0} :=
    ⟨h0m, h0R⟩
  have hcJ : ContractibleSpace ↥((planeDisc ∩ {q | q 0 ≤ 0}) ∩ {q | 0 ≤ q 0}) :=
    hJconv.contractibleSpace ⟨0, h0J⟩
  have hJ : ∀ {A B : Set (EuclideanSpace ℝ (Fin 3))},
      (∀ x : EuclideanSpace ℝ (Fin 3), x 0 = 0 → (x ∈ A ↔ x ∈ planeDisc)) →
      (∀ x : EuclideanSpace ℝ (Fin 3), x 0 = 0 → (x ∈ B ↔ x ∈ planeDisc)) →
      (A ∩ {q | q 0 ≤ 0}) ∩ (B ∩ {q | 0 ≤ q 0}) =
        (planeDisc ∩ {q | q 0 ≤ 0}) ∩ {q | 0 ≤ q 0} := by
    intro A B hA hB
    ext x
    constructor
    · rintro ⟨⟨hxA, hxL⟩, hxB, hxR⟩
      exact ⟨⟨(hA x (le_antisymm hxL hxR)).1 hxA, hxL⟩, hxR⟩
    · rintro ⟨⟨hxD, hxL⟩, hxR⟩
      have h0 : x 0 = 0 := le_antisymm hxL hxR
      exact ⟨⟨(hA x h0).2 hxD, hxL⟩, (hB x h0).2 hxD, hxR⟩
  have hA₁ : ∀ x : EuclideanSpace ℝ (Fin 3), x 0 = 0 → (x ∈ F₁ ↔ x ∈ planeDisc) :=
    fun x hx => mem_iff_of_flat_right h₁ (by rw [hx]; linarith)
  have hA₂ : ∀ x : EuclideanSpace ℝ (Fin 3), x 0 = 0 → (x ∈ F₂ ↔ x ∈ planeDisc) :=
    fun x hx => mem_iff_of_flat_left h₂ (by rw [hx]; exact hη)
  have hsplit : ∀ A : Set (EuclideanSpace ℝ (Fin 3)),
      A ∩ {q | q 0 ≤ 0} ∪ A ∩ {q | 0 ≤ q 0} = A := by
    intro A
    ext x
    constructor
    · rintro (hx | hx)
      · exact hx.1
      · exact hx.1
    · intro hx
      rcases le_total (x 0) 0 with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  -- the half-discs of the two surfaces
  have hQ₁ : F₁ ∩ {q | 0 ≤ q 0} = planeDisc ∩ {q | 0 ≤ q 0} := by
    ext x
    constructor
    · rintro ⟨hxF, hxR⟩
      have hxR' : (0 : ℝ) ≤ x 0 := hxR
      exact ⟨(mem_iff_of_flat_right h₁ (by linarith)).1 hxF, hxR⟩
    · rintro ⟨hxD, hxR⟩
      have hxR' : (0 : ℝ) ≤ x 0 := hxR
      exact ⟨(mem_iff_of_flat_right h₁ (by linarith)).2 hxD, hxR⟩
  have hP₂ : F₂ ∩ {q | q 0 ≤ 0} = planeDisc ∩ {q | q 0 ≤ 0} := by
    ext x
    constructor
    · rintro ⟨hxF, hxL⟩
      have hxL' : x 0 ≤ 0 := hxL
      exact ⟨(mem_iff_of_flat_left h₂ (by linarith)).1 hxF, hxL⟩
    · rintro ⟨hxD, hxL⟩
      have hxL' : x 0 ≤ 0 := hxL
      exact ⟨(mem_iff_of_flat_left h₂ (by linarith)).2 hxD, hxL⟩
  have hcQ₁ : ContractibleSpace ↥(F₁ ∩ {q | 0 ≤ q 0}) := by
    rw [hQ₁]
    exact hDp.contractibleSpace ⟨0, h0p⟩
  have hcP₂ : ContractibleSpace ↥(F₂ ∩ {q | q 0 ≤ 0}) := by
    rw [hP₂]
    exact hDm.contractibleSpace ⟨0, h0m⟩
  have hc : ContractibleSpace ↥((F₁ ∩ {q | q 0 ≤ 0}) ∩ (F₂ ∩ {q | 0 ≤ q 0})) := by
    rw [hJ hA₁ hA₂]
    exact hcJ
  have hc₁ : ContractibleSpace ↥((F₁ ∩ {q | q 0 ≤ 0}) ∩ (F₁ ∩ {q | 0 ≤ q 0})) := by
    rw [hJ hA₁ hA₁]
    exact hcJ
  have hc₂ : ContractibleSpace ↥((F₂ ∩ {q | 0 ≤ q 0}) ∩ (F₂ ∩ {q | q 0 ≤ 0})) := by
    rw [inter_comm, hJ hA₂ hA₂]
    exact hcJ
  -- the three decompositions
  let e : Bruschlinsky.H1 ↥(F₁ ∩ {q | q 0 ≤ 0} ∪ F₂ ∩ {q | 0 ≤ q 0}) ≃ₗ[ℤ]
      Bruschlinsky.H1 ↥(F₁ ∩ {q | q 0 ≤ 0}) × Bruschlinsky.H1 ↥(F₂ ∩ {q | 0 ≤ q 0}) :=
    LinearEquiv.ofBijective
      ((Bruschlinsky.pullback (⟨Set.inclusion Set.subset_union_left,
          continuous_inclusion Set.subset_union_left⟩ :
          C(↥(F₁ ∩ {q | q 0 ≤ 0}), ↥(F₁ ∩ {q | q 0 ≤ 0} ∪ F₂ ∩ {q | 0 ≤ q 0})))).prod
        (Bruschlinsky.pullback (⟨Set.inclusion Set.subset_union_right,
          continuous_inclusion Set.subset_union_right⟩ :
          C(↥(F₂ ∩ {q | 0 ≤ q 0}), ↥(F₁ ∩ {q | q 0 ≤ 0} ∪ F₂ ∩ {q | 0 ≤ q 0})))))
      (Bruschlinsky.bijective_pullback_inclusion_union (hk₁.inter_right hL)
        (hk₂.inter_right hR) hc)
  let e₁ : Bruschlinsky.H1 ↥(F₁ ∩ {q | q 0 ≤ 0} ∪ F₁ ∩ {q | 0 ≤ q 0}) ≃ₗ[ℤ]
      Bruschlinsky.H1 ↥(F₁ ∩ {q | q 0 ≤ 0}) :=
    LinearEquiv.ofBijective _
      (Bruschlinsky.bijective_pullback_inclusion_union_left (hk₁.inter_right hL)
        (hk₁.inter_right hR) hc₁ hcQ₁)
  let e₂ : Bruschlinsky.H1 ↥(F₂ ∩ {q | 0 ≤ q 0} ∪ F₂ ∩ {q | q 0 ≤ 0}) ≃ₗ[ℤ]
      Bruschlinsky.H1 ↥(F₂ ∩ {q | 0 ≤ q 0}) :=
    LinearEquiv.ofBijective _
      (Bruschlinsky.bijective_pullback_inclusion_union_left (hk₂.inter_right hR)
        (hk₂.inter_right hL) hc₂ hcP₂)
  let c₁ : Bruschlinsky.H1 ↥F₁ ≃ₗ[ℤ]
      Bruschlinsky.H1 ↥(F₁ ∩ {q | q 0 ≤ 0} ∪ F₁ ∩ {q | 0 ≤ q 0}) :=
    Bruschlinsky.pullbackEquiv (Homeomorph.setCongr (hsplit F₁))
  let c₂ : Bruschlinsky.H1 ↥F₂ ≃ₗ[ℤ]
      Bruschlinsky.H1 ↥(F₂ ∩ {q | 0 ≤ q 0} ∪ F₂ ∩ {q | q 0 ≤ 0}) :=
    Bruschlinsky.pullbackEquiv (Homeomorph.setCongr ((union_comm _ _).trans (hsplit F₂)))
  exact ⟨e.trans (LinearEquiv.prodCongr (c₁.trans e₁).symm (c₂.trans e₂).symm)⟩

/-- A connected set which agrees with the flat unit disc on the half-space `x > -η` has a
connected part in the half-space `x ≤ 0`: pushing the points with `x > 0` to the plane `x = 0`
retracts the set onto that part. -/
theorem isConnected_inter_nonpos_of_flat (hconn : IsConnected F₁) (hη : 0 < η)
    (h₁ : F₁ ∩ {q | -η < q 0} = planeDisc ∩ {q | -η < q 0}) :
    IsConnected (F₁ ∩ {q | q 0 ≤ 0}) := by
  set r : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun q => !₂[min (q 0) 0, q 1, q 2] with hr
  have hrc : Continuous r := by
    have h0 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => min (q 0) 0 :=
      (show Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 0 by fun_prop).min continuous_const
    have h1 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 1 := by fun_prop
    have h2 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 2 := by fun_prop
    rw [hr]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hfix : ∀ q : EuclideanSpace ℝ (Fin 3), q 0 ≤ 0 → r q = q := by
    intro q hq
    ext i
    fin_cases i
    · show min (q 0) 0 = q 0
      exact min_eq_left hq
    · rfl
    · rfl
  have himg : r '' F₁ = F₁ ∩ {q | q 0 ≤ 0} := by
    apply Subset.antisymm
    · rintro _ ⟨q, hq, rfl⟩
      rcases le_or_gt (q 0) 0 with h | h
      · rw [hfix q h]
        exact ⟨hq, h⟩
      · obtain ⟨hq2, hq1⟩ := (mem_iff_of_flat_right h₁ (by linarith)).1 hq
        have e0 : r q 0 = 0 := by
          show min (q 0) 0 = 0
          exact min_eq_right h.le
        have e1 : r q 1 = q 1 := rfl
        have e2 : r q 2 = q 2 := rfl
        refine ⟨(mem_iff_of_flat_right h₁ (by rw [e0]; linarith)).2 ⟨by rw [e2]; exact hq2, ?_⟩,
          le_of_eq e0⟩
        rw [e0, e1]
        nlinarith [sq_nonneg (q 0)]
    · rintro q ⟨hq, hqL⟩
      exact ⟨q, hq, hfix q hqL⟩
  rw [← himg]
  exact hconn.image r hrc.continuousOn

/-- A connected set which agrees with the flat unit disc on the half-space `x < η` has a
connected part in the half-space `x ≥ 0`. -/
theorem isConnected_inter_nonneg_of_flat (hconn : IsConnected F₂) (hη : 0 < η)
    (h₂ : F₂ ∩ {q | q 0 < η} = planeDisc ∩ {q | q 0 < η}) :
    IsConnected (F₂ ∩ {q | 0 ≤ q 0}) := by
  set r : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun q => !₂[max (q 0) 0, q 1, q 2] with hr
  have hrc : Continuous r := by
    have h0 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => max (q 0) 0 :=
      (show Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 0 by fun_prop).max continuous_const
    have h1 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 1 := by fun_prop
    have h2 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 2 := by fun_prop
    rw [hr]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hfix : ∀ q : EuclideanSpace ℝ (Fin 3), 0 ≤ q 0 → r q = q := by
    intro q hq
    ext i
    fin_cases i
    · show max (q 0) 0 = q 0
      exact max_eq_left hq
    · rfl
    · rfl
  have himg : r '' F₂ = F₂ ∩ {q | 0 ≤ q 0} := by
    apply Subset.antisymm
    · rintro _ ⟨q, hq, rfl⟩
      rcases le_or_gt 0 (q 0) with h | h
      · rw [hfix q h]
        exact ⟨hq, h⟩
      · obtain ⟨hq2, hq1⟩ := (mem_iff_of_flat_left h₂ (by linarith)).1 hq
        have e0 : r q 0 = 0 := by
          show max (q 0) 0 = 0
          exact max_eq_right h.le
        have e1 : r q 1 = q 1 := rfl
        have e2 : r q 2 = q 2 := rfl
        refine ⟨(mem_iff_of_flat_left h₂ (by rw [e0]; exact hη)).2 ⟨by rw [e2]; exact hq2, ?_⟩,
          le_of_eq e0.symm⟩
        rw [e0, e1]
        nlinarith [sq_nonneg (q 0)]
    · rintro q ⟨hq, hqR⟩
      exact ⟨q, hq, hfix q hqR⟩
  rw [← himg]
  exact hconn.image r hrc.continuousOn

/-- The boundary sum of two compact connected sets which agree with the flat unit disc near the
plane `x = 0` is compact and connected. -/
theorem isCompact_isConnected_union_of_flat (hk₁ : IsCompact F₁) (hk₂ : IsCompact F₂)
    (hn₁ : IsConnected F₁) (hn₂ : IsConnected F₂) (hη : 0 < η)
    (h₁ : F₁ ∩ {q | -η < q 0} = planeDisc ∩ {q | -η < q 0})
    (h₂ : F₂ ∩ {q | q 0 < η} = planeDisc ∩ {q | q 0 < η}) :
    IsCompact (F₁ ∩ {q | q 0 ≤ 0} ∪ F₂ ∩ {q | 0 ≤ q 0}) ∧
      IsConnected (F₁ ∩ {q | q 0 ≤ 0} ∪ F₂ ∩ {q | 0 ≤ q 0}) := by
  have hx0 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 0 := by fun_prop
  have hL : IsClosed {q : EuclideanSpace ℝ (Fin 3) | q 0 ≤ 0} :=
    isClosed_le hx0 continuous_const
  have hR : IsClosed {q : EuclideanSpace ℝ (Fin 3) | 0 ≤ q 0} :=
    isClosed_le continuous_const hx0
  have h00 : ((0 : EuclideanSpace ℝ (Fin 3)) 0 : ℝ) = 0 := rfl
  refine ⟨(hk₁.inter_right hL).union (hk₂.inter_right hR), IsConnected.union ⟨0, ?_, ?_⟩
    (isConnected_inter_nonpos_of_flat hn₁ hη h₁) (isConnected_inter_nonneg_of_flat hn₂ hη h₂)⟩
  · exact ⟨(mem_iff_of_flat_right h₁ (by rw [h00]; linarith)).2 zero_mem_planeDisc,
      le_of_eq h00⟩
  · exact ⟨(mem_iff_of_flat_left h₂ (by rw [h00]; exact hη)).2 zero_mem_planeDisc,
      le_of_eq h00.symm⟩

end BoundarySum

/-! ### Normal fields on flat pieces -/

section Normal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Orthogonality to curves is a local condition.**  Let `ν` be orthogonal to the velocities of
the curves of `F`.  If a set `G` lies in `F` on an open set `U`, then `ν` is orthogonal to the
velocity of every curve of `G` that starts in `U`. -/
theorem inner_eq_zero_of_inter_subset {F G U : Set E} {ν : E → E}
    (hν : ∀ (γ : ℝ → E) (w : E), (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Ici 0) 0 →
      inner ℝ (ν (γ 0)) w = 0)
    (hU : IsOpen U) (hGU : G ∩ U ⊆ F) {γ : ℝ → E} {w : E} (hγ : ∀ s, 0 ≤ s → γ s ∈ G)
    (hw : HasDerivWithinAt γ w (Ici 0) 0) (h0 : γ 0 ∈ U) : inner ℝ (ν (γ 0)) w = 0 := by
  have hcont : ContinuousWithinAt γ (Ici 0) 0 := hw.continuousWithinAt
  have hpre : γ ⁻¹' U ∈ 𝓝[Ici 0] (0 : ℝ) := hcont (hU.mem_nhds h0)
  obtain ⟨c, hc, hcU⟩ := (mem_nhdsGE_iff_exists_Ico_subset' (zero_lt_one' ℝ)).1 hpre
  have hc0 : (0 : ℝ) < c := hc
  have hslow : HasDerivAt (fun s : ℝ => c / 2 * (s / (1 + s ^ 2))) (c / 2) 0 :=
    hasDerivAt_slowParam (c / 2)
  have hmaps : MapsTo (fun s : ℝ => c / 2 * (s / (1 + s ^ 2))) (Ici 0) (Ici 0) :=
    fun s hs => (slowParam_mem (by positivity) hs).1
  have hz : c / 2 * ((0 : ℝ) / (1 + (0 : ℝ) ^ 2)) = 0 := by simp
  have hw' : HasDerivWithinAt γ w (Ici 0) (c / 2 * ((0 : ℝ) / (1 + (0 : ℝ) ^ 2))) := by
    rw [hz]
    exact hw
  have hcomp : HasDerivWithinAt (γ ∘ fun s : ℝ => c / 2 * (s / (1 + s ^ 2))) ((c / 2) • w)
      (Ici 0) 0 := hw'.scomp 0 hslow.hasDerivWithinAt hmaps
  have hmem : ∀ s : ℝ, 0 ≤ s → (γ ∘ fun s : ℝ => c / 2 * (s / (1 + s ^ 2))) s ∈ F := by
    intro s hs
    obtain ⟨h1, h2⟩ := slowParam_mem (δ := c / 2) (by positivity) hs
    exact hGU ⟨hγ _ h1, hcU ⟨h1, by linarith⟩⟩
  have h := hν _ _ hmem hcomp
  rw [Function.comp_apply, hz, inner_smul_right] at h
  rcases mul_eq_zero.1 h with h | h
  · linarith
  · exact h

/-- **The normal is orthogonal to the chords of a convex piece.**  If `ν` is orthogonal to the
velocities of the curves of `F`, and `C` is a convex subset of `F`, then `ν p` is orthogonal to
`q - p` for all points `p` and `q` of `C`. -/
theorem inner_sub_eq_zero_of_convex {F C : Set E} {ν : E → E}
    (hν : ∀ (γ : ℝ → E) (w : E), (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Ici 0) 0 →
      inner ℝ (ν (γ 0)) w = 0)
    (hC : Convex ℝ C) (hCF : C ⊆ F) {p q : E} (hp : p ∈ C) (hq : q ∈ C) :
    inner ℝ (ν p) (q - p) = 0 := by
  have hd : HasDerivAt (fun s : ℝ => p + ((1 : ℝ) * (s / (1 + s ^ 2))) • (q - p))
      ((1 : ℝ) • (q - p)) 0 := ((hasDerivAt_slowParam 1).smul_const (q - p)).const_add p
  have hmem : ∀ s : ℝ, 0 ≤ s → p + ((1 : ℝ) * (s / (1 + s ^ 2))) • (q - p) ∈ F := by
    intro s hs
    obtain ⟨h1, h2⟩ := slowParam_mem (δ := 1) zero_le_one hs
    exact hCF (hC.add_smul_sub_mem hp hq ⟨h1, h2⟩)
  have h := hν _ _ hmem hd.hasDerivWithinAt
  simpa using h

end Normal

/-- **The normal of a flat piece.**  Let a two-sided spanning surface `F` contain a convex set
`C` which contains the origin, a point `(0, a, 0)` and a point `(b, 0, 0)` with `a` and `b` not
zero.  Then `F` has a normal field which, at every point of `C`, is the vertical unit vector
`(0, 0, 1)`: a normal field is vertical along `C`, with a constant sign as `C` is connected, and
the opposite field is a normal field too. -/
theorem IsOrientedSpan.exists_normal_eq_single_of_convex {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (h : IsOrientedSpan L F ν)
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : Convex ℝ C) (hCF : C ⊆ F)
    (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ C) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (haC : (!₂[0, a, 0] : EuclideanSpace ℝ (Fin 3)) ∈ C)
    (hbC : (!₂[b, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ C) :
    ∃ ν' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsOrientedSpan L F ν' ∧ ∀ p ∈ C, ν' p = EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  have key : ∀ v w : EuclideanSpace ℝ (Fin 3),
      inner ℝ v w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := fun v w => by
    simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
  -- on `C` the normal is vertical
  have hvert : ∀ p ∈ C, ν p 0 = 0 ∧ ν p 1 = 0 ∧ (ν p 2 = 1 ∨ ν p 2 = -1) := by
    intro p hp
    have e0 := inner_sub_eq_zero_of_convex h.inner_eq_zero hC hCF hp h0
    have ea := inner_sub_eq_zero_of_convex h.inner_eq_zero hC hCF hp haC
    have eb := inner_sub_eq_zero_of_convex h.inner_eq_zero hC hCF hp hbC
    rw [key] at e0 ea eb
    have e0' : ν p 0 * (0 - p 0) + ν p 1 * (0 - p 1) + ν p 2 * (0 - p 2) = 0 := e0
    have ea' : ν p 0 * (0 - p 0) + ν p 1 * (a - p 1) + ν p 2 * (0 - p 2) = 0 := ea
    have eb' : ν p 0 * (b - p 0) + ν p 1 * (0 - p 1) + ν p 2 * (0 - p 2) = 0 := eb
    have h1 : ν p 1 = 0 := by
      have : ν p 1 * a = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right ha
    have h2 : ν p 0 = 0 := by
      have : ν p 0 * b = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right hb
    have hn : inner ℝ (ν p) (ν p) = 1 := by
      rw [real_inner_self_eq_norm_sq, h.norm_eq_one p (hCF hp), one_pow]
    rw [key, h1, h2] at hn
    refine ⟨h2, h1, mul_self_eq_one_iff.1 ?_⟩
    linarith
  have hf : ContinuousOn (fun p => ν p 2) C :=
    (EuclideanSpace.proj (2 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp_continuousOn (h.continuousOn.mono hCF)
  have hsingle : ∀ v : EuclideanSpace ℝ (Fin 3), v 0 = 0 → v 1 = 0 → v 2 = 1 →
      v = EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    intro v h0 h1 h2
    ext i
    fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
  by_cases hall : ∀ p ∈ C, ν p 2 = 1
  · exact ⟨ν, h, fun p hp => hsingle _ (hvert p hp).1 (hvert p hp).2.1 (hall p hp)⟩
  · push Not at hall
    obtain ⟨p₁, hp₁, hne₁⟩ := hall
    have hm₁ : ν p₁ 2 = -1 := (hvert p₁ hp₁).2.2.resolve_left hne₁
    have hall' : ∀ p ∈ C, ν p 2 = -1 := by
      intro p₂ hp₂
      refine (hvert p₂ hp₂).2.2.resolve_left fun hone => ?_
      have hivt := hC.isPreconnected.intermediate_value hp₁ hp₂ hf
      have hmem : (0 : ℝ) ∈ Icc (ν p₁ 2) (ν p₂ 2) := by
        rw [hm₁, hone]
        constructor <;> norm_num
      obtain ⟨p₃, hp₃, hz⟩ := hivt hmem
      have hz' : ν p₃ 2 = 0 := hz
      rcases (hvert p₃ hp₃).2.2 with h3 | h3
      · rw [hz'] at h3
        norm_num at h3
      · rw [hz'] at h3
        norm_num at h3
    refine ⟨fun p => -ν p, h.neg, fun p hp => hsingle _ ?_ ?_ ?_⟩
    · rw [PiLp.neg_apply, (hvert p hp).1, neg_zero]
    · rw [PiLp.neg_apply, (hvert p hp).2.1, neg_zero]
    · rw [PiLp.neg_apply, hall' p hp, neg_neg]

/-! ### The boundary sum is a two-sided spanning surface -/

/-- **The boundary sum of two two-sided spanning surfaces.**  Let the knots `k₁`, `k₂`, `k` of
`ℝ³` be in sum position, and let `G₁` and `G₂` be two-sided spanning surfaces of `k₁` and `k₂`
which agree with the flat unit disc of the plane `z = 0`, the first on the half-space `x > -δ`
and the second on the half-space `x < δ`.  Then the union of the part of `G₁` in `x ≤ 0` and the
part of `G₂` in `x ≥ 0` is a two-sided spanning surface of `k`, and the classes of maps to the
circle on it are the pairs of classes on `G₁` and on `G₂`.  The normal field is the vertical one
near the plane `x = 0`, where the two surfaces are flat, and is a normal field of `G₁` on the
left and of `G₂` on the right. -/
theorem IsSumPosition.exists_isOrientedSpan_glue
    {k₁ k₂ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsSumPosition (k₁ 0) (k₂ 0) (k 0)) {G₁ G₂ : Set (EuclideanSpace ℝ (Fin 3))}
    {ν₁ ν₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h₁ : IsOrientedSpan k₁ G₁ ν₁) (h₂ : IsOrientedSpan k₂ G₂ ν₂) {δ : ℝ} (hδ : 0 < δ)
    (hG₁ : G₁ ∩ {p | -δ < p 0} = planeDisc ∩ {p | -δ < p 0})
    (hG₂ : G₂ ∩ {p | p 0 < δ} = planeDisc ∩ {p | p 0 < δ}) :
    ∃ ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsOrientedSpan k (G₁ ∩ {p | p 0 ≤ 0} ∪ G₂ ∩ {p | 0 ≤ p 0}) ν ∧
      Nonempty (Bruschlinsky.H1 ↥(G₁ ∩ {p | p 0 ≤ 0} ∪ G₂ ∩ {p | 0 ≤ p 0}) ≃ₗ[ℤ]
        Bruschlinsky.H1 ↥G₁ × Bruschlinsky.H1 ↥G₂) := by
  have hx0 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 0 := by fun_prop
  have hL : IsClosed {q : EuclideanSpace ℝ (Fin 3) | q 0 ≤ 0} :=
    isClosed_le hx0 continuous_const
  have hR : IsClosed {q : EuclideanSpace ℝ (Fin 3) | 0 ≤ q 0} :=
    isClosed_le continuous_const hx0
  have hUm : IsOpen {q : EuclideanSpace ℝ (Fin 3) | q 0 < 0} := isOpen_lt hx0 continuous_const
  have hUp : IsOpen {q : EuclideanSpace ℝ (Fin 3) | 0 < q 0} := isOpen_lt continuous_const hx0
  have hU0 : IsOpen {q : EuclideanSpace ℝ (Fin 3) | -δ < q 0 ∧ q 0 < δ} :=
    (isOpen_lt continuous_const hx0).inter (isOpen_lt hx0 continuous_const)
  -- the flat pieces of the two surfaces
  have hC₁ : Convex ℝ (planeDisc ∩ {p | -δ < p 0}) :=
    convex_planeDisc.inter (convex_halfSpace_gt
      (EuclideanSpace.proj (0 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap.isLinear (-δ))
  have hC₂ : Convex ℝ (planeDisc ∩ {p | p 0 < δ}) :=
    convex_planeDisc.inter (convex_halfSpace_lt
      (EuclideanSpace.proj (0 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap.isLinear δ)
  have hsub₁ : planeDisc ∩ {p | -δ < p 0} ⊆ G₁ := fun p hp =>
    (mem_iff_of_flat_right hG₁ hp.2).2 hp.1
  have hsub₂ : planeDisc ∩ {p | p 0 < δ} ⊆ G₂ := fun p hp =>
    (mem_iff_of_flat_left hG₂ hp.2).2 hp.1
  set t : ℝ := min δ 1 / 2 with ht
  have hmin : 0 < min δ 1 := lt_min hδ one_pos
  have ht0 : 0 < t := by positivity
  have htδ : t < δ := by
    have := min_le_left δ 1
    rw [ht]
    linarith
  have ht1 : t < 1 := by
    have := min_le_right δ 1
    rw [ht]
    linarith
  have hz₁ : (0 : EuclideanSpace ℝ (Fin 3)) ∈ planeDisc ∩ {p | -δ < p 0} :=
    ⟨zero_mem_planeDisc, (by linarith : -δ < (0 : ℝ))⟩
  have hz₂ : (0 : EuclideanSpace ℝ (Fin 3)) ∈ planeDisc ∩ {p | p 0 < δ} :=
    ⟨zero_mem_planeDisc, hδ⟩
  have haD : (!₂[0, 1 / 2, 0] : EuclideanSpace ℝ (Fin 3)) ∈ planeDisc := by
    refine ⟨rfl, ?_⟩
    show (0 : ℝ) ^ 2 + (1 / 2) ^ 2 ≤ 1
    norm_num
  have ha₁ : (!₂[0, 1 / 2, 0] : EuclideanSpace ℝ (Fin 3)) ∈ planeDisc ∩ {p | -δ < p 0} :=
    ⟨haD, (by linarith : -δ < (0 : ℝ))⟩
  have ha₂ : (!₂[0, 1 / 2, 0] : EuclideanSpace ℝ (Fin 3)) ∈ planeDisc ∩ {p | p 0 < δ} :=
    ⟨haD, hδ⟩
  have hb₁ : (!₂[-t, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ planeDisc ∩ {p | -δ < p 0} := by
    refine ⟨⟨rfl, ?_⟩, (by linarith : -δ < -t)⟩
    show (-t) ^ 2 + (0 : ℝ) ^ 2 ≤ 1
    nlinarith
  have hb₂ : (!₂[t, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ planeDisc ∩ {p | p 0 < δ} := by
    refine ⟨⟨rfl, ?_⟩, htδ⟩
    show t ^ 2 + (0 : ℝ) ^ 2 ≤ 1
    nlinarith
  -- normal fields that are vertical on the flat pieces
  obtain ⟨μ₁, hμ₁, hμ₁e⟩ := h₁.exists_normal_eq_single_of_convex hC₁ hsub₁ hz₁
    (a := 1 / 2) (b := -t) (by norm_num) (by linarith) ha₁ hb₁
  obtain ⟨μ₂, hμ₂, hμ₂e⟩ := h₂.exists_normal_eq_single_of_convex hC₂ hsub₂ hz₂
    (a := 1 / 2) (b := t) (by norm_num) (by linarith) ha₂ hb₂
  obtain ⟨hcomp, hconn⟩ := isCompact_isConnected_union_of_flat h₁.isCompact h₂.isCompact
    h₁.isConnected h₂.isConnected hδ hG₁ hG₂
  obtain ⟨hint, hedge⟩ := isSurface_union_of_isSumPosition h h₁.isSurfaceAt
    h₁.isSurfaceWithEdgeAt h₂.isSurfaceAt h₂.isSurfaceWithEdgeAt hδ hG₁ hG₂
  refine ⟨fun p => if p 0 ≤ 0 then μ₁ p else μ₂ p, ?_,
    nonempty_linearEquiv_H1_union_of_flat h₁.isCompact h₂.isCompact hδ hG₁ hG₂⟩
  -- the glued field on the two parts
  have hνA : ∀ p ∈ G₁ ∩ {p | p 0 ≤ 0}, (if p 0 ≤ 0 then μ₁ p else μ₂ p) = μ₁ p :=
    fun p hp => if_pos hp.2
  have hνB : ∀ p ∈ G₂ ∩ {p | 0 ≤ p 0}, (if p 0 ≤ 0 then μ₁ p else μ₂ p) = μ₂ p := by
    intro p hp
    have hp2 : (0 : ℝ) ≤ p 0 := hp.2
    rcases eq_or_lt_of_le hp2 with h0 | h0
    · have hpD : p ∈ planeDisc := (mem_iff_of_flat_left hG₂ (by rw [← h0]; exact hδ)).1 hp.1
      rw [if_pos (le_of_eq h0.symm), hμ₁e p ⟨hpD, (by rw [← h0]; linarith : -δ < p 0)⟩,
        hμ₂e p ⟨hpD, (by rw [← h0]; exact hδ : p 0 < δ)⟩]
    · exact if_neg (not_le.2 h0)
  refine ⟨hcomp, hconn, hint, hedge, ?_, ?_, ?_⟩
  · refine ContinuousOn.union_of_isClosed ?_ ?_ (h₁.isClosed.inter hL) (h₂.isClosed.inter hR)
    · exact (hμ₁.continuousOn.mono inter_subset_left).congr hνA
    · exact (hμ₂.continuousOn.mono inter_subset_left).congr hνB
  · rintro p (hp | hp)
    · rw [hνA p hp]
      exact hμ₁.norm_eq_one p hp.1
    · rw [hνB p hp]
      exact hμ₂.norm_eq_one p hp.1
  · intro γ w hγ hw
    rcases lt_trichotomy (γ 0 0) 0 with h0 | h0 | h0
    · rw [if_pos h0.le]
      refine inner_eq_zero_of_inter_subset hμ₁.inner_eq_zero hUm ?_ hγ hw h0
      rw [← inter_neg_eq_union_inter]
      exact inter_subset_left
    · have hp0 : γ 0 ∈ {q : EuclideanSpace ℝ (Fin 3) | -δ < q 0 ∧ q 0 < δ} := by
        rw [mem_ofPred_eq, h0]
        exact ⟨by linarith, hδ⟩
      have hpG : γ 0 ∈ (G₁ ∩ {p | p 0 ≤ 0} ∪ G₂ ∩ {p | 0 ≤ p 0}) ∩
          {q | -δ < q 0 ∧ q 0 < δ} := ⟨hγ 0 le_rfl, hp0⟩
      rw [union_inter_slab_eq hG₁ hG₂] at hpG
      rw [if_pos h0.le, hμ₁e _ ⟨hpG.1, hp0.1⟩]
      refine inner_eq_zero_of_inter_subset (F := planeDisc)
        (ν := fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
        (fun γ w hγ hw => (planeDisc_velocity hγ hw 1).1) hU0 ?_ hγ hw hp0
      rw [union_inter_slab_eq hG₁ hG₂]
      exact inter_subset_left
    · rw [if_neg (not_le.2 h0)]
      refine inner_eq_zero_of_inter_subset hμ₂.inner_eq_zero hUp ?_ hγ hw h0
      rw [← inter_pos_eq_union_inter]
      exact inter_subset_left

end Knot
