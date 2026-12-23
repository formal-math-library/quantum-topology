/-
The exterior of a link as an oriented manifold with boundary, and spaces glued from two copies
of it.
-/
import Canon.Knot.Sphere
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.Knot.TubeExteriorBoundary
import Canon.Lemmas.Knot.TubeExteriorManifold
import Canon.Lemmas.Knot.TubeUnique
import Canon.Lemmas.Manifold.DoubleModels
import Canon.Lemmas.Surgery.UnknotSolidTorus
import Canon.Lemmas.TopManifold.Double
import Canon.Lemmas.TopManifold.DoubleOrientation
import Canon.Lemmas.Topology.NotHomeomorph
import Canon.Lemmas.Topology.SphereDouble
import Canon.TopManifold.Double

/-!
# The exterior of a link and its two glued copies

Let `T` be a tube of a link `L` in a Hausdorff 3-manifold `M`, and let `E = T.exterior` be its
exterior, a 3-manifold with boundary whose boundary is the union of the boundary tori.

## Main statements

* `Knot.Tube.isOpenEmbedding_interior_exterior`: the interior `E ∖ ∂E` is an open subspace of
  `M`, the complement of the closed tube.
* `Knot.Tube.exists_rOrientation_interior`, `Knot.Tube.rOrientation_interior_unique`: every
  `R`-orientation of `M` restricts to exactly one `R`-orientation of the interior of `E`.
* `Knot.Tube.isGluedDouble_quotient`: the quotient of two copies of `E` by the identification of
  the boundary points is glued from two copies of `E` along the boundary.
* `TopManifold.IsGluedDouble.comp_homeomorph`, `Knot.Tube.exists_homeomorph_of_isGluedDouble`:
  spaces glued from two copies of the exteriors of two tubes of one link are homeomorphic.
* `Knot.Tube.nonempty_homeomorph_sphere_prod_circle`: two copies of the exterior of the great
  circle of the 3-sphere glued along the boundary form `S² × S¹`, which is not the 3-sphere
  (`Knot.Tube.isEmpty_homeomorph_sphere_of_isGluedDouble`).
* `TopManifold.ROrientation.val_ne_neg_val_of_mem_source`: over a ring with `-1 ≠ 1` the values
  of an `R`-orientation differ from their negatives.
* `Knot.Tube.isDouble_sum_iff_of_fin_zero`: for the link with no components the exterior is the
  whole manifold, and its double is two disjoint copies with opposite orientations.
-/

open AlgebraicTopology Set Topology
open scoped Manifold

universe u v

namespace TopManifold

/-- A space glued from two copies of `M` along the boundary is glued from two copies of any
space homeomorphic to `M`: a homeomorphism carries the boundary onto the boundary. -/
theorem IsGluedDouble.comp_homeomorph {n : ℕ} [NeZero n] {M M' N : Type*} [TopologicalSpace M]
    [TopologicalSpace M'] [TopologicalSpace N] {j₁ j₂ : M → N} (h : IsGluedDouble n j₁ j₂)
    (φ : M' ≃ₜ M) : IsGluedDouble n (j₁ ∘ φ) (j₂ ∘ φ) := by
  refine ⟨h.1.comp φ.isClosedEmbedding, h.2.1.comp φ.isClosedEmbedding, ?_, fun x y => ?_⟩
  · rw [φ.surjective.range_comp, φ.surjective.range_comp]
    exact h.2.2.1
  · rw [Function.comp_apply, Function.comp_apply, h.2.2.2, φ.injective.eq_iff,
      ← image_boundary (n := n) φ, φ.injective.mem_set_image]

/-- Over a ring with `-1 ≠ 1`, for instance over the integers, the value of an `R`-orientation
of a Hausdorff space at a point of a chart domain differs from its negative. -/
theorem ROrientation.val_ne_neg_val_of_mem_source {R : Type} [CommRing R] {n : ℕ} {X : Type}
    [TopologicalSpace X] [T2Space X] (h2 : (-1 : R) ≠ 1) (ν : ROrientation R n X)
    (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n))) {x : X} (hx : x ∈ e.source) :
    (ν.toFun x).val ≠ -(ν.toFun x).val := by
  obtain ⟨μ₀, h₀⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source R e hx
    finrank_euclideanSpace_fin
  have hb := (span_singleton_eq_top_iff_bijective_smul h₀ (ν.toFun x).val).1
    (ν.toFun x).span_eq_top
  exact fun h => neg_ne_self_of_bijective_smul hb h2 h.symm

/-- **Two copies with independent orientations.**  For `R`-orientations `α` and `β` of a
Hausdorff space `M`, the disjoint union `M ⊕ M` has the `R`-orientation which the inclusion
of the first copy carries `α` to and the inclusion of the second copy carries `β` to. -/
theorem ROrientation.exists_sum {R : Type v} [CommRing R] {n : ℕ} {M : Type u}
    [TopologicalSpace M] [T2Space M] (α β : ROrientation R n M) :
    ∃ ν : ROrientation R n (M ⊕ M),
      (∀ x : M, (homologyAlong.map R Sum.inl continuous_inl Sum.inl_injective x n).hom
        (α.toFun x).val = (ν.toFun (Sum.inl x)).val) ∧
      ∀ x : M, (homologyAlong.map R Sum.inr continuous_inr Sum.inr_injective x n).hom
        (β.toFun x).val = (ν.toFun (Sum.inr x)).val := by
  have ho₁ : IsOpenEmbedding (Sum.inl : M → M ⊕ M) := IsOpenEmbedding.inl
  have ho₂ : IsOpenEmbedding (Sum.inr : M → M ⊕ M) := IsOpenEmbedding.inr
  let fam : ∀ p : M ⊕ M, homologyAlong R ({p} : Set (M ⊕ M)) n := fun p =>
    Sum.rec (motive := fun p => homologyAlong R ({p} : Set (M ⊕ M)) n)
      (fun x => (homologyAlong.map R Sum.inl continuous_inl Sum.inl_injective x n).hom
        (α.toFun x).val)
      (fun x => (homologyAlong.map R Sum.inr continuous_inr Sum.inr_injective x n).hom
        (β.toFun x).val) p
  have h₁ : ∀ x : M, (homologyAlong.map R Sum.inl continuous_inl Sum.inl_injective x n).hom
      (α.toFun x).val = fam (Sum.inl x) := fun x => rfl
  have h₂ : ∀ x : M, (homologyAlong.map R Sum.inr continuous_inr Sum.inr_injective x n).hom
      (β.toFun x).val = fam (Sum.inr x) := fun x => rfl
  have hgen : ∀ p, Submodule.span R {fam p} = ⊤ := by
    rintro (x | x)
    · exact (span_singleton_apply_eq_top_iff _
        (homologyAlong.bijective_map R _ ho₁ x n) _).2 (α.toFun _).span_eq_top
    · exact (span_singleton_apply_eq_top_iff _
        (homologyAlong.bijective_map R _ ho₂ x n) _).2 (β.toFun _).span_eq_top
  have hcons : IsLocallyConsistent R n fam := by
    rintro (x | x)
    · exact α.isLocallyConsistent.exists_of_map_eq _ ho₁ h₁ x
    · exact β.isLocallyConsistent.exists_of_map_eq _ ho₂ h₂ x
  obtain ⟨ν, hν⟩ := ROrientation.exists_of_isLocallyConsistent fam hgen hcons
  exact ⟨ν, fun x => (h₁ x).trans (hν (Sum.inl x)).symm,
    fun x => (h₂ x).trans (hν (Sum.inr x)).symm⟩

/-- The disjoint union of two copies of a Hausdorff space `M` has the `R`-orientation which is a
given `R`-orientation `o` on the first copy and `-o` on the second copy. -/
theorem ROrientation.exists_sum_neg {R : Type v} [CommRing R] {n : ℕ} {M : Type u}
    [TopologicalSpace M] [T2Space M] (o : ROrientation R n M) :
    ∃ ν : ROrientation R n (M ⊕ M),
      (∀ x : M, (homologyAlong.map R Sum.inl continuous_inl Sum.inl_injective x n).hom
        (o.toFun x).val = (ν.toFun (Sum.inl x)).val) ∧
      ∀ x : M, (homologyAlong.map R Sum.inr continuous_inr Sum.inr_injective x n).hom
        (o.toFun x).val = -(ν.toFun (Sum.inr x)).val := by
  obtain ⟨o', ho'⟩ := o.exists_neg
  obtain ⟨ν, hl, hr⟩ := ROrientation.exists_sum o o'
  refine ⟨ν, hl, fun x => ?_⟩
  have h := hr x
  rw [ho' x, map_neg] at h
  rw [← h, neg_neg]

end TopManifold

namespace Knot

namespace Tube

section General

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The boundary of the exterior of a tube, as a manifold with boundary, is a closed subset. -/
theorem isClosed_boundary_exterior [T2Space M] (T : Tube L) :
    IsClosed (TopManifold.boundary 3 ↥T.exterior) := by
  rw [T.boundary_exterior, ← T.frontier_exterior]
  exact isClosed_frontier.preimage continuous_subtype_val

/-- The interior of the exterior of a tube, as a manifold with boundary, is the complement of
the closed tube. -/
theorem range_interior_exterior [T2Space M] (T : Tube L) :
    range (fun y : ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ => ((y : ↥T.exterior) : M)) =
      T.closedTubeᶜ := by
  ext x
  rw [mem_compl_iff, T.closedTube_eq]
  constructor
  · rintro ⟨y, rfl⟩ hy
    rcases hy with hy | hy
    · exact y.1.2 hy
    · have hb : (y : ↥T.exterior) ∈ Subtype.val ⁻¹' ⋃ i, T.boundaryTorus i := hy
      rw [← T.boundary_exterior] at hb
      exact y.2 hb
  · intro hx
    have hxe : x ∈ T.exterior := fun h => hx (Or.inl h)
    refine ⟨⟨⟨x, hxe⟩, fun hb => ?_⟩, rfl⟩
    rw [T.boundary_exterior] at hb
    exact hx (Or.inr hb)

/-- The interior of the exterior of a tube in a Hausdorff 3-manifold is an open subspace of the
manifold. -/
theorem isOpenEmbedding_interior_exterior [T2Space M] (T : Tube L) :
    IsOpenEmbedding
      (fun y : ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ => ((y : ↥T.exterior) : M)) := by
  refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
  rw [T.range_interior_exterior]
  exact T.isClosed_closedTube.isOpen_compl

/-- **The orientation of a link exterior.**  An `R`-orientation `o` of a Hausdorff 3-manifold
restricts to an `R`-orientation of the interior of the exterior of a tube: the inclusion of the
interior sends its values to those of `o`. -/
theorem exists_rOrientation_interior {R : Type v} [CommRing R] [T2Space M] (T : Tube L)
    (o : TopManifold.ROrientation R 3 M) :
    ∃ μ : TopManifold.ROrientation R 3 ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ, ∀ x,
      (homologyAlong.map R
        (fun y : ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ => ((y : ↥T.exterior) : M))
        (continuous_subtype_val.comp continuous_subtype_val)
        (Subtype.val_injective.comp Subtype.val_injective) x 3).hom (μ.toFun x).val =
          (o.toFun ((x : ↥T.exterior) : M)).val := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  exact TopManifold.ROrientation.exists_map_eq _ T.isOpenEmbedding_interior_exterior o

/-- The restriction of an `R`-orientation to the interior of the exterior of a tube is unique:
two classes of the local homology of the interior with the same image in that of the manifold
are equal. -/
theorem rOrientation_interior_unique {R : Type v} [CommRing R] [T2Space M] (T : Tube L)
    (x : ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ)
    {α β : homologyAlong R ({x} : Set ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ) 3}
    (h : (homologyAlong.map R
        (fun y : ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ => ((y : ↥T.exterior) : M))
        (continuous_subtype_val.comp continuous_subtype_val)
        (Subtype.val_injective.comp Subtype.val_injective) x 3).hom α =
      (homologyAlong.map R
        (fun y : ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ => ((y : ↥T.exterior) : M))
        (continuous_subtype_val.comp continuous_subtype_val)
        (Subtype.val_injective.comp Subtype.val_injective) x 3).hom β) : α = β :=
  TopManifold.homologyAlong.map_injective _ T.isOpenEmbedding_interior_exterior x 3 h

/-- **The quotient model of the double of a link exterior.**  The quotient of the disjoint union
of two copies of the exterior of a tube by the identification of the two copies of each boundary
point is glued from two copies of the exterior along the boundary. -/
theorem isGluedDouble_quotient [T2Space M] (T : Tube L) :
    TopManifold.IsGluedDouble 3
      (fun x : ↥T.exterior =>
        Quotient.mk (GluedCopies.setoid (TopManifold.boundary 3 ↥T.exterior)) (Sum.inl x))
      (fun x : ↥T.exterior =>
        Quotient.mk (GluedCopies.setoid (TopManifold.boundary 3 ↥T.exterior)) (Sum.inr x)) :=
  GluedCopies.isGlued_quotient T.isClosed_boundary_exterior

/-- The exterior of the link with no components is the whole manifold, and it has no boundary
points. -/
theorem boundary_exterior_of_fin_zero [T2Space M] {L : Link (𝓡 3) M 0} (T : Tube L) :
    TopManifold.boundary 3 ↥T.exterior = ∅ := by
  rw [T.boundary_exterior]
  ext y
  simp

/-- In a non-empty Hausdorff 3-manifold, the exterior of a tube has interior points: with no
components the closed tube is empty, and otherwise the collar of the first solid torus leaves
it. -/
theorem nonempty_interior_exterior [T2Space M] [Nonempty M] (T : Tube L) :
    Nonempty ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ := by
  have hx : ∃ x, x ∉ T.closedTube := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨x⟩ := ‹Nonempty M›
      refine ⟨x, fun hx => ?_⟩
      obtain ⟨i, -⟩ := mem_iUnion.1 hx
      exact i.elim0
    · refine ⟨T ⟨0, hn⟩ (0, 2), fun hx => ?_⟩
      obtain ⟨j, ⟨t, w⟩, ⟨-, hw⟩, h⟩ := mem_iUnion.1 hx
      have h2 : w = 2 := (T.injective h).2.1
      rw [h2, mem_closedBall_zero_iff] at hw
      norm_num at hw
  obtain ⟨x, hx⟩ := hx
  have hx' : x ∈ range
      (fun y : ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ => ((y : ↥T.exterior) : M)) := by
    rw [T.range_interior_exterior]
    exact hx
  obtain ⟨y, -⟩ := hx'
  exact ⟨y⟩

/-- Over a ring with `-1 ≠ 1`, a class of the local homology of the interior of the exterior
which the inclusion carries to the value of an `R`-orientation of the manifold differs from its
negative. -/
theorem ne_neg_of_map_eq_val {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Link (𝓡 3) M n} {R : Type}
    [CommRing R] [T2Space M] (T : Tube L) (h2 : (-1 : R) ≠ 1) (o : TopManifold.ROrientation R 3 M)
    (x : ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ)
    {α : homologyAlong R ({x} : Set ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ) 3}
    (hα : (homologyAlong.map R
        (fun y : ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ => ((y : ↥T.exterior) : M))
        (continuous_subtype_val.comp continuous_subtype_val)
        (Subtype.val_injective.comp Subtype.val_injective) x 3).hom α =
          (o.toFun ((x : ↥T.exterior) : M)).val) : α ≠ -α := by
  intro h
  have h' := congrArg (homologyAlong.map R
    (fun y : ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ => ((y : ↥T.exterior) : M))
    (continuous_subtype_val.comp continuous_subtype_val)
    (Subtype.val_injective.comp Subtype.val_injective) x 3).hom h
  rw [map_neg, hα] at h'
  exact TopManifold.ROrientation.val_ne_neg_val_of_mem_source h2 o
    (chartAt (EuclideanSpace ℝ (Fin 3)) ((x : ↥T.exterior) : M)) (mem_chart_source _ _) h'

/-- For the link with no components the exterior is the whole manifold, and the disjoint union
of two copies of the manifold is glued from two copies of the exterior along its empty
boundary. -/
theorem isGluedDouble_sum_of_fin_zero [T2Space M] {L : Link (𝓡 3) M 0} (T : Tube L) :
    TopManifold.IsGluedDouble 3 (fun x : ↥T.exterior => (Sum.inl (x : M) : M ⊕ M))
      (fun x : ↥T.exterior => (Sum.inr (x : M) : M ⊕ M)) := by
  have huniv : T.exterior = univ := by simp [exterior, openTube]
  have hval : IsClosedEmbedding (Subtype.val : ↥T.exterior → M) :=
    T.isClosed_exterior.isClosedEmbedding_subtypeVal
  refine ⟨IsClosedEmbedding.inl.comp hval, IsClosedEmbedding.inr.comp hval, ?_, fun x y => ?_⟩
  · refine eq_univ_of_forall fun p => ?_
    rcases p with m | m
    · exact Or.inl ⟨⟨m, huniv ▸ mem_univ m⟩, rfl⟩
    · exact Or.inr ⟨⟨m, huniv ▸ mem_univ m⟩, rfl⟩
  · rw [T.boundary_exterior_of_fin_zero]
    simp

/-- For the link with no components every point of the manifold is an interior point of the
exterior. -/
theorem exists_interior_eq_of_fin_zero [T2Space M] {L : Link (𝓡 3) M 0} (T : Tube L) (x : M) :
    ∃ y : ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ, ((y : ↥T.exterior) : M) = x := by
  have hx : x ∈ range
      (fun y : ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ => ((y : ↥T.exterior) : M)) := by
    rw [T.range_interior_exterior]
    intro hx
    obtain ⟨i, -⟩ := mem_iUnion.1 hx
    exact i.elim0
  exact hx

/-- The inclusion of the interior of the exterior into a copy of the manifold factors through
the manifold: on local homology it is the map of the inclusion into the manifold followed by
that of the inclusion of the copy. -/
theorem map_inl_comp_interior {R : Type v} [CommRing R] (T : Tube L)
    (x : ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ)
    (α : homologyAlong R ({x} : Set ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ) 3)
    (hc : Continuous ((fun x : ↥T.exterior => (Sum.inl (x : M) : M ⊕ M)) ∘
      (Subtype.val : ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ → ↥T.exterior)))
    (hi : Function.Injective ((fun x : ↥T.exterior => (Sum.inl (x : M) : M ⊕ M)) ∘
      (Subtype.val : ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ → ↥T.exterior))) :
    (homologyAlong.map R _ hc hi x 3).hom α =
      (homologyAlong.map R Sum.inl continuous_inl Sum.inl_injective ((x : ↥T.exterior) : M) 3).hom
        ((homologyAlong.map R
          (fun y : ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ => ((y : ↥T.exterior) : M))
          (continuous_subtype_val.comp continuous_subtype_val)
          (Subtype.val_injective.comp Subtype.val_injective) x 3).hom α) :=
  (homologyAlong.map_map R _ (continuous_subtype_val.comp continuous_subtype_val)
    (Subtype.val_injective.comp Subtype.val_injective) Sum.inl continuous_inl Sum.inl_injective
    x 3 α).symm

/-- The inclusion of the interior of the exterior into the second copy of the manifold factors
through the manifold. -/
theorem map_inr_comp_interior {R : Type v} [CommRing R] (T : Tube L)
    (x : ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ)
    (α : homologyAlong R ({x} : Set ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ) 3)
    (hc : Continuous ((fun x : ↥T.exterior => (Sum.inr (x : M) : M ⊕ M)) ∘
      (Subtype.val : ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ → ↥T.exterior)))
    (hi : Function.Injective ((fun x : ↥T.exterior => (Sum.inr (x : M) : M ⊕ M)) ∘
      (Subtype.val : ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ → ↥T.exterior))) :
    (homologyAlong.map R _ hc hi x 3).hom α =
      (homologyAlong.map R Sum.inr continuous_inr Sum.inr_injective ((x : ↥T.exterior) : M) 3).hom
        ((homologyAlong.map R
          (fun y : ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ => ((y : ↥T.exterior) : M))
          (continuous_subtype_val.comp continuous_subtype_val)
          (Subtype.val_injective.comp Subtype.val_injective) x 3).hom α) :=
  (homologyAlong.map_map R _ (continuous_subtype_val.comp continuous_subtype_val)
    (Subtype.val_injective.comp Subtype.val_injective) Sum.inr continuous_inr Sum.inr_injective
    x 3 α).symm

/-- **The double of the complement of the link with no components.**  Let `μ` be the restriction
of an `R`-orientation `o` of a Hausdorff 3-manifold `M` to the exterior of the link with no
components, which is all of `M`.  The disjoint union `M ⊕ M` with an `R`-orientation `ν` is the
double of the exterior with `μ` exactly when `ν` is `o` on the first copy and `-o` on the second
copy. -/
theorem isDouble_sum_iff_of_fin_zero {R : Type v} [CommRing R] [T2Space M]
    {L : Link (𝓡 3) M 0} (T : Tube L) (o : TopManifold.ROrientation R 3 M)
    (μ : TopManifold.ROrientation R 3 ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ)
    (hμ : ∀ x, (homologyAlong.map R
        (fun y : ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ => ((y : ↥T.exterior) : M))
        (continuous_subtype_val.comp continuous_subtype_val)
        (Subtype.val_injective.comp Subtype.val_injective) x 3).hom (μ.toFun x).val =
          (o.toFun ((x : ↥T.exterior) : M)).val)
    (ν : TopManifold.ROrientation R 3 (M ⊕ M)) :
    TopManifold.IsDouble μ ν (fun x : ↥T.exterior => (Sum.inl (x : M) : M ⊕ M))
        (fun x : ↥T.exterior => (Sum.inr (x : M) : M ⊕ M)) ↔
      (∀ x : M, (homologyAlong.map R Sum.inl continuous_inl Sum.inl_injective x 3).hom
        (o.toFun x).val = (ν.toFun (Sum.inl x)).val) ∧
      ∀ x : M, (homologyAlong.map R Sum.inr continuous_inr Sum.inr_injective x 3).hom
        (o.toFun x).val = -(ν.toFun (Sum.inr x)).val := by
  have hg := T.isGluedDouble_sum_of_fin_zero
  constructor
  · intro hd
    refine ⟨fun x => ?_, fun x => ?_⟩
    · obtain ⟨y, rfl⟩ := T.exists_interior_eq_of_fin_zero x
      rw [← hμ y, ← T.map_inl_comp_interior y _ (hg.1.continuous.comp continuous_subtype_val)
        (hg.1.injective.comp Subtype.val_injective)]
      exact hd.map_left y
    · obtain ⟨y, rfl⟩ := T.exists_interior_eq_of_fin_zero x
      rw [← hμ y, ← T.map_inr_comp_interior y _ (hg.2.1.continuous.comp continuous_subtype_val)
        (hg.2.1.injective.comp Subtype.val_injective)]
      exact hd.map_right y
  · rintro ⟨hl, hr⟩
    refine ⟨hg, fun y => ?_, fun y => ?_⟩
    · rw [T.map_inl_comp_interior y _ (hg.1.continuous.comp continuous_subtype_val)
        (hg.1.injective.comp Subtype.val_injective), hμ y]
      exact hl _
    · rw [T.map_inr_comp_interior y _ (hg.2.1.continuous.comp continuous_subtype_val)
        (hg.2.1.injective.comp Subtype.val_injective), hμ y]
      exact hr _

/-- **The double of a link exterior does not depend on the tube.**  Two spaces glued from two
copies of the exteriors of two tubes of a link in a Hausdorff 3-manifold, along the boundary,
are homeomorphic. -/
theorem exists_homeomorph_of_isGluedDouble [T2Space M] (T T' : Tube L) {N N' : Type*}
    [TopologicalSpace N] [TopologicalSpace N'] {j₁ j₂ : T.exterior → N}
    {k₁ k₂ : T'.exterior → N'} (h : TopManifold.IsGluedDouble 3 j₁ j₂)
    (h' : TopManifold.IsGluedDouble 3 k₁ k₂) :
    ∃ (φ : ↥T.exterior ≃ₜ ↥T'.exterior) (e : N ≃ₜ N'), e ∘ j₁ = k₁ ∘ φ ∧ e ∘ j₂ = k₂ ∘ φ := by
  obtain ⟨φ⟩ := Tube.nonempty_homeomorph_exterior T T'
  have h'' := h'.comp_homeomorph φ
  obtain ⟨e, he₁, he₂⟩ := GluedCopies.exists_homeomorph h.1 h.2.1 h.2.2.1 h.2.2.2 h''.1 h''.2.1
    h''.2.2.1 h''.2.2.2
  exact ⟨φ, e, he₁, he₂⟩

end General

section GreatCircle

/-- The two halves `(hemisphere) × S¹` of `S² × S¹` are two copies of the exterior of the
standard tube of the great circle of the 3-sphere, a solid torus `D² × S¹`, glued along its
boundary torus. -/
theorem isGluedDouble_hemisphereProd :
    TopManifold.IsGluedDouble 3
      (Complex.hemisphereProd 1 ∘ Surgery.Unknot.exteriorHomeo.symm)
      (Complex.hemisphereProd (-1) ∘ Surgery.Unknot.exteriorHomeo.symm) := by
  refine ⟨(Complex.isClosedEmbedding_hemisphereProd 1).comp
      Surgery.Unknot.exteriorHomeo.symm.isClosedEmbedding,
    (Complex.isClosedEmbedding_hemisphereProd (-1)).comp
      Surgery.Unknot.exteriorHomeo.symm.isClosedEmbedding, ?_, fun x y => ?_⟩
  · rw [Surgery.Unknot.exteriorHomeo.symm.surjective.range_comp,
      Surgery.Unknot.exteriorHomeo.symm.surjective.range_comp]
    exact Complex.range_hemisphereProd_union
  · have hmem : x ∈ TopManifold.boundary 3 ↥(SphereTube.tube 0).exterior ↔
        ‖((Surgery.Unknot.exteriorHomeo.symm x).1 : ℂ)‖ = 1 := by
      rw [(SphereTube.tube 0).boundary_exterior_knot,
        ← Surgery.Unknot.exteriorHomeo_image_boundary 0]
      constructor
      · rintro ⟨z, hz, rfl⟩
        simpa using hz
      · intro h
        exact ⟨_, h, Surgery.Unknot.exteriorHomeo.apply_symm_apply x⟩
    simp only [Function.comp_apply, Complex.hemisphereProd_eq_iff,
      Surgery.Unknot.exteriorHomeo.symm.injective.eq_iff, hmem]
    have hne : ¬ ((1 : ℤˣ) = -1) := by decide
    simp [hne]

/-- **The double of the complement of the unknot.**  A space glued from two copies of the
exterior of a tube of the great circle of the 3-sphere, along the boundary, is `S² × S¹`. -/
theorem nonempty_homeomorph_sphere_prod_circle (T : Tube SphereTube.greatCircle) {N : Type*}
    [TopologicalSpace N] {j₁ j₂ : T.exterior → N} (h : TopManifold.IsGluedDouble 3 j₁ j₂) :
    Nonempty (N ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) := by
  obtain ⟨-, e, -⟩ := exists_homeomorph_of_isGluedDouble T (SphereTube.tube 0) h
    isGluedDouble_hemisphereProd
  exact ⟨e⟩

/-- A space glued from two copies of the exterior of a tube of the great circle of the 3-sphere,
along the boundary, is not the 3-sphere: it is not simply connected. -/
theorem isEmpty_homeomorph_sphere_of_isGluedDouble (T : Tube SphereTube.greatCircle) {N : Type*}
    [TopologicalSpace N] {j₁ j₂ : T.exterior → N} (h : TopManifold.IsGluedDouble 3 j₁ j₂) :
    IsEmpty (N ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨e'⟩ := nonempty_homeomorph_sphere_prod_circle T h
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨Complex.hemisphere 1 0⟩
  exact Circle.not_simplyConnectedSpace_prod (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (e'.symm.trans e).toHomotopyEquiv.simplyConnectedSpace

end GreatCircle

end Tube

end Knot
