/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Cylinder.Stack
import Canon.Lemmas.Manifold.CircleExp

/-!
# The cylinder over a disjoint union

The cylinder over a disjoint union of X-manifolds is the disjoint union of the cylinders over
the pieces, with the given disjoint union at both ends.

## Main definitions

* `HQFT.XManifold.DisjointUnion.cylinder D`: the disjoint union of the cylinders.
-/

open scoped Manifold ContDiff
open Set Manifold Manifold.ProdOverHalfSpace InstantonFloer

universe u v

noncomputable section

namespace HQFT.XManifold

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ} {M L : XManifold.{u} X x n}
  {f : M.M → L.M}

/-- The identity of the segment times a map of X-manifolds, as a map of cylinders. -/
def cylinderProdMap (f : M.M → L.M) (p : OrientedCylinder.Space n M.M) :
    OrientedCylinder.Space n L.M :=
  ofProd (Prod.map id f (toProd p))

/-- The identity of the segment times a local diffeomorphism is a local diffeomorphism. -/
theorem isLocalDiffeomorph_cylinderProdMap (hf : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ f) :
    IsLocalDiffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ (cylinderProdMap f) := fun p =>
  (((ProdOverHalfSpace.diffeomorph n (Icc (0 : ℝ) 1 × M.M) ∞).symm.isLocalDiffeomorph p).comp
    (hg := (Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).isLocalDiffeomorph.prodMap hf _)).comp
    (hg := (ProdOverHalfSpace.diffeomorph n (Icc (0 : ℝ) 1 × L.M) ∞).isLocalDiffeomorph _)

/-- The identity of the segment times an orientation preserving map preserves the orientations of
the cylinders. -/
theorem isPreserving_cylinderProdMap (hf : MDifferentiable (𝓡 n) (𝓡 n) f)
    (h : M.orientation.IsPreserving L.orientation f) :
    M.cylinderCobordism.orientation.IsPreserving L.cylinderCobordism.orientation
      (cylinderProdMap f) := fun (p : OrientedCylinder.Space n M.M) => by
  have hs : M.cylinderCobordism.orientation.sign p *
      L.cylinderCobordism.orientation.sign (cylinderProdMap f p) =
      M.orientation.sign (toProd p).2 * L.orientation.sign (f (toProd p).2) := by
    by_cases hp : ((toProd p).1 : ℝ) < 1
    · exact congrArg₂ (· * ·) (OrientedCylinder.sign_of_lt _ hp)
        (OrientedCylinder.sign_of_lt _ hp)
    · exact (congrArg₂ (· * ·) (OrientedCylinder.sign_of_not_lt M.orientation (p := p) hp)
        (OrientedCylinder.sign_of_not_lt L.orientation (p := cylinderProdMap f p) hp)).trans
        (neg_mul_neg _ _)
  have hd : LinearMap.det (show EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (n + 1)) from
        mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (cylinderProdMap f) p).toLinearMap =
      LinearMap.det (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
        mfderiv (𝓡 n) (𝓡 n) f (toProd p).2).toLinearMap := by
    have hi : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1)
        (toProd p).1 := mdifferentiableAt_id
    have h1 := (hi.prodMap (hf (toProd p).2)).hasMFDerivAt
    rw [mfderiv_prodMap hi (hf _), mfderiv_id] at h1
    have h2 := ((hasMFDerivAt_ofProd (m := n) (Prod.map id f (toProd p))).comp (toProd p) h1).comp
      p (hasMFDerivAt_toProd p)
    rw [show cylinderProdMap f = (ofProd ∘ Prod.map id f) ∘ toProd from rfl, h2.mfderiv]
    change LinearMap.det ((modelEquiv n).toLinearEquiv.toLinearMap ∘ₗ
      ((LinearMap.id : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] _).prodMap
        (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
          mfderiv (𝓡 n) (𝓡 n) f (toProd p).2).toLinearMap) ∘ₗ
      (modelEquiv n).toLinearEquiv.symm.toLinearMap) = _
    rw [LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, one_mul]
  exact (h (toProd p).2).trans_eq (congrArg₂ (· * ·)
    (congrArg (fun u : ℤˣ => ((u : ℤ) : ℝ)) hs.symm) hd.symm)

/-- The identity of the segment times an injective map is injective. -/
theorem injective_cylinderProdMap (hf : Function.Injective f) :
    Function.Injective (cylinderProdMap f) := fun p q hpq => by
  have h : Prod.map id f (toProd p) = Prod.map id f (toProd q) := congrArg toProd hpq
  exact (congrArg (ofProd (m := n)) (Function.injective_id.prodMap hf h) :)

/-- A point of a cylinder is in the range of the product when its second coordinate is in that
of the map. -/
theorem mem_range_cylinderProdMap {p : OrientedCylinder.Space n L.M} :
    p ∈ range (cylinderProdMap f) ↔ (toProd p).2 ∈ range f := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨(toProd q).2, rfl⟩
  · rintro ⟨m, hm⟩
    exact ⟨ofProd ((toProd p).1, m), congrArg ofProd (Prod.ext rfl hm)⟩

/-- The cylinder over a disjoint union is the disjoint union of the cylinders over the pieces. -/
def DisjointUnion.cylinder {N : XManifold.{u} X x n} (D : M.DisjointUnion N L) :
    XCobordism.DisjointUnion M.cylinderCobordism N.cylinderCobordism L.cylinderCobordism where
  i := cylinderProdMap D.i
  j := cylinderProdMap D.j
  isLocalDiffeomorph_i := isLocalDiffeomorph_cylinderProdMap D.isLocalDiffeomorph_i
  isLocalDiffeomorph_j := isLocalDiffeomorph_cylinderProdMap D.isLocalDiffeomorph_j
  injective_i := injective_cylinderProdMap D.injective_i
  injective_j := injective_cylinderProdMap D.injective_j
  isPreserving_i := isPreserving_cylinderProdMap
    (D.isLocalDiffeomorph_i.mdifferentiable (by simp)) D.isPreserving_i
  isPreserving_j := isPreserving_cylinderProdMap
    (D.isLocalDiffeomorph_j.mdifferentiable (by simp)) D.isPreserving_j
  isCompl_range := by
    refine ⟨disjoint_left.2 fun p hi hj => disjoint_left.1 D.isCompl_range.disjoint
      (mem_range_cylinderProdMap.1 hi) (mem_range_cylinderProdMap.1 hj),
      codisjoint_iff_le_sup.2 fun (p : OrientedCylinder.Space n L.M) _ => ?_⟩
    rcases D.isCompl_range.codisjoint.top_le (mem_univ (toProd p).2) with h | h
    exacts [Or.inl (mem_range_cylinderProdMap.2 h), Or.inr (mem_range_cylinderProdMap.2 h)]
  charMap_i := fun (p : OrientedCylinder.Space n M.M) => D.charMap_i (toProd p).2
  charMap_j := fun (p : OrientedCylinder.Space n N.M) => D.charMap_j (toProd p).2
  base₀ := D
  base₁ := D
  incl₀_i _ := rfl
  incl₀_j _ := rfl
  incl₁_i _ := rfl
  incl₁_j _ := rfl

end HQFT.XManifold

end
