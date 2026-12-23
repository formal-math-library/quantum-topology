/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.GCobordism.Proofs.CobordismUnions
import Canon.Lemmas.HQFT.GCobordism.Proofs.Cylinders
import Canon.Lemmas.Manifold.CircleExp

/-!
# The cylinder over a disjoint union

## Main results

* `HQFT.GCobordism.isEquivalent_sum_cylinder`: the disjoint union of two cylinders is the cylinder
  over the disjoint union.
-/

open scoped Manifold ContDiff
open Set Manifold Manifold.ProdOverHalfSpace InstantonFloer ComplementaryLemmas FieldTheoryResults.HQFTUnique

universe v

noncomputable section

namespace HQFT

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ}

namespace XManifold

variable {M L : XManifold.{0} X x n} {k : M.M → L.M}

/-- The identity of the segment times a map, on cylinders. -/
def cylinderLift (k : M.M → L.M) : OrientedCylinder.Space n M.M → OrientedCylinder.Space n L.M :=
  ofProd ∘ Prod.map id k ∘ toProd

/-- The identity of the segment times a local diffeomorphism is one. -/
theorem isLocalDiffeomorph_cylinderLift (hk : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ k) :
    IsLocalDiffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ (cylinderLift k) := fun p =>
  (((ProdOverHalfSpace.diffeomorph n (Icc (0 : ℝ) 1 × M.M) ∞).symm.isLocalDiffeomorph p).comp _ _
    (((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).isLocalDiffeomorph.prodMap hk) _)).comp _ _
      ((ProdOverHalfSpace.diffeomorph n (Icc (0 : ℝ) 1 × L.M) ∞).isLocalDiffeomorph _)

/-- The identity of the segment times a map preserves orientations when the map does. -/
theorem isPreserving_cylinderLift (hk : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ k)
    (h : M.orientation.IsPreserving L.orientation k) :
    M.cylinderCobordism.orientation.IsPreserving L.cylinderCobordism.orientation
      (cylinderLift k) := fun (p : OrientedCylinder.Space n M.M) => by
  have hf : MDifferentiableAt (𝓡 n) (𝓡 n) k (toProd p).2 := (hk _).mdifferentiableAt (by simp)
  have hi : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1)
      (toProd p).1 := mdifferentiableAt_id
  have h1 := (hi.prodMap hf).hasMFDerivAt
  rw [mfderiv_prodMap hi hf, mfderiv_id] at h1
  have h2 := ((hasMFDerivAt_ofProd (m := n)
    (Prod.map id k (toProd p))).comp (toProd p) h1).comp p (hasMFDerivAt_toProd p)
  have hd : LinearMap.det (show EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))
      from mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (cylinderLift k) p).toLinearMap =
      LinearMap.det (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
        mfderiv (𝓡 n) (𝓡 n) k (toProd p).2).toLinearMap := by
    rw [show (cylinderLift k : OrientedCylinder.Space n M.M → OrientedCylinder.Space n L.M) =
      (ofProd ∘ Prod.map id k) ∘ toProd from rfl, h2.mfderiv]
    change LinearMap.det ((modelEquiv n).toLinearEquiv.toLinearMap ∘ₗ
      ((LinearMap.id : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] _).prodMap
        (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
          mfderiv (𝓡 n) (𝓡 n) k (toProd p).2).toLinearMap) ∘ₗ
      (modelEquiv n).toLinearEquiv.symm.toLinearMap) = _
    rw [LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, one_mul]
  have hs : M.cylinderCobordism.orientation.sign p *
      L.cylinderCobordism.orientation.sign (cylinderLift k p) =
      M.orientation.sign (toProd p).2 * L.orientation.sign (k (toProd p).2) := by
    by_cases hp : ((toProd p).1 : ℝ) < 1
    · exact congrArg₂ (· * ·) (OrientedCylinder.sign_of_lt _ hp)
        (OrientedCylinder.sign_of_lt _ hp)
    · exact (congrArg₂ (· * ·) (OrientedCylinder.sign_of_not_lt M.orientation (p := p) hp)
        (OrientedCylinder.sign_of_not_lt L.orientation (p := cylinderLift k p) hp)).trans
        (neg_mul_neg _ _)
  exact (h (toProd p).2).trans_eq (congrArg₂ (· * ·)
    (congrArg (fun u : ℤˣ => ((u : ℤ) : ℝ)) hs.symm) hd.symm)

/-- The cylinder over a disjoint union is the disjoint union of the cylinders. -/
def cylinderSum (M N : XManifold.{0} X x n) :
    (OrientedCylinder.Space n M.M ⊕ OrientedCylinder.Space n N.M) ≃ₘ⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯
      OrientedCylinder.Space n (DisjointSum.sum M N).M :=
  IsLocalDiffeomorph.diffeomorphOfBijective
    (f := Sum.elim (cylinderLift (L := DisjointSum.sum M N) Sum.inl)
      (cylinderLift (L := DisjointSum.sum M N) Sum.inr))
    (DisjointSum.isLocalDiffeomorph_sumElim
      (isLocalDiffeomorph_cylinderLift (DisjointSum.union M N).isLocalDiffeomorph_i)
      (isLocalDiffeomorph_cylinderLift (DisjointSum.union M N).isLocalDiffeomorph_j))
    (by
      refine ⟨?_, fun p => ?_⟩
      · rintro (p | p) (q | q) h
        · exact congrArg Sum.inl (Prod.ext (congrArg (fun p => (toProd p).1) h)
            (Sum.inl_injective (congrArg (fun p => (toProd p).2) h)))
        · exact (Sum.inl_ne_inr (congrArg (fun p => (toProd p).2) h)).elim
        · exact (Sum.inr_ne_inl (congrArg (fun p => (toProd p).2) h)).elim
        · exact congrArg Sum.inr (Prod.ext (congrArg (fun p => (toProd p).1) h)
            (Sum.inr_injective (congrArg (fun p => (toProd p).2) h)))
      · obtain ⟨t, m | m⟩ := p
        exacts [⟨.inl (ofProd (t, m)), rfl⟩, ⟨.inr (ofProd (t, m)), rfl⟩])

end XManifold

namespace GCobordism

variable {S T S' T' : HomotopyXManifold.{0} X x 2} {M N : XManifold.{0} X x 2}

/-- **The disjoint union of cylinders is the cylinder over the disjoint union.** -/
theorem isEquivalent_sum_cylinder (a : S.XHomeomorph M.toHomotopy) (b : T.XHomeomorph M.toHomotopy)
    (a' : S'.XHomeomorph N.toHomotopy) (b' : T'.XHomeomorph N.toHomotopy) :
    ((cylinder a b).sum (cylinder a' b')).IsEquivalent
      (cylinder (M := DisjointSum.sum M N) (a.sumCongr a') (b.sumCongr b')) := by
  refine (isEquivalent_ofX_iff (W := sumCobordism M.cylinderCobordism N.cylinderCobordism)
    (W' := (DisjointSum.sum M N).cylinderCobordism)).2 ⟨XManifold.cylinderSum M N, ?_, ?_, ?_, ?_⟩
  · exact isPreserving_sumElim
      (fun m => (XManifold.cylinderSum M N).mdifferentiable (by simp) m)
      (XManifold.isPreserving_cylinderLift (DisjointSum.union M N).isLocalDiffeomorph_i
        (DisjointSum.union M N).isPreserving_i)
      (XManifold.isPreserving_cylinderLift (DisjointSum.union M N).isLocalDiffeomorph_j
        (DisjointSum.union M N).isPreserving_j)
  · convert ContinuousMap.HomotopicRel.refl _
    refine ContinuousMap.ext ?_
    rintro (p | p) <;> rfl
  · rintro (s | s) <;> rfl
  · rintro (s | s) <;> rfl

end GCobordism

end HQFT

end
