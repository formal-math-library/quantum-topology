/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.HomotopyXManifold
import Canon.Lemmas.HQFT.OrientationPreserving

/-!
# Identities, composites and inverses of X-homeomorphisms

X-homeomorphisms have identities and inverses beside their composites
`HQFT.XManifold.XHomeomorph.trans`, X-cobordisms have identities, and a disjoint union stays one
when the two pieces are exchanged.
-/

open scoped Manifold ContDiff
open Set

universe u v

noncomputable section

namespace HQFT

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ}

/-- The identity of an X-manifold. -/
def XManifold.XHomeomorph.refl (M : XManifold.{u} X x n) : M.XHomeomorph M where
  toDiffeomorph := Diffeomorph.refl (𝓡 n) M.M ∞
  isPreserving := ManifoldOrientation.isPreserving_id M.orientation
  image_basepoints := image_id _
  charMap_comp _ := rfl

/-- The underlying map of the identity. -/
@[simp]
theorem XManifold.XHomeomorph.refl_apply (M : XManifold.{u} X x n) (m : M.M) :
    (XManifold.XHomeomorph.refl M).toDiffeomorph m = m :=
  rfl

/-- The inverse of an X-homeomorphism. -/
def XManifold.XHomeomorph.symm {M N : XManifold.{u} X x n} (f : M.XHomeomorph N) :
    N.XHomeomorph M where
  toDiffeomorph := f.toDiffeomorph.symm
  isPreserving := f.isPreserving.symm (by simp) f.toDiffeomorph
  image_basepoints := by
    rw [← f.image_basepoints, image_image]
    simp
  charMap_comp m := by
    have h := f.charMap_comp (f.toDiffeomorph.symm m)
    rw [f.toDiffeomorph.apply_symm_apply] at h
    exact h.symm

/-- The identity of an X-cobordism. -/
def XCobordism.XHomeomorph.refl (W : XCobordism.{u} X x n) : W.XHomeomorph W where
  toDiffeomorph := Diffeomorph.refl (𝓡∂ (n + 1)) W.W ∞
  isPreserving := ManifoldOrientation.isPreserving_id W.orientation
  base₀ := XManifold.XHomeomorph.refl W.xBase₀
  base₁ := XManifold.XHomeomorph.refl W.xBase₁
  incl₀_comp _ := rfl
  incl₁_comp _ := rfl
  charMap_comp _ := rfl

/-- The disjoint union with the two pieces exchanged. -/
def XManifold.DisjointUnion.symm {M N L : XManifold.{u} X x n} (D : M.DisjointUnion N L) :
    N.DisjointUnion M L where
  i := D.j
  j := D.i
  isLocalDiffeomorph_i := D.isLocalDiffeomorph_j
  isLocalDiffeomorph_j := D.isLocalDiffeomorph_i
  injective_i := D.injective_j
  injective_j := D.injective_i
  isPreserving_i := D.isPreserving_j
  isPreserving_j := D.isPreserving_i
  isCompl_range := D.isCompl_range.symm
  basepoints := by rw [D.basepoints, union_comm]
  charMap_i := D.charMap_j
  charMap_j := D.charMap_i

end HQFT

end
