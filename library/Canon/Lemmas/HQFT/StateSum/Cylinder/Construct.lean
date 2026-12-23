/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.Basic
import Canon.Lemmas.HQFT.StateSum.Homeomorphs
import Canon.Lemmas.InstantonFloer.CylinderSign

/-!
# The cylinder over an X-manifold

Over every X-manifold `(M, g)` there is a cylinder: `[0, 1] × M` charted over the half-space,
with the orientation of `InstantonFloer.OrientedCylinder.sign`, the bases at the two levels and
the characteristic map `g ∘ snd`.

## Main definitions

* `HQFT.XManifold.cylinderCobordism M`: the X-cobordism `([0, 1] × M, g ∘ snd)`.
* `HQFT.XManifold.cylinderData M`: it is a cylinder over `M`, with identities at both ends.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Manifold.ProdOverHalfSpace InstantonFloer

universe u v

noncomputable section

namespace HQFT.XManifold

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ}

variable (M : XManifold.{u} X x n)

/-- The slice of the cylinder over `M` at the level `t`. -/
def slice (t : Icc (0 : ℝ) 1) (m : M.M) : OrientedCylinder.Space n M.M :=
  ofProd (t, m)

theorem continuous_slice (t : Icc (0 : ℝ) 1) : Continuous (M.slice t) :=
  (ModelChange.homeomorph _ _ _).continuous.comp (continuous_const.prodMk continuous_id)

theorem contMDiff_slice (t : Icc (0 : ℝ) 1) :
    ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ (M.slice t) :=
  (ProdOverHalfSpace.diffeomorph n (Icc (0 : ℝ) 1 × M.M) ∞).contMDiff.comp
    (contMDiff_const.prodMk contMDiff_id)

theorem injective_slice (t : Icc (0 : ℝ) 1) : Function.Injective (M.slice t) :=
  fun _ _ h => (Prod.ext_iff.1 (congrArg toProd h)).2

theorem mfderiv_slice (t : Icc (0 : ℝ) 1) (m : M.M) :
    mfderiv (𝓡 n) (𝓡∂ (n + 1)) (M.slice t) m =
      (modelEquiv n).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ
        (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin n))) :=
  (OrientedCylinder.hasMFDerivAt_slice (m := n) t m).mfderiv

/-- The X-cobordism `([0, 1] × M, g ∘ snd)` over the X-manifold `(M, g)`. -/
def cylinderCobordism : XCobordism.{u} X x n where
  W := OrientedCylinder.Space n M.M
  t2Space := inferInstanceAs (T2Space (Icc (0 : ℝ) 1 × M.M))
  compactSpace := inferInstanceAs (CompactSpace (Icc (0 : ℝ) 1 × M.M))
  orientation := OrientedCylinder.orientation M.orientation
  base₀ := M.toPointedClosedManifold
  base₁ := M.toPointedClosedManifold
  incl₀ := M.slice ⊥
  incl₁ := M.slice ⊤
  isClosedEmbedding₀ :=
    haveI : T2Space (OrientedCylinder.Space n M.M) :=
      inferInstanceAs (T2Space (Icc (0 : ℝ) 1 × M.M))
    (M.continuous_slice ⊥).isClosedEmbedding (M.injective_slice ⊥)
  isClosedEmbedding₁ :=
    haveI : T2Space (OrientedCylinder.Space n M.M) :=
      inferInstanceAs (T2Space (Icc (0 : ℝ) 1 × M.M))
    (M.continuous_slice ⊤).isClosedEmbedding (M.injective_slice ⊤)
  contMDiff₀ := M.contMDiff_slice ⊥
  contMDiff₁ := M.contMDiff_slice ⊤
  disjoint_range := disjoint_left.2 fun p ⟨a, ha⟩ ⟨b, hb⟩ =>
    bot_ne_top (α := Icc (0 : ℝ) 1) (Prod.ext_iff.1 (congrArg toProd (ha.trans hb.symm))).1
  range_union := by
    rw [ProdOverHalfSpace.boundary_eq,
      ModelWithCorners.boundary_of_boundaryless_right (J := 𝓡 n), boundary_Icc]
    ext p
    constructor
    · rintro (⟨m, rfl⟩ | ⟨m, rfl⟩)
      · exact ⟨(⊥, m), ⟨Or.inl rfl, mem_univ _⟩, rfl⟩
      · exact ⟨(⊤, m), ⟨Or.inr rfl, mem_univ _⟩, rfl⟩
    · rintro ⟨⟨t, m⟩, ⟨rfl | rfl, -⟩, rfl⟩
      · exact Or.inl ⟨m, rfl⟩
      · exact Or.inr ⟨m, rfl⟩
  orientation₀ m := by
    have h : (OrientedCylinder.orientation M.orientation).sign (M.slice ⊥ m) =
        M.orientation.sign m := OrientedCylinder.sign_of_lt _ (by simp [slice])
    rw [h, M.mfderiv_slice, OrientedCylinder.boundaryOrientationDet_slice]
    simp
  orientation₁ m := by
    have h : (OrientedCylinder.orientation M.orientation).sign (M.slice ⊤ m) =
        -M.orientation.sign m := OrientedCylinder.sign_of_not_lt _ (by simp [slice])
    rw [h, M.mfderiv_slice, OrientedCylinder.boundaryOrientationDet_slice]
    simp
  charMap := M.charMap.comp
    ⟨fun p => (toProd p).2,
      continuous_snd.comp (ModelChange.homeomorph _ _ _).symm.continuous⟩
  charMap_basepoint₀ := M.charMap_basepoint
  charMap_basepoint₁ := M.charMap_basepoint

/-- `([0, 1] × M, g ∘ snd)` is a cylinder over `(M, g)`, with the identities at its ends. -/
def cylinderData : M.Cylinder M.cylinderCobordism where
  toDiffeomorph := (Diffeomorph.prodComm (𝓡 n) (𝓡∂ 1) M.M (Icc (0 : ℝ) 1) ∞).trans
    (ProdOverHalfSpace.diffeomorph n (Icc (0 : ℝ) 1 × M.M) ∞)
  base₀ := XHomeomorph.refl M
  base₁ := XHomeomorph.refl M
  zero _ := rfl
  one _ := rfl
  charMap_basepoint p hp _ := M.charMap_basepoint p hp

end HQFT.XManifold

end
