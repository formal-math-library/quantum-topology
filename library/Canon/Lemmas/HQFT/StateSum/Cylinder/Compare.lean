/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Geometry.Manifold.Bordism.HQFTBridge.Forget
import Canon.Lemmas.HQFT.StateSum.Cylinder.Holonomy
import Canon.Lemmas.HQFT.StateSum.Cylinder.Orientation
import Canon.Lemmas.Manifold.Orientation.CollarTwist

/-!
# Every cylinder is the standard one

A cylinder over an X-manifold is X-homeomorphic to the standard cylinder with a possibly
different characteristic map, by the two identifications of the bases; that map has the holonomy
of the standard one relative to the ends.  The diffeomorphism preserves orientation at the
bottom, because the identification of the incoming bases does, hence along every segment.

## Main results

* `HQFT.Cobordism.sign_mul_det_mfderiv_pos_incl₀`: a diffeomorphism of cobordisms preserves
  orientation along the incoming base when it does so on it.
* `HQFT.XManifold.Cylinder.exists_xHomeomorph_cylinderCobordism`.
-/

open Set
open scoped Manifold ContDiff

universe u

noncomputable section

namespace HQFT

variable {n : ℕ}

/-- A diffeomorphism of cobordisms that restricts to an orientation preserving map of the
incoming bases preserves orientation at the points of the incoming base. -/
theorem Cobordism.sign_mul_det_mfderiv_pos_incl₀ (W W' : Cobordism.{u} n)
    (Φ : W.W ≃ₘ⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ W'.W)
    (φ : W.base₀.M ≃ₘ⟮𝓡 n, 𝓡 n⟯ W'.base₀.M)
    (hφ : W.base₀.orientation.IsPreserving W'.base₀.orientation φ)
    (h : ∀ m, Φ (W.incl₀ m) = W'.incl₀ (φ m)) (m : W.base₀.M) :
    0 < (((W.orientation.sign (W.incl₀ m) *
        W'.orientation.sign (Φ (W.incl₀ m)) : ℤˣ) : ℤ) : ℝ) * LinearMap.det
      (show EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
        mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) Φ (W.incl₀ m)).toLinearMap := by
  set D : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) Φ (W.incl₀ m)
  set A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    mfderiv (𝓡 n) (𝓡∂ (n + 1)) W.incl₀ m
  set A' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    mfderiv (𝓡 n) (𝓡∂ (n + 1)) W'.incl₀ (φ m)
  set L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    mfderiv (𝓡 n) (𝓡 n) φ m
  have hd₀ := W.contMDiff₀.mdifferentiable (by simp) m
  have hd₀' := W'.contMDiff₀.mdifferentiable (by simp) (φ m)
  have hbd : Φ (W.incl₀ m) ∈ (𝓡∂ (n + 1)).boundary W'.W :=
    W'.range_union.le (Or.inl ⟨φ m, (h m).symm⟩)
  have hA' : ∀ v, A' v 0 = 0 :=
    Bordism.HQFTBridge.mfderiv_apply_zero_of_mem_boundary hd₀' (h m ▸ hbd)
  have hcomp : D.comp A = A'.comp L := by
    have h1 := mfderiv_comp m (Φ.mdifferentiable (by simp) (W.incl₀ m)) hd₀
    rw [show Φ ∘ W.incl₀ = W'.incl₀ ∘ φ from funext h,
      mfderiv_comp m hd₀' (φ.mdifferentiable (by simp) m)] at h1
    exact h1.symm
  have h0 : ∀ v, D (A v) 0 = 0 := fun v =>
    (congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) => T v 0)
      hcomp).trans (hA' (L v))
  have hW := W.orientation₀ m
  have hW' := W'.orientation₀ (φ m)
  have hne : boundaryOrientationDet A ≠ 0 := fun h' =>
    hW.ne (by rw [show boundaryOrientationDet (mfderiv (𝓡 n) (𝓡∂ (n + 1)) W.incl₀ m) = 0 from h',
      mul_zero])
  have hc := mfderiv_single_zero_pos Φ hbd hne h0
  have hdet := boundaryOrientationDet_comp_left D h0
  rw [hcomp, boundaryOrientationDet_comp_right hA'] at hdet
  have hφm := hφ m
  rw [h m]
  change 0 < _ * LinearMap.det D.toLinearMap
  set c := D (EuclideanSpace.single 0 1) 0
  set a := boundaryOrientationDet A
  set a' := boundaryOrientationDet A'
  set s : ℝ := ((W.orientation.sign (W.incl₀ m) : ℤ) : ℝ)
  set s' : ℝ := ((W'.orientation.sign (W'.incl₀ (φ m)) : ℤ) : ℝ)
  set μ : ℝ := ((W.base₀.orientation.sign m : ℤ) : ℝ)
  set μ' : ℝ := ((W'.base₀.orientation.sign (φ m) : ℤ) : ℝ)
  replace hW : s * μ * a < 0 := by simpa [s, μ, a, A] using hW
  replace hW' : s' * μ' * a' < 0 := by simpa [s', μ', a', A'] using hW'
  replace hφm : 0 < μ * μ' * LinearMap.det L.toLinearMap := by simpa [μ, μ', L] using hφm
  have key : s * s' * LinearMap.det D.toLinearMap * (μ * μ * (μ' * μ') * (a * a)) =
      c * (μ * μ' * LinearMap.det L.toLinearMap) * ((s * μ * a) * (s' * μ' * a')) := by
    linear_combination (-(s * s' * (μ * μ * (μ' * μ')) * a)) * hdet
  have hsq : 0 < μ * μ * (μ' * μ') * (a * a) := by
    have : ∀ u : ℤˣ, ((u : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1 := fun u => by
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp
    rw [this, this]
    simpa using mul_self_pos.2 hne
  have hpos : 0 < s * s' * LinearMap.det D.toLinearMap * (μ * μ * (μ' * μ') * (a * a)) :=
    key ▸ mul_pos (mul_pos hc hφm) (mul_pos_of_neg_of_neg hW hW')
  simpa [s, s'] using (mul_pos_iff_of_pos_right hsq).1 hpos

namespace XManifold.Cylinder

open InstantonFloer _root_.HQFT.StateSum

variable {X : Type*} [TopologicalSpace X] {x : X} {M : XManifold.{u} X x n}
  {W : XCobordism.{u} X x n}

/-- The standard cylinder is diffeomorphic to every cylinder, along the product structures. -/
def diffeomorphOfStandard (C : M.Cylinder W) :
    OrientedCylinder.Space n M.M ≃ₘ⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ W.W :=
  M.cylinderData.toDiffeomorph.symm.trans C.toDiffeomorph

theorem isPreserving_diffeomorphOfStandard (C : M.Cylinder W) :
    M.cylinderCobordism.orientation.IsPreserving W.orientation C.diffeomorphOfStandard := by
  refine (ManifoldOrientation.isPreserving_iff_preservesAt _ _).2
    fun q : OrientedCylinder.Space n M.M => ?_
  obtain ⟨t, m, rfl⟩ : ∃ t m, M.slice t m = q :=
    ⟨(Manifold.ProdOverHalfSpace.toProd (m := n) q).1,
      (Manifold.ProdOverHalfSpace.toProd (m := n) q).2, rfl⟩
  have hU : IsPreconnected (range fun s : Icc (0 : ℝ) 1 => M.slice s m) :=
    isPreconnected_range ((Manifold.ModelChange.homeomorph _ _ _).continuous.comp
      (continuous_id.prodMk continuous_const))
  refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
    (n := ∞) (by simp) hU (fun p _ => C.diffeomorphOfStandard.isLocalDiffeomorph p)
    (x₀ := M.slice ⊥ m) ⟨⊥, rfl⟩ ?_ ⟨t, rfl⟩
  exact (ManifoldOrientation.preservesAt_toOrientation_iff _ _ _).2
    (Cobordism.sign_mul_det_mfderiv_pos_incl₀ M.cylinderCobordism.toCobordism W.toCobordism
      C.diffeomorphOfStandard C.base₀.toDiffeomorph C.base₀.isPreserving C.zero m)

/-- Every cylinder over an X-manifold is X-homeomorphic, by the identifications of its bases,
to the standard one with a characteristic map that has the holonomy of the standard one relative
to the ends. -/
theorem exists_xHomeomorph_cylinderCobordism (C : M.Cylinder W) :
    ∃ g h₀ h₁, ∃ e : (XCobordism.mk M.cylinderCobordism.toCobordism g h₀ h₁).XHomeomorph W,
      (∀ m, e.base₀.toDiffeomorph m = C.base₀.toDiffeomorph m) ∧
      (∀ m, e.base₁.toDiffeomorph m = C.base₁.toDiffeomorph m) ∧
      SameHolonomy ((𝓡∂ (n + 1)).boundary _) M.cylinderCobordism.charMap g := by
  let g : C(OrientedCylinder.Space n M.M, X) :=
    W.charMap.comp ⟨C.diffeomorphOfStandard, C.diffeomorphOfStandard.continuous⟩
  have hg₀ : ∀ m, g (M.slice ⊥ m) = M.charMap m := fun m =>
    (congrArg W.charMap (C.zero m)).trans (C.base₀.charMap_comp m)
  have hg₁ : ∀ m, g (M.slice ⊤ m) = M.charMap m := fun m =>
    (congrArg W.charMap (C.one m)).trans (C.base₁.charMap_comp m)
  refine ⟨g, fun p hp => (hg₀ p).trans (M.charMap_basepoint p hp),
    fun p hp => (hg₁ p).trans (M.charMap_basepoint p hp),
    { toDiffeomorph := C.diffeomorphOfStandard
      isPreserving := C.isPreserving_diffeomorphOfStandard
      base₀ :=
        { toDiffeomorph := C.base₀.toDiffeomorph
          isPreserving := C.base₀.isPreserving
          image_basepoints := C.base₀.image_basepoints
          charMap_comp := fun m => congrArg W.charMap (C.zero m).symm }
      base₁ :=
        { toDiffeomorph := C.base₁.toDiffeomorph
          isPreserving := C.base₁.isPreserving
          image_basepoints := C.base₁.image_basepoints
          charMap_comp := fun m => congrArg W.charMap (C.one m).symm }
      incl₀_comp := C.zero
      incl₁_comp := C.one
      charMap_comp := fun _ => rfl },
    fun _ => rfl, fun _ => rfl, ?_⟩
  exact sameHolonomy_of_cylinder g hg₀ hg₁ fun t p hp => C.charMap_basepoint p hp t

end XManifold.Cylinder

end HQFT

end
