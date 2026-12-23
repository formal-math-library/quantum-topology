/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.SkeletalTower

/-!
# The change of group and naturality in the long exact sequences

An extension for a group is one for every group that maps to it, and the change of group commutes
with the maps of equivariant maps and with the boundary homomorphism.  Maps of extensions
commute with the suspended boundaries.

## Main results

* `KTheory.AlgAction.IsEquivariant.comap`, `KTheory.AlgAction.IsExtension.comap`: the maps and
  extensions after the change of group.
* `KTheory.AlgAction.k0Restrict_k0Map`: the change of group commutes with the induced maps.
* `KTheory.AlgAction.IsExtension.k0Restrict_boundary`,
  `KTheory.AlgAction.IsExtension.k0Restrict_suspendedBoundary`: it commutes with the boundary.
* `KTheory.AlgAction.IsExtension.suspendedBoundary_natural`: naturality in every degree.
-/

open scoped ZeroAtInfty Topology

namespace KTheory.AlgAction

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {I A B : Type*}
  [NonUnitalNormedRing I] [NormedSpace ℂ I] [IsScalarTower ℂ I I] [SMulCommClass ℂ I I]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  {η : AlgAction G I} {α : AlgAction G A} {β : AlgAction G B}
  {i : I →ₙₐ[ℂ] A} {p : A →ₙₐ[ℂ] B} (φ : H →* G) (hφ : Continuous φ)

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] in
/-- An equivariant map stays equivariant after the change of group. -/
theorem IsEquivariant.comap {f : A →ₙₐ[ℂ] B} (hf : α.IsEquivariant β f) :
    (α.comap φ hφ).IsEquivariant (β.comap φ hφ) f := fun g a => hf (φ g) a

/-- The change of group commutes with the maps of equivariant maps. -/
theorem k0Restrict_k0Map {f : A →ₙₐ[ℂ] B} (hf : α.IsEquivariant β f) (x : α.k0) :
    β.k0Restrict φ hφ (k0Map f hf x) = k0Map f (hf.comap φ hφ) (α.k0Restrict φ hφ x) := by
  refine Subtype.ext ?_
  show β.unitK0Restrict φ hφ (unitK0Map f hf x) =
    unitK0Map f (hf.comap φ hφ) (α.unitK0Restrict φ hφ x)
  refine DFunLike.congr_fun (k0_hom_ext (φ := (β.unitK0Restrict φ hφ).comp (unitK0Map f hf))
    (ψ := (unitK0Map f (hf.comap φ hφ)).comp (α.unitK0Restrict φ hφ)) fun P => ?_)
    (x : equivariantK0 α.unitAction)
  simp only [AddMonoidHom.comp_apply, unitK0Map_of, unitK0Restrict, equivariantK0.lift_of]
  rfl

namespace IsExtension

omit [IsScalarTower ℂ I I] [SMulCommClass ℂ I I] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] in
/-- An extension is an extension for every group that maps to the group. -/
theorem comap (h : IsExtension η α β i p) :
    IsExtension (η.comap φ hφ) (α.comap φ hφ) (β.comap φ hφ) i p where
  left_equivariant := h.left_equivariant.comap φ hφ
  right_equivariant := h.right_equivariant.comap φ hφ
  injective := h.injective
  continuous_left := h.continuous_left
  continuous_right := h.continuous_right
  surjective := h.surjective
  exact := h.exact

variable [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup H] [CompactSpace H]
  [CompleteSpace I] [CompleteSpace A] [CompleteSpace B]

/-- The change of group commutes with the boundary. -/
theorem k0Restrict_boundary (h : IsExtension η α β i p) (x : (β.zeroAtInfty ℝ).k0) :
    η.k0Restrict φ hφ (h.boundary x) =
      (h.comap φ hφ).boundary ((β.zeroAtInfty ℝ).k0Restrict φ hφ x) := by
  refine (h.comap φ hφ).bijective_k0Map_coneInl.1 ?_
  refine Eq.trans ?_ ((h.comap φ hφ).k0Map_coneInl_boundary _).symm
  have e₁ := k0Restrict_k0Map φ hφ h.isExtension_coneInl.left_equivariant (h.boundary x)
  rw [h.k0Map_coneInl_boundary] at e₁
  exact e₁.symm.trans (k0Restrict_k0Map φ hφ (isEquivariant_coneInr h.right_equivariant) x)

/-- The change of group commutes with the suspended boundaries. -/
theorem k0Restrict_suspendedBoundary (h : IsExtension η α β i p) (j : ℕ)
    (x : (β.zeroAtInfty (EuclideanSpace ℝ (Fin (j + 1)))).k0) :
    (η.zeroAtInfty (EuclideanSpace ℝ (Fin j))).k0Restrict φ hφ (h.suspendedBoundary j x) =
      (h.comap φ hφ).suspendedBoundary j
        ((β.zeroAtInfty (EuclideanSpace ℝ (Fin (j + 1)))).k0Restrict φ hφ x) := by
  refine (k0Restrict_boundary φ hφ (h.zeroAtInfty (X := EuclideanSpace ℝ (Fin j))) _).trans
    (congrArg ((h.comap φ hφ).zeroAtInfty (X := EuclideanSpace ℝ (Fin j))).boundary ?_)
  exact (k0Restrict_k0Map φ hφ _ _).trans
    (congrArg _ (k0Restrict_k0Map φ hφ _ x))

variable {I' A' B' : Type*}
  [NonUnitalNormedRing I'] [NormedSpace ℂ I'] [IsScalarTower ℂ I' I'] [SMulCommClass ℂ I' I']
  [NonUnitalNormedRing A'] [NormedSpace ℂ A'] [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A']
  [NonUnitalNormedRing B'] [NormedSpace ℂ B'] [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B']
  [CompleteSpace I'] [CompleteSpace A'] [CompleteSpace B']
  {η' : AlgAction G I'} {α' : AlgAction G A'} {β' : AlgAction G B'}
  {i' : I' →ₙₐ[ℂ] A'} {p' : A' →ₙₐ[ℂ] B'}

omit [IsTopologicalGroup H] [CompactSpace H] in
/-- Maps of extensions commute with the suspended boundaries. -/
theorem suspendedBoundary_natural (h : IsExtension η α β i p) (h' : IsExtension η' α' β' i' p')
    {fI : I →ₙₐ[ℂ] I'} {fA : A →ₙₐ[ℂ] A'} {fB : B →ₙₐ[ℂ] B'} (hI : η.IsEquivariant η' fI)
    (hA : α.IsEquivariant α' fA) (hB : β.IsEquivariant β' fB) (hIc : Continuous fI)
    (hAc : Continuous fA) (hBc : Continuous fB)
    (hi : ∀ x, fA (i x) = i' (fI x)) (hp : ∀ a, fB (p a) = p' (fA a)) (j : ℕ)
    (x : (β.zeroAtInfty (EuclideanSpace ℝ (Fin (j + 1)))).k0) :
    k0Map (ZeroAtInftyContinuousMap.mapValues (EuclideanSpace ℝ (Fin j)) fI hIc)
        (hI.mapValues hIc) (h.suspendedBoundary j x) =
      h'.suspendedBoundary j
        (k0Map (ZeroAtInftyContinuousMap.mapValues (EuclideanSpace ℝ (Fin (j + 1))) fB hBc)
          (hB.mapValues hBc) x) :=
  ((h.zeroAtInfty (X := EuclideanSpace ℝ (Fin j))).boundary_natural
    (h'.zeroAtInfty (X := EuclideanSpace ℝ (Fin j))) (hI.mapValues hIc) (hA.mapValues hAc)
    (hB.mapValues hBc) (ZeroAtInftyContinuousMap.continuous_mapValues _ fB hBc)
    (fun φ => ZeroAtInftyContinuousMap.ext fun y => hi (φ y))
    (fun φ => ZeroAtInftyContinuousMap.ext fun y => hp (φ y)) _).trans
    (congrArg (h'.zeroAtInfty (X := EuclideanSpace ℝ (Fin j))).boundary
      (euclideanShift_natural j hB hBc x).symm)

end IsExtension

end KTheory.AlgAction
