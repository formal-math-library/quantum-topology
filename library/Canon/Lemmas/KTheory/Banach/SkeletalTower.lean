/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.LongExact
import Canon.Lemmas.KTheory.SkeletalExact
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.Equiv

/-!
# The long exact sequences of a tower of extensions

A tower of extensions `I (p + 1) → B (p + 1) → B p` that starts at `I 0 ≅ B 0` gives, with the
suspensions by the Euclidean spaces, groups with the exact sequences of `KTheory.SkeletalTower`.

## Main results

* `KTheory.AlgAction.euclideanShift`: one suspension more.
* `KTheory.AlgAction.IsExtension.suspendedBoundary`: the boundary map in every degree.
* `KTheory.AlgAction.skeletalTower`: the tower of the suspensions.
-/

open scoped ZeroAtInfty Topology
open ZeroAtInftyContinuousMap

noncomputable section

namespace KTheory.AlgAction

variable {G : Type*} [Group G] [TopologicalSpace G] {A A' : Type*}
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [NonUnitalNormedRing A'] [NormedSpace ℂ A'] [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A']
  (α : AlgAction G A) {β : AlgAction G A'}

/-- The line times the `j`-dimensional Euclidean space is the next one. -/
def lineProdHomeomorph (j : ℕ) :
    ℝ × EuclideanSpace ℝ (Fin j) ≃ₜ EuclideanSpace ℝ (Fin (j + 1)) :=
  (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (EuclideanSpace.equiv (Fin j) ℝ)).trans
    ((Fin.consEquivL ℝ fun _ : Fin (j + 1) => ℝ).trans
      (EuclideanSpace.equiv (Fin (j + 1)) ℝ).symm)).toHomeomorph

/-- The suspension of the `j`-th suspension is the next one. -/
def euclideanShift (j : ℕ) :
    (α.zeroAtInfty (EuclideanSpace ℝ (Fin (j + 1)))).k0 ≃+
      ((α.zeroAtInfty (EuclideanSpace ℝ (Fin j))).zeroAtInfty ℝ).k0 :=
  (α.k0EquivHomeomorph (lineProdHomeomorph j)).trans
    (α.k0EquivCurry ℝ (EuclideanSpace ℝ (Fin j)))

variable {α}

/-- The shift of suspensions is natural. -/
theorem euclideanShift_natural (j : ℕ) {f : A →ₙₐ[ℂ] A'} (hf : α.IsEquivariant β f)
    (hc : Continuous f) (x : (α.zeroAtInfty (EuclideanSpace ℝ (Fin (j + 1)))).k0) :
    β.euclideanShift j (k0Map (mapValues (EuclideanSpace ℝ (Fin (j + 1))) f hc)
        (hf.mapValues hc) x) =
      k0Map (mapValues ℝ (mapValues (EuclideanSpace ℝ (Fin j)) f hc)
          (continuous_mapValues _ f hc))
        ((hf.mapValues hc).mapValues (continuous_mapValues _ f hc))
        (α.euclideanShift j x) := by
  have h₁ := k0Map_congr
    ((β.isEquivariant_compHomeomorph (lineProdHomeomorph j)).comp (hf.mapValues hc))
    ((hf.mapValues hc).comp (α.isEquivariant_compHomeomorph (lineProdHomeomorph j)))
    (fun φ => ZeroAtInftyContinuousMap.ext fun z => rfl) x
  have h₂ := k0Map_congr
    ((β.isEquivariant_curryZeroAtInfty (X := ℝ) (Y := EuclideanSpace ℝ (Fin j))).comp
      (hf.mapValues hc))
    (((hf.mapValues hc).mapValues (continuous_mapValues _ f hc)).comp
      (α.isEquivariant_curryZeroAtInfty (X := ℝ) (Y := EuclideanSpace ℝ (Fin j))))
    (fun φ => ZeroAtInftyContinuousMap.ext fun s => ZeroAtInftyContinuousMap.ext fun y => rfl)
    (α.k0EquivHomeomorph (lineProdHomeomorph j) x)
  have e : β.k0EquivHomeomorph (lineProdHomeomorph j)
        (k0Map (mapValues (EuclideanSpace ℝ (Fin (j + 1))) f hc) (hf.mapValues hc) x) =
      k0Map (mapValues (ℝ × EuclideanSpace ℝ (Fin j)) f hc) (hf.mapValues hc)
        (α.k0EquivHomeomorph (lineProdHomeomorph j) x) :=
    (k0Map_k0Map _ _ x).trans (h₁.trans (k0Map_k0Map _ _ x).symm)
  exact (congrArg (β.k0EquivCurry ℝ (EuclideanSpace ℝ (Fin j))) e).trans
    ((k0Map_k0Map _ _ _).trans (h₂.trans (k0Map_k0Map _ _ _).symm))

/-- Exactness is carried along isomorphisms that commute with the first map. -/
theorem exact_comp_equiv {X X' Y Y' Z : Type*} [AddCommGroup X] [AddCommGroup X'] [AddCommGroup Y]
    [AddCommGroup Y'] [AddCommGroup Z] (e : X ≃+ X') (e' : Y ≃+ Y') (f : X →+ Y) (f' : X' →+ Y')
    (g : Y' →+ Z) (hc : ∀ x, e' (f x) = f' (e x)) (hex : ∀ y, g y = 0 ↔ ∃ x, f' x = y) :
    Function.Exact f (g.comp e'.toAddMonoidHom) := fun y => by
  refine (hex (e' y)).trans ⟨fun ⟨x, hx⟩ => ⟨e.symm x, e'.injective ?_⟩, fun ⟨x, hx⟩ => ⟨e x, ?_⟩⟩
  · rw [hc, e.apply_symm_apply, hx]
  · rw [← hc, hx]

section Extension

variable {I B : Type*} [NonUnitalNormedRing I] [NormedSpace ℂ I] [IsScalarTower ℂ I I]
  [SMulCommClass ℂ I I] [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B]
  [SMulCommClass ℂ B B] [CompleteSpace I] [CompleteSpace A] [CompleteSpace B]
  [IsTopologicalGroup G] [CompactSpace G] {η : AlgAction G I} {γ : AlgAction G B}
  {i : I →ₙₐ[ℂ] A} {q : A →ₙₐ[ℂ] B}

/-- The boundary map of an extension from a suspension of the quotient. -/
def IsExtension.suspendedBoundary (h : IsExtension η α γ i q) (j : ℕ) :
    (γ.zeroAtInfty (EuclideanSpace ℝ (Fin (j + 1)))).k0 →+
      (η.zeroAtInfty (EuclideanSpace ℝ (Fin j))).k0 :=
  (h.zeroAtInfty (X := EuclideanSpace ℝ (Fin j))).boundary.comp
    (γ.euclideanShift j).toAddMonoidHom

/-- Exactness at the middle algebra of every suspension. -/
theorem IsExtension.exact_suspended (h : IsExtension η α γ i q) (j : ℕ) :
    Function.Exact
      (k0Map (mapValues (EuclideanSpace ℝ (Fin j)) i h.continuous_left)
        (h.left_equivariant.mapValues h.continuous_left))
      (k0Map (mapValues (EuclideanSpace ℝ (Fin j)) q h.continuous_right)
        (h.right_equivariant.mapValues h.continuous_right)) := fun _ =>
  ⟨fun hx => h.zeroAtInfty.exists_k0Map_eq hx, fun ⟨y, hy⟩ =>
    hy ▸ h.zeroAtInfty.k0Map_k0Map_eq_zero y⟩

/-- Exactness at the quotient of every suspension. -/
theorem IsExtension.exact_suspendedBoundary (h : IsExtension η α γ i q) (j : ℕ) :
    Function.Exact
      (k0Map (mapValues (EuclideanSpace ℝ (Fin (j + 1))) q h.continuous_right)
        (h.right_equivariant.mapValues h.continuous_right))
      (h.suspendedBoundary j) :=
  exact_comp_equiv (α.euclideanShift j) (γ.euclideanShift j) _ _ _
    (euclideanShift_natural j h.right_equivariant h.continuous_right)
    fun y => (h.zeroAtInfty (X := EuclideanSpace ℝ (Fin j))).boundary_eq_zero_iff y

/-- Exactness at the ideal of every suspension. -/
theorem IsExtension.exact_suspendedBoundary_left (h : IsExtension η α γ i q) (j : ℕ) :
    Function.Exact (h.suspendedBoundary j)
      (k0Map (mapValues (EuclideanSpace ℝ (Fin j)) i h.continuous_left)
        (h.left_equivariant.mapValues h.continuous_left)) := fun y => by
  refine (h.zeroAtInfty.k0Map_eq_zero_iff_exists_boundary y).trans
    ⟨fun ⟨x, hx⟩ => ⟨(γ.euclideanShift j).symm x, ?_⟩, fun ⟨x, hx⟩ => ⟨_, hx⟩⟩
  exact (congrArg (h.zeroAtInfty (X := EuclideanSpace ℝ (Fin j))).boundary
    ((γ.euclideanShift j).apply_symm_apply x)).trans hx

end Extension

section Tower

universe u v

variable {B : ℕ → Type u} {J : ℕ → Type v} [∀ p, NonUnitalNormedRing (B p)]
  [∀ p, NormedSpace ℂ (B p)] [∀ p, IsScalarTower ℂ (B p) (B p)]
  [∀ p, SMulCommClass ℂ (B p) (B p)] [∀ p, CompleteSpace (B p)]
  [∀ p, NonUnitalNormedRing (J p)] [∀ p, NormedSpace ℂ (J p)]
  [∀ p, IsScalarTower ℂ (J p) (J p)] [∀ p, SMulCommClass ℂ (J p) (J p)]
  [∀ p, CompleteSpace (J p)] [IsTopologicalGroup G] [CompactSpace G]
  {β : ∀ p, AlgAction G (B p)} {η : ∀ p, AlgAction G (J p)}

/-- **The exact sequences of a tower of extensions**, in all suspensions. -/
def skeletalTower {i : ∀ p, J p →ₙₐ[ℂ] B p} {r : ∀ p, B (p + 1) →ₙₐ[ℂ] B p}
    (h : ∀ p, IsExtension (η (p + 1)) (β (p + 1)) (β p) (i (p + 1)) (r p))
    (hic : ∀ p, Continuous (i p)) (hie : ∀ p, (η p).IsEquivariant (β p) (i p))
    (h0 : ∀ j, Function.Bijective
      (k0Map (mapValues (EuclideanSpace ℝ (Fin j)) (i 0) (hic 0)) ((hie 0).mapValues (hic 0)))) :
    SkeletalTower (fun p j => ↥((β p).zeroAtInfty (EuclideanSpace ℝ (Fin j))).k0)
      (fun p j => ↥((η p).zeroAtInfty (EuclideanSpace ℝ (Fin j))).k0) where
  inclusion p j := k0Map (mapValues (EuclideanSpace ℝ (Fin j)) (i p) (hic p))
    ((hie p).mapValues (hic p))
  restriction p j := k0Map (mapValues (EuclideanSpace ℝ (Fin j)) (r p) (h p).continuous_right)
    ((h p).right_equivariant.mapValues (h p).continuous_right)
  boundary p j := (h p).suspendedBoundary j
  bijective_zero := h0
  exact_skeleton p j := (h p).exact_suspended j
  exact_below p j := (h p).exact_suspendedBoundary j
  exact_stratum p j := (h p).exact_suspendedBoundary_left j

end Tower

end KTheory.AlgAction
