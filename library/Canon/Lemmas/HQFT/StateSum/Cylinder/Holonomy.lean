/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Cylinder.Construct
import Canon.Lemmas.HQFT.StateSum.Holonomy
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Holonomy along homotopies and on cylinders

Homotopic maps have the same holonomy relative to every set on which the tracks of the homotopy
are null-homotopic.  Two maps on the cylinder over an X-manifold that restrict to the
characteristic map on both ends and are the base point on the segments over the base points
therefore have the same holonomy relative to the ends: both retract to the bottom, and the loop
over a point of the top moves to a base point of its component, where it is constant.

## Main statements

* `HQFT.StateSum.SameHolonomy.of_homotopy`, `HQFT.StateSum.SameHolonomy.of_homotopicRel`.
* `HQFT.StateSum.sameHolonomy_of_cylinder`.
-/

open Set
open scoped Manifold ContDiff unitInterval

universe u v

noncomputable section

namespace HQFT.StateSum

variable {X : Type*} [TopologicalSpace X] {M : Type*} [TopologicalSpace M]

/-- Homotopic maps have the same holonomy relative to a set on which the tracks of the homotopy
are null-homotopic. -/
theorem SameHolonomy.of_homotopy {A : Set M} {g g' : C(M, X)} (F : g.Homotopy g')
    (hA : ∀ m ∈ A, ∃ h : g' m = g m,
      ((F.evalAt m).cast rfl h.symm).Homotopic (Path.refl (g m))) :
    SameHolonomy A g g' :=
  ⟨F.evalAt, hA, fun _ _ p => Path.Homotopic.map_trans_evalAt F p⟩

/-- Maps that are homotopic relative to a set have the same holonomy relative to it. -/
theorem SameHolonomy.of_homotopicRel {A : Set M} {g g' : C(M, X)}
    (h : g.HomotopicRel g' A) : SameHolonomy A g g' := by
  obtain ⟨F⟩ := h
  refine .of_homotopy F.toHomotopy fun m hm => ⟨(F.fst_eq_snd hm).symm, ?_⟩
  exact (Path.ext (funext fun t => F.eq_fst t hm) :
    (F.toHomotopy.evalAt m).cast rfl (F.fst_eq_snd hm) = Path.refl (g m)) ▸ .refl _

/-- In a square whose top and bottom sides are equal and whose left side is constant, the right
side is null-homotopic. -/
theorem homotopic_refl_of_square {a b a' b' : X} (α : Path a b) (β : Path a' b')
    (e₁ : Path a a') (e₂ : Path b b') (hβ : ∀ s, β s = α s) (he : ∀ s, e₁ s = a)
    (h : (α.trans e₂).Homotopic (e₁.trans β)) :
    ∃ hb : b' = b, (e₂.cast rfl hb.symm).Homotopic (Path.refl b) := by
  obtain rfl : a' = a := e₁.target.symm.trans (he 1)
  obtain rfl : b' = b := β.target.symm.trans ((hβ 1).trans α.target)
  obtain rfl : β = α := Path.ext (funext hβ)
  obtain rfl : e₁ = Path.refl a' := Path.ext (funext he)
  refine ⟨rfl, Path.Homotopic.Quotient.eq.1 ?_⟩
  have h' := Path.Homotopic.Quotient.eq.2 h
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans] at h'
  have h'' := congrArg (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk β).symm) h'
  rwa [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans, ← Path.Homotopic.Quotient.mk_refl] at h''

/-- A homotopy between two maps that agree along a path has a null-homotopic track at the end
of the path when it is constant at the beginning. -/
theorem homotopic_evalAt_refl {g g' : C(M, X)} (F : g.Homotopy g') {u v : M} (P : Path u v)
    (hP : ∀ s, g' (P s) = g (P s)) (hu : ∀ t, F (t, u) = g u) :
    ∃ h : g' v = g v, ((F.evalAt v).cast rfl h.symm).Homotopic (Path.refl (g v)) :=
  homotopic_refl_of_square _ _ _ _ hP hu (Path.Homotopic.map_trans_evalAt F P)

section Cylinder

open Manifold Manifold.ProdOverHalfSpace InstantonFloer

variable {x : X} {n : ℕ} {M : XManifold.{u} X x n}

/-- The retraction of the cylinder to its bottom, as a homotopy from a map `g` that is the
characteristic map at the bottom to the map that is constant along the segments. -/
def bottomHomotopy (g : C(OrientedCylinder.Space n M.M, X))
    (h₀ : ∀ m, g (M.slice ⊥ m) = M.charMap m) :
    g.Homotopy M.cylinderCobordism.charMap where
  toFun p := g (ofProd (projIcc 0 1 zero_le_one ((1 - (p.1 : ℝ)) * ((toProd p.2).1 : ℝ)),
    (toProd p.2).2))
  continuous_toFun := by
    have hc : Continuous fun p : I × OrientedCylinder.Space n M.M => toProd p.2 :=
      (ModelChange.homeomorph _ _ _).symm.continuous.comp continuous_snd
    exact g.continuous.comp ((ModelChange.homeomorph _ _ _).continuous.comp
      (((continuous_projIcc).comp (((continuous_const.sub (continuous_subtype_val.comp
        continuous_fst))).mul (continuous_subtype_val.comp (continuous_fst.comp hc)))).prodMk
        (continuous_snd.comp hc)))
  map_zero_left p := by
    suffices h : ∀ t, t = (toProd p).1 → g (ofProd (t, (toProd p).2)) = g p from
      h _ (by simp)
    rintro _ rfl
    rfl
  map_one_left p := by
    suffices h : ∀ t, t = ⊥ → g (ofProd (t, (toProd p).2)) = M.cylinderCobordism.charMap p from
      h _ (by simp; rfl)
    rintro _ rfl
    exact h₀ (toProd p).2

/-- Two maps on the cylinder over an X-manifold that are its characteristic map on both ends and
the base point on the segments over the base points have the same holonomy relative to the
ends. -/
theorem sameHolonomy_of_cylinder (g : C(OrientedCylinder.Space n M.M, X))
    (h₀ : ∀ m, g (M.slice ⊥ m) = M.charMap m) (h₁ : ∀ m, g (M.slice ⊤ m) = M.charMap m)
    (hx : ∀ t, ∀ p ∈ M.basepoints, g (M.slice t p) = x) :
    SameHolonomy ((𝓡∂ (n + 1)).boundary (OrientedCylinder.Space n M.M))
      M.cylinderCobordism.charMap g := by
  refine .of_homotopy (bottomHomotopy g h₀).symm fun q hq => ?_
  replace hq := M.cylinderCobordism.range_union.ge hq
  obtain hq | hq := hq
  · obtain ⟨m, rfl⟩ : ∃ m : M.M, M.slice ⊥ m = q := hq
    refine homotopic_evalAt_refl _ (Path.refl (M.slice ⊥ m)) (fun _ => h₀ m) fun t => ?_
    suffices h : ∀ s, s = ⊥ → g (ofProd (s, m)) = M.charMap m from
      h _ (by simp [XManifold.slice]; rfl)
    rintro _ rfl
    exact h₀ m
  · obtain ⟨m, rfl⟩ : ∃ m : M.M, M.slice ⊤ m = q := hq
    have : LocallyPathConnectedSpace M.M :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) M.M
    obtain ⟨b, hb, hbm⟩ := (M.existsUnique_basepoint m).exists
    rw [← pathComponent_eq_connectedComponent] at hbm
    refine homotopic_evalAt_refl _ ((hbm.somePath.symm).map (M.continuous_slice ⊤))
      (fun s => h₁ _) fun t => ?_
    exact (hx _ b hb).trans (M.charMap_basepoint b hb).symm

end Cylinder

end HQFT.StateSum

end
