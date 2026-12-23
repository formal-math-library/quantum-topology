/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedPoint
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Surface.Degree

/-!
# Homotopies that fix the base points of a surface

The map off a graph is moved along a homotopy.  If the homotopy fixes the base points of the
surfaces on the boundary, the images of the tracks there do not change.

## Main definitions

* `FurtherTheorems.GraphHQFT.FixesPoints`: the homotopy fixes the base points of two surfaces.

## Main results

* `FurtherTheorems.GraphHQFT.TiledSurface.mk_eq_refl`: a point of a surface runs through a
  null-homotopic loop if the map on the surface is the same at the start and at the end.
-/

open FurtherTheory.GraphHQFT

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type*} [TopologicalSpace X] {x : X}

/-- The homotopy `H` of maps off `A` fixes the base points of the surfaces `M` and `N`. -/
def FixesPoints {M N : TiledSurface X x} {W : Type} [TopologicalSpace W] (place : C(M.M ⊕ N.M, W))
    {A : Set W} {g g' : C(↥Aᶜ, X)} (H : g.Homotopy g') : Prop :=
  (∀ p ∈ M.basepoints, ∀ h t, H (t, ⟨place (.inl p), h⟩) = x) ∧
    ∀ p ∈ N.basepoints, ∀ h t, H (t, ⟨place (.inr p), h⟩) = x

/-- Along a homotopy that fixes the base points of a surface and keeps the map on the surface at its
ends, the points that are joined to a base point run through null-homotopic loops. -/
theorem TiledSurface.mk_eq_refl {M : TiledSurface X x} {Z : Type*} [TopologicalSpace Z]
    {f : C(M.Off, Z)} {g g' : C(Z, X)} (H : g.Homotopy g') (hg : ∀ m, g (f m) = M.charMap.1 m)
    (hg' : ∀ m, g' (f m) = M.charMap.1 m) (hH : ∀ p : M.Point, ∀ t, H (t, f p.1) = x)
    {p : M.Point} {m : M.Off} (c : Path p.1 m) {l : Path (M.charMap.1 m) (M.charMap.1 m)}
    (hl : ∀ t, l t = H (t, f m)) : Path.Homotopic.Quotient.mk l = .refl _ := by
  have h : (Path.Homotopic.Quotient.mk (c.map M.charMap.1.continuous)).trans (.mk l) =
      .mk (c.map M.charMap.1.continuous) := by
    refine Eq.trans ?_ (Path.Homotopic.Quotient.refl_trans _)
    exact Path.Homotopic.Quotient.eq.2 (homotopic_trans_of_square
      ⟨fun a => H (a.1, f (c a.2)), by fun_prop⟩ (fun _ => (H.apply_zero _).trans (hg _))
      (fun _ => (H.apply_one _).trans (hg' _))
      (fun t => by simpa using (hH p t).trans (M.charMap.2 p.1 p.2).symm) fun t => by simp [hl])
  rw [← Path.Homotopic.Quotient.refl_trans (.mk l), ← Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_assoc, h]

end FurtherTheorems.GraphHQFT

end
