/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.TwoHandle.PushOff
import Canon.Lemmas.FurtherNotions.TransverseEnds.Inclusion

/-!
# Attaching a 2-handle induces an epimorphism of skein modules

Let `h` be a 2-handle attached along `γ` to the closed region `N` of a three-manifold, where `N` is
a topological manifold of dimension three, and let the framed points lie on the boundary of `N` off
the handle.  Every relative framed link of `N ∪ h` is isotopic to one in `N`, so the inclusion of
`N` in `N ∪ h` induces a surjective map of relative Kauffman bracket skein modules.
-/

open Set Function Module
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.TwoHandle

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {N h γ : Set W} {k : ℕ} {ξ : Fin k → ℝ → W}

/-- A 2-handle is closed. -/
theorem isClosed_of_isTwoHandle (hh : IsTwoHandle I N h γ) : IsClosed h := by
  obtain ⟨-, η, hP⟩ := hh
  exact (isCompact_handle (I := I) (N := N) (γ := γ) hP).isClosed

/-- **The handle is attached along the boundary.**  A 2-handle attached to a region `N` which is a
topological manifold of dimension three meets `N` in boundary points of this manifold. -/
theorem mem_boundary_of_isTwoHandle (hh : IsTwoHandle I N h γ)
    (hN3 : TopManifold.IsTopologicalManifold 3 N) (x : N) (hx : (x : W) ∈ h) :
    x ∈ TopManifold.boundary 3 N := by
  obtain ⟨hE, η, hP⟩ := hh
  exact mem_boundary_of_mem_handle (I := I) (γ := γ) (η := η) hE hP hN3 x hx

/-- **Every link with a 2-handle attached is isotopic to one without it.**  A relative framed link
of `N ∪ h` is isotopic in `N ∪ h` to a relative framed link of `N`. -/
theorem exists_relIsotopic_of_isTwoHandle (hh : IsTwoHandle I N h γ) (hN : IsClosed N)
    (hN3 : TopManifold.IsTopologicalManifold 3 N) (hξ : IsFramedPoints I N ξ)
    (hξh : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∉ h) (L : RelLink I (N ∪ h) ξ) :
    ∃ L' : RelLink I (N ∪ h) ξ, IsRelLink I N ξ L'.1 ∧ RelIsotopic I (N ∪ h) ξ L L' := by
  obtain ⟨hE, η, hP⟩ := hh
  obtain ⟨L₁, L₂, h1, h2, h3, -⟩ :=
    exists_relBandIsotopic_disjoint_handle (γ := γ) hE hP hN hN3 hξ hξh L.2
  exact ⟨⟨L₂, h2.isRelLink_snd⟩, h3, Relation.EqvGen.trans _ ⟨L₁, h1.isRelLink_snd⟩ _
    (Relation.EqvGen.rel _ _ h1) (Relation.EqvGen.rel _ _ h2)⟩

/-- The region with a 2-handle attached contains the region and agrees with it near the framed
points off the handle. -/
theorem isEnlargement_of_isTwoHandle (hh : IsTwoHandle I N h γ) (hξ : IsFramedPoints I N ξ)
    (hξh : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∉ h) : IsEnlargement I N (N ∪ h) ξ where
  subset := subset_union_left
  isFramedPoints := isFramedPoints_union (isClosed_of_isTwoHandle hh) hξ hξh
  exists_isOpen := ⟨hᶜ, (isClosed_of_isTwoHandle hh).isOpen_compl, hξh, by
    rw [union_inter_distrib_right, inter_compl_self, union_empty]⟩

/-- **Attaching a 2-handle induces an epimorphism.**  The map of relative Kauffman bracket skein
modules induced by the inclusion of `N` in `N ∪ h` is surjective. -/
theorem surjective_inclusion_of_isTwoHandle (hh : IsTwoHandle I N h γ) (hN : IsClosed N)
    (hN3 : TopManifold.IsTopologicalManifold 3 N) (hξ : IsFramedPoints I N ξ)
    (hξh : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∉ h) (o : Manifold.Orientation I W) (R : Type*)
    [CommRing R] (A : Rˣ) :
    Surjective ((isEnlargement_of_isTwoHandle hh hξ hξh).inclusion o R A) := by
  intro x
  induction x using RelSkeinModule.induction_on with
  | mk L hL =>
    obtain ⟨L', h1, h2⟩ := exists_relIsotopic_of_isTwoHandle hh hN hN3 hξ hξh ⟨L, hL⟩
    exact ⟨RelSkeinModule.mk o N ξ R A L'.1, (IsEnlargement.inclusion_mk o R A _ h1).trans
      (RelSkeinModule.mk_eq_mk_of_relIsotopic o (N ∪ h) ξ R A h2).symm⟩
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x + y, map_add _ _ _⟩
  | smul r x hx =>
    obtain ⟨x, rfl⟩ := hx
    exact ⟨r • x, map_smul _ _ _⟩

end FurtherTheory.TwoHandle
