/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Bordism

/-!
# Upright graphs without arcs

An upright graph between surfaces without arcs is empty.  It is a refinement of every other one that
differs from it by a diffeomorphism.

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightBordism.Refinement.ofIsEmpty`: the refinement.
-/

open Set Function CategoryTheory TensorCat
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

namespace UprightGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : UprightGraph W)

theorem isEmpty_coupon [IsEmpty Γ.Arc] : IsEmpty Γ.Coupon :=
  ⟨fun c => isEmptyElim (Γ.leg false ⟨c, ⟨0, Γ.size_pos c⟩⟩)⟩

theorem notMem_support [IsEmpty Γ.Arc] (w : W.W) : w ∉ Γ.support := by
  have := Γ.isEmpty_coupon
  rintro (h | h) <;> simp at h

end UprightGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G} {M N : LabelledSurface S φ}

/-- Upright graphs without arcs that differ by a diffeomorphism refine each other. -/
def UprightBordism.Refinement.ofIsEmpty {P' P : UprightBordism M N} [IsEmpty P'.graph.Arc]
    [IsEmpty P.graph.Arc] (Φ : P.space.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ P'.space.W)
    (hΦ : P.space.orientation.IsPreserving P'.space.orientation Φ)
    (h : ∀ m, Φ (P.place m) = P'.place m) (hg : UprightGraph.Refinement.Agree Φ P'.map P.map) :
    P'.Refinement P :=
  have := P'.graph.isEmpty_coupon
  have := P.graph.isEmpty_coupon
  { toDiffeomorph := Φ
    isPreserving := hΦ
    place_eq := h
    refines :=
      { continuous := Φ.continuous
        injective := Φ.injective
        mapsTo_boundary := by
          rw [← P.range_place, ← P'.range_place]
          rintro _ ⟨m, rfl⟩
          exact ⟨m, (h m).symm⟩
        mapsTo_support := fun w hw => (P.graph.notMem_support w hw).elim
        arc := isEmptyElim
        coupon := isEmptyElim
        injective_coupon := fun c => isEmptyElim c
        size_eq := isEmptyElim
        arc_leg := fun _ => isEmptyElim
        coupon_eq := isEmptyElim
        arc_eq := isEmptyElim
        size_inserted := isEmptyElim
        arc_inserted := isEmptyElim
        coupon_inserted := isEmptyElim }
    agree := hg
    colouringIso := ⟨isEmptyElim, isEmptyElim, isEmptyElim⟩
    compIso_colourIso := fun i => (IsEmpty.false (P.arcAt i)).elim }

end FurtherTheorems.GraphHQFT

end
