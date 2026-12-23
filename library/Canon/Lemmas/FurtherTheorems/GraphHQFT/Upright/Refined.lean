/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Bordism

/-!
# Colourings of refinements between surfaces

A refinement of a coloured upright graph between coloured surfaces is coloured along any tracks.

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightBordism.refined`: the refinement with given tracks and colours.
* `FurtherTheorems.GraphHQFT.UprightBordism.refinedRefinement`: it refines the coloured graph.
* `FurtherTheorems.GraphHQFT.UprightGraph.Refinement.ledTrack`: the track of an arc, led to an arc that
  runs on it.
-/

open Set Function CategoryTheory TensorCat RibbonGraphB
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G}

namespace UprightGraph.Refinement

variable {V W : HQFT.Cobordism.{0} 2} {Γ' : UprightGraph W} {Γ : UprightGraph V} {j : V.W → W.W}
  (F : Γ'.Refinement Γ j) {g' : C(↥Γ'.supportᶜ, X)} {g : C(↥Γ.supportᶜ, X)} (hg : Agree j g' g)

/-- The track of an arc, led to the start of an arc of the refinement that runs on it. -/
def ledTrack {r : Γ'.Arc} (ρ : Path.Homotopic.Quotient x (g (Γ.front (F.arc r) 1))) :
    Path.Homotopic.Quotient x (g' (Γ'.front r 1)) :=
  ρ.trans (along (g.comp (Γ.front (F.arc r))) (s := 1) (t := F.height r 1) rfl
    (F.map_front_eq hg rfl 1))

theorem arcElem_ledTrack {r : Γ'.Arc} (ρ : Path.Homotopic.Quotient x (g (Γ.front (F.arc r) 1))) :
    F.arcElem hg φ rfl (F.ledTrack hg ρ) ρ = 1 := by
  rw [arcElem, between, ledTrack, Path.Homotopic.Quotient.trans_assoc, arcClass, along_trans,
    along_self, Path.Homotopic.Quotient.trans_refl, FurtherTheory.GraphHQFT.quot_self]

end UprightGraph.Refinement

namespace UprightBordism

variable {M N : LabelledSurface S φ} (P : UprightBordism M N) {Q : UprightCobordism M N}
  {j : P.space.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ Q.space.W} (F : Q.graph.Refinement P.graph j)
  (hj : ∀ m, j (P.place m) = Q.place m) (hg : UprightGraph.Refinement.Agree j Q.map P.map)
  (ρ : ∀ r, Path.Homotopic.Quotient x (Q.map (Q.graph.front r 1)))
  (τ : ∀ c, Path.Homotopic.Quotient x (Q.map (Q.graph.couponFront c (unitHalf, unitHalf))))
  {U : Q.graph.Arc → B} (κ : ∀ r, U r ≅ (S.action.F (F.arcElem hg φ rfl (ρ r)
    (P.colouring.track (F.arc r)))).obj (P.colouring.colour (F.arc r)))

/-- **A refinement of a coloured graph**, coloured along given tracks. -/
def refined : UprightBordism M N where
  toUprightCobordism := Q
  colouring := F.colouring hg P.colouring ρ τ κ
  colourIso i := S.action.rightDivIso (UprightCobordism.between_mul_arcElem F hj hg i _ _)
    (P.colourIso i) (F.arcIso hg κ (UprightCobordism.arc_arcAt F hj i))

/-- It refines the coloured graph. -/
def refinedRefinement (ho : P.space.orientation.IsPreserving Q.space.orientation j) :
    (P.refined F hj hg ρ τ κ).Refinement P where
  toDiffeomorph := j
  isPreserving := ho
  place_eq := hj
  refines := F
  agree := hg
  colouringIso := F.colouringIso hg P.colouring ρ τ κ
  compIso_colourIso _ := S.action.compIso_rightDivIso _ _ _

end UprightBordism

end FurtherTheorems.GraphHQFT

end
