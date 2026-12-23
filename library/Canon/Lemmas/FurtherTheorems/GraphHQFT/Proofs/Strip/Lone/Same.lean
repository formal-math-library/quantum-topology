/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Entry
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Standard
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Tied.AllTied

/-!
# Isomorphic cobordisms without coupons that carry no arcs

Isomorphic coloured `G`-cobordisms are isomorphic without the coupons that carry no arcs.
-/

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.ColouredCobordism

open CategoryTheory MonoidalCategory TensorCat

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  {S : BraidedGCrossed k G γ.GCentre} {T : PointedEilenbergMacLaneOne G X x}
  {M N : ColouredSurface S T.fundamentalGroupEquiv} {P Q : ColouredCobordism M N}

/-- **Isomorphic cobordisms have isomorphic reduced cobordisms.** -/
theorem Same.tied (h : P.Same Q) : P.tied.Same Q.tied :=
  let ⟨F, H⟩ := h
  ⟨F.tied, ColouredSurface.EndIso.carries_tied H.1, ColouredSurface.EndIso.carries_tied H.2⟩

/-- A cobordism all of whose coupons have arcs is isomorphic with its reduced cobordism. -/
theorem tied_same (h : P.graph.IsTied) : P.tied.Same P :=
  have h c : ¬P.graph.IsLone c := not_forall.2 (h c)
  ⟨P.tiedIso h, P.source.carries_tiedIso h, P.target.carries_tiedIso h⟩

end FurtherTheory.GraphHQFT.ColouredCobordism
