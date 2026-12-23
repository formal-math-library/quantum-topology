/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Boundary

/-!
# The ends of coloured cobordisms

An end of a coloured `G`-graph that the graph does not meet is a surface without marked points.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.plain`: an end without marked points.
* `FurtherTheory.GraphHQFT.ColouredCobordism.ends`: the identification of the boundary.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- A surface that is identified with an end of the boundary off the graph. -/
def ColouredSurface.EndIso.plain (P : ColouredXGraph S φ) (o : Bool) (M : XManifold.{0} X x 2)
    (f : M.M ≃ₘ⟮𝓡 2, 𝓡 2⟯ (endSurface P.space o).M)
    (hf : M.orientation.IsPreserving (endSurface P.space o).orientation f)
    (hp : f '' M.basepoints = (endSurface P.space o).basepoints)
    (hd : ∀ m, endIncl P.space o (f m) ∈ P.graph.supportᶜ) (g : P.mapClass.Rep)
    (hg : ∀ m, g.1.1 ⟨_, hd m⟩ = M.charMap m) :
    (ColouredSurface.ofXManifold S φ M).EndIso P o where
  toDiffeomorph := f
  isPreserving := hf
  image_basepoints := hp
  mem_marks m := ⟨fun h => (hd m h).elim, fun h => h.elim⟩
  tip a := a.2.elim
  apply_mark a := a.2.elim
  direction_eq a := a.2.elim
  sign_eq a := a.2.elim
  mapClass_eq := ⟨⟨_, rfl⟩, g, fun m _ h =>
    (hg m.1).symm.trans (congrArg g.1.1 (Subtype.ext h.symm))⟩
  colourIso {_ _ a} := a.2.elim
  colourIso_comp {_ _ a} := a.2.elim

namespace ColouredCobordism

variable {M N : ColouredSurface S φ} {P Q : ColouredCobordism M N}

/-- The points of the manifold that are identified with the points of the two surfaces. -/
def ends (P : ColouredCobordism M N) : M.M ⊕ N.M → P.space.W :=
  Sum.elim P.source.toFun P.target.toFun

theorem ends_mem_boundary : ∀ m, P.ends m ∈ (𝓡∂ (2 + 1)).boundary P.space.W :=
  Sum.rec P.source.mem_boundary P.target.mem_boundary

end ColouredCobordism

end FurtherTheory.GraphHQFT
