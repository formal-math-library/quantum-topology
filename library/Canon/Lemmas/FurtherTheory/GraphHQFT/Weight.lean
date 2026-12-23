/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing
import Canon.FurtherTheory.GraphHQFT.Gluing.Cylinder
import Canon.FurtherTheory.GraphHQFT.Gluing.SameMorphism

/-!
# Weights of coupons

A weight is a number for every coupon of a coloured `G`-graph.  The product of the weights of the
coupons of a coloured `G`-cobordism depends on its morphism alone and is multiplicative.

## Main definitions

* `FurtherTheory.GraphHQFT.Weight`: weights.
* `FurtherTheory.GraphHQFT.Weight.total`: the product.
* `FurtherTheory.GraphHQFT.Weight.legs`: a weight that sees the numbers of inputs and outputs.
-/

open Set CategoryTheory MonoidalCategory TensorCat

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- A **weight**: a number for every coupon of a coloured graph that is kept when the graph is
changed or glued, and is `1` for the coupons that are inserted. -/
structure Weight (S : BraidedGCrossed k G C) (φ : FundamentalGroup.Concat X x ≃* G) where
  /-- The number of a coupon. -/
  toFun (P : ColouredXGraph S φ) : Fin P.graph.coupons → k
  map_iso {P Q : ColouredXGraph S φ} (f : P.Iso Q) (c) : toFun Q (f.coupon c) = toFun P c
  map_stabilise (P : ColouredXGraph S φ) {Γ : RibbonGraph P.space} (J : P.graph.Insertion Γ) (h)
    (c) : toFun (P.stabilise J h) (J.coupon c) = c.elim 1 (toFun P)
  map_conjugateOn (P : ColouredXGraph S φ) (κ : G) (D) (c) :
    toFun (P.conjugateOn κ D) c = toFun P c
  map_part {P Q : ColouredXGraph S φ} {h : Q.mapClass.Rep} {j : P.space.W → Q.space.W}
    (F : P.Part Q h j) (c) : toFun Q (F.coupon c) = toFun P c
  map_gluing {L M N : ColouredSurface S φ} {P : ColouredCobordism L M} {R : ColouredCobordism M N}
    {Q : ColouredCobordism L N} (h : P.Composite R Q) (a) :
    toFun Q.toColouredXGraph (h.junction a).coupon = 1

variable {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace Weight

section Total

variable (w : Weight S φ)

/-- The product of the numbers of the coupons. -/
def total (P : ColouredXGraph S φ) : k :=
  ∏ c, w.toFun P c

/-- An inserted coupon does not count. -/
theorem total_stabilise (P : ColouredXGraph S φ) {Γ : RibbonGraph P.space} (J : P.graph.Insertion Γ)
    (h) : w.total (P.stabilise J h) = w.total P := by
  refine (J.coupon.prod_comp (w.toFun (P.stabilise J h))).symm.trans ?_
  simp [w.map_stabilise, total]

variable {L M N L' M' L'' M'' : ColouredSurface S φ}

/-- Cobordisms that represent the same morphism have the same product. -/
theorem total_eq_of_sameMorphism {P Q : ColouredCobordism M N} (h : P.SameMorphism Q) :
    w.total P.toColouredXGraph = w.total Q.toColouredXGraph := by
  induction h with
  | rel P Q h =>
    obtain ⟨f, -⟩ | ⟨_, J, h, _, _, rfl, -⟩ | ⟨κ, D, _, _, _, _, rfl, -⟩ := h
    · exact Fintype.prod_equiv f.coupon _ _ fun c => (w.map_iso f c).symm
    · exact (w.total_stabilise _ J h).symm
    · exact Finset.prod_congr rfl fun c _ => (w.map_conjugateOn _ κ D c).symm
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h.trans h'

/-- A cylinder has no coupons. -/
theorem total_cylinder {W : ColouredCobordism M M} (h : W.Cylinder) :
    w.total W.toColouredXGraph = 1 := by
  have : IsEmpty (Fin W.graph.coupons) := h.coupons_eq ▸ inferInstance
  exact Finset.prod_of_isEmpty _

/-- The product of a composite is the product of both. -/
theorem total_composite {P : ColouredCobordism L M} {R : ColouredCobordism M N}
    {Q : ColouredCobordism L N} (h : P.Composite R Q) :
    w.total Q.toColouredXGraph = w.total P.toColouredXGraph * w.total R.toColouredXGraph := by
  classical
  have : Fintype M.marks := M.finite_marks.fintype
  refine (h.bijective_coupon.prod_comp (w.toFun _)).symm.trans ?_
  simp [w.map_part h.part₀, w.map_part h.part₁, w.map_gluing h, total]

/-- The product of a disjoint union is the product of both. -/
theorem total_union {D₀ : L.DisjointUnion L' L''} {D₁ : M.DisjointUnion M' M''}
    {P : ColouredCobordism L M} {P' : ColouredCobordism L' M'} {Q : ColouredCobordism L'' M''}
    (h : ColouredCobordism.DisjointUnion D₀ D₁ P P' Q) :
    w.total Q.toColouredXGraph = w.total P.toColouredXGraph * w.total P'.toColouredXGraph := by
  refine (h.bijective_coupon.prod_comp (w.toFun _)).symm.trans ?_
  simp [w.map_part h.part₀, w.map_part h.part₁, total]

end Total

variable (S φ) in
/-- Numbers `n i j` for the coupons with `i` inputs and `j` outputs, with `n 1 1 = 1`. -/
def legs (n : ℕ → ℕ → k) (hn : n 1 1 = 1) : Weight S φ where
  toFun P c := n (P.graph.legs c false).length (P.graph.legs c true).length
  map_iso f c := by simp [f.legs_eq]
  map_stabilise P Γ J h c := by
    change n (Γ.legs _ _).length (Γ.legs _ _).length = _
    cases c <;> simp [hn, J.legs_false, J.legs_true, J.legs_eq]
  map_conjugateOn _ _ _ _ := rfl
  map_part F c := by simp [F.isPart.legs_eq]
  map_gluing h a := by simp [(h.junction a).legs_bottom, (h.junction a).legs_top, hn]

end Weight

end FurtherTheory.GraphHQFT

end
