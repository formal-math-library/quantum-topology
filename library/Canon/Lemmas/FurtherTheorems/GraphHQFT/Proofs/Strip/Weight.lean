/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Region
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.StripMap
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Strip.Strand

/-!
# The weight of a graph with labels and states on its sheets

The state sum of a plexus contains a product of weights of the strips and coupons.  It depends on
the objects and states on both sides of the triangles of the strips only.  So it is a weight on the
boundary of the exterior of the thickened graph.

## Main definitions

* `FurtherTheory.GraphHQFT.halfArc`: the weight of a strip.
* `FurtherTheory.GraphHQFT.graphWeight`: the weight of a graph.
* `FurtherTheory.GraphHQFT.sheetWeight`: the weight for labels and states on the sheets.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT.StateSum
open FieldTheoryResults.DeltaSurface (sideMiddlePoint)

universe w w' v' v'' v u' u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {D : Type u'} [Category.{v''} D]
  [MonoidalCategory D] [RightRigidCategory D] [PivotalCategoryB D] (F : D ⥤ C) [F.Monoidal]

/-- **The weight of a strip**, for the end `e` of an arc.  The objects `ob near o i` are on the
edges of its triangles, seen from the side `o`, with the states `s near o`.  The diagonal on this
side rises if `ρ o`.  The arc is in the state `m` in its middle and in the state `n` at its end. -/
def halfArc (ρ : Bool → Bool) (e : Bool) {V U : D}
    (κ : ∀ A : C, A ⊗ F.obj (signed (e != false) V) ⟶ F.obj (signed (e != false) U) ⊗ A)
    (ob : Bool → Bool → Fin 3 → C) (s : Bool → Bool → ℕ) (m n : ℕ) : k :=
  StateSum.sphericalTrace k (ob true true 1) <|
    halfStrand k (fun L R => fromMiddle k F V m L R e) κ ρ ob s ≫ covec k _ _ n

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}

/-- The objects at a base of a coupon, from left to right. -/
def besideCoupon (ob : Γ.Leg → Bool → Bool → Fin 3 → C) (c : Fin Γ.coupons) (top : Bool) :
    Fin ((Γ.legs c top).length + 1) → C :=
  Fin.cons (if h : 0 < (Γ.legs c false).length then ob ⟨c, false, ⟨0, h⟩⟩ true true 1
    else if h : 0 < (Γ.legs c true).length then ob ⟨c, true, ⟨0, h⟩⟩ true false 1
    else 𝟙_ C) fun i => ob ⟨c, top, i⟩ true top 1

variable (U : Γ.Leg → D) (V : Fin Γ.arcs → D)
  (κ : ∀ (l : Γ.Leg) (A : C), A ⊗ F.obj (signed (l.tip.2 != false) (V l.tip.1)) ⟶
    F.obj (signed (l.tip.2 != false) (U l)) ⊗ A)
  (f : ∀ c : Fin Γ.coupons,
    tensorObj (fun i => signed (((Γ.legs c false).get i).2 != false) (U ⟨c, false, i⟩)) ⟶
      tensorObj fun i => signed (((Γ.legs c true).get i).2 != true) (U ⟨c, true, i⟩))
  (ρ : Γ.Flank → Bool)

/-- **The weight of a graph**, for objects and states on both sides of its strips.  Every arc of the
graph should have an end on a coupon: the terms do not depend on the state of an arc without such an
end, so a graph with one has the weight `0`. -/
def graphWeight (ob : Γ.Leg → Bool → Bool → Fin 3 → C) (s : Γ.Leg → Bool → Bool → ℕ) : k :=
  ∑ᶠ (m : Fin Γ.arcs → ℕ) (n : Γ.Leg → ℕ),
    (∏ l, halfArc F (fun o => ρ (l.tip, !o)) l.tip.2 (κ l) (ob l) (s l) (m l.tip.1) (n l)) * ∏ c,
      couponWeight k F (f c) (besideCoupon ob c false) (besideCoupon ob c true)
        (fun i => vec k _ _ (n ⟨c, false, i⟩)) fun i => asOutput F _ _ (vec k _ _ (n ⟨c, true, i⟩))

variable {G : Type w'} [Group G] {γ : Grading G C} (R : Reps k γ)
  (tri : Γ.Flank × Bool → C(stdSimplex ℝ (Fin 3), W.W))

/-- **The weight of a graph for labels and states on its sheets.** -/
def sheetWeight (χ : W.W → R.Label) (s : W.W → ℕ) : k :=
  graphWeight F U V κ f ρ
    (fun l near o i => R.obj (χ (tri ((l.tip, !o), near) (sideMiddlePoint i))))
    fun l near o => s (tri ((l.tip, !o), near) stdSimplex.barycenter)

theorem isWeight_sheetWeight {X : Type v'} [TopologicalSpace X] {x : X} {g : C(↥Γ.supportᶜ, X)}
    (η : ∀ q, Path (g q) x) : (Γ.region g η tri).IsWeight R (sheetWeight F U V κ f ρ R tri) := by
  intro χ χ' s s' h h'
  unfold sheetWeight
  congr 1
  · exact funext fun l => funext fun near => funext fun o => funext fun i => congrArg R.obj (h _ i)
  · exact funext fun l => funext fun near => funext fun o => h' _

end FurtherTheory.GraphHQFT

end
