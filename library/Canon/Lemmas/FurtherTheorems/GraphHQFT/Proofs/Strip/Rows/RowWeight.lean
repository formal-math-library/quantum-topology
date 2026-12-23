/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.Row
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Weight

/-!
# The weight of a graph with rows of triangles on its sheets

The strips of a ribbon graph are cut into rows of triangles.  Objects on the sides of the triangles
and states of the triangles, on both sides of every strip, give the weight of the graph.

## Main definitions

* `FurtherTheory.GraphHQFT.Step`: the objects and states of a triangle.
* `FurtherTheory.GraphHQFT.rowStrand`: the vector of a strand that passes a row.
* `FurtherTheory.GraphHQFT.rowWeight`: the weight of a graph.
* `FurtherTheory.GraphHQFT.RibbonGraph.steps`: the objects and states for labels on the sheets.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT.StateSum
open FieldTheoryResults.DeltaSurface (sideMiddlePoint)

universe w w' v' v'' v u' u

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- **A triangle of a row**, seen from the left (`true`) and from the right (`false`) of a strand:
its mark, the objects on the sides opposite to its corners and its states. -/
structure Step (C : Type u) where
  /-- The mark. -/
  mark : Bool
  /-- The objects on its sides. -/
  ob : Bool → Fin 3 → C
  /-- Its states. -/
  state : Bool → ℕ

section Strand

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C]

/-- **The vector of a strand that passes a row** of triangles.  The strand has the colour `V` and is
given between any two objects by `y`.  It goes behind `A` by `κ A`, where its colour changes to `U`.
Further objects `A` are in front of it and `B` behind it. -/
def rowStrand {U V : C} (y : ∀ L R : C, L ⟶ V ⊗ R) (κ : ∀ A : C, A ⊗ V ⟶ U ⊗ A)
    (ts : List (Step C)) : ∀ A L R B : C, A ⊗ L ⊗ B ⟶ U ⊗ A ⊗ R ⊗ B :=
  ts.rec (fun A L R B => A ◁ y L R ▷ B ⊗≫ κ A ▷ (R ⊗ B) ⊗≫ 𝟙 _) fun t _ f A L R B =>
    let p := A ◁ vec k L (t.ob true 0 ⊗ t.ob true 2) (t.state true) ▷ B
    let q X Y := U ◁ A ◁ covec k R (X ⊗ Y) (t.state false) ▷ B
    if t.mark then
      p ⊗≫ f (A ⊗ t.ob true 0) (t.ob true 2) (t.ob false 2) B ⊗≫ q (t.ob true 0) (t.ob false 2)
    else p ⊗≫ f A (t.ob true 0) (t.ob false 0) (t.ob true 2 ⊗ B) ⊗≫ q (t.ob false 0) (t.ob true 2)

end Strand

/-- The object on the first line of a row, on one of its sides. -/
def firstObject {C : Type u} [Category.{v} C] [MonoidalCategory C] (ts : List (Step C)) (o : Bool) :
    C :=
  ts.head?.elim (𝟙_ C) (Step.ob · o 1)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {D : Type u'} [Category.{v''} D]
  [MonoidalCategory D] [RightRigidCategory D] [PivotalCategoryB D] (F : D ⥤ C) [F.Monoidal]

/-- **The weight of a row**, for the end `e` of an arc.  The arc is in the state `m` in its middle
and in the state `n` at its end. -/
def rowArc (e : Bool) {V U : D}
    (κ : ∀ A : C, A ⊗ F.obj (signed (e != false) V) ⟶ F.obj (signed (e != false) U) ⊗ A)
    (ts : List (Step C)) (m n : ℕ) : k :=
  let L := firstObject ts true
  let R := firstObject ts false
  StateSum.sphericalTrace k L <|
    𝟙 L ⊗≫ rowStrand k (fun L R => fromMiddle k F V m L R e) κ ts (𝟙_ C) L R (𝟙_ C) ⊗≫
      covec k L (F.obj (signed (e != false) U) ⊗ R) n

theorem rowArc_eq (e : Bool) {V U : D}
    (κ : ∀ A : C, A ⊗ F.obj (signed (e != false) V) ⟶ F.obj (signed (e != false) U) ⊗ A)
    {ts : List (Step C)} {L R : C} (hL : firstObject ts true = L) (hR : firstObject ts false = R)
    {m : ℕ} {f : ∀ A L R B : C, A ⊗ L ⊗ B ⟶ F.obj (signed (e != false) U) ⊗ A ⊗ R ⊗ B}
    (hf : rowStrand k (fun L R => fromMiddle k F V m L R e) κ ts = f) (n : ℕ) :
    rowArc (k := k) F e κ ts m n = StateSum.sphericalTrace k L (𝟙 L ⊗≫ f (𝟙_ C) L R (𝟙_ C) ⊗≫
      covec k L (F.obj (signed (e != false) U) ⊗ R) n) := by
  subst hL hR hf
  rfl

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}

/-- The objects at a base of a coupon, from left to right. -/
def rowsBeside (ts : Γ.Leg → List (Step C)) (c : Fin Γ.coupons) (top : Bool) :
    Fin ((Γ.legs c top).length + 1) → C :=
  Fin.cons (if h : 0 < (Γ.legs c false).length then firstObject (ts ⟨c, false, ⟨0, h⟩⟩) true
    else if h : 0 < (Γ.legs c true).length then firstObject (ts ⟨c, true, ⟨0, h⟩⟩) false
    else 𝟙_ C) fun i => firstObject (ts ⟨c, top, i⟩) top

variable (U : Γ.Leg → D) (V : Fin Γ.arcs → D)
  (κ : ∀ (l : Γ.Leg) (A : C), A ⊗ F.obj (signed (l.tip.2 != false) (V l.tip.1)) ⟶
    F.obj (signed (l.tip.2 != false) (U l)) ⊗ A)
  (f : ∀ c : Fin Γ.coupons,
    tensorObj (fun i => signed (((Γ.legs c false).get i).2 != false) (U ⟨c, false, i⟩)) ⟶
      tensorObj fun i => signed (((Γ.legs c true).get i).2 != true) (U ⟨c, true, i⟩))

/-- **The weight of a graph with rows on its strips**, for graphs every arc of which has an end on a
coupon.  The terms do not depend on the state of an arc without such an end, so a graph with one has
the weight `0`. -/
def rowWeight (ts : Γ.Leg → List (Step C)) : k :=
  ∑ᶠ (m : Fin Γ.arcs → ℕ) (n : Γ.Leg → ℕ),
    (∏ l, rowArc F l.tip.2 (κ l) (ts l) (m l.tip.1) (n l)) * ∏ c,
      couponWeight k F (f c) (rowsBeside ts c false) (rowsBeside ts c true)
        (fun i => vec k _ _ (n ⟨c, false, i⟩)) fun i => asOutput F _ _ (vec k _ _ (n ⟨c, true, i⟩))

/-- **The triangles of the rows with labels and states on the sheets.** -/
def RibbonGraph.steps {G : Type w'} [Group G] {γ : Grading G C} (R : Reps k γ) {n : Γ.Leg → ℕ}
    (t : ∀ l, Fin (n l) → Bool) (tri : (Σ l, Fin (n l)) × Bool → C(stdSimplex ℝ (Fin 3), W.W))
    (χ : W.W → R.Label) (s : W.W → ℕ) (l : Γ.Leg) : List (Step C) :=
  List.ofFn fun i => ⟨t l i, fun o j => R.obj (χ (tri (⟨l, i⟩, o) (sideMiddlePoint j))),
    fun o => s (tri (⟨l, i⟩, o) stdSimplex.barycenter)⟩

theorem isWeight_rowWeight {X : Type v'} [TopologicalSpace X] {x : X} {g : C(↥Γ.supportᶜ, X)}
    (η : ∀ q, Path (g q) x) {G : Type w'} [Group G] {γ : Grading G C} (R : Reps k γ)
    [Nonempty R.Label] {n : Γ.Leg → ℕ} (t : ∀ l, Fin (n l) → Bool)
    (tri : (Σ l, Fin (n l)) × Bool → C(stdSimplex ℝ (Fin 3), W.W)) :
    (Γ.region g η tri).IsWeight R fun χ s => rowWeight F U V κ f (Γ.steps R t tri χ s) := by
  intro χ χ' s s' h h'
  refine congrArg (rowWeight F U V κ f) (funext fun l => congrArg List.ofFn (funext fun i => ?_))
  exact congrArg₂ (Step.mk _) (funext fun o => funext fun j => congrArg R.obj (h _ j))
    (funext fun o => h' _)

end FurtherTheory.GraphHQFT

end
