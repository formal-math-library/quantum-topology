/-
Two steps at cycles without common point commute.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.LevelParity
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamArcs
import Canon.Lemmas.LinkPoly.FoamEvaluation.StoreyArcs

/-!
# Far commutation

A coloured step changes the pigments only at the points of its cycle.  Its circles run in the
upright lines over the points at which the pigments part below or above and along the sides of
the cycle at which they part, in the middle plane.  So if two steps are at cycles without common
point and their colourings in the two orders correspond with the same ends and numerators, and
with the same sums of Euler characteristics, the two stacks have the same colour matrix.

* `GlFoam.SlabFoam.StepArc`: the arcs of a coloured step.
* `GlFoam.SlabFoam.stackArc_stepArc`: the arcs of a stack of two steps.
* `GlFoam.SlabFoam.IsFarPair`: the hypotheses on a coloured pair of steps and its exchange.
* `GlFoam.SlabFoam.colourMatrix_stack_eq_of_far`: far steps commute.
-/

namespace GlFoam

open Triangulation

namespace SlabFoam

variable {N : ℕ}

/-- The arcs of a coloured step: `A` and `A'` say where the pigments part below and above, `B`
along which sides of the cycle. -/
inductive StepArc (A A' : ℝ × ℝ → Prop) (B : ℝ × ℝ → ℝ × ℝ → Prop) :
    (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ → Prop
  | lower (p) : A p → StepArc A A' B (p, 0) (p, 1 / 2)
  | upper (p) : A' p → StepArc A A' B (p, 1 / 2) (p, 1)
  | side (p q) : B p q → StepArc A A' B (p, 1 / 2) (q, 1 / 2)

/-- The arcs of a stack of two steps are those between the storeys. -/
theorem stackArc_stepArc (A A₁ A' : ℝ × ℝ → Prop) (B₁ B₂ : ℝ × ℝ → ℝ × ℝ → Prop) :
    StackArc (StepArc A A₁ B₁) (StepArc A₁ A' B₂) = StoreyArc A A₁ A' B₁ B₂ := by
  funext a b
  refine propext ⟨?_, fun h => ?_⟩
  · rintro (⟨a, b, h, rfl, rfl⟩ | ⟨a, b, h, rfl, rfl⟩)
    · cases h with
      | lower p hp => convert StoreyArc.low₁ p hp using 1 <;> norm_num [lowerHalf]
      | upper p hp => convert StoreyArc.high₁ p hp using 1 <;> norm_num [lowerHalf]
      | side p q hp => convert StoreyArc.side₁ p q hp using 1 <;> norm_num [lowerHalf]
    · cases h with
      | lower p hp => convert StoreyArc.low₂ p hp using 1 <;> norm_num [upperHalf]
      | upper p hp => convert StoreyArc.high₂ p hp using 1 <;> norm_num [upperHalf]
      | side p q hp => convert StoreyArc.side₂ p q hp using 1 <;> norm_num [upperHalf]
  · cases h with
    | low₁ p hp =>
      exact Or.inl ⟨_, _, .lower p hp, by norm_num [lowerHalf], by norm_num [lowerHalf]⟩
    | high₁ p hp =>
      exact Or.inl ⟨_, _, .upper p hp, by norm_num [lowerHalf], by norm_num [lowerHalf]⟩
    | low₂ p hp =>
      exact Or.inr ⟨_, _, .lower p hp, by norm_num [upperHalf], by norm_num [upperHalf]⟩
    | high₂ p hp =>
      exact Or.inr ⟨_, _, .upper p hp, by norm_num [upperHalf], by norm_num [upperHalf]⟩
    | side₁ p q hp =>
      exact Or.inl ⟨_, _, .side p q hp, by norm_num [lowerHalf], by norm_num [lowerHalf]⟩
    | side₂ p q hp =>
      exact Or.inr ⟨_, _, .side p q hp, by norm_num [upperHalf], by norm_num [upperHalf]⟩

/-- What is asked of a coloured pair of steps at cycles with the points `C` and `D`, in this order
and exchanged: how the pigments part in the four webs and along the sides of the cycles. -/
structure IsFarPair {Γ Γ₁ Γ₂ Γ' : PlaneWeb} {W : SlabFoam Γ Γ₁} {W' : SlabFoam Γ₁ Γ'}
    {V : SlabFoam Γ Γ₂} {V' : SlabFoam Γ₂ Γ'} (C D : Set (ℝ × ℝ)) (i j : Fin N)
    (y : Colouring N W.toFoam) (y' : Colouring N W'.toFoam) (z : Colouring N V.toFoam)
    (z' : Colouring N V'.toFoam) (A A₁ A₂ A' : ℝ × ℝ → Prop)
    (B₁ B₂ : ℝ × ℝ → ℝ × ℝ → Prop) : Prop where
  /-- The first step in the given order. -/
  arcs₁ : HasArcs y i j (StepArc A A₁ B₁)
  /-- The second step in the given order. -/
  arcs₁' : HasArcs y' i j (StepArc A₁ A' B₂)
  /-- The first step in the other order. -/
  arcs₂ : HasArcs z i j (StepArc A A₂ B₂)
  /-- The second step in the other order. -/
  arcs₂' : HasArcs z' i j (StepArc A₂ A' B₁)
  /-- The first step changes the parting only at its cycle. -/
  same₁ : ∀ p, p ∉ C → (A₁ p ↔ A p)
  /-- The second step changes the parting only at its cycle. -/
  same₁' : ∀ p, p ∉ D → (A' p ↔ A₁ p)
  /-- So in the other order. -/
  same₂ : ∀ p, p ∉ D → (A₂ p ↔ A p)
  /-- So in the other order. -/
  same₂' : ∀ p, p ∉ C → (A' p ↔ A₂ p)
  /-- The sides of the first cycle join its points. -/
  mem₁ : ∀ p q, B₁ p q → p ∈ C ∧ q ∈ C
  /-- The sides of the second cycle join its points. -/
  mem₂ : ∀ p q, B₂ p q → p ∈ D ∧ q ∈ D
  /-- Along the first cycle a circle meets a point at which it can rise or descend. -/
  exit₁ : ∀ p q, B₁ p q → ∃ r, (A r ∨ A₁ r) ∧ Relation.EqvGen B₁ p r
  /-- So along the second cycle. -/
  exit₁' : ∀ p q, B₂ p q → ∃ r, (A₁ r ∨ A' r) ∧ Relation.EqvGen B₂ p r
  /-- So along the second cycle in the other order. -/
  exit₂ : ∀ p q, B₂ p q → ∃ r, (A r ∨ A₂ r) ∧ Relation.EqvGen B₂ p r
  /-- So along the first cycle in the other order. -/
  exit₂' : ∀ p q, B₁ p q → ∃ r, (A₂ r ∨ A' r) ∧ Relation.EqvGen B₁ p r

/-- **Far steps commute.**  Two steps at cycles without common point, taken in the two orders with
corresponding colourings, give stacks with the same colour matrix. -/
theorem colourMatrix_stack_eq_of_far {Γ Γ₁ Γ₂ Γ' : PlaneWeb} (W : SlabFoam Γ Γ₁)
    (W' : SlabFoam Γ₁ Γ') (V : SlabFoam Γ Γ₂) (V' : SlabFoam Γ₂ Γ') {C D : Set (ℝ × ℝ)}
    (hCD : Disjoint C D)
    (σ : Colouring N (W.stack W').toFoam ≃ Colouring N (V.stack V').toFoam)
    (hb : ∀ c, V.bottomPigments (V.lowerColouring V' (σ c)) =
      W.bottomPigments (W.lowerColouring W' c))
    (ht : ∀ c, V'.topPigments (V.upperColouring V' (σ c)) =
      W'.topPigments (W.upperColouring W' c))
    (hnum : ∀ c, V.numerator (V.lowerColouring V' (σ c)) *
        V'.numerator (V.upperColouring V' (σ c)) =
      W.numerator (W.lowerColouring W' c) * W'.numerator (W.upperColouring W' c))
    (hmono : ∀ c i, eulerChar V.vertex ((V.lowerColouring V' (σ c)).monochrome i) +
        eulerChar V'.vertex ((V.upperColouring V' (σ c)).monochrome i) =
      eulerChar W.vertex ((W.lowerColouring W' c).monochrome i) +
        eulerChar W'.vertex ((W.upperColouring W' c).monochrome i))
    (hbi : ∀ c i j, eulerChar V.vertex ((V.lowerColouring V' (σ c)).bichrome i j) +
        eulerChar V'.vertex ((V.upperColouring V' (σ c)).bichrome i j) =
      eulerChar W.vertex ((W.lowerColouring W' c).bichrome i j) +
        eulerChar W'.vertex ((W.upperColouring W' c).bichrome i j))
    (hfar : ∀ c i j, ∃ A A₁ A₂ A' B₁ B₂, IsFarPair C D i j (W.lowerColouring W' c)
      (W.upperColouring W' c) (V.lowerColouring V' (σ c)) (V.upperColouring V' (σ c))
      A A₁ A₂ A' B₁ B₂) :
    colourMatrix N (W.stack W') = colourMatrix N (V.stack V') := by
  refine colourMatrix_eq_of_arcs σ (fun c => ?_) (fun c => ?_) (fun c => ?_) (fun c i => ?_)
    (fun c i j => ?_) (storeyShift C D) (storeyShift D C) (fun v hv => storeyShift_of_outside hv)
    (fun v hv => storeyShift_of_outside hv) fun c i j => ?_
  · rw [bottomPigments_stack, bottomPigments_stack, hb]
  · rw [topPigments_stack, topPigments_stack, ht]
  · rw [numerator_stack, numerator_stack, hnum]
  · rw [eulerChar_monochrome_stack, eulerChar_monochrome_stack,
      (V.isColouring_topPigments _).eulerOf_monochrome,
      (W.isColouring_topPigments _).eulerOf_monochrome, hmono]
  · rw [eulerChar_bichrome_stack, eulerChar_bichrome_stack,
      PlaneWeb.eulerOf_bichrome (V.isColouring_topPigments _),
      PlaneWeb.eulerOf_bichrome (W.isColouring_topPigments _), hbi]
  · obtain ⟨A, A₁, A₂, A', B₁, B₂, hp⟩ := hfar c i j
    exact ⟨_, _, stackArc_stepArc A A₁ A' B₁ B₂ ▸ HasArcs.stack W W' c hp.arcs₁ hp.arcs₁',
      stackArc_stepArc A A₂ A' B₂ B₁ ▸ HasArcs.stack V V' (σ c) hp.arcs₂ hp.arcs₂',
      fun a b a' b' v hab hab' hv hva hva' => hab.eq_of_outside hab' hv hva hva',
      fun a b a' b' v hab hab' hv hva hva' => hab.eq_of_outside hab' hv hva hva',
      fun a b hab => hab.exists_outside hCD hp.same₁ hp.same₁' hp.exit₁ hp.exit₁',
      fun a b hab => hab.exists_outside hCD.symm hp.same₂ hp.same₂' hp.exit₂ hp.exit₂',
      fun a b hab => hab.eqvGen_exchange hCD hp.same₁ hp.same₁' hp.same₂ hp.same₂' hp.mem₁
        hp.mem₂,
      fun a b hab => hab.eqvGen_exchange hCD.symm hp.same₂ hp.same₂' hp.same₁ hp.same₁' hp.mem₂
        hp.mem₁⟩

end SlabFoam

end GlFoam
