/-
The circles of two coloured cycle steps stacked.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepPaths

/-!
# Two steps stacked

The circles of two coloured cycle steps stacked run along the arcs of either step, squeezed.  A
path through both goes up through a point of the web between.  Every arc reaches one of the outer
planes if circles along both cycles have exits and from every point at which the pigments part
between the steps one of the outer webs parts them too.

* `GlFoam.HasExits.rev`: exits of a step read backwards.
* `GlFoam.IsCycleStep.hasArcs_stack`: the arcs of the stack.
* `GlFoam.SlabFoam.exists_plane_of_stackArc`: the arcs lead out.
* `GlFoam.SlabFoam.eqvGen_stackArc_upper_upper`, `GlFoam.SlabFoam.eqvGen_stackArc_through`: paths.
-/

namespace GlFoam

open Triangulation

namespace SlabFoam

variable {R R' : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ → Prop} {u v : (ℝ × ℝ) × ℝ}

/-- Paths of the lower step are paths of the stack. -/
theorem eqvGen_stackArc_lower (h : Relation.EqvGen R u v) :
    Relation.EqvGen (StackArc R R') (lowerHalf u) (lowerHalf v) := by
  induction h with
  | rel u v h => exact .rel _ _ (Or.inl ⟨u, v, h, rfl, rfl⟩)
  | refl u => exact .refl _
  | symm u v _ ih => exact ih.symm _ _
  | trans u v w _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- Paths of the upper step are paths of the stack. -/
theorem eqvGen_stackArc_upper (h : Relation.EqvGen R' u v) :
    Relation.EqvGen (StackArc R R') (upperHalf u) (upperHalf v) := by
  induction h with
  | rel u v h => exact .rel _ _ (Or.inr ⟨u, v, h, rfl, rfl⟩)
  | refl u => exact .refl _
  | symm u v _ ih => exact ih.symm _ _
  | trans u v w _ _ ih ih' => exact ih.trans _ _ _ ih'

variable {A₀ A₁ A₂ : ℝ × ℝ → Prop} {B₁ B₂ : ℝ × ℝ → ℝ × ℝ → Prop} {p q r : ℝ × ℝ}

/-- A path through both steps. -/
theorem eqvGen_stackArc_through (h₁ : Relation.EqvGen (StepArc A₀ A₁ B₁) (p, 0) (q, 1))
    (h₂ : Relation.EqvGen (StepArc A₁ A₂ B₂) (q, 0) (r, 1)) :
    Relation.EqvGen (StackArc (StepArc A₀ A₁ B₁) (StepArc A₁ A₂ B₂)) (p, 0) (r, 1) := by
  have l := eqvGen_stackArc_lower (R' := StepArc A₁ A₂ B₂) h₁
  have u := eqvGen_stackArc_upper (R := StepArc A₀ A₁ B₁) h₂
  norm_num [lowerHalf, upperHalf] at l u
  exact l.trans _ _ _ u

/-- A path between two points of the lower plane. -/
theorem eqvGen_stackArc_lower_lower (h : Relation.EqvGen (StepArc A₀ A₁ B₁) (p, 0) (q, 0)) :
    Relation.EqvGen (StackArc (StepArc A₀ A₁ B₁) (StepArc A₁ A₂ B₂)) (p, 0) (q, 0) := by
  simpa [lowerHalf] using eqvGen_stackArc_lower (R' := StepArc A₁ A₂ B₂) h

/-- A path between two points of the upper plane. -/
theorem eqvGen_stackArc_upper_upper (h : Relation.EqvGen (StepArc A₁ A₂ B₂) (p, 1) (q, 1)) :
    Relation.EqvGen (StackArc (StepArc A₀ A₁ B₁) (StepArc A₁ A₂ B₂)) (p, 1) (q, 1) := by
  simpa [upperHalf] using eqvGen_stackArc_upper (R := StepArc A₀ A₁ B₁) h

/-- **The arcs lead out** if sides do and the pigments that part between part outside. -/
theorem exists_plane_of_stackArc
    (e₁ : ∀ p q, B₁ p q → ∃ r, (A₀ r ∨ A₁ r) ∧ Relation.EqvGen B₁ p r)
    (e₂ : ∀ p q, B₂ p q → ∃ r, (A₁ r ∨ A₂ r) ∧ Relation.EqvGen B₂ p r)
    (hmid : ∀ r, A₁ r → A₀ r ∨ A₂ r) {a b : (ℝ × ℝ) × ℝ}
    (h : StackArc (StepArc A₀ A₁ B₁) (StepArc A₁ A₂ B₂) a b) :
    ∃ w, (w.2 = 0 ∨ w.2 = 1) ∧
      Relation.EqvGen (StackArc (StepArc A₀ A₁ B₁) (StepArc A₁ A₂ B₂)) a w := by
  have middle : ∀ r, A₁ r → ∃ w, (w.2 = 0 ∨ w.2 = 1) ∧
      Relation.EqvGen (StackArc (StepArc A₀ A₁ B₁) (StepArc A₁ A₂ B₂)) (r, 1 / 2) w := by
    intro r hr
    rcases hmid r hr with h₀ | h₂
    · refine ⟨(r, 0), Or.inl rfl, ?_⟩
      have := eqvGen_stackArc_lower (R' := StepArc A₁ A₂ B₂)
        ((eqvGen_stepArc_lower_upper (B := B₁) h₀ hr (.refl r)).symm _ _)
      norm_num [lowerHalf] at this ⊢
      exact this
    · refine ⟨(r, 1), Or.inr rfl, ?_⟩
      have := eqvGen_stackArc_upper (R := StepArc A₀ A₁ B₁)
        (eqvGen_stepArc_lower_upper (B := B₂) hr h₂ (.refl r))
      norm_num [upperHalf] at this ⊢
      exact this
  rcases h with ⟨u, v, h, rfl, rfl⟩ | ⟨u, v, h, rfl, rfl⟩
  · cases h with
    | lower p hp => exact ⟨(p, 0), Or.inl rfl, by rw [lowerHalf]; norm_num; exact .refl _⟩
    | upper p hp =>
      obtain ⟨w, hw, hp'⟩ := middle p hp
      refine ⟨w, hw, ?_⟩
      have := eqvGen_stackArc_lower (R' := StepArc A₁ A₂ B₂)
        (Relation.EqvGen.rel _ _ (StepArc.upper (A := A₀) (B := B₁) p hp))
      norm_num [lowerHalf] at this hp' ⊢
      exact this.trans _ _ _ hp'
    | side p q hpq =>
      obtain ⟨r, hr, hpr⟩ := e₁ p q hpq
      have side := eqvGen_stepArc_side (A := A₀) (A' := A₁) hpr
      rcases hr with hr | hr
      · refine ⟨(r, 0), Or.inl rfl, ?_⟩
        have := eqvGen_stackArc_lower (R' := StepArc A₁ A₂ B₂)
          (side.trans _ _ _ ((Relation.EqvGen.rel _ _ (StepArc.lower r hr)).symm _ _))
        norm_num [lowerHalf] at this ⊢
        exact this
      · obtain ⟨w, hw, hr'⟩ := middle r hr
        refine ⟨w, hw, ?_⟩
        have := eqvGen_stackArc_lower (R' := StepArc A₁ A₂ B₂)
          (side.trans _ _ _ (Relation.EqvGen.rel _ _ (StepArc.upper r hr)))
        norm_num [lowerHalf] at this hr' ⊢
        exact this.trans _ _ _ hr'
  · cases h with
    | lower p hp =>
      obtain ⟨w, hw, hp'⟩ := middle p hp
      refine ⟨w, hw, ?_⟩
      norm_num [upperHalf] at hp' ⊢
      exact hp'
    | upper p hp =>
      refine ⟨(p, 1), Or.inr rfl, ?_⟩
      have := eqvGen_stackArc_upper (R := StepArc A₀ A₁ B₁)
        (Relation.EqvGen.rel _ _ (StepArc.upper (A := A₁) (B := B₂) p hp))
      norm_num [upperHalf] at this ⊢
      exact this
    | side p q hpq =>
      obtain ⟨r, hr, hpr⟩ := e₂ p q hpq
      have side := eqvGen_stepArc_side (A := A₁) (A' := A₂) hpr
      rcases hr with hr | hr
      · obtain ⟨w, hw, hr'⟩ := middle r hr
        refine ⟨w, hw, ?_⟩
        have := eqvGen_stackArc_upper (R := StepArc A₀ A₁ B₁)
          (side.trans _ _ _ ((Relation.EqvGen.rel _ _ (StepArc.lower r hr)).symm _ _))
        norm_num [upperHalf] at this hr' ⊢
        exact this.trans _ _ _ hr'
      · refine ⟨(r, 1), Or.inr rfl, ?_⟩
        have := eqvGen_stackArc_upper (R := StepArc A₀ A₁ B₁)
          (side.trans _ _ _ (Relation.EqvGen.rel _ _ (StepArc.upper r hr)))
        norm_num [upperHalf] at this ⊢
        exact this

end SlabFoam

variable {n k : ℕ} [NeZero n] [NeZero k] {N m l : ℕ} {Γ Γ₁ Γ' : PlaneWeb} {P : Fin n → ℝ × ℝ}
  {Q : Fin k → ℝ × ℝ} {a a' : Bool}

/-- The sides of the reversed cycle are those of the cycle. -/
theorem exists_rev_side_iff (p q : ℝ × ℝ) :
    (∃ j, s((P ∘ Fin.rev) j, (P ∘ Fin.rev) (j + 1)) = s(p, q)) ↔
      ∃ j, s(P j, P (j + 1)) = s(p, q) := by
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨(j + 1).rev, ?_⟩
    rw [← hj, rev_add_one_add_one, Sym2.eq_swap]
    rfl
  · rintro ⟨j, hj⟩
    refine ⟨(j + 1).rev, ?_⟩
    rw [← hj, Function.comp_apply, Function.comp_apply, rev_add_one_add_one, Fin.rev_rev,
      Fin.rev_rev, Sym2.eq_swap]

/-- **Exits of a step read backwards.** -/
theorem HasExits.rev (e : HasExits Γ Γ' P) : HasExits Γ' Γ (P ∘ Fin.rev) := by
  have key : ∀ (Δ : PlaneWeb) (j : Fin n), Δ.netFlow ((P ∘ Fin.rev) (j + 1).rev)
      ((P ∘ Fin.rev) ((j + 1).rev + 1)) = -Δ.netFlow (P j) (P (j + 1)) := fun Δ j => by
    simp only [Function.comp_apply, rev_add_one_add_one, Fin.rev_rev, PlaneWeb.netFlow, neg_sub]
  obtain ⟨f, hf⟩ := e.first
  obtain ⟨g, hg⟩ := e.second
  obtain ⟨b, hb⟩ := e.both
  refine ⟨⟨(g + 1).rev, ?_⟩, ⟨(f + 1).rev, ?_⟩, ⟨(b + 1).rev, ?_⟩⟩
  · rw [key]; omega
  · rw [key]; omega
  · rw [key, key]; omega

namespace IsCycleStep

/-- Sides along which the pigments part lead out where the cycle has exits. -/
theorem exists_exit_sides (h : IsCycleStep Γ Γ₁ m P a) (e : HasExits Γ Γ₁ P)
    (D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ) (y : Colouring N h.foam)
    {γ : Fin Γ.numEdges → Finset (Fin N)} {γ₁ : Fin Γ₁.numEdges → Finset (Fin N)}
    {S : Finset (Fin N)} (hb : (h.slab D).bottomPigments y = γ)
    (ht : (h.slab D).topPigments y = γ₁) (hS : y.1 h.membraneFacet = S) {i j : Fin N} (p q : ℝ × ℝ)
    (hpq : Parted (rimColours P γ γ₁ S p q) i j) :
    ∃ r, (Parted (Γ.coloursAt γ r) i j ∨ Parted (Γ₁.coloursAt γ₁ r) i j) ∧
      Relation.EqvGen (fun p q => Parted (rimColours P γ γ₁ S p q) i j) p r := by
  subst hb ht hS
  exact exists_exit_of_parted_rimColours h.injective h.three_le
    ((h.slab D).isColouring_bottomPigments y) ((h.slab D).isColouring_topPigments y)
    (h.isPigmentStep D y) e.first e.second e.both hpq

/-- **The arcs of two steps stacked.** -/
theorem hasArcs_stack (h₁ : IsCycleStep Γ Γ₁ m P a) (h₂ : IsCycleStep Γ₁ Γ' l Q a')
    (D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ)
    (E : MvPolynomial.symmetricSubalgebra (Fin l) ℤ)
    (c : Colouring N ((h₁.slab D).stack (h₂.slab E)).toFoam)
    {γ : Fin Γ.numEdges → Finset (Fin N)} {γ₁ : Fin Γ₁.numEdges → Finset (Fin N)}
    {γ' : Fin Γ'.numEdges → Finset (Fin N)} {S T : Finset (Fin N)}
    (hb : ((h₁.slab D).stack (h₂.slab E)).bottomPigments c = γ)
    (hm : (h₁.slab D).topPigments ((h₁.slab D).lowerColouring (h₂.slab E) c) = γ₁)
    (ht : ((h₁.slab D).stack (h₂.slab E)).topPigments c = γ')
    (hS : ((h₁.slab D).lowerColouring (h₂.slab E) c).1 h₁.membraneFacet = S)
    (hT : ((h₁.slab D).upperColouring (h₂.slab E) c).1 h₂.membraneFacet = T) (i j : Fin N) :
    SlabFoam.HasArcs c i j (SlabFoam.StackArc
      (SlabFoam.StepArc (fun p => Parted (Γ.coloursAt γ p) i j)
        (fun p => Parted (Γ₁.coloursAt γ₁ p) i j)
        fun p q => Parted (rimColours P γ γ₁ S p q) i j)
      (SlabFoam.StepArc (fun p => Parted (Γ₁.coloursAt γ₁ p) i j)
        (fun p => Parted (Γ'.coloursAt γ' p) i j)
        fun p q => Parted (rimColours Q γ₁ γ' T p q) i j)) := by
  have hm' := ((h₁.slab D).topPigments_lowerColouring (h₂.slab E) c).symm.trans hm
  rw [SlabFoam.bottomPigments_stack] at hb
  rw [SlabFoam.topPigments_stack] at ht
  subst hb hm ht hS hT
  refine SlabFoam.HasArcs.stack (h₁.slab D) (h₂.slab E) c
    (SlabFoam.hasArcs_cycleStep (W := h₁.slab D) (Equiv.refl _) (fun _ => rfl)
      h₁.flowStep.isFanTriangulation _ (fun t => congrFun (h₁.pigments_eq D _) t) i j) ?_
  rw [← hm']
  exact SlabFoam.hasArcs_cycleStep (W := h₂.slab E) (Equiv.refl _) (fun _ => rfl)
    h₂.flowStep.isFanTriangulation _ (fun t => congrFun (h₂.pigments_eq E _) t) i j

end IsCycleStep

end GlFoam
