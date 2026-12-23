/-
Regrouping two foams inside a stack of three.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackAssoc

/-!
# Regrouping inside a stack

A relabelling of the lower of two stacked foams that moves the heights only is one of the stack.
So stacking three foams in either order below a fourth gives foams with the same evaluation.

* `GlFoam.FoamBetween.stackLeft`: the relabelling of a stack by one of its lower foam.
* `GlFoam.FoamBetween.evaluation_stack_regroup`: four stacked foams in two orders.
-/

namespace GlFoam

open Triangulation

/-- A change of the height of the slab, squeezed into its lower half. -/
noncomputable def lowerHeight (φ : ℝ → ℝ) (z : ℝ) : ℝ :=
  if z ≤ 1 / 2 then φ (2 * z) / 2 else z

/-- A squeezed increasing change of the height is increasing. -/
theorem lowerHeight_strictMono {φ : ℝ → ℝ} (hφ : StrictMono φ) (h₁ : φ 1 = 1) :
    StrictMono (lowerHeight φ) := by
  intro x y h
  unfold lowerHeight
  split_ifs with hx hy
  · linarith [hφ (show 2 * x < 2 * y from mul_lt_mul_of_pos_left h zero_lt_two)]
  · linarith [hφ.monotone (show 2 * x ≤ 1 by linarith)]
  · linarith
  · exact h

namespace FoamBetween

variable {Γ₀ Γ₁ Γ₂ Γ₃ : PlaneWeb} {X X' : FoamBetween Γ₀ Γ₂} (e : X.toFoam.Relabelling X'.toFoam)
  (φ : ℝ → ℝ) (hφ : StrictMono φ) (h₁ : φ 1 = 1)
  (hp : ∀ v : (ℝ × ℝ) × ℝ, e.point v = (v.1, φ v.2)) (G : FoamBetween Γ₂ Γ₃)

/-- The triangles of a stack with a relabelled lower foam. -/
def stackLeftTriangle : Fin (X.numTriangles + G.numTriangles) ≃
    Fin (X'.numTriangles + G.numTriangles) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr e.tri (Equiv.refl _)).trans finSumFinEquiv)

/-- A lower triangle is relabelled. -/
theorem stackLeftTriangle_lower (t : Fin X.numTriangles) :
    stackLeftTriangle e G (Fin.castAdd G.numTriangles t) = Fin.castAdd G.numTriangles (e.tri t) := by
  simp [stackLeftTriangle]

/-- An upper triangle is kept. -/
theorem stackLeftTriangle_upper (t : Fin G.numTriangles) :
    stackLeftTriangle e G (Fin.natAdd X.numTriangles t) = Fin.natAdd X'.numTriangles t := by
  simp [stackLeftTriangle]

/-- A relabelling of the lower foam that moves the heights only, as one of the stack. -/
noncomputable def stackLeft : (X.stack G).toFoam.Relabelling (X'.stack G).toFoam where
  tri := stackLeftTriangle e G
  point v := (v.1, lowerHeight φ v.2)
  shift := Fin.append e.shift fun _ => 0
  injOn := fun v _ w _ h =>
    Prod.ext (Prod.ext_iff.1 h).1 ((lowerHeight_strictMono hφ h₁).injective (Prod.ext_iff.1 h).2)
  vertex_eq t k := by
    show X'.stackVertex G _ _ = ((X.stackVertex G t k).1, lowerHeight φ (X.stackVertex G t k).2)
    induction t using Fin.addCases with
    | left t =>
      erw [stackLeftTriangle_lower, Fin.append_left, stackVertex_castAdd, stackVertex_castAdd]
      show lowerHalf (X'.vertex (e.tri t) (k + e.shift t)) = _
      rw [e.vertex_eq, hp]
      refine Prod.ext rfl ?_
      show φ (X.vertex t k).2 / 2 = lowerHeight φ ((X.vertex t k).2 / 2)
      rw [lowerHeight, if_pos (by linarith [(X.height_mem t k).2]), mul_div_cancel₀ _ two_ne_zero]
    | right t =>
      erw [stackLeftTriangle_upper, Fin.append_right, stackVertex_natAdd, stackVertex_natAdd]
      show upperHalf (G.vertex t (k + 0)) = _
      rw [add_zero]
      refine Prod.ext rfl ?_
      show ((G.vertex t k).2 + 1) / 2 = lowerHeight φ (((G.vertex t k).2 + 1) / 2)
      unfold lowerHeight
      split_ifs with h
      · have h0 : (G.vertex t k).2 = 0 := by linarith [(G.height_mem t k).1]
        rw [h0]
        norm_num [h₁]
      · rfl
  next_eq := by
    rintro ⟨t, k⟩
    show X'.stackNext G (stackLeftTriangle e G t, k + Fin.append e.shift (fun _ => 0) t) =
      (stackLeftTriangle e G (X.stackNext G (t, k)).1,
        (X.stackNext G (t, k)).2 + Fin.append e.shift (fun _ => 0) (X.stackNext G (t, k)).1)
    induction t using Fin.addCases with
    | left t =>
      erw [X.stackNext_lowerSide G (t, k), stackLeftTriangle_lower, stackLeftTriangle_lower,
        Fin.append_left, Fin.append_left]
      exact (X'.stackNext_lowerSide G (e.tri t, k + e.shift t)).trans
        (congrArg _ (e.next_eq (t, k)))
    | right t =>
      erw [X.stackNext_upperSide G (t, k), stackLeftTriangle_upper, stackLeftTriangle_upper,
        Fin.append_right, Fin.append_right]
      simp only [add_zero]
      exact X'.stackNext_upperSide G (t, k)
  thickness_eq t := by
    show X'.stackLabel G (stackLeftTriangle e G t) = X.stackLabel G t
    induction t using Fin.addCases with
    | left t =>
      rw [stackLeftTriangle_lower, stackLabel, stackLabel, Fin.append_left, Fin.append_left]
      exact e.thickness_eq t
    | right t =>
      rw [stackLeftTriangle_upper, stackLabel, stackLabel, Fin.append_right, Fin.append_right]

/-- A lower foam may be relabelled under the evaluation. -/
theorem evaluation_stackLeft (hφ : StrictMono φ) (h₁ : φ 1 = 1)
    (hp : ∀ v : (ℝ × ℝ) × ℝ, e.point v = (v.1, φ v.2)) (N : ℕ)
    (hnum : ∀ c, X'.numerator (e.colouringEquiv N c) = X.numerator c) :
    (X'.stack G).evaluation N = (X.stack G).evaluation N := by
  refine Foam.Relabelling.evaluation_eq_of_numerator (stackLeft e φ hφ h₁ hp G) N fun c => ?_
  have hc := (stackLeft e φ hφ h₁ hp G).pigments_colouringEquiv c
  rw [numerator_stack, numerator_stack, ← hnum (X.lowerColouring G c)]
  congr 1
  · refine congrArg X'.numerator (Subtype.ext (funext fun f => ?_))
    induction f using Quot.inductionOn with
    | h t =>
      obtain ⟨t, rfl⟩ := e.tri.surjective t
      have := hc (Fin.castAdd G.numTriangles t)
      erw [stackLeftTriangle_lower] at this
      exact this.trans (e.pigments_colouringEquiv (X.lowerColouring G c) t).symm
  · refine congrArg G.numerator (Subtype.ext (funext fun f => ?_))
    induction f using Quot.inductionOn with
    | h t =>
      have := hc (Fin.natAdd X.numTriangles t)
      erw [stackLeftTriangle_upper] at this
      exact this

variable {Γ : PlaneWeb}

/-- Three foams stacked in either order below a fourth have the same evaluation. -/
theorem evaluation_stack_regroup (F : FoamBetween Γ₀ Γ) (W : FoamBetween Γ Γ₁)
    (W' : FoamBetween Γ₁ Γ₂) (N : ℕ) :
    ((F.stack (W.stack W')).stack G).evaluation N =
      (((F.stack W).stack W').stack G).evaluation N := by
  refine evaluation_stackLeft (F.stackAssoc W W') regroupHeight G regroupHeight_strictMono
    (by norm_num [regroupHeight]) (fun v => rfl) N fun c => ?_
  have hc := (F.stackAssoc W W').pigments_colouringEquiv c
  rw [numerator_stack, numerator_stack, numerator_stack, numerator_stack, mul_assoc]
  congr 1
  · refine congrArg F.numerator (Subtype.ext (funext fun f => ?_))
    induction f using Quot.inductionOn with
    | h t =>
      have := hc (Fin.castAdd W'.numTriangles (Fin.castAdd W.numTriangles t))
      erw [assocTriangle_lowest] at this
      exact this
  congr 1
  · refine congrArg W.numerator (Subtype.ext (funext fun f => ?_))
    induction f using Quot.inductionOn with
    | h t =>
      have := hc (Fin.castAdd W'.numTriangles (Fin.natAdd F.numTriangles t))
      erw [assocTriangle_middle] at this
      exact this
  · refine congrArg W'.numerator (Subtype.ext (funext fun f => ?_))
    induction f using Quot.inductionOn with
    | h t =>
      have := hc (Fin.natAdd (F.numTriangles + W.numTriangles) t)
      erw [assocTriangle_highest] at this
      exact this

end FoamBetween

end GlFoam
