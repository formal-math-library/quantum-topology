/-
The line with two origins.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.RegularChart
import Mathlib.Topology.Separation.Hausdorff

/-!
# The line with two origins

Two copies of the affine line are glued outside of the origin.  The regular functions have affine
charts, and the classical topology is not Hausdorff.

## Main definitions

* `FurtherNotions.DoubledLine`: the line with two origins.
* `FurtherNotions.DoubledLine.IsQuotientAt`: the functions that are regular at a point.

## Main results

* `FurtherNotions.DoubledLine.isRegularChart`: each copy of the line is an affine chart.
* `FurtherNotions.DoubledLine.not_t2Space`
-/

open MvPolynomial Set Topology

namespace FurtherNotions

/-- The **line with two origins**. -/
inductive DoubledLine : Type where
  /-- The points of a line. -/
  | point (w : ℂ) : DoubledLine
  /-- The second origin. -/
  | origin : DoubledLine

namespace DoubledLine

/-- The coordinate of a point. -/
def coord : DoubledLine → ℂ
  | point w => w
  | origin => 0

open Classical in
/-- The two copies of the line. -/
noncomputable def line (b : Bool) (w : ℂ) : DoubledLine :=
  if b ∧ w = 0 then origin else point w

theorem coord_line (b : Bool) (w : ℂ) : coord (line b w) = w := by
  by_cases h : b ∧ w = 0
  · rw [line, if_pos h, h.2, coord]
  · rw [line, if_neg h, coord]

theorem line_eq {b b' : Bool} {w : ℂ} (hw : w ≠ 0) : line b w = line b' w := by
  simp [line, hw]

theorem line_zero_ne {b b' : Bool} (h : b ≠ b') : line b 0 ≠ line b' 0 := by
  cases b <;> cases b' <;> simp [line] at h ⊢

theorem exists_line (x : DoubledLine) : ∃ b, line b (coord x) = x := by
  rcases x with w | _
  · exact ⟨false, if_neg fun h => Bool.noConfusion h.1⟩
  · exact ⟨true, if_pos ⟨rfl, rfl⟩⟩

noncomputable instance : TopologicalSpace DoubledLine :=
  ⨆ b, .coinduced (line b) inferInstance

theorem isOpen_iff {T : Set DoubledLine} : IsOpen T ↔ ∀ b, IsOpen (line b ⁻¹' T) := by
  rw [isOpen_iSup_iff]
  exact forall_congr' fun b => isOpen_coinduced

theorem continuous_line (b : Bool) : Continuous (line b) :=
  continuous_def.2 fun _ hT => isOpen_iff.1 hT b

theorem continuous_coord : Continuous coord :=
  continuous_def.2 fun T hT => isOpen_iff.2 fun b => by
    rwa [← preimage_comp, show coord ∘ line b = id from funext (coord_line b), preimage_id]

theorem mem_range_line {b : Bool} {x : DoubledLine} :
    x ∈ range (line b) ↔ line b (coord x) = x :=
  ⟨fun ⟨w, hw⟩ => by rw [← hw, coord_line], fun h => ⟨_, h⟩⟩

/-- The function is, on one of the lines through the point, a quotient of polynomials. -/
def IsQuotientAt (z : DoubledLine → ℂ) (x : DoubledLine) : Prop :=
  ∃ (b : Bool) (P Q : MvPolynomial (Fin 1) ℂ),
    x ∈ range (line b) ∧ eval (fun _ => coord x) Q ≠ 0 ∧
      ∀ w : ℂ, eval (fun _ => w) Q * z (line b w) = eval (fun _ => w) P

/-- Each copy of the line is an affine chart. -/
theorem isRegularChart (b : Bool) :
    IsRegularChart IsQuotientAt (range (line b)) fun x (_ : Fin 1) => coord x := by
  have hopen : IsOpen (range (line b)) := isOpen_iff.2 fun b' => by
    by_cases h : b' = b
    · subst h
      rw [preimage_range]
      exact isOpen_univ
    · convert isOpen_compl_singleton (x := (0 : ℂ)) using 1
      ext w
      rw [mem_preimage, mem_range_line, coord_line]
      refine ⟨?_, fun hw => line_eq hw⟩
      rintro h1 rfl
      exact line_zero_ne h h1.symm
  have hline : IsEmbedding fun w : ℂ => fun _ : Fin 1 => w :=
    (Homeomorph.funUnique (Fin 1) ℂ).symm.isEmbedding
  refine ⟨hopen, ?_, ⟨∅, ?_⟩, ?_⟩
  · let e : range (line b) ≃ₜ ℂ :=
      { toFun x := coord x
        invFun w := ⟨line b w, w, rfl⟩
        left_inv x := Subtype.ext (mem_range_line.1 x.2)
        right_inv := coord_line b
        continuous_toFun := continuous_coord.comp continuous_subtype_val
        continuous_invFun := (continuous_line b).subtype_mk _ }
    exact hline.comp e.isEmbedding
  · ext v
    refine iff_of_true ⟨line b (v 0), ⟨_, rfl⟩, funext fun i => ?_⟩ (by simp)
    exact (coord_line b _).trans (congrArg v (Subsingleton.elim _ _))
  · rintro x hx z
    constructor
    · rintro ⟨b', P, Q, hx', hQ, hP⟩
      by_cases hb : b' = b
      · subst hb
        refine ⟨P, Q, hQ, ?_⟩
        rintro _ ⟨w, rfl⟩
        simp only [coord_line, hP]
      · have hx0 : coord x ≠ 0 := fun h0 => line_zero_ne hb
          (h0 ▸ (mem_range_line.1 hx').trans (mem_range_line.1 hx).symm)
        refine ⟨X 0 * P, X 0 * Q, by simpa using ⟨hx0, hQ⟩, ?_⟩
        rintro _ ⟨w, rfl⟩
        by_cases hw : w = 0
        · simp [coord_line, hw]
        · simp only [coord_line, map_mul, eval_X, line_eq (b' := b') hw, mul_assoc, hP]
    · rintro ⟨P, Q, hQ, hP⟩
      exact ⟨b, P, Q, hx, hQ, fun w => by simpa only [coord_line] using hP (line b w) ⟨w, rfl⟩⟩

/-- The two origins have no disjoint neighbourhoods. -/
theorem not_t2Space : ¬ T2Space DoubledLine := fun _ => by
  have h : line true = line false := by
    refine (continuous_line true).ext_on (dense_compl_singleton (0 : ℂ)) (continuous_line false) ?_
    exact fun w hw => line_eq hw
  exact line_zero_ne (by decide) (congrFun h 0)

end DoubledLine

end FurtherNotions
