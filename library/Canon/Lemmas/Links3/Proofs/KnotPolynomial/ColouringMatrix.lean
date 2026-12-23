/-
The colouring matrix of a diagram and the crossing relations of the Alexander quandle.
-/
import Canon.Lemmas.Links3.Proofs.Diagram.VirtualVisits
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ConwayAlexander.Matrix
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Logic.Equiv.Bool

/-!
# The colouring matrix of a diagram

`Canon.SkeinState.colourMatrix t σ S o` has a row for each visit of a crossing and a column for each
edge.  The official `StandardForms.VirtualAlexander.crossingRelations X ν S` has two rows for each
crossing and a column for each short arc.  At the code of a virtual link diagram `X`, with all its
crossings live, the first is the second for the switch `(t, 1 - t; 0, 1)` of the Alexander quandle,
up to an invertible combination of the two rows of each crossing.  So both matrices have the same
row space, and the same determinant up to a unit.  Colours of the edges do not change at a crossing
that is not live, and the relations at the other crossings are those of a diagram without it.

## Main results

* `ColouringMatrix.colourMatrix_eq`: the agreement up to row operations.
* `ColouringMatrix.forall_sum_colourMatrix_iff`: the relations when some crossings are dead.
-/

open StandardForms.VirtualAlexander
open Published3.Links.VirtualCode Published3.Links.VirtualVisits

namespace Published3.Links.ColouringMatrix

variable (X : Virtual.OrientedDiagram) {n : ℕ} (ν : Numbering X n) {R : Type*} [CommRing R]

/-- The visit at which the short arc with a given number arrives. -/
def arcVisit : Fin n × Fin 2 ≃ Fin n × Bool :=
  (Equiv.refl _).prodCongr (finTwoEquiv.trans Equiv.boolNot)

/-- The code is positive at the crossings that are positive in the diagram. -/
theorem isPositive_eq (i : Fin n) :
    (virtualCode X ν).isPositive i = decide (IsPositiveAt X ν i) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, IsPositiveAt, Diagram.PD.sign_eq_ite_isPositiveAt]
  show X.code.isPositiveAt X.orientation (ν i).1 = true ↔ _
  cases X.code.isPositiveAt X.orientation (ν i).1 <;> simp

/-- The short arc with a given number arrives at the passage of its visit. -/
theorem passage_arcVisit (k : Fin n × Fin 2) : passage X ν (arcVisit k) = shortArc X ν k := by
  obtain ⟨i, j⟩ := k
  refine Prod.ext rfl ?_
  simp only [passage, arcVisit, shortArc, Canon.LinkDiagram.upperVisit, isPositive_eq]
  by_cases h : IsPositiveAt X ν i <;> fin_cases j <;> simp [h] <;> rfl

/-- The short arc that arrives at a crossing, in terms of the visits. -/
theorem incoming_eq (i : Fin n) (o : Bool) (k : Fin n × Fin 2) :
    (incoming X ν i o k : R) =
      if arcVisit k = (i, o == (virtualCode X ν).upperVisit i) then 1 else 0 := by
  rw [incoming, ← passage_arcVisit, ← passage_beq X ν i o]
  exact if_congr (passage_injective X ν).eq_iff rfl rfl

/-- The successor of a visit in the code of the diagram. -/
abbrev nextVisit : Equiv.Perm (Fin n × Bool) := (virtualCode X ν).visitPerm

/-- The short arc that leaves a crossing, in terms of the visits. -/
theorem outgoing_eq (i : Fin n) (o : Bool) (k : Fin n × Fin 2) :
    (outgoing X ν i o k : R) =
      if arcVisit k = nextVisit X ν (i, o == (virtualCode X ν).upperVisit i) then 1 else 0 := by
  rw [outgoing, ← passage_arcVisit, ← passage_beq X ν i o]
  exact if_congr ((joinedTo_passage_iff X ν _ _).trans eq_comm) rfl rfl

/-- The coefficient of a row of the colouring matrix, in terms of the short arcs at the crossing. -/
theorem colourMatrix_apply (t : Rˣ) (i : Fin n) (o : Bool) (k : Fin n × Fin 2) :
    Canon.SkeinState.colourMatrix t (nextVisit X ν) Finset.univ
        (virtualCode X ν).upperVisit (i, o == (virtualCode X ν).upperVisit i) (arcVisit k) =
      if o then incoming X ν i true k - outgoing X ν i true k
      else incoming X ν i false k -
        (if IsPositiveAt X ν i then (t⁻¹ : Rˣ) else t : R) * outgoing X ν i false k -
        (1 - (if IsPositiveAt X ν i then (t⁻¹ : Rˣ) else t : R)) * outgoing X ν i true k := by
  have hu : (virtualCode X ν).upperVisit i = !decide (IsPositiveAt X ν i) :=
    congrArg (!·) (isPositive_eq X ν i)
  simp only [incoming_eq, outgoing_eq, Canon.SkeinState.colourMatrix, Matrix.of_apply,
    Canon.SkeinState.colourMix, Canon.SkeinState.crossingSign, hu]
  cases o <;> by_cases hp : IsPositiveAt X ν i <;>
    simp [hp, Pi.single_apply, sub_add_eq_sub_sub]

/-- The combination of the two rows of a crossing that turns the crossing relations into the rows of
the colouring matrix. -/
def rowChange (t : Rˣ) (i : Fin n) : Matrix (Fin 2) (Fin 2) R :=
  if IsPositiveAt X ν i then !![↑t⁻¹ * (1 - t), -↑t⁻¹; -1, 0] else 1

/-- The combination of rows is invertible. -/
theorem isUnit_rowChange (t : Rˣ) : IsUnit (rowChange X ν t) := by
  refine Pi.isUnit_iff.2 fun i => ?_
  rw [Matrix.isUnit_iff_isUnit_det, rowChange]
  split_ifs
  · rw [Matrix.det_fin_two_of]
    simp
  · simp

/-- The combinations of the two rows of each crossing, as one matrix. -/
def rowChangeMatrix (t : Rˣ) : Matrix (Fin n × Fin 2) (Fin n × Fin 2) R :=
  (Matrix.reindexRingEquiv R (Equiv.prodComm (Fin 2) (Fin n))).toRingHom.comp
    (Matrix.blockDiagonalRingHom (Fin 2) (Fin n) R) (rowChange X ν t)

/-- The entries of the matrix of row operations. -/
theorem rowChangeMatrix_apply (t : Rˣ) (r k : Fin n × Fin 2) :
    rowChangeMatrix X ν t r k = if r.1 = k.1 then rowChange X ν t r.1 r.2 k.2 else 0 :=
  Matrix.blockDiagonal_apply _ _ _

/-- The rows of the colouring matrix combine the two rows of the crossing relations. -/
theorem colourMatrix_arcVisit (t : Rˣ) (i : Fin n) (j : Fin 2) (k : Fin n × Fin 2) :
    Canon.SkeinState.colourMatrix t (nextVisit X ν) Finset.univ (virtualCode X ν).upperVisit
        (arcVisit (i, j)) (arcVisit k) =
      rowChange X ν t i j 0 * crossingRelations X ν !![(t : R), 1 - t; 0, 1] (i, 0) k +
        rowChange X ν t i j 1 * crossingRelations X ν !![(t : R), 1 - t; 0, 1] (i, 1) k := by
  have hu : (virtualCode X ν).upperVisit i = !decide (IsPositiveAt X ν i) :=
    congrArg (!·) (isPositive_eq X ν i)
  have hj : (arcVisit (i, j) : Fin n × Bool) =
      (i, (if IsPositiveAt X ν i then j == 1 else j == 0) == (virtualCode X ν).upperVisit i) := by
    rw [hu]
    by_cases hp : IsPositiveAt X ν i <;> fin_cases j <;> simp [hp, arcVisit] <;> rfl
  have ht : (↑t⁻¹ * t : R) = 1 := t.inv_mul
  rw [hj, colourMatrix_apply]
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  all_goals by_cases hp : IsPositiveAt X ν i <;> simp [hp, rowChange, crossingRelations]
  linear_combination (outgoing X ν i true k - incoming X ν i false k) * ht

/-- At the code of an oriented virtual link diagram with all crossings live, the colouring matrix is
the matrix of the crossing relations of the Alexander quandle, up to an invertible matrix that
combines the two rows of each crossing. -/
theorem colourMatrix_eq (t : Rˣ) :
    ∃ U : Matrix (Fin n × Fin 2) (Fin n × Fin 2) R,
      IsUnit U ∧ (∀ r k, r.1 ≠ k.1 → U r k = 0) ∧
      (Canon.SkeinState.colourMatrix (X := Fin n) t (virtualCode X ν).visitPerm Finset.univ
        (virtualCode X ν).upperVisit).submatrix arcVisit arcVisit =
          U * crossingRelations X ν !![(t : R), 1 - t; 0, 1] := by
  refine ⟨rowChangeMatrix X ν t, (isUnit_rowChange X ν t).map _,
    fun r k h => by rw [rowChangeMatrix_apply, if_neg h], Matrix.ext fun r k => ?_⟩
  refine (colourMatrix_arcVisit X ν t r.1 r.2 k).trans ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r.1]
  · simp [rowChangeMatrix_apply, Fin.sum_univ_two]
  · intro i _ hi
    simp [rowChangeMatrix_apply, Ne.symm hi]
  · simp

/-! ### Dead crossings -/

section Dead

variable {Y A : Type*} [Fintype Y] [DecidableEq Y] [AddCommGroup A] [Module R A]

open Canon.SkeinState in
/-- The row of the colouring matrix at a visit, applied to colours of the edges. -/
theorem sum_colourMatrix (t : Rˣ) (σ : Equiv.Perm (Y × Bool)) (S : Finset Y) (o : Y → Bool)
    (v : Y × Bool) (c : Y × Bool → A) : ∑ w, colourMatrix t σ S o v w • c w =
      c v - if v.1 ∈ S ∧ v.2 ≠ o v.1 then
        ((t ^ (-crossingSign o v.1) : Rˣ) : R) • c (σ v) +
          (1 - ((t ^ (-crossingSign o v.1) : Rˣ) : R)) • c (σ (v.1, !v.2)) else c (σ v) := by
  simp only [colourMatrix, Matrix.of_apply, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib,
    colourMix]
  congr 1
  · simp [Pi.single_apply]
  · split_ifs
    · simp [Pi.single_apply, add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    · simp [Pi.single_apply]

/-- Invertible combinations of the rows of a matrix do not change the colours it kills. -/
theorem forall_sum_mul_eq_zero_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {U : Matrix ι ι R} (hU : IsUnit U) (N : Matrix ι κ R) (c : κ → A) :
    (∀ r, ∑ k, (U * N) r k • c k = 0) ↔ ∀ r, ∑ k, N r k • c k = 0 := by
  have key : ∀ (U : Matrix ι ι R) (N : Matrix ι κ R), (∀ r, ∑ k, N r k • c k = 0) →
      ∀ r, ∑ k, (U * N) r k • c k = 0 := fun U N h r => by
    simp only [Matrix.mul_apply, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    simp [← Finset.smul_sum, h]
  refine ⟨fun h => ?_, key U N⟩
  obtain ⟨V, hV⟩ := hU.exists_left_inv
  have h' := key V _ h
  rwa [← Matrix.mul_assoc, hV, Matrix.one_mul] at h'

/-- **Dead crossings.**  Let the crossings of the diagram be the live ones of a state, with the same
upper visits, such that the strands of the diagram join the live visits as the state does past the
dead ones.  Colours of the edges of the state satisfy the relations of its colouring matrix exactly
when they do not change at the dead crossings and, on the edges that end at live ones, satisfy the
crossing relations of the diagram. -/
theorem forall_sum_colourMatrix_iff (t : Rˣ) {σ : Equiv.Perm (Y × Bool)} {S : Finset Y}
    {o : Y → Bool} (e : Fin n ≃ S) (ho : ∀ i, o (e i) = (virtualCode X ν).upperVisit i)
    (hσ : ∀ v, ∃ k, σ^[k + 1] ((e v.1).1, v.2) = ((e (nextVisit X ν v).1).1, (nextVisit X ν v).2) ∧
      ∀ l < k, (σ^[l + 1] ((e v.1).1, v.2)).1 ∉ S) (c : Y × Bool → A) :
    (∀ v, ∑ w, Canon.SkeinState.colourMatrix t σ S o v w • c w = 0) ↔
      (∀ v, v.1 ∉ S → c (σ v) = c v) ∧
        ∀ r, ∑ k, crossingRelations X ν !![(t : R), 1 - t; 0, 1] r k •
          c ((e (arcVisit k).1).1, (arcVisit k).2) = 0 := by
  obtain ⟨U, hU, -, hUe⟩ := colourMatrix_eq X ν t
  have hlive : (∀ r, ∑ k, crossingRelations X ν !![(t : R), 1 - t; 0, 1] r k •
      c ((e (arcVisit k).1).1, (arcVisit k).2) = 0) ↔
        ∀ v, ∑ w, Canon.SkeinState.colourMatrix t (nextVisit X ν) Finset.univ
          (virtualCode X ν).upperVisit v w • c ((e w.1).1, w.2) = 0 := by
    rw [← forall_sum_mul_eq_zero_iff hU, ← hUe]
    refine arcVisit.forall_congr fun r => ?_
    rw [← arcVisit.sum_comp]
    rfl
  rw [hlive]
  have hrow : (∀ v, v.1 ∉ S → c (σ v) = c v) → ∀ v,
      ∑ w, Canon.SkeinState.colourMatrix t σ S o ((e v.1).1, v.2) w • c w =
        ∑ w, Canon.SkeinState.colourMatrix t (nextVisit X ν) Finset.univ
          (virtualCode X ν).upperVisit v w • c ((e w.1).1, w.2) := fun hd v => by
    have hn : ∀ v, c (σ ((e v.1).1, v.2)) =
        c ((e (nextVisit X ν v).1).1, (nextVisit X ν v).2) := fun v => by
      obtain ⟨k, hk, hl⟩ := hσ v
      have key : ∀ l ≤ k, c (σ^[l + 1] ((e v.1).1, v.2)) = c (σ ((e v.1).1, v.2)) := fun l => by
        induction l with
        | zero => exact fun _ => rfl
        | succ l ih =>
          intro h
          rw [Function.iterate_succ_apply', hd _ (hl l h), ih (Nat.le_of_succ_le h)]
      rw [← hk, key k le_rfl]
    refine (sum_colourMatrix t σ S o _ c).trans (Eq.trans ?_ (sum_colourMatrix t (nextVisit X ν)
      Finset.univ (virtualCode X ν).upperVisit v fun w => c ((e w.1).1, w.2)).symm)
    have hn' := hn (v.1, !v.2)
    simp [hn, hn', ho, Canon.SkeinState.crossingSign]
  constructor
  · intro h
    have hd : ∀ v, v.1 ∉ S → c (σ v) = c v := fun v hv => by
      have h' := (sum_colourMatrix t σ S o v c).symm.trans (h v)
      rw [if_neg fun hv' => hv hv'.1] at h'
      exact (sub_eq_zero.1 h').symm
    exact ⟨hd, fun v => (hrow hd v).symm.trans (h _)⟩
  · rintro ⟨hd, h⟩ ⟨y, b⟩
    by_cases hy : y ∈ S
    · have h' := (hrow hd (e.symm ⟨y, hy⟩, b)).trans (h _)
      rwa [e.apply_symm_apply] at h'
    · rw [sum_colourMatrix, if_neg fun hv' => hy hv'.1, hd _ hy, sub_self]

end Dead

end Published3.Links.ColouringMatrix
