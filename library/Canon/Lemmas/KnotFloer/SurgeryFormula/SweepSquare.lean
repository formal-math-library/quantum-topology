/-
A naturality square that keeps the middle complex, read on one label and one copy.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.CyclicLevels
import Canon.Lemmas.KnotFloer.SurgeryFormula.TwistedClass
import Canon.Lemmas.KnotFloer.SurgeryFormula.WeightedNaturality
import Canon.Lemmas.FloerAnalysis.Flavours.Equivalence

/-!
# One copy of a square

A map into copies is read on the generators of one label into one copy.  When the middle
differential keeps the label, a composite with it or with counts on the copies reads as the
composite of what is read.

## Main definitions

* `KnotFloer.SurgeryFormula.copyRestrict`: the counts from one label into one copy.

## Main results

* `KnotFloer.SurgeryFormula.convolve_copyRestrict`: a composite with counts keeping the label.
* `KnotFloer.SurgeryFormula.convolve_copyRestrict_copiesCoeff`: a composite with counts on copies.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels

namespace KnotFloer.SurgeryFormula

variable {X Y Y' : Type*} {m : ℕ}

/-- The counts from the generators of the label `k` into the copy `t`. -/
def copyRestrict (lab : X → ℤ) (k : ℤ) (t : ZMod m) (f : X → Y × ZMod m → ℤ → ZMod 2) :
    {x // lab x = k} → Y → ℤ → ZMod 2 :=
  fun x y n => f x (y, t) n

variable [NeZero m] {lab : X → ℤ} {k : ℤ} {t : ZMod m} {c : X → X → ℤ → ZMod 2}
  {d : Y → Y → ℤ → ZMod 2} {d' : Y' → Y' → ℤ → ZMod 2} {f : X → Y × ZMod m → ℤ → ZMod 2}

/-- A composite with copies of one map is computed in the copy. -/
theorem convolve_copyRestrict_copiesCoeff [Finite Y] (b : Y → Y' → ℤ → ZMod 2)
    (x : {x // lab x = k}) (z : Y') (n : ℤ) :
    convolve f (fun p q i => if p.2 = q.2 then b p.1 q.1 i else 0) x (z, t) n =
      convolve (copyRestrict lab k t f) b x z n := by
  classical
  have := Fintype.ofFinite Y
  simp only [convolve, finsum_eq_sum_of_fintype, Fintype.sum_prod_type, copyRestrict, mul_ite,
    mul_zero]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

omit [NeZero m] in
/-- A composite after counts that keep the label is computed on the label. -/
theorem convolve_copyRestrict (hc : ∀ x y n, c x y n ≠ 0 → lab x = lab y)
    (x : {x // lab x = k}) (z : Y) (n : ℤ) :
    convolve c f x (z, t) n =
      convolve (fun a b : {x // lab x = k} => c a b) (copyRestrict lab k t f) x z n := by
  have hkeep : KeepsClass (Subtype.val : {x // lab x = k} → X) Subtype.val c :=
    fun a y i h => ⟨⟨y, (hc _ y i h).symm.trans a.2⟩, rfl⟩
  exact (convolve_comapCoeff (μ := fun y : Y => (y, t)) Subtype.val_injective f hkeep x z n).symm

end KnotFloer.SurgeryFormula

end
