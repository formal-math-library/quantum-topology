/-
Incidences of regular cells given by matrices in each dimension.
-/
import Canon.Lemmas.Topology.RegularCells.FlagChains
import Mathlib.Data.Matrix.Mul

/-!
# Incidences given degree by degree

The cells of dimension `q` of regular cells may be named by a type `ι q`; matrices between these
types in consecutive degrees are one matrix on all cells.

* `Gauge.CellTorsion.totalMatrix`: that matrix, with `Gauge.CellTorsion.totalMatrix_apply`.
* `Gauge.CellTorsion.isIncidence_totalMatrix`: when it is an integral incidence.
-/

open Matrix

noncomputable section

namespace Gauge.CellTorsion

variable {X : Type*} [TopologicalSpace X] {C : Type*} {R : Topology.RegularCells X C}
  {ι : ℕ → Type*} {A : Type*}

/-- Matrices in consecutive degrees as one matrix on all cells. -/
def totalMatrix [Zero A] (R : Topology.RegularCells X C) (κ : ∀ q, ι q ≃ {c // R.dim c = q})
    (M : ∀ q, Matrix (ι q) (ι (q + 1)) A) : Matrix C C A :=
  of fun f c => if h : R.dim c = R.dim f + 1 then
    M (R.dim f) ((κ _).symm ⟨f, rfl⟩) ((κ _).symm ⟨c, h⟩) else 0

variable (κ : ∀ q, ι q ≃ {c // R.dim c = q})

/-- The matrix on all cells has the given entries. -/
theorem totalMatrix_apply [Zero A] (M : ∀ q, Matrix (ι q) (ι (q + 1)) A) (q : ℕ) (a : ι q)
    (b : ι (q + 1)) : totalMatrix R κ M (κ q a).1 (κ (q + 1) b).1 = M q a b := by
  obtain ⟨f, rfl⟩ : ∃ f, (κ q).symm f = a := ⟨κ q a, (κ q).symm_apply_apply a⟩
  obtain ⟨c, rfl⟩ : ∃ c, (κ (q + 1)).symm c = b := ⟨κ (q + 1) b, (κ _).symm_apply_apply b⟩
  obtain ⟨f, rfl⟩ := f
  obtain ⟨c, hc⟩ := c
  simp [totalMatrix, hc]

/-- The matrix on all cells vanishes unless the dimensions are consecutive. -/
theorem of_totalMatrix_ne_zero [Zero A] {M : ∀ q, Matrix (ι q) (ι (q + 1)) A} {f c : C}
    (h : totalMatrix R κ M f c ≠ 0) :
    ∃ q a b, (κ q a).1 = f ∧ (κ (q + 1) b).1 = c ∧ M q a b ≠ 0 := by
  by_cases hd : R.dim c = R.dim f + 1
  · exact ⟨_, (κ _).symm ⟨f, rfl⟩, (κ _).symm ⟨c, hd⟩, by simp, by simp,
      by simpa [totalMatrix, hd] using h⟩
  · simp [totalMatrix, hd] at h

variable [Fintype C] [∀ q, Fintype (ι q)]

/-- A column of the matrix on all cells is a column in its degree. -/
theorem sum_totalMatrix_apply [AddCommMonoid A] (M : ∀ q, Matrix (ι q) (ι (q + 1)) A)
    (F : C → A → A) (hF : ∀ f, F f 0 = 0) (q : ℕ) (b : ι (q + 1)) :
    ∑ f, F f (totalMatrix R κ M f (κ (q + 1) b).1) = ∑ a, F (κ q a).1 (M q a b) := by
  refine (Fintype.sum_of_injective (fun a => (κ q a).1)
    (Subtype.val_injective.comp (κ q).injective) _ _ (fun f hf => ?_) fun a => ?_).symm
  · rw [show totalMatrix R κ M f (κ (q + 1) b).1 = 0 from ?_, hF]
    rw [totalMatrix, of_apply, dif_neg]
    intro h
    have hd : R.dim f = q := by have := (κ (q + 1) b).2; omega
    exact hf ⟨(κ q).symm ⟨f, hd⟩, by simp⟩
  · rw [totalMatrix_apply]

/-- Matrices that compose to zero give a matrix of square zero. -/
theorem totalMatrix_mul_self [Ring A] (M : ∀ q, Matrix (ι q) (ι (q + 1)) A)
    (hM : ∀ q, M q * M (q + 1) = 0) : totalMatrix R κ M * totalMatrix R κ M = 0 := by
  ext g c
  rw [Matrix.mul_apply, Matrix.zero_apply]
  by_cases hc : R.dim c = R.dim g + 2
  · obtain ⟨b, rfl⟩ : ∃ b, (κ (R.dim g + 1 + 1) b).1 = c :=
      ⟨(κ _).symm ⟨c, by omega⟩, by simp⟩
    rw [sum_totalMatrix_apply κ M (fun f x => totalMatrix R κ M g f * x) (fun f => mul_zero _)]
    have h : (M (R.dim g) * M (R.dim g + 1)) ((κ _).symm ⟨g, rfl⟩) b = 0 := by rw [hM]; rfl
    rw [← h, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => congrArg (· * _) ?_
    rw [← totalMatrix_apply κ M _ ((κ _).symm ⟨g, rfl⟩) a]
    simp
  · refine Finset.sum_eq_zero fun f _ => ?_
    rw [totalMatrix, of_apply, of_apply]
    split_ifs with h1 h2
    · omega
    all_goals simp

/-- **An incidence given degree by degree.** -/
theorem isIncidence_totalMatrix (E : ∀ q, Matrix (ι q) (ι (q + 1)) ℤ)
    (hbelow : ∀ q a b, E q a b ≠ 0 → R.Below (κ q a).1 (κ (q + 1) b).1)
    (hE : ∀ q, E q * E (q + 1) = 0) (hedge : ∀ b, ∑ a, E 0 a b = 0)
    (hunit : ∀ q b, ∃ a, E q a b * E q a b = 1) : R.IsIncidence (totalMatrix R κ E) where
  support f c h := by
    obtain ⟨q, a, b, rfl, rfl, h'⟩ := of_totalMatrix_ne_zero κ h
    exact ⟨by rw [(κ q a).2, (κ (q + 1) b).2], hbelow q a b h'⟩
  mul_self g c := congrFun (congrFun (totalMatrix_mul_self κ E hE) g) c
  edge c hc := by
    obtain ⟨b, rfl⟩ : ∃ b, (κ (0 + 1) b).1 = c := ⟨(κ _).symm ⟨c, hc⟩, by simp⟩
    rw [sum_totalMatrix_apply κ E (fun _ x => x) fun _ => rfl, hedge]
  exists_unit c hc := by
    obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hc
    obtain ⟨b, rfl⟩ : ∃ b, (κ (q + 1) b).1 = c := ⟨(κ _).symm ⟨c, hq⟩, by simp⟩
    obtain ⟨a, ha⟩ := hunit q b
    exact ⟨(κ q a).1, by rwa [totalMatrix_apply]⟩

end Gauge.CellTorsion
