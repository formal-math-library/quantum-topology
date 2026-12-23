/-
The multiplicities of the simple objects in the powers of a self-dual object, compared in two
categories.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.HomCount
import Canon.Lemmas.KazhdanWenzl.TensorPower

/-!
# Multiplicities in the powers of a self-dual object

The multiplicities of the simple objects in the powers of a self-dual object `V` are numbers of
walks in the graph of the tensor products with `V`.

* `TubaWenzl.finrank_hom_lpow_succ`: one more step.
* `TubaWenzl.finrank_hom_lpow_eq_sum`: the multiplicities of one category as sums of those of
  another one, for a matrix that commutes with the graphs.
-/

open CategoryTheory MonoidalCategory TensorCat Module KazhdanWenzl

universe w v u v' u'

namespace TubaWenzl

variable (k : Type w) [Field k] [IsAlgClosed k]

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsMultitensor k C] [IsSemisimple C] {V : C} [ExactPairing V V] {ι : Type*} [Fintype ι]
  {S : ι → C} [∀ i, Simple (S i)]

/-- A simple object occurs in the next power of a self-dual object as often as the summands of its
product with this object occur in the power. -/
theorem finrank_hom_lpow_succ (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hsurj : ∀ Z : C, Simple Z → ∃ i, Nonempty (Z ≅ S i)) (Z : C) (m : ℕ) :
    finrank k (Z ⟶ lpow V (m + 1)) =
      ∑ i, finrank k (S i ⟶ Z ⊗ V) * finrank k (S i ⟶ lpow V m) :=
  (finrank_hom_tensor_right k Z V V (lpow V m)).symm.trans <|
    finrank_hom_eq_sum_mul k hinj fun T hT h =>
      let ⟨i, ⟨e⟩⟩ := hsurj T hT
      ((h i).false e).elim

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [IsMultitensor k D] [IsSemisimple D] {W : D} [ExactPairing W W] {κ : Type*} [Fintype κ]
  {T : κ → D} [∀ i, Simple (T i)]

/-- **Comparison of two graphs of tensor products.**  A matrix `R` that commutes with the
multiplicities of the tensor products with `V` and with `W` and is right for the unit objects
expresses the multiplicities in the powers of `V` by those in the powers of `W`. -/
theorem finrank_hom_lpow_eq_sum (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hsurj : ∀ Z : C, Simple Z → ∃ i, Nonempty (Z ≅ S i))
    (hinj' : ∀ i j, Nonempty (T i ≅ T j) → i = j)
    (hsurj' : ∀ Z : D, Simple Z → ∃ i, Nonempty (Z ≅ T i)) {R : ι → κ → ℕ}
    (hunit : ∀ i, finrank k (S i ⟶ 𝟙_ C) = ∑ a, R i a * finrank k (T a ⟶ 𝟙_ D))
    (hR : ∀ i a, ∑ j, finrank k (S j ⟶ S i ⊗ V) * R j a =
      ∑ b, R i b * finrank k (T a ⟶ T b ⊗ W)) (i : ι) (m : ℕ) :
    finrank k (S i ⟶ lpow V m) = ∑ a, R i a * finrank k (T a ⟶ lpow W m) := by
  induction m generalizing i with
  | zero => exact hunit i
  | succ m ih =>
    simp only [finrank_hom_lpow_succ k hinj hsurj, finrank_hom_lpow_succ k hinj' hsurj', ih,
      Finset.mul_sum, ← mul_assoc]
    refine Finset.sum_comm.trans (Eq.trans (Finset.sum_congr rfl fun a _ => ?_) Finset.sum_comm)
    rw [← Finset.sum_mul, ← Finset.sum_mul, hR]

end TubaWenzl
