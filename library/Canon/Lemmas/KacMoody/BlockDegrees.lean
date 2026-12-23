/-
Degrees of the products of dots and crossings of a block of parallel strands.
-/
import Canon.Lemmas.KacMoody.DividedPowerThree

/-!
# Degrees of the products of dots and crossings of a block

* `KacMoody.blockCross_mem_grading_deg`: the degree of the crossing of two strands of a block.
* `KacMoody.nilStair_mem_deg`, `KacMoody.nilLong_mem_deg`: the degrees of the staircase and of
  the longest word in any families of 2-endomorphisms of one degree, so also in the dots and
  crossings of a block with the strands counted from the right.
-/

universe u v w w'

open CategoryTheory CategoryTheory.Bicategory

namespace KacMoody

section Degree

open PresentedBicategory

variable {k : Type w} [CommRing k] {I : Type u} {X : Type v} [AddCommGroup X] {α : I → X}
  {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}
  (C : QuantumGroup.CartanDatum I) {h : I → X →+ ℤ} (exDeg : Ex → ℤ)
  (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hRh : ∀ a x y ρ, ρ ∈ R a x y →
    ρ ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a x y →
    ∃ n, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg) n)
  {a b : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R}
  (f : a ⟶ b) (ε : ℤˣ) (i : I) (u v : List (Letter I)) (m : ℕ)

include hα in
/-- The crossing of two strands of a block has degree `-2 d_i` for the grading by the degrees of
the generators. -/
theorem blockCross_mem_grading_deg (hf : f.1 = u ++ List.replicate m (ε, i) ++ v) {r : ℕ}
    (hr : r + 1 < m) :
    (blockCross f ε i u v m r : f ⟶ f) ∈
      (PresentedBicategory.grading (Gen.deg C h exDeg) hRh).deg f f (-(2 * (C.d i : ℤ))) := by
  unfold blockCross
  rw [toEnd_of_mem f (strandCross_mem_of_eq f ε i u v m hf hr)]
  exact mk_mem_grading_deg _ _ _ (strandCross_mem_homogeneousPart C exDeg hα a.as ε i _ _)

end Degree

variable {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  {a b : B} {f : a ⟶ b} {X : ℕ → End f} {d : ℤ} {n : ℕ}

/-- If every `X r` has degree `d`, the product of the first `j` of them has degree `j d`. -/
theorem nilDots_mem_deg (hX : ∀ r, r < n → (X r : f ⟶ f) ∈ Grading.deg f f d) :
    ∀ j, j ≤ n →
      ((KLRAlgebra.nilDots X j : End f) : f ⟶ f) ∈ Grading.deg f f ((j : ℤ) * d) := by
  intro j hj
  induction j with
  | zero => exact Grading.mem_of_eq (by simp) (Grading.id_mem f)
  | succ j ih =>
    exact Grading.mem_of_eq (by push_cast; ring)
      (end_mul_mem_deg (ih (by omega)) (hX j (by omega)))

/-- If every `X r` has degree `d`, the staircase product has degree `choose j 2` times `d`. -/
theorem nilStair_mem_deg (hX : ∀ r, r < n → (X r : f ⟶ f) ∈ Grading.deg f f d) :
    ∀ j, j ≤ n →
      ((KLRAlgebra.nilStair X j : End f) : f ⟶ f) ∈ Grading.deg f f ((j.choose 2 : ℤ) * d) := by
  intro j hj
  induction j with
  | zero => exact Grading.mem_of_eq (by simp) (Grading.id_mem f)
  | succ j ih =>
    exact Grading.mem_of_eq (by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]; push_cast; ring)
      (end_mul_mem_deg (nilDots_mem_deg hX j (by omega)) (ih (by omega)))

/-- If every `T r` has degree `d`, the longest word has degree `choose j 2` times `d`. -/
theorem nilLong_mem_deg (hX : ∀ r, r + 1 < n → (X r : f ⟶ f) ∈ Grading.deg f f d) :
    ∀ j, j ≤ n →
      ((KLRAlgebra.nilLong X j : End f) : f ⟶ f) ∈ Grading.deg f f ((j.choose 2 : ℤ) * d) := by
  have hc : ∀ j, j < n → ((KLRAlgebra.nilCyc X j : End f) : f ⟶ f) ∈
      Grading.deg f f ((j : ℤ) * d) := by
    intro j hj
    induction j with
    | zero => exact Grading.mem_of_eq (by simp) (Grading.id_mem f)
    | succ j ih =>
      rw [KLRAlgebra.nilCyc_succ]
      exact Grading.mem_of_eq (by push_cast; ring)
        (end_mul_mem_deg (hX j (by omega)) (ih (by omega)))
  intro j hj
  induction j with
  | zero => exact Grading.mem_of_eq (by simp) (Grading.id_mem f)
  | succ j ih =>
    rw [KLRAlgebra.nilLong_succ]
    exact Grading.mem_of_eq (by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]; push_cast; ring)
      (end_mul_mem_deg (ih (by omega)) (hc j (by omega)))

end KacMoody
