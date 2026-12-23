/-
Graded differentials of an algebra are the commutative dg algebra structures with its product.
-/
import Canon.FieldTheory.P0Algebra
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.ChernWeil.GradedDifferential
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Graded differentials and commutative dg algebras

`HodgeRiemann.GradedDifferential Ω` is a grading of a real algebra `Ω` by natural numbers with a
differential, such that elements commute up to the sign of their degrees.  The official notion
`IsCommDGAlgebraOn` is a property of pieces indexed by the integers and of operations that only
matter on the pieces.  With zero pieces in the negative degrees the two agree if the pieces span the
algebra, as they do for differential forms; if they do not, the differential has to satisfy the same
rules off the span as well.

## Main results

* `Published2.Links.HodgeTheory.isCommDGAlgebraOn`: a graded differential gives a commutative dg
  algebra.
* `Published2.Links.HodgeTheory.gradedDifferentialEquiv`: the two structures correspond when the
  pieces span the algebra.
-/

open HodgeRiemann

namespace Published2.Links.HodgeTheory

variable {Ω : Type*} [Ring Ω] [Algebra ℝ Ω]

/-- Pieces in the natural degrees as pieces in all degrees: in negative degrees only zero. -/
def piece (gr : ℕ → Submodule ℝ Ω) : ℤ → Set Ω
  | .ofNat k => gr k
  | .negSucc _ => {0}

theorem zero_mem_piece (gr : ℕ → Submodule ℝ Ω) (p : ℤ) : (0 : Ω) ∈ piece gr p := by
  cases p with
  | ofNat k => exact zero_mem (gr k)
  | negSucc k => rfl

theorem negOnePow_smul (k : ℕ) (a : Ω) : (k : ℤ).negOnePow • a = (-1 : ℝ) ^ k • a := by
  rcases Nat.even_or_odd k with h | h
  · rw [Int.negOnePow_even _ (by exact_mod_cast h), h.neg_one_pow, one_smul, one_smul]
  · rw [Int.negOnePow_odd _ (by exact_mod_cast h), h.neg_one_pow, neg_smul, one_smul,
      Units.smul_def]
    simp

/-- **A graded differential makes an algebra a commutative dg algebra in the official sense**, with
zero in the negative degrees. -/
theorem isCommDGAlgebraOn (G : GradedDifferential Ω) :
    IsCommDGAlgebraOn ℝ (piece G.gr) 1 (· * ·) G.d where
  zero_mem := zero_mem_piece G.gr
  add_mem p a ha b hb := by
    cases p with
    | ofNat k => exact add_mem (S := Submodule ℝ Ω) ha hb
    | negSucc k =>
      obtain rfl : a = 0 := ha
      rwa [zero_add]
  smul_mem p c a ha := by
    cases p with
    | ofNat k => exact (G.gr k).smul_mem c ha
    | negSucc k =>
      obtain rfl : a = 0 := ha
      exact smul_zero c
  one_mem := G.one_mem
  mul_mem p q a ha b hb := by
    cases p with
    | ofNat k =>
      cases q with
      | ofNat l => exact G.mul_mem ha hb
      | negSucc l =>
        obtain rfl : b = 0 := hb
        rw [mul_zero]
        exact zero_mem_piece _ _
    | negSucc k =>
      obtain rfl : a = 0 := ha
      rw [zero_mul]
      exact zero_mem_piece _ _
  d_mem p a ha := by
    cases p with
    | ofNat k => exact G.d_mem ha
    | negSucc k =>
      obtain rfl : a = 0 := ha
      rw [map_zero]
      exact zero_mem_piece _ _
  add_mul _ _ _ _ _ _ _ _ := add_mul _ _ _
  smul_mul _ _ c _ _ _ _ := smul_mul_assoc c _ _
  one_mul _ _ _ := one_mul _
  mul_assoc _ _ _ _ _ _ _ _ _ := mul_assoc _ _ _
  mul_comm p q a ha b hb := by
    cases p with
    | ofNat k =>
      cases q with
      | ofNat l => exact (G.comm ha hb).trans (negOnePow_smul (k * l) _).symm
      | negSucc l =>
        obtain rfl : b = 0 := hb
        simp
    | negSucc k =>
      obtain rfl : a = 0 := ha
      simp
  d_add _ _ _ _ _ := map_add _ _ _
  d_smul _ c _ _ := map_smul _ c _
  d_d _ a _ := G.d_d a
  d_mul p q a ha b hb := by
    cases p with
    | ofNat k => exact (G.leibniz ha b).trans (congrArg _ (negOnePow_smul k _).symm)
    | negSucc k =>
      obtain rfl : a = 0 := ha
      simp

/-- **Pieces that span a real algebra and a linear map on it form a graded differential exactly when
they make the algebra a commutative dg algebra in the official sense.** -/
def gradedDifferentialEquiv :
    {G : GradedDifferential Ω // ⨆ k, G.gr k = ⊤} ≃
      {x : (ℕ → Submodule ℝ Ω) × (Ω →ₗ[ℝ] Ω) //
        ⨆ k, x.1 k = ⊤ ∧ IsCommDGAlgebraOn ℝ (piece x.1) 1 (· * ·) x.2} where
  toFun G := ⟨(G.1.gr, G.1.d), G.2, isCommDGAlgebraOn G.1⟩
  invFun x :=
    have hx := x.2.2
    have key : ∀ {p : Ω → Prop}, (∀ k, ∀ a ∈ x.1.1 k, p a) → p 0 → (∀ a b, p a → p b → p (a + b)) →
        ∀ a, p a := fun {p} h h0 hadd a =>
      Submodule.iSup_induction (motive := p) x.1.1 (x.2.1.ge Submodule.mem_top : a ∈ ⨆ k, x.1.1 k)
        h h0 hadd
    ⟨{  gr := x.1.1
        d := x.1.2
        one_mem := hx.one_mem
        mul_mem := fun {k l a b} ha hb => hx.mul_mem k l a ha b hb
        d_mem := fun {k a} ha => hx.d_mem k a ha
        leibniz := fun {k a} ha => key
          (fun l b hb => (hx.d_mul k l a ha b hb).trans (congrArg _ (negOnePow_smul k _)))
          (by simp) fun b c hb hc => by
            rw [mul_add, map_add, hb, hc, map_add, mul_add, mul_add, smul_add]
            abel
        d_d := key (fun k a ha => hx.d_d k a ha) (by simp) fun b c hb hc => by
          rw [map_add, map_add, hb, hc, add_zero]
        comm := fun {k l a b} ha hb =>
          (hx.mul_comm k l a ha b hb).trans (negOnePow_smul (k * l) _) }, x.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Published2.Links.HodgeTheory
