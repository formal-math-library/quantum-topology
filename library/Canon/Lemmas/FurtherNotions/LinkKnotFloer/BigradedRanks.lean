/-
Lemmas only: the Euler sum of a filtered complex from the ranks of its bigraded homology.
-/
import Canon.Lemmas.FurtherNotions.KnotFloer.EulerSum
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.LevelPart
import Mathlib.Algebra.Field.ZMod

/-!
# Ranks of the bigraded homology

The homology of the associated graded complex of a filtered complex over the field with two elements
has a rank in every pair of a degree and a level.  The signed count of the generators is that of
these ranks.  So it is multiplied by a monomial when the levels are shifted, and does not change
under inversion of the variable when the ranks are symmetric.

## Main results

* `FurtherNotions.LinkKnotFloer.levelRank`: the ranks.
* `FurtherNotions.LinkKnotFloer.eulerSum_eq_finsum_levelRank`: the Euler sum.
* `FurtherNotions.LinkKnotFloer.eulerSum_eq_T_mul`: shifted levels.
* `FurtherNotions.LinkKnotFloer.invert_eulerSum_of_symmetric`: symmetric ranks.
-/

open Finsupp HeegaardFloer Module

open scoped LaurentPolynomial

noncomputable section

namespace FurtherNotions.LinkKnotFloer

variable {G G' : Type*} {δ : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} {M A : G → ℤ}
  {δ' : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)} {M' A' : G' → ℤ}

/-- The rank of the homology of the associated graded complex in a pair of a degree and a level. -/
def levelRank (δ : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)) (M A : G → ℤ) (b : ℤ × ℤ) : ℕ :=
  finrank (ZMod 2) (supportedHomology (levelPart A A δ) {x | (M x, A x) = b}
    {x | (M x, A x) = b + (1, 0)})

/-- The differential lowers the degree by one, does not raise the level and has square zero. -/
structure IsGradedDifferential (δ : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)) (M A : G → ℤ) :
    Prop where
  /-- The square is zero. -/
  sq : δ ∘ₗ δ = 0
  /-- The degree is lowered by one. -/
  degree : ∀ x, ∀ y ∈ (δ (single x 1)).support, M y = M x - 1
  /-- The level is not raised. -/
  level : ∀ x, ∀ y ∈ (δ (single x 1)).support, A y ≤ A x

/-- The rank vanishes where there is no generator. -/
theorem levelRank_eq_zero {b : ℤ × ℤ} (h : ∀ x, (M x, A x) ≠ b) : levelRank δ M A b = 0 := by
  have : Subsingleton (supportedHomology (levelPart A A δ) {x | (M x, A x) = b}
      {x | (M x, A x) = b + (1, 0)}) := by
    refine ⟨fun p q => ?_⟩
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ p
    obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hz : ∀ u : ↥(LinearMap.ker (levelPart A A δ) ⊓
        supported (ZMod 2) (ZMod 2) {x | (M x, A x) = b}), u = 0 := fun u =>
      Subtype.ext (support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun x hx =>
        h x (u.2.2 hx)))
    rw [hz p, hz q]
  exact finrank_zero_of_subsingleton

/-- Finitely many ranks are not zero. -/
theorem finite_support_levelRank [Finite G] : (Function.support (levelRank δ M A)).Finite :=
  (Set.finite_range fun x : G => (M x, A x)).subset fun b hb => by
    by_contra h
    exact hb (levelRank_eq_zero fun x hx => h ⟨x, hx⟩)

/-- **The Euler sum** is the signed count of the ranks. -/
theorem eulerSum_eq_finsum_levelRank [Finite G] (h : IsGradedDifferential δ M A) :
    IsKnotFilteredComplex.eulerSum M A = ∑ᶠ b : ℤ × ℤ,
      (AddMonoidAlgebra.single b.2 ((b.1.negOnePow : ℤ) * (levelRank δ M A b : ℤ)) :
        ℤ[T;T⁻¹]) := by
  have hsq : levelPart A A δ ∘ₗ levelPart A A δ = 0 := by
    rw [← levelPart_comp h.level h.level, h.sq, levelPart_zero]
  have hdeg : ∀ m s, ∀ c ∈ supported (ZMod 2) (ZMod 2) {x | M x = m + 1 ∧ A x = s},
      levelPart A A δ c ∈ supported (ZMod 2) (ZMod 2) {x | M x = m ∧ A x = s} := by
    intro m s c hc
    have h₁ := SignedKnotFloer.apply_mem_supported_of_homogeneous (f := levelPart A A δ)
      (N := fun x => (M x, A x)) (N' := fun x => (M x, A x)) (c := (-1, 0)) (b := (m + 1, s))
      (fun x y hy => by
        obtain ⟨hl, hy⟩ := mem_support_levelPart.1 (Finset.mem_coe.1 hy)
        exact Prod.ext (h.degree x y hy) (hl.trans (add_zero _).symm))
      (fun x hx => Prod.ext (hc hx).1 (hc hx).2)
    exact fun y hy => by
      have h₂ := h₁ hy
      have h₃ : M y = m + 1 + -1 := congrArg Prod.fst h₂
      have h₄ : A y = s + 0 := congrArg Prod.snd h₂
      exact ⟨by omega, by omega⟩
  rw [← KnotFloer.gradedEulerChar_cyclesModBoundaries hsq hdeg]
  refine finsum_congr fun b => ?_
  have e : ∀ c : ℤ × ℤ, {x | M x = c.1 ∧ A x = c.2} = {x | (M x, A x) = c} := fun c =>
    Set.ext fun x => by simp only [Set.mem_ofPred_eq, Prod.ext_iff]
  have e₁ := e b
  have e₂ := e (b + (1, 0))
  rw [Prod.fst_add, Prod.snd_add, add_zero] at e₂
  rw [levelRank, ← e₁, ← e₂]

/-- **Shifted levels.**  When the ranks agree up to a shift of the levels the Euler sums differ by a
power of the variable. -/
theorem eulerSum_eq_T_mul [Finite G] [Finite G'] (h : IsGradedDifferential δ M A)
    (h' : IsGradedDifferential δ' M' A') {k : ℤ}
    (hr : ∀ b, levelRank δ' M' A' (b + (0, k)) = levelRank δ M A b) :
    IsKnotFilteredComplex.eulerSum M' A' =
      LaurentPolynomial.T k * IsKnotFilteredComplex.eulerSum M A := by
  rw [eulerSum_eq_finsum_levelRank h, eulerSum_eq_finsum_levelRank h',
    ← finsum_comp_equiv (Equiv.addRight ((0 : ℤ), k))]
  refine Eq.trans (finsum_congr fun b => ?_)
    ((AddAut.mulLeft (LaurentPolynomial.isUnit_T (R := ℤ) k).unit).map_finsum _).symm
  change AddMonoidAlgebra.single (b + (0, k)).2 (((b + (0, k)).1.negOnePow : ℤ) *
    (levelRank δ' M' A' (b + (0, k)) : ℤ)) = LaurentPolynomial.T k * _
  rw [hr, Prod.fst_add, Prod.snd_add, add_zero, LaurentPolynomial.T,
    AddMonoidAlgebra.single_mul_single, one_mul, add_comm]

/-- **Symmetric ranks.**  When the ranks are symmetric the Euler sum does not change under inversion
of the variable. -/
theorem invert_eulerSum_of_symmetric [Finite G] (h : IsGradedDifferential δ M A)
    (hr : ∀ m a, levelRank δ M A (m - 2 * a, -a) = levelRank δ M A (m, a)) :
    LaurentPolynomial.invert (IsKnotFilteredComplex.eulerSum M A) =
      IsKnotFilteredComplex.eulerSum M A := by
  let σ : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun b => (b.1 - 2 * b.2, -b.2)
      invFun := fun b => (b.1 - 2 * b.2, -b.2)
      left_inv := fun b => by ext <;> simp
      right_inv := fun b => by ext <;> simp }
  rw [eulerSum_eq_finsum_levelRank h]
  conv_rhs => rw [← finsum_comp_equiv σ]
  refine ((LaurentPolynomial.invert (R := ℤ)).toAddEquiv.map_finsum _).trans
    (finsum_congr fun b => ?_)
  change LaurentPolynomial.invert (AddMonoidAlgebra.single b.2 _) = AddMonoidAlgebra.single (-b.2)
    (((b.1 - 2 * b.2).negOnePow : ℤ) * (levelRank δ M A (b.1 - 2 * b.2, -b.2) : ℤ))
  rw [hr, Int.negOnePow_sub, Int.negOnePow_two_mul, mul_one, LaurentPolynomial.invert,
    AddMonoidAlgebra.domCongr_single]
  rfl

end FurtherNotions.LinkKnotFloer

end
