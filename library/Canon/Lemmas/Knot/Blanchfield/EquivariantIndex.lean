/-
The equivariant intersection number of chains in the infinite cyclic covering.
-/
import Canon.Lemmas.Covering.FiniteCoveringManifold
import Canon.Lemmas.Knot.Blanchfield.TranslateChains

/-!
# The equivariant intersection number

For a 1-chain `α` and a 2-chain `c` of the covering the Laurent polynomial `∑ₖ (α · tᵏ c) Tᵏ`,
with the homological intersection numbers of `Knot.crossingIndex`.

## Main definitions

* `Knot.equivariantIndex hp α c`: the polynomial.

## Main results

* `Knot.equivariantIndex_add_left`, `Knot.equivariantIndex_polynomialTranslate_left`,
  `Knot.equivariantIndex_polynomialTranslate_right`: linear in the first, conjugate linear in the
  second variable.
* `Knot.equivariantIndex_boundary_symm`: exchanging the chains conjugates.
* `Knot.equivariantIndex_eq_zero_of_boundary_eq_zero`: on a torsion class it only depends on the
  boundary of the 2-chain.
-/

open CategoryTheory Simplicial Opposite Set Metric AlgebraicTopology LaurentPolynomial
open scoped Manifold Topology

noncomputable section

namespace Knot

variable {E : Type} [TopologicalSpace E] {t : E ≃ₜ E}
  {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {p : E → K.complement}
  (hp : IsInfiniteCyclicCovering p t)

/-- The intersection number with the `k`-th translate. -/
def translateIndex (k : ℤ) (α : singularChain E 1) (c : singularChain E 2) : ℤ :=
  haveI := hp.1.t2Space
  crossingIndex (sphereProjection hp) (isLocallyInjective_sphereProjection hp) α (translate t k c)

/-- Almost all intersection numbers with translates vanish. -/
theorem finite_support_translateIndex (α : singularChain E 1) (c : singularChain E 2) :
    (Function.support fun k => translateIndex hp k α c).Finite := by
  refine (finite_setOf_not_chainsDisjoint_translate hp α c).subset ?_
  intro k hk h
  exact hk (haveI := hp.1.t2Space; crossingIndex_eq_zero_of_disjoint _ _ h)

/-- The equivariant intersection number. -/
def equivariantIndex (α : singularChain E 1) (c : singularChain E 2) : ℤ[T;T⁻¹] :=
  AddMonoidAlgebra.ofCoeff
    (Finsupp.ofSupportFinite _ (finite_support_translateIndex hp α c))

/-- Its coefficients. -/
theorem coeff_equivariantIndex (α : singularChain E 1) (c : singularChain E 2) (k : ℤ) :
    (equivariantIndex hp α c).coeff k = translateIndex hp k α c :=
  rfl

/-- The coefficients of a product with a power of the variable. -/
theorem coeff_T_mul (j k : ℤ) (f : ℤ[T;T⁻¹]) :
    ((T j : ℤ[T;T⁻¹]) * f).coeff k = f.coeff (k - j) := by
  rw [T, AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (k - j) (fun m _ => by omega), one_mul]

variable {α α' : singularChain E 1} {c c' : singularChain E 2}

/-- Additive in the 1-chain. -/
theorem equivariantIndex_add_left (h : IsAdmissible t α c) (h' : IsAdmissible t α' c) :
    equivariantIndex hp (α + α') c = equivariantIndex hp α c + equivariantIndex hp α' c :=
  LaurentPolynomial.ext fun k => by
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_equivariantIndex,
      translateIndex]
    have := hp.1.t2Space
    exact crossingIndex_add_left _ _ (h.disjoint₁ k) (h.disjoint₂ k) (h'.disjoint₁ k)
      (h'.disjoint₂ k)

/-- Additive in the 2-chain. -/
theorem equivariantIndex_add_right (h : IsAdmissible t α c) (h' : IsAdmissible t α c') :
    equivariantIndex hp α (c + c') = equivariantIndex hp α c + equivariantIndex hp α c' :=
  LaurentPolynomial.ext fun k => by
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_equivariantIndex,
      translateIndex, map_add]
    have := hp.1.t2Space
    exact crossingIndex_add_right _ _ (h.disjoint₁ k) (h.disjoint₂ k) (h'.disjoint₁ k)
      (h'.disjoint₂ k)

/-- Integer multiples of the 1-chain. -/
theorem equivariantIndex_zsmul_left (h : IsAdmissible t α c) (r : ℤ) :
    equivariantIndex hp (r • α) c = C r * equivariantIndex hp α c :=
  LaurentPolynomial.ext fun k => by
    rw [← smul_eq_C_mul]
    simp only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_equivariantIndex,
      translateIndex, smul_eq_mul]
    have := hp.1.t2Space
    exact crossingIndex_zsmul_left _ _ (h.disjoint₁ k) (h.disjoint₂ k) r

/-- Integer multiples of the 2-chain. -/
theorem equivariantIndex_zsmul_right (h : IsAdmissible t α c) (r : ℤ) :
    equivariantIndex hp α (r • c) = C r * equivariantIndex hp α c :=
  LaurentPolynomial.ext fun k => by
    rw [← smul_eq_C_mul]
    simp only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_equivariantIndex,
      translateIndex, smul_eq_mul, map_zsmul]
    have := hp.1.t2Space
    exact crossingIndex_zsmul_right _ _ (h.disjoint₁ k) (h.disjoint₂ k) r

/-- A translate of the 1-chain. -/
theorem equivariantIndex_translate_left (h : IsAdmissible t α c) (j : ℤ) :
    equivariantIndex hp (translate t j α) c = T j * equivariantIndex hp α c :=
  LaurentPolynomial.ext fun k => by
    rw [coeff_T_mul, coeff_equivariantIndex, coeff_equivariantIndex, translateIndex,
      translateIndex, show k = j + (k - j) by ring, ← translate_translate, add_sub_cancel_left]
    have := hp.1.t2Space
    exact crossingIndex_push _ _ _ _ ((t ^ j : E ≃ₜ E) : C(E, E)) (t ^ j).injective
      (sphereProjection_comp_zpow hp j) (h.disjoint₁ _) (h.disjoint₂ _)

/-- A translate of the 2-chain. -/
theorem equivariantIndex_translate_right (j : ℤ) :
    equivariantIndex hp α (translate t j c) = T (-j) * equivariantIndex hp α c :=
  LaurentPolynomial.ext fun k => by
    rw [coeff_T_mul, coeff_equivariantIndex, coeff_equivariantIndex, translateIndex,
      translateIndex, translate_translate, sub_neg_eq_add]

/-- The empty 1-chain. -/
theorem equivariantIndex_zero_left :
    equivariantIndex hp 0 c = 0 :=
  LaurentPolynomial.ext fun k => by
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_equivariantIndex, translateIndex]
    have := hp.1.t2Space
    exact crossingIndex_eq_zero_of_disjoint _ _ ChainsDisjoint.zero_left

/-- Chains that avoid each other. -/
theorem equivariantIndex_eq_zero_of_avoids (h : Avoids t α c) : equivariantIndex hp α c = 0 :=
  LaurentPolynomial.ext fun k => by
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_equivariantIndex, translateIndex]
    have := hp.1.t2Space
    exact crossingIndex_eq_zero_of_disjoint _ _ (h k)

/-- Negation of the 2-chain. -/
theorem equivariantIndex_neg_right (h : IsAdmissible t α c) :
    equivariantIndex hp α (-c) = -equivariantIndex hp α c := by
  have := equivariantIndex_zsmul_right hp h (-1)
  rwa [neg_smul, one_smul, map_neg, map_one, neg_one_mul] at this

/-- Translation of the 1-chain by a polynomial. -/
theorem equivariantIndex_polynomialTranslate_left (h : IsAdmissible t α c) (f : ℤ[T;T⁻¹]) :
    IsAdmissible t (polynomialTranslate t f α) c ∧
      equivariantIndex hp (polynomialTranslate t f α) c = f * equivariantIndex hp α c := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg =>
    rw [polynomialTranslate_add]
    exact ⟨hf.1.add_left hg.1, by
      rw [equivariantIndex_add_left hp hf.1 hg.1, hf.2, hg.2, add_mul]⟩
  | C_mul_T k r =>
    rw [polynomialTranslate_monomial]
    exact ⟨(h.translate_left k).zsmul_left r, by
      rw [equivariantIndex_zsmul_left hp (h.translate_left k),
        equivariantIndex_translate_left hp h, mul_assoc]⟩

/-- Translation of the 2-chain by a polynomial. -/
theorem equivariantIndex_polynomialTranslate_right (h : IsAdmissible t α c) (f : ℤ[T;T⁻¹]) :
    IsAdmissible t α (polynomialTranslate t f c) ∧
      equivariantIndex hp α (polynomialTranslate t f c) =
        invert f * equivariantIndex hp α c := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg =>
    rw [polynomialTranslate_add]
    exact ⟨hf.1.add_right hg.1, by
      rw [equivariantIndex_add_right hp hf.1 hg.1, hf.2, hg.2, map_add, add_mul]⟩
  | C_mul_T k r =>
    rw [polynomialTranslate_monomial]
    exact ⟨(h.translate_right k).zsmul_right r, by
      rw [equivariantIndex_zsmul_right hp (h.translate_right k),
        equivariantIndex_translate_right, map_mul, invert_C, invert_T, mul_assoc]⟩

/-- **Exchanging the chains conjugates.** -/
theorem equivariantIndex_boundary_symm {γ c : singularChain E 2}
    (h : Avoids t (singularChainBoundary E 2 γ) (singularChainBoundary E 2 c)) :
    equivariantIndex hp (singularChainBoundary E 2 γ) c =
      invert (equivariantIndex hp (singularChainBoundary E 2 c) γ) :=
  LaurentPolynomial.ext fun k => by
    rw [invert_apply, coeff_equivariantIndex, coeff_equivariantIndex, translateIndex,
      translateIndex]
    have := hp.1.t2Space
    have h1 := crossingIndex_boundary_symm (sphereProjection hp)
      (isLocallyInjective_sphereProjection hp) (γ := γ) (c := translate t k c)
      (by rw [singularChainBoundary_translate]; exact h k)
    rw [h1, singularChainBoundary_translate]
    have hd : IsAdmissible t (singularChainBoundary E 2 c) γ :=
      IsAdmissible.of_cycle (Manifold.singularChainBoundary_boundary_eq_zero c) h.symm
    have h2 := crossingIndex_push (sphereProjection hp) (isLocallyInjective_sphereProjection hp)
      (sphereProjection hp) (isLocallyInjective_sphereProjection hp) ((t ^ k : E ≃ₜ E) : C(E, E))
      (t ^ k).injective (sphereProjection_comp_zpow hp k)
      (hd.disjoint₁ (-k)) (hd.disjoint₂ (-k))
    refine Eq.trans ?_ h2
    rw [show singularChainPush 2 ((t ^ k : E ≃ₜ E) : C(E, E)) (translate t (-k) γ) = γ from
      (translate_translate k (-k) γ).trans (by rw [add_neg_cancel, translate_zero])]
    rfl

/-- The boundary of the zero chain is zero, so a 2-cycle has equivariant intersection number zero
with every cycle that has a multiple which bounds. -/
theorem equivariantIndex_eq_zero_of_boundary_eq_zero {δ : ℤ[T;T⁻¹]} (hδ : δ ≠ 0)
    {γ z : singularChain E 2} (hα : singularChainBoundary E 1 α = 0)
    (hγ : singularChainBoundary E 2 γ = polynomialTranslate t δ α)
    (hz : singularChainBoundary E 2 z = 0) : equivariantIndex hp α z = 0 := by
  have hadm : IsAdmissible t α z :=
    IsAdmissible.of_cycle hα (by rw [hz]; exact Avoids.zero_left.symm)
  have h := (equivariantIndex_polynomialTranslate_left hp hadm δ).2
  rw [← hγ, equivariantIndex_boundary_symm hp (by rw [hz]; exact Avoids.zero_left.symm), hz,
    equivariantIndex_zero_left, map_zero] at h
  exact (mul_eq_zero.1 h.symm).resolve_left hδ

end Knot
