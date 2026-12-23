/-
The graded Euler characteristic of the specialised foam complex.
-/
import Canon.LinkPoly.FoamEvaluation.Homology
import Canon.Lemmas.LinkPoly.FoamEvaluation.EulerSpecialAlgebra
import Canon.Lemmas.LinkPoly.FoamEvaluation.ChainDegrees
import Canon.Lemmas.LinkPoly.FoamEvaluation.EulerSpecialChain

/-!
# Euler characteristic of foam link homology

For a diagram whose resolutions have homogeneous bases the chains are free of graded rank given
by MOY evaluations, and when they form a complex its homology at `x₁ = … = x_N = 0` is finite
dimensional with the MOY invariant as graded Euler characteristic.

* `GlFoam.DrawnDiagram.hasChainRank_chainRank`: freeness and rank of the chains.
* `GlFoam.DrawnDiagram.eulerChar_specialHomology`: finiteness and Euler characteristic.
-/

set_option maxSynthPendingDepth 3

open TensorProduct

namespace GlFoam

namespace DrawnDiagram

variable (D : DrawnDiagram) (N : ℕ)

/-- The chains are free with graded rank the shifted MOY evaluations of the resolutions. -/
theorem hasChainRank_chainRank (hD : ∀ r : D.State, HasHomogeneousBasis N (D.resolution r))
    (i : ℤ) : D.HasChainRank N ℚ i (D.chainRank N i) :=
  let ⟨n, b, deg, hb, _, hrank⟩ := D.exists_chain_homogeneousBasis N hD i
  ⟨n, b, deg, D.mem_chainPart_iff_repr N ℚ b deg hb, hrank⟩

set_option synthInstance.maxHeartbeats 100000 in
/-- The dimension of the specialised chains in one bidegree. -/
theorem finrank_specialPart (hD : ∀ r : D.State, HasHomogeneousBasis N (D.resolution r)) (i : ℤ) :
    ∃ (n : ℕ) (deg : Fin n → ℤ), D.chainRank N i = ∑ a, LaurentPolynomial.T (deg a) ∧
      ∀ j, FiniteDimensional ℚ (D.specialPart N ℚ ℚ i j) ∧
        Module.finrank ℚ (D.specialPart N ℚ ℚ i j) =
          (Finset.univ.filter fun a => deg a = j).card := by
  obtain ⟨n, b, deg, hb, hrepr, hrank⟩ := D.exists_chain_homogeneousBasis N hD i
  refine ⟨n, deg, hrank, fun j => ?_⟩
  have : FiniteDimensional ℚ (D.ReducedChain N ℚ i) :=
    finiteDimensional_quotient_smul_top b (evalZero N ℚ)
  have : FiniteDimensional ℚ (D.SpecialChain N ℚ ℚ i) := Module.Finite.equiv (TensorProduct.lid ℚ (D.ReducedChain N ℚ i)).symm
  refine ⟨inferInstance, ?_⟩
  rw [specialPart, finrank_baseChange_self]
  exact finrank_map_mkQ_smul_top b (evalZero N ℚ) (D.chainPart N ℚ i j) _
    (fun a ha => (Finset.mem_filter.1 ha).2 ▸ hb a)
    fun x hx a ha => hrepr j x hx a fun h => ha (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)

/-- The differential at zero keeps the degree. -/
theorem map_specialPart_le (h : IsGradedComplex (D.differential N ℚ) (D.chainPart N ℚ))
    (a b : ℤ)
    (hab : a + 1 = b) (j : ℤ) :
    (D.specialPart N ℚ ℚ a j).map (D.specialDifferential N ℚ ℚ a b) ≤
      D.specialPart N ℚ ℚ b j := by
  subst hab
  rw [specialPart, Submodule.baseChange_eq_span, Submodule.map_span]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
  exact Submodule.tmul_mem_baseChange_of_mem _ ⟨_, h.2.1 a j ⟨x, hx, rfl⟩, rfl⟩

/-- A degree without resolutions has no degrees of generators. -/
theorem eq_zero_of_chainRank {i : ℤ} (hi : i ∉ Finset.univ.image D.stateDegree) {n : ℕ}
    (deg : Fin n → ℤ) (hn : D.chainRank N i = ∑ a, LaurentPolynomial.T (deg a)) : n = 0 := by
  classical
  by_contra h
  rw [D.chainRank_eq_zero N fun r hr => hi (Finset.mem_image.2 ⟨r, Finset.mem_univ _, hr⟩)] at hn
  have h1 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)) hn
  simp [LaurentPolynomial.eval₂_T] at h1
  exact h (by exact_mod_cast h1.symm)

set_option maxHeartbeats 1000000 in
/-- **Euler characteristic.**  At `x₁ = … = x_N = 0` the homology is finite dimensional and its
graded Euler characteristic is the MOY invariant. -/
theorem eulerChar_specialHomology (hD : ∀ r : D.State, HasHomogeneousBasis N (D.resolution r))
    (h : IsGradedComplex (D.differential N ℚ) (D.chainPart N ℚ)) :
    (∀ i j : ℤ, FiniteDimensional ℚ (D.specialHomology N ℚ ℚ i j)) ∧
    {x : ℤ × ℤ | Nontrivial (D.specialHomology N ℚ ℚ x.1 x.2)}.Finite ∧
    ∑ᶠ x : ℤ × ℤ, LaurentPolynomial.C
        (((x.1.negOnePow : ℤˣ) : ℤ) * (Module.finrank ℚ (D.specialHomology N ℚ ℚ x.1 x.2) : ℤ)) *
      LaurentPolynomial.T x.2 = D.colouredMOYInvariant N := by
  classical
  choose n deg hrank hpart using D.finrank_specialPart N hD
  have := fun i j => (hpart i j).1
  obtain ⟨h1, h2, h3⟩ := gradedEulerChar_partQuotient (K := ℚ)
    (V := fun i => D.SpecialChain N ℚ ℚ i)
    (fun a b => D.specialDifferential N ℚ ℚ a b) (D.specialPart N ℚ ℚ) deg
    (Finset.univ.image D.stateDegree)
    (fun i hi => D.eq_zero_of_chainRank N hi (deg i) (hrank i)) (fun i j => (hpart i j).2)
    (by rintro a _ _ rfl rfl; exact D.specialDifferential_comp N ℚ ℚ h a)
    (fun j a b hab => D.map_specialPart_le N h a b hab j)
  refine ⟨h1, h2, h3.trans ?_⟩
  rw [← D.finsum_chainRank, finsum_eq_sum_of_support_subset
    (s := Finset.univ.image D.stateDegree) _ fun i hi => ?_]
  · simp only [hrank]
  · by_contra hI
    refine hi ?_
    show LaurentPolynomial.C _ * D.chainRank N i = 0
    rw [D.chainRank_eq_zero N fun r hr => hI (by simp [← hr]), mul_zero]

end DrawnDiagram

end GlFoam
