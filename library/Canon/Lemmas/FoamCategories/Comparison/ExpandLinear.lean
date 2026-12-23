/-
The factorization of a web over the ring of the points.
-/
import Canon.FoamCategories.ColouredHomology
import Canon.Lemmas.FoamCategories.ColouredKR.RowWeights
import Canon.Lemmas.FoamCategories.Comparison.GradedFree

/-!
# The factorization of a web over the ring of the points

The elements `xᵘ e_S` span the factorization over the ring of the boundary, and the expansion
carries boundary linear maps and homogeneous elements to those over the ring of the points.

* `FoamCat.ColouredKR.exists_monomial_split`: a monomial is a boundary one times an inner one.
* `FoamCat.ColouredKR.linearCombination_expand`: boundary linear maps in expanded form.
* `FoamCat.ColouredKR.expand_mem_gradedPiece`: expansions of homogeneous elements.
-/

namespace FoamCat.ColouredKR

open MvPolynomial

variable {k : Type} [CommRing k] {B P : Type} {col : B → ℕ} {colP : P → ℕ}
  {W W' : MarkedWeb B col} {φ : B → P} {hφ : ∀ b, colP (φ b) = col b}

/-- A monomial is a monomial in the boundary variables times one in the inner variables. -/
theorem exists_monomial_split (ν : W.Var →₀ ℕ) :
    ∃ (νb : W.BoundaryVar →₀ ℕ) (νi : W.InnerVar →₀ ℕ),
      (∀ c : k, monomial ν c = W.boundaryInclusion k (monomial νb c) * W.innerMonomial k νi) ∧
      Finsupp.weight MarkedWeb.varDegree ν =
        Finsupp.weight MarkedWeb.varDegree νb + Finsupp.weight MarkedWeb.varDegree νi := by
  induction ν using Finsupp.induction with
  | zero => exact ⟨0, 0, fun c => by simp [MarkedWeb.innerMonomial], by simp⟩
  | single_add v e ν _ _ ih =>
    obtain ⟨νb, νi, h, hw⟩ := ih
    rcases v with ⟨b | s, i⟩
    · refine ⟨Finsupp.single ⟨b, i⟩ e + νb, νi, fun c => ?_, ?_⟩
      · rw [monomial_single_add, h, monomial_single_add, map_mul, map_pow, mul_assoc]
        simp [MarkedWeb.boundaryInclusion]
      · rw [map_add, map_add, hw, add_assoc, Finsupp.weight_single, Finsupp.weight_single]
        rfl
    · refine ⟨νb, Finsupp.single ⟨s, i⟩ e + νi, fun c => ?_, ?_⟩
      · rw [monomial_single_add, h, MarkedWeb.innerMonomial, MarkedWeb.innerMonomial,
          monomial_single_add, map_mul, map_pow, rename_X, mul_left_comm]
      · rw [map_add, map_add, hw, add_left_comm, Finsupp.weight_single, Finsupp.weight_single]
        rfl

/-- The coefficients of a boundary element times an inner monomial. -/
theorem innerCoeff_mul_innerMonomial (q : MvPolynomial W.BoundaryVar k) (μ : W.InnerVar →₀ ℕ) :
    W.innerCoeff k (W.boundaryInclusion k q * W.innerMonomial k μ) = Finsupp.single μ q := by
  have h₁ : (sumAlgEquiv k W.InnerVar W.BoundaryVar).toAlgHom.comp
      (rename (R := k) Sum.inr) = IsScalarTower.toAlgHom k (MvPolynomial W.BoundaryVar k)
        (MvPolynomial W.InnerVar (MvPolynomial W.BoundaryVar k)) :=
    MvPolynomial.algHom_ext fun v => by simp
  have h₂ : (sumAlgEquiv k W.InnerVar W.BoundaryVar).toAlgHom.comp (rename Sum.inl) =
      mapAlgHom (Algebra.ofId k (MvPolynomial W.BoundaryVar k)) :=
    MvPolynomial.algHom_ext fun v => by simp
  have e₁ : sumAlgEquiv k W.InnerVar W.BoundaryVar
      (rename W.varSplit (W.boundaryInclusion k q)) = C q := by
    rw [MarkedWeb.boundaryInclusion, rename_rename,
      show W.varSplit ∘ (fun v => ⟨Sum.inl v.1, v.2⟩) = Sum.inr from rfl]
    exact AlgHom.congr_fun h₁ q
  have e₂ : sumAlgEquiv k W.InnerVar W.BoundaryVar
      (rename W.varSplit (W.innerMonomial k μ)) = monomial μ 1 := by
    rw [MarkedWeb.innerMonomial, rename_rename,
      show W.varSplit ∘ (fun v : W.InnerVar => (⟨Sum.inr v.1, v.2⟩ : W.Var)) = Sum.inl from rfl]
    refine (AlgHom.congr_fun h₂ _).trans ?_
    simp [MvPolynomial.map_monomial]
  rw [MarkedWeb.innerCoeff, map_mul, map_mul, e₁, e₂, C_mul_monomial, mul_one]
  rfl

/-- Expansion is additive. -/
theorem expand_add (x y : W.Space k) :
    expand W φ hφ (x + y) = expand W φ hφ x + expand W φ hφ y := by
  classical
  have h0 : ∀ S : Finset (Fin W.numRows), ((W.innerCoeff k (0 : MvPolynomial W.Var k)).mapRange
      (boundaryAt k φ hφ) (map_zero _)).mapDomain (Prod.mk S) = 0 := fun S => by
    simp [MarkedWeb.innerCoeff]
  refine Finsupp.sum_add_index' h0 fun S p q => ?_
  rw [show W.innerCoeff k (p + q) = W.innerCoeff k p + W.innerCoeff k q by
      simp only [MarkedWeb.innerCoeff, map_add, AddMonoidAlgebra.coeff_add],
    Finsupp.mapRange_add (map_add _), Finsupp.mapDomain_add]

/-- The expansion of a boundary element times a basis element. -/
theorem expand_smul_basisElement (q : MvPolynomial W.BoundaryVar k)
    (g : Finset (Fin W.numRows) × (W.InnerVar →₀ ℕ)) :
    expand W φ hφ (W.boundaryInclusion k q • basisElement k W g) =
      Finsupp.single g (boundaryAt k φ hφ q) := by
  rw [basisElement, Finsupp.smul_single, smul_eq_mul, expand,
    Finsupp.sum_single_index (by simp [MarkedWeb.innerCoeff]), innerCoeff_mul_innerMonomial,
    Finsupp.mapRange_single, Finsupp.mapDomain_single]

/-- The expansion of a basis element is itself. -/
theorem expand_basisElement' (g : Finset (Fin W.numRows) × (W.InnerVar →₀ ℕ)) :
    expand W φ hφ (basisElement k W g) = Finsupp.single g 1 := by
  simpa using expand_smul_basisElement (φ := φ) (hφ := hφ) (1 : MvPolynomial W.BoundaryVar k) g

/-- A property of sums that holds for boundary monomials times basis elements holds for all. -/
theorem boundary_induction {Q : W.Space k → Prop} (zero : Q 0)
    (add : ∀ x y, Q x → Q y → Q (x + y))
    (basis : ∀ νb c g, Q (W.boundaryInclusion k (monomial νb c) • basisElement k W g))
    (x : W.Space k) : Q x := by
  induction x using Finsupp.induction_linear with
  | zero => exact zero
  | add x y hx hy => exact add x y hx hy
  | single S p =>
    induction p using MvPolynomial.induction_on' with
    | monomial ν c =>
      obtain ⟨νb, νi, h, -⟩ := exists_monomial_split (k := k) ν
      rw [h, ← smul_eq_mul, ← Finsupp.smul_single]
      exact basis νb c (S, νi)
    | add p q hp hq => rw [Finsupp.single_add]; exact add _ _ hp hq

/-- **A boundary linear map in expanded form.** -/
theorem linearCombination_expand {L : W.Space k →ₗ[k] W'.Space k}
    (hL : MarkedWeb.IsBoundaryLinear L) (x : W.Space k) :
    Finsupp.linearCombination (MvPolynomial (Σ p, Fin (colP p)) k)
        (fun g => expand W' φ hφ (L (basisElement k W g))) (expand W φ hφ x) =
      expand W' φ hφ (L x) := by
  induction x using boundary_induction with
  | zero => simp [expand]
  | add x y hx hy => rw [expand_add, map_add, map_add, expand_add, hx, hy]
  | basis νb c g =>
    rw [expand_smul_basisElement, Finsupp.linearCombination_single, hL]
    induction (L (basisElement k W g)) using boundary_induction with
    | zero => simp [expand]
    | add x y hx hy => rw [expand_add, smul_add, hx, hy, smul_add, expand_add]
    | basis νb' c' g' =>
      rw [smul_smul, ← map_mul, expand_smul_basisElement, expand_smul_basisElement,
        Finsupp.smul_single, smul_eq_mul, map_mul]

/-- **Expansions of homogeneous elements are homogeneous.** -/
theorem expand_mem_gradedPiece {N : ℕ} {ε : ZMod 2} {j : ℤ} {x : W.Space k}
    (hx : x ∈ W.piece k N ε j) :
    expand W φ hφ x ∈ gradedPiece MarkedWeb.varDegree
      (fun g : Finset (Fin W.numRows) × (W.InnerVar →₀ ℕ) => (g.1.card : ZMod 2))
      (basisDegree W N) ε j := by
  classical
  refine MarkedWeb.piece_induction (P := fun y => expand W φ hφ y ∈ _) ?_
    (fun y z hy hz => ?_) (fun S p hS hp => ?_) hx
  · simp [expand]
  · rw [expand_add]
    exact add_mem hy hz
  · rw [p.as_sum, Finsupp.single_finsetSum]
    induction p.support using Finset.induction with
    | empty => simp [expand]
    | insert ν s hν ih =>
      rw [Finset.sum_insert hν, expand_add]
      refine add_mem ?_ ih
      by_cases hc : p.coeff ν = 0
      · simp [hc, expand]
      · obtain ⟨νb, νi, h, hw⟩ := exists_monomial_split (k := k) ν
        rw [h, ← smul_eq_mul, ← Finsupp.smul_single,
          show Finsupp.single S (W.innerMonomial k νi) = basisElement k W (S, νi) from rfl,
          expand_smul_basisElement]
        intro g
        by_cases hg : (S, νi) = g
        · subst hg
          refine ⟨fun hne => absurd hS hne, ?_⟩
          rw [Finsupp.single_eq_same, boundaryAt]
          intro d hd
          obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ d hd
          obtain rfl : νb = u := by
            by_contra e
            simp [coeff_monomial, e] at hu
          have hv := hp hc
          rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul]),
            show (νb.sum fun v e => e • MarkedWeb.varDegree
                (⟨φ v.1, Fin.cast (hφ v.1).symm v.2⟩ : Σ p, Fin (colP p))) =
              Finsupp.weight MarkedWeb.varDegree νb from rfl, basisDegree]
          linarith
        · rw [Finsupp.single_eq_of_ne' hg]
          exact ⟨fun _ => rfl, isWeightedHomogeneous_zero k _ _⟩

end FoamCat.ColouredKR
