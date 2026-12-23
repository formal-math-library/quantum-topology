import Canon.Lemmas.KhovanovRozansky.FactorCoordinates

/-!
# The coefficients of the differentials of a marked diagram

The coefficient of a choice of basis elements in the image of a chain under either differential is
the sum over the factors and the basis elements there of an entry of the matrix of the factor
times the coefficient of the choice changed in that factor, with the Koszul sign of the factor.

## Main results

* `KhovanovRozansky.LinkMarking.factorDifferential_apply`,
  `KhovanovRozansky.LinkMarking.edgeDifferential_apply`: the two coefficients.
-/

noncomputable section

open MatrixFactorization

namespace KhovanovRozansky.LinkMarking

variable {X : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X) (n : ℕ)

open Classical in
/-- A sum over the factors before one does not depend on the choice in that one. -/
theorem sum_lt_update {A : Type*} [AddCommMonoid A] (F : ∀ s, FactorGen n (m.kind s) → A)
    (r : m.Position) (γ : m.Index n) (g : FactorGen n (m.kind r)) :
    (∑ s, if m.positionEquiv s < m.positionEquiv r then F s (Function.update γ r g s) else 0) =
      ∑ s, if m.positionEquiv s < m.positionEquiv r then F s (γ s) else 0 := by
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : s = r
  · subst hs; simp
  · rw [Function.update_of_ne hs]

open Classical in
/-- The coefficients of a map that changes one choice at a time by matrices. -/
theorem apply_eq_sum_entries (F : m.Chain n →ₗ[MvPolynomial m.MarkVar ℚ] m.Chain n)
    (M : ∀ r : m.Position, FactorGen n (m.kind r) → FactorGen n (m.kind r) →
      MvPolynomial m.MarkVar ℚ)
    (σ : m.Position → m.Index n → ℤ)
    (hσ : ∀ r γ g, σ r (Function.update γ r g) = σ r γ)
    (hF : ∀ γ, F (Finsupp.single γ 1) =
      ∑ r, σ r γ • ∑ h ∈ genFinset n (m.kind r),
        Finsupp.single (Function.update γ r h) (M r h (γ r)))
    (v : m.Chain n) (γ : m.Index n) :
    F v γ = ∑ r, σ r γ • ∑ h ∈ genFinset n (m.kind r),
      M r (γ r) h * v (Function.update γ r h) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    simp only [map_add, Finsupp.add_apply, hv, hw, mul_add, Finset.sum_add_distrib, smul_add]
  | single δ c =>
    rw [show Finsupp.single δ c = c • Finsupp.single δ (1 : MvPolynomial m.MarkVar ℚ) by simp,
      map_smul, hF, Finsupp.smul_apply, Finsupp.finsetSum_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finsupp.smul_apply, Finsupp.finsetSum_apply]
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_zero, mul_one]
    by_cases he : Function.update γ r (δ r) = δ
    · have hσ' : σ r δ = σ r γ := by rw [← he, hσ]
      have hb : ∀ h, Function.update δ r h = γ ↔ h = γ r := by
        intro h
        refine ⟨fun e => ?_, fun e => ?_⟩
        · rw [← e, Function.update_self]
        · rw [e, ← he, Function.update_idem, Function.update_eq_self]
      have ha : ∀ h, δ = Function.update γ r h ↔ h = δ r := by
        intro h
        refine ⟨fun e => ?_, fun e => ?_⟩
        · rw [e, Function.update_self]
        · rw [e, he]
      simp only [hb, ha, Finset.sum_ite_eq', mem_genFinset, if_true, hσ', mul_smul_comm]
      rw [mul_comm c]
    · have hb : ∀ h, Function.update δ r h ≠ γ := fun h e =>
        he (by rw [← e, Function.update_idem, Function.update_eq_self])
      have ha : ∀ h, δ ≠ Function.update γ r h := fun h e =>
        he (by rw [e, Function.update_self])
      simp [hb, ha]

/-- The coefficient of a choice in the differential of the factorizations of a chain. -/
theorem factorDifferential_apply (v : m.Chain n) (γ : m.Index n) :
    m.factorDifferential n v γ =
      ∑ r, paritySign (∑ s, if m.positionEquiv s < m.positionEquiv r then
          genParity n (m.kind s) (γ s) else 0) •
        ∑ h ∈ genFinset n (m.kind r), m.dEntry n r (γ r) h *
          v (open Classical in Function.update γ r h) := by
  classical
  refine m.apply_eq_sum_entries n _ (m.dEntry n) (fun r γ => paritySign
    (∑ s, if m.positionEquiv s < m.positionEquiv r then genParity n (m.kind s) (γ s) else 0))
    (fun r γ g => congrArg paritySign (m.sum_lt_update n _ r γ g)) (fun γ => ?_) v γ
  exact (m.factorDifferential_single n γ).trans
    (Finset.sum_congr rfl fun r _ => by congr!)

/-- The coefficient of a choice in the differential of the complex applied to a chain. -/
theorem edgeDifferential_apply (v : m.Chain n) (γ : m.Index n) :
    m.edgeDifferential n v γ =
      ∑ r, ((∑ s, if m.positionEquiv s < m.positionEquiv r then
          genHeight n (m.kind s) (γ s) else 0).negOnePow : ℤ) •
        ∑ h ∈ genFinset n (m.kind r), m.eEntry n r (γ r) h *
          v (open Classical in Function.update γ r h) := by
  classical
  refine m.apply_eq_sum_entries n _ (m.eEntry n) (fun r γ => ((∑ s,
    if m.positionEquiv s < m.positionEquiv r then genHeight n (m.kind s) (γ s) else
      0).negOnePow : ℤ))
    (fun r γ g => congrArg (fun a => (Int.negOnePow a : ℤ)) (m.sum_lt_update n _ r γ g))
    (fun γ => ?_) v γ
  exact (m.edgeDifferential_single n γ).trans
    (Finset.sum_congr rfl fun r _ => by congr!)

end KhovanovRozansky.LinkMarking
