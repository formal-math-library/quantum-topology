import Canon.Lemmas.FurtherTheorems.TangleCobordism.CodeMatrices
import Canon.Lemmas.FurtherTheorems.TangleCobordism.GradedParts

/-!
# The chains of one degree of a marked tangle diagram

The chains of a marked tangle diagram have a basis over the rational numbers of elements that have
all three degrees, the monomials at the choices.

## Main definitions

* `FurtherTheorems.TangleCobordism.monomialBasis`, `FurtherTheorems.TangleCobordism.monomialDegree`.
-/

noncomputable section

open MatrixFactorization KhovanovRozansky LinkMarking FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism

variable {a b : ℕ} {ε : Fin a ⊕ Fin b → Bool} (D : MarkedCode ε) (n : ℕ)

/-- The monomials at the choices, a basis of the chains over the rational numbers. -/
def monomialBasis : Module.Basis (Σ _ : D.Index n, D.Mark →₀ ℕ) ℚ (D.Chain n) :=
  Finsupp.basis fun _ => MvPolynomial.basisMonomials D.Mark ℚ

/-- The three degrees of a monomial at a choice. -/
def monomialDegree (x : Σ _ : D.Index n, D.Mark →₀ ℕ) : ZMod 2 × ℤ × ℤ :=
  (∑ r, genParity n (D.kind r) (x.1 r), ∑ r, genHeight n (D.kind r) (x.1 r),
    ∑ r, genDeg n (D.kind r) (x.1 r) + 2 * (x.2.degree : ℕ))

variable {D n}

theorem hasTridegree_iff_hasDegreeIn {p : ZMod 2} {i j : ℤ} {v : D.Chain n} :
    D.HasTridegree n p i j v ↔
      HasDegreeIn (monomialBasis D n) (monomialDegree D n) (p, i, j) v := by
  rw [hasTridegree_iff]
  constructor
  · rintro h ⟨γ, u⟩ hu
    obtain ⟨h₁, h₂, h₃⟩ := h γ u (MvPolynomial.mem_support_iff.2 hu)
    exact Prod.ext h₁ (Prod.ext h₂ h₃)
  · intro h γ u hu
    have := h ⟨γ, u⟩ (MvPolynomial.mem_support_iff.1 hu)
    exact ⟨congrArg Prod.fst this, congrArg (fun x => x.2.1) this, congrArg (fun x => x.2.2) this⟩

/-- Maps of chains that agree on chains of one degree are equal. -/
theorem chain_hom_ext {A : Type} [AddCommGroup A] [Module ℚ A] {f g : D.Chain n →ₗ[ℚ] A}
    (h : ∀ p i j v, D.HasTridegree n p i j v → f v = g v) : f = g :=
  (monomialBasis D n).ext fun x =>
    h _ _ _ _ (hasTridegree_iff_hasDegreeIn.2 (hasDegreeIn_basis (a := monomialDegree D n) x))

end FurtherTheorems.TangleCobordism
