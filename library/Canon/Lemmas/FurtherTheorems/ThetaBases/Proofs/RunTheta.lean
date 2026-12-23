/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.ThetaBases.Proofs.ChamberRun
import Canon.Lemmas.FurtherTheorems.ThetaBases.Proofs.ClusterMonomials

/-!
# The theta function of a cluster monomial of a seed reached by mutations

A tropical point whose coordinates in the seed reached by a list of mutations are non-negative at
the exchangeable indices has finitely many broken lines at every point of every chamber, and its
theta function in the positive chamber is the cluster monomial with these exponents.

## Main statements

* `FurtherTheorems.ThetaBases.finite_multiplierBrokenLine_run`;
* `FurtherTheorems.ThetaBases.exists_finsupp_eq_prod_run`.
-/

namespace FurtherTheorems.ThetaBases

open Cluster Matrix Finset FockGoncharov

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {ex : Finset κ} {D : κ → ℕ+} {E : Matrix κ κ ℤ}
  {A : Matrix κ ex ℤ} {k : Type*} [Field k] [CharZero k] {𝔇 : ScatteringDiagram A k}
  {F : Type*} [Field F] [Algebra k F] {P : Set F} {z : κ → F}

/-- **Finitely many broken lines** end at the points of the chambers. -/
theorem finite_multiplierBrokenLine_run (h : 𝔇.IsClusterDiagram D)
    (hA : A = scaledMatrix D (E.transpose.submatrix id Subtype.val))
    (hE : IsScaledFullRank D (E.transpose.submatrix id Subtype.val : Matrix κ ex ℤ))
    (hP : IsPositivePart P) (hz : ∀ i, z i ∈ P) (ks : List ex) {q : κ → ℤ}
    (hq : ∀ i ∈ ex, 0 ≤ tropicalXRun E.transpose (ks.map Subtype.val) q i) {T : κ → F}
    {w : κ → κ → ℤ}
    (hT : IsChamberVectors T z (E.transpose.submatrix id Subtype.val : Matrix κ ex ℤ) w)
    {Q : κ → ℝ} (hQ : Q ∈ chamberCone ex D w) :
    Finite (MultiplierBrokenLine 𝔇 D (dualBasisPoint D q) Q) := by
  subst hA
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨v, hv, hsum⟩ := exists_isChamberVectors_principalARun hP ks hE hz
  rw [← hsum q hq]
  exact finite_multiplierBrokenLine hv hT hE hq h hQ

/-- **The theta function in the positive chamber** is the cluster monomial. -/
theorem exists_finsupp_eq_prod_run (h : 𝔇.IsClusterDiagram D)
    (hA : A = scaledMatrix D (E.transpose.submatrix id Subtype.val))
    (hE : IsScaledFullRank D (E.transpose.submatrix id Subtype.val : Matrix κ ex ℤ))
    (hP : IsPositivePart P) (hz : ∀ i, z i ∈ P) (ks : List ex) {q : κ → ℤ}
    (hq : ∀ i ∈ ex, 0 ≤ tropicalXRun E.transpose (ks.map Subtype.val) q i) :
    ∃ θ : (κ → ℤ) →₀ k,
      (∀ Q, IsGenericOn 0 Q → (∀ i ∈ ex, 0 < Q i) → ∀ b,
        𝔇.multiplierTheta D Q (dualBasisPoint D q) (dualBasisPoint D b) = θ b) ∧
      θ.sum (fun b c => algebraMap k F c * ∏ i, z i ^ b i) =
        ∏ i, principalARun E (ks.map Subtype.val) (Sum.elim z 1) (.inl i) ^
          tropicalXRun E.transpose (ks.map Subtype.val) q i := by
  subst hA
  obtain ⟨v, hv, hsum⟩ := exists_isChamberVectors_principalARun hP ks hE hz
  obtain ⟨θ, hθ, hθsum⟩ := exists_finsupp_eq_prod_of_pos (k := k) hv hE hq h
  rw [hsum q hq] at hθ
  exact ⟨θ, hθ, hθsum⟩

end FurtherTheorems.ThetaBases
