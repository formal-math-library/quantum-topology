/-
Euler classes and changes of the action.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.Normalisation
import Canon.Lemmas.GromovWitten.Orbibundle.Power

/-!
# Euler classes and changes of the action

An orbibundle with a map to another one that turns the action of a number into that of its power
`k`, or of its conjugate, has the Euler class of the other, with the parameter multiplied by `k`, or
by `-1`.

## Main results

* `GromovWitten.Orbibundle.eulerPolynomial_of_pow`.
* `GromovWitten.Orbibundle.eulerPolynomial_of_conj`.
-/

open Set Topology StableMappingClass.Recon StableMappingClass.Moduli Polynomial ComplexConjugate

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

variable {B : Type} [TopologicalSpace B]

/-- The coefficients after a change of the parameter. -/
theorem coeff_stretch (c : ℂ) (f : (ComplexCohomology B)[X]) (j : ℕ) :
    (stretch B c f).coeff j = c ^ j • f.coeff j := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, coeff_add, coeff_add, hf, hg, smul_add]
  | monomial n a =>
    have h : stretch B c (monomial n a) = C a * (C (c • 1) * X) ^ n := eval₂_monomial _ _
    rw [h, (commute_X _).symm.mul_pow, ← C_pow, _root_.smul_pow, one_pow, ← mul_assoc, ← C_mul,
      mul_smul_comm, mul_one, coeff_C_mul_X_pow, coeff_monomial]
    split_ifs with h1 h2 h2
    · rw [h1]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · exact (smul_zero _).symm

/-- A change of the parameter does not raise the degree. -/
theorem natDegree_stretch_le (c : ℂ) (f : (ComplexCohomology B)[X]) :
    (stretch B c f).natDegree ≤ f.natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun j hj => by
    rw [coeff_stretch, coeff_eq_zero_of_natDegree_lt hj, smul_zero]

namespace Orbibundle

variable [CompactSpace B] [Nonempty B] [T2Space B] {D D' m : ℕ} {chart : B → OrbifoldChart D B}
  {w : Fin (m + 1) → ℕ} (S : Orbibundle chart w) {chart' : B → OrbifoldChart D' B}
  {w' : Fin (m + 1) → ℕ} (E : Orbibundle chart' w')

/-- **The Euler class after passing to powers.** -/
theorem eulerPolynomial_of_pow {k : ℕ} (hk : 0 < k) (φ : C(S.Total, E.Total))
    (h : ∀ x, E.proj (φ x) = S.proj x) (hs : ∀ t x, φ (S.scale t x) = E.scale (t ^ k) (φ x))
    (h0 : ∀ x, φ x ∈ range E.zero → x ∈ range S.zero) (hw : ∏ i, w i = k ^ (m + 1) * ∏ i, w' i) :
    S.eulerPolynomial = stretch B k E.eulerPolynomial := by
  refine (eq_eulerPolynomial ((natDegree_stretch_le _ _).trans E.natDegree_eulerPolynomial_le) ?_
    ?_).symm
  · rw [coeff_stretch, E.coeff_eulerPolynomial, smul_smul]
    exact congrArg (· • 1) (by exact_mod_cast hw.symm)
  · exact borelPullback_stretch_of_pow _ _
      (⟨fun x => ⟨φ x.1, fun hx => x.2 (h0 x.1 hx)⟩, by fun_prop⟩ : C(↥S.nonzero, ↥E.nonzero))
      (fun x => h x.1) hk (fun t x => Subtype.ext (hs (t ()) x.1))
      (E.borelPullback_nonzero_eq_zero_iff.2 ⟨1, (one_mul _).symm⟩)

/-- **The Euler class after conjugation.** -/
theorem eulerPolynomial_of_conj (φ : C(S.Total, E.Total)) (h : ∀ x, E.proj (φ x) = S.proj x)
    (hs : ∀ t x, φ (S.scale t x) = E.scale (conj t) (φ x))
    (h0 : ∀ x, φ x ∈ range E.zero → x ∈ range S.zero) (hw : ∏ i, w i = ∏ i, w' i) :
    S.eulerPolynomial = C ((-1) ^ (m + 1)) * stretch B (-1) E.eulerPolynomial := by
  refine (eq_eulerPolynomial ((natDegree_C_mul_le _ _).trans ((natDegree_stretch_le _ _).trans
    E.natDegree_eulerPolynomial_le)) ?_ ?_).symm
  · rw [coeff_C_mul, coeff_stretch, E.coeff_eulerPolynomial,
      show ∏ i, (w i : ℂ) = ∏ i, (w' i : ℂ) by exact_mod_cast hw]
    rcases Nat.even_or_odd (m + 1) with h | h <;> simp [h.neg_one_pow]
  · rw [map_mul, borelPullback_stretch_of_conj _ _
      (⟨fun x => ⟨φ x.1, fun hx => x.2 (h0 x.1 hx)⟩, by fun_prop⟩ : C(↥S.nonzero, ↥E.nonzero))
      (fun x => h x.1) (fun t x => Subtype.ext (hs (t ()) x.1))
      (E.borelPullback_nonzero_eq_zero_iff.2 ⟨1, (one_mul _).symm⟩), mul_zero]

end Orbibundle

end GromovWitten
