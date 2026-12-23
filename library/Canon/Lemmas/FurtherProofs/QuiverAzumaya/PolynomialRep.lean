import Canon.Lemmas.FurtherProofs.QuiverAzumaya.VertexDatum
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Polynomials in a generic matrix as a representation of `∏ GL_(d v)`

The product of the groups `GL_(d v)` acts on the rows of a generic matrix whose rows and columns are
the coordinates of all vertices.  Here the polynomials in its entries are made into a weighted
representation, twisted by powers of the determinants.

## Main definitions and results

* `FurtherProofs.QuiverAzumaya.rowDerivation`: the derivation that replaces a row by another one.
* `FurtherProofs.QuiverAzumaya.polynomialRep`: the representation.
-/

noncomputable section

open MvPolynomial FurtherNotions.QuantumGroup.ReductiveDatum
open RootPairing.Base (WeightRep)

namespace FurtherProofs.QuiverAzumaya

variable {V : Type*} {d : V → ℕ} [DecidableEq V]

/-- The weight of an entry of a generic matrix is the unit vector of its row. -/
abbrev rowWeight (x : (Σ v, Fin (d v)) × (Σ v, Fin (d v))) : (Σ v, Fin (d v)) → ℤ :=
  Pi.single x.1 (1 : ℤ)

/-- The derivation of the polynomials in a generic matrix that replaces the row `s` by the row
`t`. -/
def rowDerivation (s t : Σ v, Fin (d v)) :
    Derivation ℂ (MvPolynomial ((Σ v, Fin (d v)) × (Σ v, Fin (d v))) ℂ)
      (MvPolynomial ((Σ v, Fin (d v)) × (Σ v, Fin (d v))) ℂ) :=
  MvPolynomial.mkDerivation ℂ fun x => if x.1 = s then X (t, x.2) else 0

theorem rowDerivation_X (s t : Σ v, Fin (d v)) (x : (Σ v, Fin (d v)) × (Σ v, Fin (d v))) :
    rowDerivation s t (X x) = if x.1 = s then X (t, x.2) else 0 :=
  mkDerivation_X _ _ _

/-- The commutator of two replacements. -/
theorem rowDerivation_comm (s t s' t' : Σ v, Fin (d v)) (ψ) :
    rowDerivation s t (rowDerivation s' t' ψ) - rowDerivation s' t' (rowDerivation s t ψ) =
      (if t' = s then rowDerivation s' t ψ else 0) -
        if t = s' then rowDerivation s t' ψ else 0 := by
  have h : ⁅rowDerivation s t, rowDerivation s' t'⁆ =
      (if t' = s then rowDerivation s' t else 0) - if t = s' then rowDerivation s t' else 0 :=
    derivation_ext fun x => by
      rw [Derivation.commutator_apply, rowDerivation_X, rowDerivation_X]
      split_ifs <;> simp_all [rowDerivation_X]
  have h' := congrArg (fun D => D ψ) h
  simp only [Derivation.commutator_apply] at h'
  rw [h', Derivation.sub_apply]
  split_ifs <;> rfl

variable [Fintype V]

/-- A replacement of rows by partial derivatives. -/
theorem rowDerivation_apply (s t : Σ v, Fin (d v)) (ψ) :
    rowDerivation s t ψ = ∑ c, X (t, c) * pderiv (s, c) ψ := by
  have hs (φ : MvPolynomial ((Σ v, Fin (d v)) × (Σ v, Fin (d v))) ℂ) :
      (∑ c, (X (t, c) : MvPolynomial _ ℂ) • pderiv (s, c)) φ = ∑ c, X (t, c) * pderiv (s, c) φ := by
    rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    rfl
  have h : rowDerivation s t = ∑ c, (X (t, c) : MvPolynomial _ ℂ) • pderiv (s, c) :=
    derivation_ext fun x => by
      rw [hs, rowDerivation_X]
      simp only [pderiv_X, Pi.single_apply, Prod.ext_iff, mul_ite, mul_one, mul_zero]
      split_ifs with h <;> simp [h]
  rw [h, hs]

/-- Replacing rows changes the weight. -/
theorem isWeightedHomogeneous_rowDerivation (s t : Σ v, Fin (d v)) {ψ} {κ : (Σ v, Fin (d v)) → ℤ}
    (h : IsWeightedHomogeneous rowWeight ψ κ) :
    IsWeightedHomogeneous rowWeight (rowDerivation s t ψ)
      (κ + (Pi.single t 1 - Pi.single s 1)) := by
  rw [rowDerivation_apply]
  refine IsWeightedHomogeneous.sum _ _ _ fun c _ => ?_
  have h' : IsWeightedHomogeneous rowWeight (pderiv (s, c) ψ) (κ - Pi.single s 1) :=
    h.pderiv (sub_add_cancel _ _)
  convert (isWeightedHomogeneous_X ℂ rowWeight (t, c)).mul h' using 1
  simp only [rowWeight]
  abel

/-- The weight of a monomial counts the entries of each row. -/
theorem eq_sum_of_weight {m : (Σ v, Fin (d v)) × (Σ v, Fin (d v)) →₀ ℕ} {κ : (Σ v, Fin (d v)) → ℤ}
    (hm : Finsupp.weight rowWeight m = κ) (s : Σ v, Fin (d v)) : κ s = ∑ c, (m (s, c) : ℤ) := by
  rw [← hm, Finsupp.weight_apply,
    Finsupp.sum_fintype m (fun x c => c • rowWeight x) fun _ => zero_smul ℕ _,
    Finset.sum_apply, Fintype.sum_prod_type]
  simp [Pi.single_apply]

/-- A row replaced by itself. -/
theorem rowDerivation_self (s : Σ v, Fin (d v)) {ψ} {κ : (Σ v, Fin (d v)) → ℤ}
    (h : IsWeightedHomogeneous rowWeight ψ κ) : rowDerivation s s ψ = (κ s : ℂ) • ψ := by
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add φ ψ _ _ hφ hψ => rw [map_add, hφ, hψ, smul_add]
  | monomial m r hm =>
    rw [rowDerivation_apply, eq_sum_of_weight hm]
    simp only [X_mul_pderiv_monomial, ← Finset.sum_smul]
    push_cast
    rw [← Nat.cast_sum, Nat.cast_smul_eq_nsmul]

variable (d) in
/-- **The polynomials in a generic matrix**, as a representation of `∏ GL_(d v)` on its rows,
twisted by the powers `-N v` of the determinants. -/
def polynomialRep (N : V → ℕ) :
    WeightRep ℂ (base (vertexDatum d))
      (MvPolynomial ((Σ v, Fin (d v)) × (Σ v, Fin (d v))) ℂ) :=
  have hint : DirectSum.IsInternal (weightedHomogeneousSubmodule ℂ (rowWeight (d := d))) :=
    (weightedDecomposition ℂ rowWeight).isInternal
  weightRep (vertexDatum d)
    (fun μ => weightedHomogeneousSubmodule ℂ rowWeight fun s => μ s + N s.1)
    (fun p => (rowDerivation (highSlot d p) (lowSlot d p)).toLinearMap)
    (fun p => (rowDerivation (lowSlot d p) (highSlot d p)).toLinearMap)
    (hint.submodule_iSupIndep.comp (add_left_injective fun s : Σ v, Fin (d v) => (N s.1 : ℤ)))
    (((add_right_surjective fun s : Σ v, Fin (d v) => (N s.1 : ℤ)).iSup_comp
      (weightedHomogeneousSubmodule ℂ rowWeight)).trans hint.submodule_iSup_eq_top)
    (fun p μ x hx => by
      have h := isWeightedHomogeneous_rowDerivation (highSlot d p) (lowSlot d p) hx
      exact (congrArg (IsWeightedHomogeneous rowWeight _)
        (funext fun s => add_right_comm (μ s) _ _)).mpr h)
    (fun p μ x hx => by
      have h := isWeightedHomogeneous_rowDerivation (lowSlot d p) (highSlot d p) hx
      refine (congrArg (IsWeightedHomogeneous rowWeight _) (funext fun s => ?_)).mpr h
      change μ s - vertexRoot d p s + N s.1 = _
      simp only [vertexRoot, Pi.add_apply, Pi.sub_apply]
      ring)
    (fun p r μ x hx => by
      refine (rowDerivation_comm _ _ _ _ x).trans ?_
      simp only [highSlot_injective.eq_iff, lowSlot_injective.eq_iff]
      by_cases h : p = r
      · subst h
        rw [if_pos rfl, if_pos rfl, if_pos rfl, rowDerivation_self _ hx, rowDerivation_self _ hx,
          ← sub_smul]
        change _ = ((vertexCoroot d p μ : ℤ) : ℂ) • x
        rw [vertexCoroot_apply]
        push_cast
        congr 1
        change (μ (lowSlot d p) : ℂ) + N p.1 - (μ (highSlot d p) + N p.1) = _
        ring
      · rw [if_neg (Ne.symm h), if_neg h, if_neg h, sub_zero])

/-- Its raising operators. -/
theorem polynomialRep_e (N : V → ℕ) (p : Σ v, Fin (d v - 1)) (ψ) :
    (polynomialRep d N).e (simpleEquiv (vertexDatum d) p) ψ =
      rowDerivation (highSlot d p) (lowSlot d p) ψ :=
  congrArg (fun r => rowDerivation (highSlot d r) (lowSlot d r) ψ) (Equiv.symm_apply_apply _ p)

/-- Its lowering operators. -/
theorem polynomialRep_f (N : V → ℕ) (p : Σ v, Fin (d v - 1)) (ψ) :
    (polynomialRep d N).f (simpleEquiv (vertexDatum d) p) ψ =
      rowDerivation (lowSlot d p) (highSlot d p) ψ :=
  congrArg (fun r => rowDerivation (lowSlot d r) (highSlot d r) ψ) (Equiv.symm_apply_apply _ p)

end FurtherProofs.QuiverAzumaya

end
