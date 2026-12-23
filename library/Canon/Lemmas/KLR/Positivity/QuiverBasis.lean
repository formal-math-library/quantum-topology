/-
The basis theorem for the Khovanov–Lauda–Rouquier algebras of quivers.
-/
import Canon.Lemmas.KLR.BasisGraded
import Canon.Lemmas.KLR.PermWord
import Canon.Lemmas.KLR.Positivity.FactorRep
import Canon.Lemmas.KLR.SymmetricBasis

/-!
# The basis theorem for quivers

The representation from the factors of the matrix of a quiver has the shape required by
`KLRAlgebra.basisOfPolyRep`, so over a domain the products `τ_v x^e 1_i` are a basis of `R(ν)`.

* `KLRAlgebra.quiverRep`: the representation.
* `KLRAlgebra.quiverBasis`: the basis.
* `KLRAlgebra.quiverRep_injective`: the representation is faithful.
* `KLRAlgebra.finrank_idemGraded_quiver`: the dimensions of the components.
-/

universe u v w

open MvPolynomial

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (Γ : Quiver.{w} I) {ν : Multiset I}

/-- The polynomial representation of the algebras of a quiver. -/
noncomputable def quiverRep :
    KLRAlgebra (orientedDatum (k := k) Γ) ν →ₐ[k]
      Module.End k (Seq ν → MvPolynomial (Fin (Multiset.card ν)) k) :=
  factorRep (isFactorisation_orientedDatum Γ)

/-- The idempotent `1_i` fixes the summand of `i`. -/
theorem quiverRep_idem_apply_same (i : Seq ν)
    (F : Seq ν → MvPolynomial (Fin (Multiset.card ν)) k) :
    quiverRep Γ (idem (orientedDatum Γ) i) F i = F i := by
  classical
  rw [quiverRep, factorRep_idem_apply, Pi.single_eq_same]

/-- The idempotent `1_i` kills the other summands. -/
theorem quiverRep_idem_apply_of_ne (i : Seq ν)
    (F : Seq ν → MvPolynomial (Fin (Multiset.card ν)) k) (j : Seq ν) (h : j ≠ i) :
    quiverRep Γ (idem (orientedDatum Γ) i) F j = 0 := by
  classical
  rw [quiverRep, factorRep_idem_apply, Pi.single_eq_of_ne h]

/-- The dots of a strand multiply every summand by its variable. -/
theorem quiverRep_dotSum_apply (b : Fin (Multiset.card ν))
    (F : Seq ν → MvPolynomial (Fin (Multiset.card ν)) k) (j : Seq ν) :
    quiverRep Γ (dotSum (orientedDatum Γ) b) F j = X b * F j :=
  factorRep_dotSum_apply _ b F j

variable [IsDomain k]

/-- The shape of the crossings in the representation. -/
theorem exists_quiverRep_cross_apply (a : Fin (Multiset.card ν - 1)) (i : Seq ν) :
    ∃ α β : MvPolynomial (Fin (Multiset.card ν)) k, α ≠ 0 ∧ (i.swap a ≠ i → β = 0) ∧ ∀ F,
      (X (lo a) - X (hi a)) * quiverRep Γ (cross (orientedDatum Γ) a i) F (i.swap a) =
        α * rename (Equiv.swap (lo a) (hi a)) (F i) + β * F i :=
  exists_factorRep_cross_apply _
    (fun _ _ _ => pow_ne_zero _ (sub_ne_zero.2 fun h => absurd (X_injective h) (by decide))) a i

/-- **The basis theorem** for a quiver: the products `τ_v x^e 1_i` are a basis of `R(ν)`. -/
noncomputable def quiverBasis :
    Module.Basis (Equiv.Perm (Fin (Multiset.card ν)) × (Fin (Multiset.card ν) →₀ ℕ) × Seq ν) k
      (KLRAlgebra (orientedDatum (k := k) Γ) ν) :=
  basisOfPolyRep (orientedDatum Γ) (quiverRep Γ) (quiverRep_idem_apply_same Γ)
    (quiverRep_idem_apply_of_ne Γ) (quiverRep_dotSum_apply Γ) (exists_quiverRep_cross_apply Γ)

/-- The basis along the chosen reduced words. -/
theorem quiverBasis_apply
    (p : Equiv.Perm (Fin (Multiset.card ν)) × (Fin (Multiset.card ν) →₀ ℕ) × Seq ν) :
    quiverBasis (k := k) Γ p =
      tauWord (orientedDatum Γ) (permWord p.1) * dotMonomial (orientedDatum Γ) p.2.1 *
        idem (orientedDatum Γ) p.2.2 :=
  basisOfPolyRep_apply _ _ _ _ _ _ p

/-- The representation from the factors is faithful. -/
theorem quiverRep_injective : Function.Injective (quiverRep (k := k) Γ (ν := ν)) := by
  have h := linearIndependent_map_tauWord_mul_dotMonomial_mul_idem (orientedDatum Γ)
    (quiverRep (k := k) Γ (ν := ν)) (quiverRep_idem_apply_same Γ) (quiverRep_idem_apply_of_ne Γ)
    (quiverRep_dotSum_apply Γ) (exists_quiverRep_cross_apply Γ) permWord
    (fun v => lt_of_mem_of_invCount_wordPerm_eq (by rw [wordPerm_permWord, length_permWord]))
    (fun v => by rw [wordPerm_permWord, length_permWord])
    (fun v w e => by simpa only [wordPerm_permWord] using e)
  refine LinearMap.injective_of_linearIndependent (f := (quiverRep (k := k) Γ (ν := ν)).toLinearMap)
    (quiverBasis Γ).span_eq ?_
  simpa [Function.comp_def, quiverBasis_apply] using h

/-- The dimension of `1_j R(ν)_N 1_i` counts the basis elements of that degree. -/
theorem finrank_idemGraded_quiver (c : I → I → ℤ)
    [Fact (IsHomogeneous c (orientedDatum (k := k) Γ))]
    (j i : Seq ν) (N : ℤ) :
    Module.finrank k (idemGraded (orientedDatum (k := k) Γ) c j i N) =
      Nat.card {q : Equiv.Perm (Fin (Multiset.card ν)) × (Fin (Multiset.card ν) →₀ ℕ) //
        i.comp q.1⁻¹ = j ∧ basisDegree c i q.1 q.2 = N} :=
  finrank_idemGraded _ c wordPerm_permWord length_permWord (quiverBasis Γ) (quiverBasis_apply Γ)
    j i N

end KLRAlgebra
