import Canon.Lemmas.Links2.Proofs.QuantumTorus.BasedFraction
import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.MutationAut
import Canon.Published2.QuantumTorus.Mutation

/-!
# Mutation automorphisms of the quantum torus of an integer matrix

For a skew matrix `L` and a vector `v ≠ 0` the proofs use the endomorphism
`Canon.BasedQuantumTorus.mutationAlgHom` of the skew field of fractions of the quantum torus of `L`,
which multiplies every monomial by a product of binomials in `M ^ v` or their inverses. It is the
inverse of the official conjugation `Published2.QuantumTorus.dilogConjugation` by the quantum
dilogarithm of the generator of `v`.

## Main statements

* `Published2.Links.QuantumTorus.mutationAlgHom_basedFractionEquiv`
-/

noncomputable section

namespace Published2.Links.QuantumTorus

open Skein Skein.QuantumTorus
open Canon.BasedQuantumTorus (FractionRing toFractionRing toFractionRing_ne_zero monomial
  mutationAlgHom mutationFactor mutationFactor_ne_zero mutationProd)

variable {R : Type*} [CommRing R] [IsDomain R] {ι : Type*} [Fintype ι] {u : Rˣ} {L : Matrix ι ι ℤ}

omit [IsDomain R] in
/-- The form of a skew matrix is skew-symmetric. -/
theorem matrixForm_skew (hL : L.transpose = -L) (a b : ι → ℤ) :
    matrixForm L a b = -matrixForm L b a :=
  Canon.BasedQuantumTorus.dotProduct_mulVec_eq_neg b hL a

/-- The binomials of the proofs are the factors of the quantum dilogarithm for the inverse
parameter. -/
theorem mutationFactor_eq_dilogFactor (v : ι → ℤ) (n : ℤ) :
    toFractionRing u L (mutationFactor u L v n) =
      dilogFactor u⁻¹ (toFractionRing u L (monomial u L v)) n := by
  rw [Canon.BasedQuantumTorus.toFractionRing_mutationFactor, dilogFactor, inv_zpow']

/-- On natural numbers the product of the proofs is the inverse of the product of the first
factors. -/
theorem mutationProd_natCast (v : ι → ℤ) (hv : v ≠ 0) (n : ℕ) :
    mutationProd u L v n = (dilogPoly u⁻¹ (toFractionRing u L (monomial u L v)) n)⁻¹ := by
  induction n with
  | zero => rw [dilogPoly_zero, inv_one]; rfl
  | succ n ih =>
    have hc : Commute (toFractionRing u L (mutationFactor u L v n)) (mutationProd u L v n) := by
      refine Canon.BasedQuantumTorus.commute_mutationProd v hv ?_ _
      rw [Canon.BasedQuantumTorus.toFractionRing_mutationFactor]
      exact (Commute.one_left _).add_left ((Commute.refl _).smul_left _)
    rw [Nat.cast_succ, Canon.BasedQuantumTorus.mutationProd_add_one u L v hv, dilogPoly_succ,
      mul_inv_rev, ← ih, ← mutationFactor_eq_dilogFactor, hc.inv_left₀.eq]

/-- The official conjugation by the quantum dilogarithm of a vector multiplies the generators of
non-negative degree on the left by the product of the first factors for the inverse parameter. -/
theorem dilogConjugation_e (hL : L.transpose = -L) (v a : ι → ℤ) (r : ℕ)
    (hr : matrixForm L v a = r) :
    Published2.QuantumTorus.dilogConjugation (R := R) u (matrixForm_skew hL) v one_pos
        (fun _ => Int.one_dvd _) (toFractionField u (matrixForm L) (e u (matrixForm L) a)) =
      dilogPoly u⁻¹ (toFractionField u (matrixForm L) (e u (matrixForm L) v)) r *
        toFractionField u (matrixForm L) (e u (matrixForm L) a) := by
  have hr' : matrixForm L a v = -(r * (1 : ℕ)) := by
    rw [matrixForm_skew hL, hr, Nat.cast_one, mul_one]
  have h := Exists.choose_spec (Published2.QuantumTorus.existsUnique_dilogConjugation
    (R := R) (v := u) (matrixForm_skew hL) v one_pos fun _ => Int.one_dvd _).exists a r hr'
  have hcomm : toFractionField u (matrixForm L) (e u (matrixForm L) a) *
      toFractionField u (matrixForm L) (e u (matrixForm L) v) =
        (((u ^ (2 * (-(r : ℤ))) : Rˣ) : R) •
          toFractionField u (matrixForm L) (e u (matrixForm L) v)) *
            (toFractionField u (matrixForm L) (e u (matrixForm L) a) :
              FractionField R u (matrixForm L)) := by
    rw [smul_mul_assoc, ← map_mul, ← map_mul, e_mul_e_comm, map_smul, hr', hr, Nat.cast_one,
      mul_one, two_mul, sub_eq_add_neg]
  refine Eq.trans h ?_
  simp only [one_mul]
  rw [← dilogPoly_eq_prod_range, mul_dilogPoly_of_comm_neg hcomm]

/-- The mutation endomorphism of the proofs undoes the official conjugation on the generators of
non-negative degree. -/
theorem mutationAlgHom_dilogConjugation_e (hL : L.transpose = -L) (v : ι → ℤ) (hv : v ≠ 0)
    (a : ι → ℤ) (ha : 0 ≤ matrixForm L v a) :
    mutationAlgHom hL v hv (basedFractionEquiv u L (Published2.QuantumTorus.dilogConjugation
        (R := R) u (matrixForm_skew hL) v one_pos (fun _ => Int.one_dvd _)
          (toFractionField u (matrixForm L) (e u (matrixForm L) a)))) =
      basedFractionEquiv u L (toFractionField u (matrixForm L) (e u (matrixForm L) a)) := by
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le ha
  have hne : dilogPoly u⁻¹ (toFractionRing u L (monomial u L v)) r ≠ 0 :=
    dilogPoly_ne_zero (fun n => by
      rw [← mutationFactor_eq_dilogFactor]
      exact toFractionRing_ne_zero u L (mutationFactor_ne_zero u L v hv n)) r
  have hfix : mutationAlgHom (u := u) hL v hv
      (dilogPoly u⁻¹ (toFractionRing u L (monomial u L v)) r) =
        dilogPoly u⁻¹ (toFractionRing u L (monomial u L v)) r := by
    rw [map_dilogPoly, Canon.BasedQuantumTorus.mutationAlgHom_monomial_of_eq_zero hL v hv
      (Canon.BasedQuantumTorus.dotProduct_mulVec_self hL v)]
  have hpoly : basedFractionEquiv u L (dilogPoly u⁻¹ (toFractionField u (matrixForm L)
      (e u (matrixForm L) v)) r) = dilogPoly u⁻¹ (toFractionRing u L (monomial u L v)) r := by
    rw [← basedFractionEquiv_e]
    exact map_dilogPoly (basedFractionEquiv u L).toAlgHom _ _ _
  rw [dilogConjugation_e hL v a r hr, map_mul, hpoly, basedFractionEquiv_e, map_mul, hfix,
    Canon.BasedQuantumTorus.mutationAlgHom_monomial, ← matrixForm_apply, hr,
    mutationProd_natCast v hv, mul_inv_cancel_left₀ hne]

/-- The mutation endomorphism of the proofs is the inverse of the official conjugation by the
quantum dilogarithm of the same vector, for every skew matrix and every non-zero vector. -/
theorem mutationAlgHom_basedFractionEquiv (hL : L.transpose = -L) (v : ι → ℤ) (hv : v ≠ 0)
    (x : FractionField R u (matrixForm L)) :
    mutationAlgHom hL v hv (basedFractionEquiv u L x) =
      basedFractionEquiv u L ((Published2.QuantumTorus.dilogConjugation u (matrixForm_skew hL) v
        one_pos fun _ => Int.one_dvd _).symm x) := by
  set D := Published2.QuantumTorus.dilogConjugation (R := R) u (matrixForm_skew hL) v one_pos
    fun _ => Int.one_dvd _ with hD
  have key : ((mutationAlgHom hL v hv).comp (basedFractionEquiv u L).toAlgHom).comp D.toAlgHom =
      (basedFractionEquiv u L).toAlgHom := by
    refine FractionField.algHom_ext_e fun a => ?_
    have hcl := DilogTwist.agree_closure (ι := toFractionField u (matrixForm L))
      (((mutationAlgHom hL v hv).comp (basedFractionEquiv u L).toAlgHom).comp D.toAlgHom)
      (basedFractionEquiv u L).toAlgHom {a | 0 ≤ matrixForm L v a} fun a ha =>
        mutationAlgHom_dilogConjugation_e hL v hv a ha
    rcases le_total 0 (matrixForm L v a) with h | h
    · exact hcl a (AddSubgroup.subset_closure h)
    · refine hcl a ?_
      rw [← neg_neg a]
      refine neg_mem (AddSubgroup.subset_closure ?_)
      rw [Set.mem_ofPred_eq, map_neg]
      omega
  have h := DFunLike.congr_fun key (D.symm x)
  refine Eq.trans ?_ h
  exact congrArg (fun y => mutationAlgHom hL v hv (basedFractionEquiv u L y))
    (D.apply_symm_apply x).symm

end Published2.Links.QuantumTorus
