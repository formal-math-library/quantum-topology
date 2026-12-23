/-
The fundamental theorem for the ring of symmetric functions.
-/
import Canon.Lemmas.FurtherTheory.SymmetricFunctionRing.ElementaryComplete
import Canon.Lemmas.FurtherTheory.SymmetricFunctionRing.Projection
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The fundamental theorem of symmetric functions

The symmetric functions are the polynomials, without relations, in the complete functions
`h₁, h₂, …`.  This follows from Mathlib's theorem on the elementary symmetric polynomials in `N`
variables: the complete functions are polynomials in the elementary ones and conversely, and a
symmetric function of degree at most `d` is determined by its value in `d` variables.

## Main results

* `FurtherTheory.SymmetricLimit.bijective_ofComplete`: the fundamental theorem.
-/

noncomputable section

namespace FurtherTheory.SymmetricLimit

open MvPolynomial SymmetricFunctionRing

variable {R : Type*} [CommRing R]

variable (R) in
/-- The generating series of the variables, read as the complete functions `h₀ = 1, h₁, h₂, …`. -/
def completeSeries : PowerSeries (MvPolynomial ℕ R) :=
  PowerSeries.mk fun k => if k = 0 then 1 else X (k - 1)

variable (R) in
/-- The elementary functions as polynomials in the complete functions. -/
def elementary (k : ℕ) : MvPolynomial ℕ R :=
  (-1) ^ k * PowerSeries.coeff k (PowerSeries.invOfUnit (completeSeries R) 1)

/-- The series of the signed elementary functions is inverse to that of the complete ones. -/
theorem mk_elementary_mul_completeSeries :
    PowerSeries.mk (fun k => (-1) ^ k * elementary R k) * completeSeries R = 1 := by
  have h : PowerSeries.mk (fun k => (-1) ^ k * elementary R k) =
      PowerSeries.invOfUnit (completeSeries R) 1 := by
    ext1 k
    rw [PowerSeries.coeff_mk, elementary, ← mul_assoc, ← mul_pow]
    simp
  rw [h, mul_comm, PowerSeries.mul_invOfUnit]
  simp [completeSeries, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- The value of the elementary function in `N` variables. -/
theorem proj_ofComplete_elementary (N k : ℕ) :
    proj N (ofComplete R (elementary R k)) = esymm (Fin N) R k := by
  set φ : MvPolynomial ℕ R →+* MvPolynomial (Fin N) R :=
    ((proj N).comp (ofComplete R)).toRingHom
  have hφ : PowerSeries.map φ (completeSeries R) = PowerSeries.mk (hsymm (Fin N) R) := by
    ext1 k
    rw [PowerSeries.coeff_map, completeSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    split_ifs with hk
    · rw [map_one, hk, hsymm_zero]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      exact (congrArg (proj N) (aeval_X _ k)).trans (proj_complete R N (k + 1))
  have h := congrArg (PowerSeries.map φ) (mk_elementary_mul_completeSeries (R := R))
  rw [map_mul, map_one, hφ] at h
  have h' := congrArg (PowerSeries.coeff k) (left_inv_eq_right_inv h
    ((mul_comm _ _).trans mk_esymm_mul_mk_hsymm))
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk, map_mul, map_pow, map_neg,
    map_one] at h'
  exact (isUnit_one.neg.pow k).mul_left_cancel h'

variable (R) in
/-- The involution that exchanges the complete and the elementary functions. -/
def exchange : MvPolynomial ℕ R →ₐ[R] MvPolynomial ℕ R :=
  aeval fun i => elementary R (i + 1)

/-- Exchanging the complete and the elementary functions twice changes nothing. -/
theorem exchange_exchange (p : MvPolynomial ℕ R) : exchange R (exchange R p) = p := by
  have h0 : elementary R 0 = 1 := by
    have h := congrArg (PowerSeries.coeff 0) (mk_elementary_mul_completeSeries (R := R))
    simpa [completeSeries] using h
  have hmap : PowerSeries.map (exchange R).toRingHom (completeSeries R) =
      PowerSeries.mk (elementary R) := by
    ext1 k
    rw [PowerSeries.coeff_map, completeSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    split_ifs with hk
    · rw [map_one, hk, h0]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      exact aeval_X _ k
  have h := congrArg (PowerSeries.map (exchange R).toRingHom)
    (mk_elementary_mul_completeSeries (R := R))
  rw [map_mul, map_one, hmap] at h
  have h' := congrArg (PowerSeries.rescale (-1)) (mk_elementary_mul_completeSeries (R := R))
  rw [map_mul, map_one, PowerSeries.rescale_mk, funext fun k => show (-1) ^ k *
    ((-1) ^ k * elementary R k) = elementary R k by rw [← mul_assoc, ← mul_pow]; simp] at h'
  refine DFunLike.congr_fun (algHom_ext (f := (exchange R).comp (exchange R)) (g := AlgHom.id R _)
    fun i => ?_) p
  have hi := congrArg (PowerSeries.coeff (i + 1)) (left_inv_eq_right_inv h h')
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_rescale, completeSeries,
    PowerSeries.coeff_mk, if_neg i.succ_ne_zero, map_mul, map_pow, map_neg, map_one] at hi
  rw [AlgHom.comp_apply, exchange, aeval_X]
  exact (isUnit_one.neg.pow _).mul_left_cancel hi

/-- The value in `N` variables of a polynomial in the elementary functions. -/
theorem proj_ofComplete_exchange (N : ℕ) (p : MvPolynomial ℕ R) :
    proj N (ofComplete R (exchange R p)) = aeval (fun i => esymm (Fin N) R (i + 1)) p := by
  refine DFunLike.congr_fun (algHom_ext
    (f := ((proj N).comp (ofComplete R)).comp (exchange R)) (g := aeval _) fun i => ?_) p
  rw [AlgHom.comp_apply, AlgHom.comp_apply, exchange, aeval_X, aeval_X, proj_ofComplete_elementary]

/-- The value in `N` variables of a polynomial in the first `N` elementary functions. -/
theorem proj_ofComplete_exchange_rename (N : ℕ) (q : MvPolynomial (Fin N) R) :
    proj N (ofComplete R (exchange R (rename Fin.val q))) = esymmAlgHom (Fin N) R N q := by
  rw [proj_ofComplete_exchange, aeval_rename, esymmAlgHom_apply]
  rfl

/-- Distinct polynomials in the complete functions are distinct symmetric functions. -/
theorem injective_ofComplete : Function.Injective (ofComplete R) := by
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  obtain ⟨s, q, hq⟩ := exists_finset_rename (exchange R p)
  obtain ⟨N, hN⟩ := s.exists_nat_subset_range
  set q' : MvPolynomial (Fin N) R := rename (fun x : s => ⟨x, Finset.mem_range.1 (hN x.2)⟩) q
  have hq' : exchange R p = rename Fin.val q' := by rw [hq, rename_rename]; rfl
  have h := proj_ofComplete_exchange_rename N q'
  rw [← hq', exchange_exchange, hp, map_zero] at h
  have h0 : q' = 0 := esymmAlgHom_fin_injective R le_rfl
    (Subtype.ext (h.symm.trans (by rw [map_zero]; rfl)))
  rw [← exchange_exchange p, hq', h0, map_zero, map_zero]

/-- The parts of degree at most `d` of a polynomial in the complete functions are such a
polynomial. -/
theorem exists_proj_ofComplete_eq_sum (d : ℕ) (p : MvPolynomial ℕ R) :
    ∃ p' : MvPolynomial ℕ R, ∀ N, proj N (ofComplete R p') =
      ∑ k ∈ Finset.range (d + 1), homogeneousComponent k (proj N (ofComplete R p)) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    have hm : ∀ N, (proj N (ofComplete R (monomial m c))).IsHomogeneous
        (∑ i ∈ m.support, (i + 1) * m i) := fun N => by
      rw [ofComplete, aeval_monomial, Finsupp.prod, ← Algebra.smul_def, map_smul, map_prod,
        smul_eq_C_mul]
      refine (IsHomogeneous.prod _ _ _ fun i _ => ?_).C_mul c
      rw [map_pow, proj_complete]
      exact (isHomogeneous_hsymm (i + 1)).pow (m i)
    refine ⟨if ∑ i ∈ m.support, (i + 1) * m i ∈ Finset.range (d + 1) then monomial m c else 0,
      fun N => ?_⟩
    rw [Finset.sum_congr rfl fun k _ => homogeneousComponent_of_mem (hm N), Finset.sum_ite_eq']
    split_ifs <;> simp
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    exact ⟨p' + q', fun N => by simp only [map_add, hp', hq', Finset.sum_add_distrib]⟩

/-- Every symmetric function is a polynomial in the complete functions. -/
theorem surjective_ofComplete : Function.Surjective (ofComplete R) := by
  intro f
  obtain ⟨d, hd⟩ := exists_totalDegree_proj_le f
  obtain ⟨q, hq⟩ := esymmAlgHom_surjective (σ := Fin d) (R := R) (Fintype.card_fin d).le
    ⟨proj d f, isSymmetric_proj d f⟩
  obtain ⟨p, hp⟩ := exists_proj_ofComplete_eq_sum d (exchange R (rename Fin.val q))
  refine ⟨p, sub_eq_zero.1 (eq_zero_of_proj_eq_zero (d := d) (fun N => ?_) ?_)⟩
  · rw [map_sub, hp]
    refine (totalDegree_sub _ _).trans (max_le ?_ (hd N))
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
    exact (homogeneousComponent_isHomogeneous k _).totalDegree_le.trans
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  · rw [map_sub, hp, proj_ofComplete_exchange_rename, hq, sub_eq_zero]
    conv_rhs => rw [← sum_homogeneousComponent (proj d f)]
    refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (hd d))) fun k _ hk => ?_).symm
    exact homogeneousComponent_eq_zero k _ (Nat.lt_of_succ_le (not_lt.1 (mt Finset.mem_range.2 hk)))

variable (R) in
/-- **The fundamental theorem of symmetric functions**: they are the polynomials, without
relations, in the complete functions. -/
theorem bijective_ofComplete : Function.Bijective (ofComplete R) :=
  ⟨injective_ofComplete, surjective_ofComplete⟩

end FurtherTheory.SymmetricLimit
