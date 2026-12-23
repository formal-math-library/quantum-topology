import Canon.Lemmas.Cluster.SemifieldGroupRing
import Canon.Lemmas.Links.Proofs.Cluster.LaurentData

/-!
# Exchange polynomials as exchange binomials

The proof of the Laurent phenomenon writes the right-hand side of an exchange relation as a Laurent
polynomial in all variables, exchangeable and frozen (`Cluster.LaurentPhenomenon.binom`). In an
exchange pattern the frozen variables are part of the coefficients, and the right-hand side is the
polynomial `ClusterAlgebra.ExchangePattern.exchangePolynomial` in the exchangeable variables alone.
For normalized patterns the two agree.

## Main definition

* `Published.Links.LaurentSeed.toLaurent`: polynomials with coefficients in the group ring of
  `P × Trop(m)`, as Laurent polynomials in the exchangeable and the frozen variables.

## Main results

* `Published.Links.LaurentSeed.toLaurent_exchangePolynomial`: exchange polynomials are exchange
  binomials.
* `Published.Links.LaurentSeed.toLaurent_injective`: no information is lost.
-/

namespace Published.Links.LaurentSeed

open ClusterAlgebra _root_.Cluster _root_.Cluster.LaurentPhenomenon AddMonoidAlgebra

attribute [local instance] prodSemifield

section General

variable {P : Type*} [CoefficientSemifield P] {n m : Type*} {A : Type*} [CommRing A]

/-- An element of `P × Trop(m)` as a Laurent monomial in the frozen variables, with its component
in `P` as coefficient. -/
noncomputable def coeffMono (ψ : P →* Aˣ) :
    P × TropicalSemifield m →* AddMonoidAlgebra A (n ⊕ m → ℤ) where
  toFun q := single (Sum.elim 0 fun l => Tropical.untrop (q.2 l)) (ψ q.1 : A)
  map_one' := by
    rw [one_def]
    congr 1
    · funext l
      rcases l with l | l <;> rfl
    · simp
  map_mul' p q := by
    rw [single_mul_single]
    congr 1
    · funext l
      rcases l with l | l <;> simp
    · simp

variable [DecidableEq n] [DecidableEq m]

/-- A polynomial in the exchangeable variables with coefficients in the group ring of `P × Trop(m)`,
as a Laurent polynomial in the exchangeable and the frozen variables. -/
noncomputable def toLaurent (ψ : P →* Aˣ) :
    MvPolynomial n (MonoidAlgebra ℤ (P × TropicalSemifield m)) →+*
      AddMonoidAlgebra A (n ⊕ m → ℤ) :=
  MvPolynomial.eval₂Hom (MonoidAlgebra.lift ℤ _ _ (coeffMono ψ)).toRingHom
    fun i => single (Pi.single (Sum.inl i) 1) 1

/-- The Laurent monomial of a monomial. -/
theorem toLaurent_monomial (ψ : P →* Aˣ) (e : n →₀ ℕ) (q : P × TropicalSemifield m) (c : ℤ) :
    toLaurent ψ (MvPolynomial.monomial e (MonoidAlgebra.single q c)) =
      single (Sum.elim (fun i => (e i : ℤ)) fun l => Tropical.untrop (q.2 l)) (c * ψ q.1 : A) := by
  rw [toLaurent, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
  simp only [coeffMono, single_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MonoidAlgebra.lift_single, MonoidHom.coe_mk, OneHom.coe_mk, smul_single, zsmul_eq_mul,
    nsmul_eq_mul, one_pow, finsuppProd_single, Finsupp.prod_fun_one, single_mul_single, mul_one]
  congr 1
  funext l
  rcases l with l | l
  · simp +contextual [Finsupp.sum, Finset.sum_apply, Pi.single_apply, eq_comm]
  · simp [Finsupp.sum, Finset.sum_apply]

attribute [local instance] CoefficientSemifield.isDomain_groupRing

/-- In a normalized exchange pattern with coefficients in `P × Trop(m)`, the exchange polynomial
`ClusterAlgebra.ExchangePattern.exchangePolynomial` on the edge `t —k— t'` is, as a Laurent
polynomial, the binomial `Cluster.LaurentPhenomenon.binom` of the ratio of the two coefficients and
of the column `k` of the exchange matrix at `t`, the frozen rows being the exponents of the ratio of
the coefficients. -/
theorem toLaurent_exchangePolynomial (R : CoeffRule P A) (hR : ∀ p, R.h p = p + 1)
    (M : ExchangePattern (P × TropicalSemifield m) n) (hM : M.IsNormalized) (t : RegularTree n)
    (k : n) :
    toLaurent R.ψ (M.exchangePolynomial t k) =
      binom R ((M.mono t k).coeff.1 / (M.mono (t.step k) k).coeff.1)
        (Sum.elim (fun i => M.exchangeMatrix t i k) fun l =>
          Tropical.untrop ((M.mono t k).coeff.2 l) -
            Tropical.untrop ((M.mono (t.step k) k).coeff.2 l)) := by
  have h := hM t k
  have h1 : (M.mono t k).coeff.1 + (M.mono (t.step k) k).coeff.1 = 1 := congrArg Prod.fst h
  have h2 : ∀ l, min (Tropical.untrop ((M.mono t k).coeff.2 l))
      (Tropical.untrop ((M.mono (t.step k) k).coeff.2 l)) = 0 := fun l =>
    congrArg Tropical.untrop (congrFun (congrArg Prod.snd h) l)
  have h3 : R.h ((M.mono t k).coeff.1 / (M.mono (t.step k) k).coeff.1) =
      ((M.mono (t.step k) k).coeff.1)⁻¹ := by
    rw [hR, eq_inv_iff_mul_eq_one, CoefficientSemifield.add_mul, div_mul_cancel, one_mul, h1]
  have h4 : ∀ i, (M.mono t k).exp i = 0 ∨ (M.mono (t.step k) k).exp i = 0 := fun i =>
    or_iff_not_imp_left.2 (M.exp_step t k i)
  rw [ExchangePattern.exchangePolynomial, map_add, ExchangeMonomial.toMvPolynomial,
    ExchangeMonomial.toMvPolynomial, MonoidAlgebra.of_apply, MonoidAlgebra.of_apply,
    toLaurent_monomial, toLaurent_monomial, binom, h3]
  congr 2
  · funext l
    rcases l with l | l
    · have := h4 l
      simp only [posPart', ExchangePattern.exchangeMatrix, Sum.elim_inl, Matrix.of_apply]
      omega
    · have := h2 l
      simp only [posPart', Sum.elim_inr]
      omega
  · simp
  · funext l
    rcases l with l | l
    · have := h4 l
      simp only [posPart', ExchangePattern.exchangeMatrix, Sum.elim_inl, Matrix.of_apply,
        Pi.neg_apply]
      omega
    · have := h2 l
      simp only [posPart', Sum.elim_inr, Pi.neg_apply]
      omega
  · simp

end General

variable {P : Type*} [CoefficientSemifield P] {n m : Type*} [DecidableEq n] [DecidableEq m]

/-- A multiple of an element of `P` in the group ring. -/
theorem intCast_mul_rule (p : P) (c : ℤ) :
    (c : MonoidAlgebra ℤ P) * ((SemifieldSeed.semifieldRule P).ψ p : _) =
      MonoidAlgebra.single p c := by
  change (c : MonoidAlgebra ℤ P) * MonoidAlgebra.of ℤ P p = _
  rw [← zsmul_eq_mul]
  simp

/-- The coefficients of the Laurent polynomial of a polynomial. -/
theorem coeff_toLaurent (q : MvPolynomial n (MonoidAlgebra ℤ (P × TropicalSemifield m)))
    (e : n →₀ ℕ) (p : P) (a : TropicalSemifield m) :
    ((toLaurent (SemifieldSeed.semifieldRule P).ψ q).coeff
      (Sum.elim (fun i => (e i : ℤ)) fun l => Tropical.untrop (a l))).coeff p =
        (q.coeff e).coeff (p, a) := by
  classical
  induction q using MvPolynomial.induction_on' with
  | monomial u r =>
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add r s hr hs => simp only [map_add, MvPolynomial.coeff_add] at hr hs ⊢; simp [hr, hs]
    | single q c =>
      have h1 : (Sum.elim (fun i => (u i : ℤ)) fun l => Tropical.untrop (q.2 l)) =
          (Sum.elim (fun i => (e i : ℤ)) fun l => Tropical.untrop (a l)) ↔ u = e ∧ q.2 = a := by
        constructor
        · intro h
          exact ⟨Finsupp.ext fun i => Int.ofNat_inj.1 (congrFun h (Sum.inl i)),
            funext fun l => Tropical.untrop_injective (congrFun h (Sum.inr l))⟩
        · rintro ⟨rfl, rfl⟩
          rfl
      rw [toLaurent_monomial, MvPolynomial.coeff_monomial, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply, intCast_mul_rule, if_congr h1 rfl rfl]
      obtain ⟨q, b⟩ := q
      by_cases hu : u = e <;> by_cases hb : b = a <;>
        simp [hu, hb, Finsupp.single_apply]
  | add p q hp hq => simp [hp, hq]

/-- A polynomial with coefficients in the group ring of `P × Trop(m)` is determined by its Laurent
polynomial. -/
theorem toLaurent_injective : Function.Injective
    (toLaurent (n := n) (m := m) (SemifieldSeed.semifieldRule P).ψ) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  ext e ⟨p, a⟩
  rw [← coeff_toLaurent, hq]
  simp

/-- Every Laurent polynomial becomes a polynomial in the exchangeable variables after
multiplication by a monomial in them. -/
theorem exists_toLaurent [Fintype n] (r : AddMonoidAlgebra (MonoidAlgebra ℤ P) (n ⊕ m → ℤ)) :
    ∃ N : ℕ, ∃ q, toLaurent (SemifieldSeed.semifieldRule P).ψ q =
      single (Sum.elim (fun _ => (N : ℤ)) 0) 1 * r := by
  -- the monomial with all exponents of the exchangeable variables equal to `N`
  have hN : ∀ N : ℕ, toLaurent (n := n) (m := m) (SemifieldSeed.semifieldRule P).ψ
      (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun _ => N)
        (MonoidAlgebra.single 1 1)) = single (Sum.elim (fun _ => (N : ℤ)) 0) 1 := by
    intro N
    rw [toLaurent_monomial]
    congr 1
    simp
  have hadd : ∀ N M : ℕ, (Sum.elim (fun _ => (N : ℤ)) 0 + Sum.elim (fun _ => (M : ℤ)) 0 :
      n ⊕ m → ℤ) = Sum.elim (fun _ => ((N + M : ℕ) : ℤ)) 0 := by
    intro N M
    funext l
    rcases l with l | l <;> simp
  induction r using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, 0, by simp⟩
  | add r s hr hs =>
    obtain ⟨N, p, hp⟩ := hr
    obtain ⟨M, q, hq⟩ := hs
    refine ⟨N + M, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun _ => M)
      (MonoidAlgebra.single 1 1) * p + MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun _ => N) (MonoidAlgebra.single 1 1) * q, ?_⟩
    rw [map_add, map_mul, map_mul, hp, hq, hN, hN, mul_add, ← mul_assoc, ← mul_assoc,
      single_mul_single, single_mul_single, one_mul, hadd, hadd, add_comm M N]
  | single g a =>
    refine ⟨∑ i, (g (Sum.inl i)).natAbs, ?_⟩
    induction a using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add a b ha hb =>
      obtain ⟨p, hp⟩ := ha
      obtain ⟨q, hq⟩ := hb
      exact ⟨p + q, by rw [map_add, hp, hq, ← mul_add, ← single_add]⟩
    | single p c =>
      refine ⟨MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i =>
        (∑ i, (g (Sum.inl i)).natAbs + g (Sum.inl i)).toNat) (MonoidAlgebra.single
          (p, fun l => Tropical.trop (g (Sum.inr l))) c), ?_⟩
      rw [toLaurent_monomial, single_mul_single, one_mul, intCast_mul_rule]
      congr 1
      funext l
      rcases l with l | l
      · have h := Finset.single_le_sum (f := fun i => (g (Sum.inl i)).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
        simp only [Sum.elim_inl, Finsupp.equivFunOnFinite_symm_apply_apply, Pi.add_apply]
        omega
      · simp

end Published.Links.LaurentSeed
