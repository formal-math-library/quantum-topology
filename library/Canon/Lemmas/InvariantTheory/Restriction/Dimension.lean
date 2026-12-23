/-
Homogeneous polynomials with the origin as only common zero.
-/
import Canon.Lemmas.InvariantTheory.Restriction.KrullDimension
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nullstellensatz

/-!
# Homogeneous systems of parameters of a polynomial ring

Let `g` be homogeneous polynomials of positive degree over an algebraically closed field whose
only common zero is the origin.  The polynomial ring is integral over the algebra they generate,
so if there are as many of them as variables they are algebraically independent, and the zero
locus of some of them has the dimension of the number of the others.

## Main results

* `MvPolynomial.isIntegral_adjoin_of_isHomogeneous`: integrality.
* `MvPolynomial.algebraicIndependent_of_isHomogeneous`: independence.
* `MvPolynomial.ringKrullDim_quotient_radical_span`: the dimension.
-/

namespace MvPolynomial

variable {k : Type*} [Field k] [IsAlgClosed k] {ι α : Type*} [Finite ι]

/-- The polynomial ring is integral over homogeneous polynomials of positive degree with the
origin as only common zero. -/
theorem isIntegral_adjoin_of_isHomogeneous (g : α → MvPolynomial ι k) (d : α → ℕ)
    (hd : ∀ a, 0 < d a) (hg : ∀ a, (g a).IsHomogeneous (d a))
    (hzero : ∀ v, (∀ a, eval v (g a) = 0) → v = 0) :
    Algebra.IsIntegral (Algebra.adjoin k (Set.range g)) (MvPolynomial ι k) := by
  classical
  have := Fintype.ofFinite ι
  set A := Algebra.adjoin k (Set.range g)
  have hX : ∀ i, ∃ n, (X i : MvPolynomial ι k) ^ n ∈ Ideal.span (Set.range g) := fun i => by
    change X i ∈ (Ideal.span (Set.range g)).radical
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k), mem_vanishingIdeal_iff]
    intro v hv
    rw [aeval_X, hzero v fun a => ?_, Pi.zero_apply]
    simpa [coe_aeval_eq_eval] using hv (g a) (Ideal.subset_span ⟨a, rfl⟩)
  choose n hn using hX
  set N := Finset.univ.sup n + 1
  have hN : ∀ i, (X i : MvPolynomial ι k) ^ N ∈ Ideal.span (Set.range g) := fun i => by
    have hle : n i ≤ N := (Finset.le_sup (Finset.mem_univ i)).trans (Nat.le_succ _)
    rw [← Nat.add_sub_cancel' hle, pow_add]
    exact Ideal.mul_mem_right _ _ (hn i)
  -- the monomials with all exponents below `N` span over `A`
  let s : Set (MvPolynomial ι k) :=
    Set.range fun m : ι → Fin N => monomial (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)) 1
  have key : ∀ D : ℕ, ∀ F : MvPolynomial ι k, F.IsHomogeneous D → F ∈ Submodule.span A s := by
    intro D
    induction D using Nat.strong_induction_on with
    | _ D IH =>
      intro F hF
      rw [F.as_sum]
      refine Submodule.sum_mem _ fun e he => ?_
      have heD : e.degree = D := by
        by_contra h
        exact mem_support_iff.1 he (hF.coeff_eq_zero h)
      rw [← mul_one (F.coeff e), ← C_mul_monomial, ← algebraMap_eq,
        IsScalarTower.algebraMap_apply k A (MvPolynomial ι k), ← Algebra.smul_def]
      refine Submodule.smul_mem _ _ ?_
      by_cases hsmall : ∀ i, e i < N
      · exact Submodule.subset_span ⟨fun i => ⟨e i, hsmall i⟩, by simp⟩
      push Not at hsmall
      obtain ⟨i, hi⟩ := hsmall
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (hN i)
      -- the part of degree `N` of the relation
      have hrel : (X i : MvPolynomial ι k) ^ N = ∑ a ∈ c.support with d a ≤ N,
          homogeneousComponent (N - d a) (c a) * g a := by
        rw [← homogeneousComponent_eq_self ((isHomogeneous_X k i).pow N), one_mul, ← hc,
          Finsupp.sum, map_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [smul_eq_mul]
        conv_lhs => rw [← sum_homogeneousComponent (c a), Finset.sum_mul, map_sum]
        rw [Finset.sum_congr rfl fun m _ => homogeneousComponent_of_mem
          ((homogeneousComponent_isHomogeneous m (c a)).mul (hg a))]
        split_ifs with hle
        · rw [Finset.sum_eq_single (N - d a)]
          · rw [if_pos (by omega)]
          · intro m _ hm
            rw [if_neg (by omega)]
          · intro hm
            rw [Finset.mem_range] at hm
            rw [homogeneousComponent_eq_zero (N - d a) (c a) (by omega), zero_mul, ite_self]
        · exact Finset.sum_eq_zero fun m _ => by rw [if_neg (by omega)]
      have hsplit : monomial e (1 : k) = monomial (e - Finsupp.single i N) 1 * X i ^ N := by
        rw [X_pow_eq_monomial, monomial_mul, one_mul,
          tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hi)]
      rw [hsplit, hrel, Finset.mul_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      rw [Finset.mem_filter] at ha
      rw [← mul_assoc, mul_comm _ (g a)]
      have hga : g a ∈ A := Algebra.subset_adjoin ⟨a, rfl⟩
      refine Submodule.smul_mem (Submodule.span A s) (⟨g a, hga⟩ : A)
        (IH ((e - Finsupp.single i N).degree + (N - d a)) ?_ _
          ((isHomogeneous_monomial _ rfl).mul (homogeneousComponent_isHomogeneous _ _)))
      have : (e - Finsupp.single i N).degree + N = D := by
        rw [← heD]
        conv_rhs => rw [← tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hi)]
        simp
      have := hd a
      omega
  have : Module.Finite A (MvPolynomial ι k) := by
    refine ⟨Submodule.fg_def.2 ⟨s, Set.finite_range _, eq_top_iff.2 fun F _ => ?_⟩⟩
    rw [← sum_homogeneousComponent F]
    exact Submodule.sum_mem _ fun m _ => key m _ (homogeneousComponent_isHomogeneous m F)
  exact Algebra.IsIntegral.of_finite A _

/-- As many homogeneous polynomials of positive degree as variables, with the origin as only
common zero, are algebraically independent. -/
theorem algebraicIndependent_of_isHomogeneous [Finite α] (g : α → MvPolynomial ι k) (d : α → ℕ)
    (hd : ∀ a, 0 < d a) (hg : ∀ a, (g a).IsHomogeneous (d a))
    (hzero : ∀ v, (∀ a, eval v (g a) = 0) → v = 0) (hcard : Nat.card α = Nat.card ι) :
    AlgebraicIndependent k g := by
  have := isIntegral_adjoin_of_isHomogeneous g d hd hg hzero
  refine (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k g ?_).1
  have := Fintype.ofFinite α
  have := Fintype.ofFinite ι
  rw [MvPolynomial.trdeg_of_isDomain]
  simp only [Cardinal.mk_fintype, Cardinal.lift_natCast, Nat.cast_le]
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard]

/-- Let homogeneous polynomials `f` and `y` of positive degree, together as many as the variables,
have the origin as only common zero.  Then the reduced zero locus of `f` has dimension the number
of the `y`. -/
theorem ringKrullDim_quotient_radical_span {β : Type*} [Finite α] [Finite β]
    (f : α → MvPolynomial ι k) (y : β → MvPolynomial ι k) (d : α ⊕ β → ℕ) (hd : ∀ a, 0 < d a)
    (hg : ∀ a, (Sum.elim f y a).IsHomogeneous (d a))
    (hzero : ∀ v, (∀ a, eval v (f a) = 0) → (∀ b, eval v (y b) = 0) → v = 0)
    (hcard : Nat.card α + Nat.card β = Nat.card ι) :
    ringKrullDim (MvPolynomial ι k ⧸ (Ideal.span (Set.range f)).radical) = Nat.card β := by
  classical
  set g := Sum.elim f y
  have hzero' : ∀ v, (∀ a, eval v (g a) = 0) → v = 0 := fun v h =>
    hzero v (fun a => h (.inl a)) fun b => h (.inr b)
  have hind := algebraicIndependent_of_isHomogeneous g d hd hg hzero'
    (by rw [Nat.card_sum, hcard])
  have hint := isIntegral_adjoin_of_isHomogeneous g d hd hg hzero'
  set A := Algebra.adjoin k (Set.range g)
  set I := (Ideal.span (Set.range f)).radical
  let e : MvPolynomial (α ⊕ β) k ≃ₐ[k] A := hind.aevalEquiv
  have he : ∀ P, ((e P : A) : MvPolynomial ι k) = aeval g P := fun P => rfl
  let π : MvPolynomial (α ⊕ β) k →ₐ[k] MvPolynomial β k := aeval (Sum.elim (fun _ => 0) X)
  let p : Ideal A := RingHom.ker (π.comp e.symm.toAlgHom)
  have hp : p.IsPrime := RingHom.ker_isPrime _
  obtain ⟨q, -, hq, hqp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p
    (⊥ : Ideal (MvPolynomial ι k)) (by
      rw [← RingHom.ker_eq_comap_bot,
        (RingHom.injective_iff_ker_eq_bot _).1 (by exact Subtype.val_injective)]
      exact bot_le)
  have hIq : I ≤ q := by
    refine hq.radical_le_iff.2 (Ideal.span_le.2 ?_)
    rintro _ ⟨a, rfl⟩
    have hmem : (⟨f a, Algebra.subset_adjoin ⟨.inl a, rfl⟩⟩ : A) ∈ p := by
      have : (⟨f a, Algebra.subset_adjoin ⟨.inl a, rfl⟩⟩ : A) = e (X (.inl a)) :=
        Subtype.ext (by rw [he, aeval_X]; rfl)
      rw [this, RingHom.mem_ker]
      simp [π]
    rw [← hqp] at hmem
    exact hmem
  let θ : MvPolynomial β k →ₐ[k] MvPolynomial ι k ⧸ I :=
    (Ideal.Quotient.mkₐ k I).comp (aeval y)
  let _ : Algebra (MvPolynomial β k) (MvPolynomial ι k ⧸ I) := θ.toRingHom.toAlgebra
  have hinj : Function.Injective θ := by
    refine (injective_iff_map_eq_zero _).2 fun G hG => ?_
    have hval : ((e (rename Sum.inr G) : A) : MvPolynomial ι k) = aeval y G := by
      rw [he, aeval_rename]
      rfl
    have hmem : e (rename Sum.inr G) ∈ q.comap (algebraMap A (MvPolynomial ι k)) := by
      change ((e (rename Sum.inr G) : A) : MvPolynomial ι k) ∈ q
      rw [hval]
      exact hIq (Ideal.Quotient.eq_zero_iff_mem.1 hG)
    rw [hqp, RingHom.mem_ker] at hmem
    change π (e.symm (e (rename Sum.inr G))) = 0 at hmem
    rw [AlgEquiv.symm_apply_apply, show π (rename Sum.inr G) = aeval X G from aeval_rename _ _ _,
      aeval_X_left_apply] at hmem
    exact hmem
  have : Algebra.IsIntegral (MvPolynomial β k) (MvPolynomial ι k ⧸ I) := by
    refine ⟨fun z => ?_⟩
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨P, hP, hP0⟩ := hint.isIntegral F
    refine ⟨P.map (π.comp e.symm.toAlgHom).toRingHom, hP.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap (MvPolynomial β k) (MvPolynomial ι k ⧸ I)).comp
        (π.comp e.symm.toAlgHom).toRingHom =
        (Ideal.Quotient.mk I).comp (algebraMap A (MvPolynomial ι k)) := by
      have h : (θ.comp π).comp e.symm.toAlgHom = (Ideal.Quotient.mkₐ k I).comp A.val := by
        have h' : θ.comp π = ((Ideal.Quotient.mkₐ k I).comp A.val).comp e.toAlgHom := by
          refine algHom_ext fun a => ?_
          change θ (π (X a)) = Ideal.Quotient.mk I (e (X a) : MvPolynomial ι k)
          rw [he, aeval_X, aeval_X]
          rcases a with a | b
          · rw [Sum.elim_inl, map_zero]
            exact (Ideal.Quotient.eq_zero_iff_mem.2
              (Ideal.le_radical (Ideal.subset_span (Set.mem_range_self a)))).symm
          · exact congrArg (Ideal.Quotient.mk I) (aeval_X y b)
        rw [h']
        ext x
        simp
      exact RingHom.ext fun x => DFunLike.congr_fun h x
    rw [hcomp, ← Polynomial.hom_eval₂, hP0, map_zero]
  rw [ringKrullDim_eq_of_isIntegral_of_injective (R := MvPolynomial β k) hinj,
    MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]

end MvPolynomial
