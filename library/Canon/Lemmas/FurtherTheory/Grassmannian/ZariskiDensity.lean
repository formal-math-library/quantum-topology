/-
Zariski open sets of complex algebraic sets are dense for the Euclidean topology.
-/
import Canon.Lemmas.RealAlgebraic.RootContinuity
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Zariski closure and Euclidean closure

The part of an irreducible complex algebraic set on which a polynomial does not vanish is dense in
it for the Euclidean topology: by Noether normalisation the set is finite over an affine space,
where the norm of the polynomial is a polynomial that is not zero, and the roots of a monic
polynomial depend continuously on the coefficients.  So the difference of two algebraic sets has the
same closure for the Zariski topology and for the Euclidean one.

## Main results

* `FurtherTheory.mem_closure_of_isPrime`: the non-zeros of a polynomial on an irreducible set.
* `FurtherTheory.mem_closure_of_forall_eval_eq_zero`: the difference of two algebraic sets.
-/

open MvPolynomial Topology Filter

namespace FurtherTheory

/-- The non-zeros of a non-zero complex polynomial are dense. -/
theorem dense_eval_ne_zero {d : ℕ} {c : MvPolynomial (Fin d) ℂ} (hc : c ≠ 0) :
    Dense {y | eval y c ≠ 0} := by
  refine Metric.dense_iff.2 fun x r hr => by_contra fun h => hc ?_
  refine funext_set (fun j => Metric.ball (x j) r) (fun j => ?_) fun y hy => ?_
  · exact infinite_of_mem_nhds (x j) (Metric.ball_mem_nhds _ hr)
  · rw [map_zero]
    refine by_contra fun hne => h ⟨y, ?_, hne⟩
    rw [ball_pi x hr]
    exact hy

/-- The roots of the members of a family of monic polynomials stay bounded near a parameter. -/
theorem exists_eventually_norm_le {d : ℕ} {m : Polynomial (MvPolynomial (Fin d) ℂ)} (hm : m.Monic)
    (y₀ : Fin d → ℂ) :
    ∃ R : ℝ, ∀ᶠ y in 𝓝 y₀, ∀ z, (m.map (eval y)).IsRoot z → ‖z‖ ≤ R := by
  have h : ∀ᶠ y in 𝓝 y₀, ∀ i ∈ Finset.range m.natDegree,
      ‖eval y (m.coeff i)‖₊ < ∑ j ∈ Finset.range m.natDegree, ‖eval y₀ (m.coeff j)‖₊ + 1 := by
    refine (Finset.eventually_all _).2 fun i hi => ?_
    refine (MvPolynomial.continuous_eval (m.coeff i)).nnnorm.continuousAt.eventually_lt_const ?_
    exact lt_add_of_le_of_pos (Finset.single_le_sum (f := fun j => ‖eval y₀ (m.coeff j)‖₊)
      (fun _ _ => zero_le) hi) one_pos
  refine ⟨(∑ j ∈ Finset.range m.natDegree, ‖eval y₀ (m.coeff j)‖₊ + 1 + 1 : NNReal),
    h.mono fun y hy z hz => ?_⟩
  have hz' := (hz.norm_lt_cauchyBound (hm.map _).ne_zero).le
  refine NNReal.coe_le_coe.2 (hz'.trans ?_)
  rw [Polynomial.cauchyBound, (hm.map _).leadingCoeff, nnnorm_one, div_one, hm.natDegree_map]
  gcongr
  exact Finset.sup_le fun i hi => by
    rw [Polynomial.coeff_map]
    exact (hy i hi).le

section

variable {σ : Type*} [Finite σ] {P : Ideal (MvPolynomial σ ℂ)} [P.IsPrime] {d : ℕ}
  {φ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial σ ℂ ⧸ P} (hinj : Function.Injective φ)
  (hint : φ.IsIntegral) {Y : Fin d → MvPolynomial σ ℂ}
    (hY : ∀ i, Ideal.Quotient.mk P (Y i) = φ (X i))
include hinj hint hY

/-- Let the zero set of the prime ideal `P` be finite over an affine space.  Then the polynomial `H`
is a root of a monic polynomial whose coefficients are functions on the affine space, and the roots
of this polynomial over a point are the values of `H` at the points over it. -/
theorem exists_monic_isRoot (H : MvPolynomial σ ℂ) :
    ∃ m : Polynomial (MvPolynomial (Fin d) ℂ), m.Monic ∧ (H ∉ P → m.coeff 0 ≠ 0) ∧
      (∀ x, (∀ p ∈ P, eval x p = 0) → (m.map (eval fun i => eval x (Y i))).IsRoot (eval x H)) ∧
      ∀ y t, (m.map (eval y)).IsRoot t → ∃ x, (∀ p ∈ P, eval x p = 0) ∧
        (fun i => eval x (Y i)) = y ∧ eval x H = t := by
  let _ : Algebra (MvPolynomial (Fin d) ℂ) (MvPolynomial σ ℂ ⧸ P) := φ.toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial (Fin d) ℂ) (MvPolynomial σ ℂ ⧸ P) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have : Algebra.IsIntegral (MvPolynomial (Fin d) ℂ) (MvPolynomial σ ℂ ⧸ P) := ⟨hint⟩
  have hH : IsIntegral (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P H) := hint _
  refine ⟨minpoly _ (Ideal.Quotient.mk P H), minpoly.monic hH, fun hP => ?_, fun x hx => ?_,
    fun y t ht => ?_⟩
  · intro h0
    obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.2 h0
    have hqm : q.Monic := Polynomial.monic_X.of_mul_monic_left (hq ▸ minpoly.monic hH)
    have h := minpoly.aeval (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P H)
    rw [hq, map_mul, Polynomial.aeval_X] at h
    have := minpoly.min _ _ hqm
      ((mul_eq_zero.1 h).resolve_left fun h => hP (Ideal.Quotient.eq_zero_iff_mem.1 h))
    rw [hq, mul_comm, Polynomial.degree_mul_X] at this
    rw [Polynomial.degree_eq_natDegree hqm.ne_zero] at this
    exact Nat.not_succ_le_self _ (by exact_mod_cast this)
  · let ev : MvPolynomial σ ℂ ⧸ P →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ P (aeval x) fun p hp => by
      simpa [aeval_eq_eval] using hx p hp
    have hev : ∀ p, ev (Ideal.Quotient.mk P p) = eval x p := fun p => by simp [ev]
    have hφ : ev.toRingHom.comp φ.toRingHom = eval fun i => eval x (Y i) :=
      MvPolynomial.ringHom_ext (fun z => by simp) fun i => by simp [← hY, hev]
    have h := congrArg ev.toRingHom (minpoly.aeval (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P H))
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂] at h
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← hφ, ← hev]
    simpa using! h
  · let θ : Polynomial (MvPolynomial (Fin d) ℂ) →+* MvPolynomial σ ℂ ⧸ P :=
      Polynomial.eval₂RingHom φ.toRingHom (Ideal.Quotient.mk P H)
    have hθ : θ.IsIntegral := RingHom.IsIntegral.tower_top Polynomial.C θ (by
      have : θ.comp Polynomial.C = φ.toRingHom := by
        ext <;> simp [θ]
      rw [this]
      exact hint)
    let _ : Algebra (Polynomial (MvPolynomial (Fin d) ℂ)) (MvPolynomial σ ℂ ⧸ P) := θ.toAlgebra
    have : Algebra.IsIntegral (Polynomial (MvPolynomial (Fin d) ℂ)) (MvPolynomial σ ℂ ⧸ P) := ⟨hθ⟩
    let ψ : Polynomial (MvPolynomial (Fin d) ℂ) →+* ℂ := Polynomial.eval₂RingHom (eval y) t
    have hψ : (RingHom.ker ψ).IsMaximal := RingHom.ker_isMaximal_of_surjective ψ fun z =>
      ⟨Polynomial.C (C z), by simp [ψ]⟩
    obtain ⟨Q, -, hQ, hQψ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker ψ)
      (⊥ : Ideal (MvPolynomial σ ℂ ⧸ P)) fun p hp => by
        have hp' : Polynomial.aeval (Ideal.Quotient.mk P H) p = 0 := hp
        obtain ⟨q, rfl⟩ := minpoly.isIntegrallyClosed_dvd hH hp'
        rw [Polynomial.IsRoot.def, Polynomial.eval_map] at ht
        rw [RingHom.mem_ker, map_mul]
        exact mul_eq_zero_of_left ht _
    have hQm : Q.IsMaximal := by
      refine Ideal.isMaximal_of_isIntegral_of_isMaximal_comap
        (R := Polynomial (MvPolynomial (Fin d) ℂ)) Q ?_
      rw [hQψ]
      exact hψ
    have hM := Ideal.comap_isMaximal_of_surjective
      (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective (K := Q)
    obtain ⟨x, hx⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.1 hM
    have hx' : ∀ p, eval x p = 0 ↔ Ideal.Quotient.mk P p ∈ Q := fun p => by
      rw [← Ideal.mem_comap, hx]
      simp
    have hθ' : ∀ p q, Ideal.Quotient.mk P p = θ q → ψ q = 0 → eval x p = 0 := fun p q h h0 => by
      rw [hx', h]
      exact (hQψ ▸ h0 : q ∈ Q.comap θ)
    refine ⟨x, fun p hp => hθ' p 0 (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 hp)
      (map_zero _),
      funext fun i => ?_, ?_⟩
    · have := hθ' (Y i - C (y i)) (Polynomial.C (X i - C (y i)))
        (by simp [θ, hY]; rfl) (by simp [ψ])
      simpa [sub_eq_zero] using this
    · have := hθ' (H - C t) (Polynomial.X - Polynomial.C (C t)) (by simp [θ]; rfl) (by simp [ψ])
      simpa [sub_eq_zero] using this

end

/-- The non-zeros of a polynomial are dense in the zero set of a prime ideal that does not contain
it. -/
theorem mem_closure_of_isPrime {σ : Type*} [Finite σ] {P : Ideal (MvPolynomial σ ℂ)} [P.IsPrime]
    {f : MvPolynomial σ ℂ} (hf : f ∉ P) {w : σ → ℂ} (hw : ∀ p ∈ P, eval w p = 0) :
    w ∈ closure {x | (∀ p ∈ P, eval x p = 0) ∧ eval x f ≠ 0} := by
  have := Fintype.ofFinite σ
  obtain ⟨d, φ, hinj, hint⟩ := exists_integral_inj_algHom_of_fg ℂ (MvPolynomial σ ℂ ⧸ P)
  choose Y hY using fun i => Ideal.Quotient.mk_surjective (φ (X i))
  choose m hm hm0 hroot hlift using exists_monic_isRoot hinj hint hY
  set y₀ : Fin d → ℂ := fun i => eval w (Y i) with hy₀
  choose R hR using fun j => exists_eventually_norm_le (hm (X j)) y₀
  -- a polynomial that separates `w` from the other points over `y₀`
  obtain ⟨H, hHw, hH⟩ : ∃ H : MvPolynomial σ ℂ, eval w H = 0 ∧ ∀ x, (∀ p ∈ P, eval x p = 0) →
      (fun i => eval x (Y i)) = y₀ → eval x H = 0 → x = w := by
    have hfin : {x : σ → ℂ | (∀ p ∈ P, eval x p = 0) ∧ (fun i => eval x (Y i)) = y₀}.Finite := by
      refine (Set.Finite.pi fun j => ((m (X j)).map (eval y₀)).roots.toFinset.finite_toSet).subset
        fun x hx j _ => ?_
      have := hroot (X j) x hx.1
      rw [hx.2, eval_X] at this
      simpa [((hm (X j)).map _).ne_zero] using this
    have hsep : ∀ x, x ≠ w → ∃ q : MvPolynomial σ ℂ, eval w q = 1 ∧ eval x q = 0 := fun x hx => by
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
      exact ⟨C (w j - x j)⁻¹ * (X j - C (x j)),
        by simpa using inv_mul_cancel₀ (sub_ne_zero.2 hj.symm),
        by simp⟩
    choose! q hqw hqx using hsep
    refine ⟨1 - ∏ x ∈ hfin.toFinset.erase w, q x, ?_, fun x hx hxy h => by_contra fun hxw => ?_⟩
    · rw [map_sub, map_one, map_prod,
        Finset.prod_eq_one fun x hx => hqw x (Finset.ne_of_mem_erase hx), sub_self]
    · rw [map_sub, map_one, map_prod, Finset.prod_eq_zero (Finset.mem_erase.2
        ⟨hxw, hfin.mem_toFinset.2 ⟨hx, hxy⟩⟩) (hqx x hxw), sub_zero] at h
      exact one_ne_zero h
  -- points over a sequence that tends to `y₀`
  have hseq : ∀ n : ℕ, ∃ x, (∀ p ∈ P, eval x p = 0) ∧ eval x f ≠ 0 ∧
      dist (fun i => eval x (Y i)) y₀ < 1 / (n + 1) ∧ ‖eval x H‖ < 1 / (n + 1) ∧
        ∀ j, ‖x j‖ ≤ R j := fun n => by
    have hn : (0 : ℝ) < 1 / (n + 1) := by positivity
    have h1 := RealAlgebraic.exists_root_near (F := fun y => (m H).map (eval y)) (s₀ := y₀)
      (fun y => (hm H).map _) (fun y => (hm H).natDegree_map _) (fun k => by
        simpa only [Polynomial.coeff_map] using MvPolynomial.continuous_eval _)
          (hHw ▸ hroot H w hw) hn
    have h4 := mem_closure_iff_frequently.1 (dense_eval_ne_zero (hm0 f hf) y₀)
    obtain ⟨y, hy, ⟨⟨t, ht, htn⟩, hyn⟩, hyR⟩ := (h4.and_eventually
      ((h1.and (Metric.ball_mem_nhds y₀ hn)).and (eventually_all.2 hR))).exists
    obtain ⟨x, hx, rfl, rfl⟩ := hlift H y t ht
    refine ⟨x, hx, fun h0 => hy ?_, hyn, by simpa using htn, fun j => hyR j _ ?_⟩
    · have := hroot f x hx
      rwa [h0, Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero,
        Polynomial.coeff_map] at this
    · simpa using hroot (X j) x hx
  choose x hxP hxf hxY hxH hxR using hseq
  obtain ⟨a, -, ψ, hψ, ha⟩ :=
    (isCompact_univ_pi fun j => isCompact_closedBall (0 : ℂ) (R j)).tendsto_subseq
    fun n j _ => mem_closedBall_zero_iff.2 (hxR n j)
  have h0 : Tendsto (fun n => 1 / ((ψ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop
  have hlim : ∀ p : MvPolynomial σ ℂ, Tendsto (fun n => eval (x (ψ n)) p) atTop (𝓝 (eval a p)) :=
    fun p => ((MvPolynomial.continuous_eval p).tendsto a).comp ha
  obtain rfl : a = w := by
    refine hH a (fun p hp => ?_) ?_ ?_
    · exact tendsto_nhds_unique (hlim p) (by simp [hxP _ p hp])
    · exact tendsto_nhds_unique (tendsto_pi_nhds.2 fun i => hlim (Y i))
        (tendsto_iff_dist_tendsto_zero.2
          (squeeze_zero (fun _ => dist_nonneg) (fun n => (hxY (ψ n)).le) h0))
    · exact tendsto_nhds_unique (hlim H) (squeeze_zero_norm (fun n => (hxH (ψ n)).le) h0)
  exact mem_closure_of_tendsto ha (Eventually.of_forall fun n => ⟨hxP _, hxf _⟩)

/-- A point at which every polynomial vanishes that vanishes on the difference `U` of two algebraic
sets lies in the closure of `U` for the Euclidean topology. -/
theorem mem_closure_of_forall_eval_eq_zero {σ : Type*} [Finite σ] {I J : Set (MvPolynomial σ ℂ)}
    {w : σ → ℂ} (hw : ∀ p, (∀ x, (∀ q ∈ I, eval x q = 0) → (∃ q ∈ J, eval x q ≠ 0) → eval x p = 0) →
      eval w p = 0) : w ∈ closure {x | (∀ q ∈ I, eval x q = 0) ∧ ∃ q ∈ J, eval x q ≠ 0} := by
  set U := ({x | (∀ q ∈ I, eval x q = 0) ∧ ∃ q ∈ J, eval x q ≠ 0} : Set (σ → ℂ)) with hU
  set K : Ideal (MvPolynomial σ ℂ) := vanishingIdeal ℂ U
  have hK : ∀ p, p ∈ K ↔ ∀ x ∈ U, eval x p = 0 := fun p => by
    simp [K, mem_vanishingIdeal_iff, aeval_eq_eval]
  have hKw : K ≤ RingHom.ker (eval w) := fun p hp => hw p fun x hx hx' => (hK p).1 hp x ⟨hx, hx'⟩
  have := RingHom.ker_isPrime (eval w)
  obtain ⟨P, hP, hPw⟩ := Ideal.exists_minimalPrimes_le hKw
  have := hP.1.1
  have hPK : K ≤ P := hP.1.2
  -- a polynomial in the other minimal primes
  have hfin := K.finite_minimalPrimes_of_isNoetherianRing
  obtain ⟨g, hg, hgP⟩ : ∃ g ∈ (hfin.toFinset.erase P).inf id, g ∉ P := by
    refine SetLike.not_le_iff_exists.1 fun h => ?_
    obtain ⟨Q, hQ, hQP⟩ := (Ideal.IsPrime.inf_le' this).1 h
    rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hQ
    exact hQ.1 (le_antisymm hQP (hP.2 hQ.2.1 hQP))
  obtain ⟨f, hfJ, hfP⟩ : ∃ f ∈ J, f ∉ P := by
    by_contra! h
    refine hgP (hPK ((hK g).2 fun x hx => ?_))
    obtain ⟨q, hq, hqx⟩ := hx.2
    have hqg : q * g ∈ K.radical := by
      rw [← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
      intro Q hQ
      by_cases hQP : Q = P
      · exact hQP ▸ P.mul_mem_right _ (h q hq)
      · exact Q.mul_mem_left _ (Finset.inf_le (f := id)
          (Finset.mem_erase.2 ⟨hQP, hfin.mem_toFinset.2 hQ⟩) hg)
    obtain ⟨n, hn⟩ := hqg
    have := (hK _).1 hn x hx
    rw [map_pow, map_mul] at this
    exact (mul_eq_zero.1 (eq_zero_of_pow_eq_zero this)).resolve_left hqx
  refine closure_mono ?_ (mem_closure_of_isPrime hfP fun p hp => hPw hp)
  exact fun x hx => ⟨fun q hq => hx.1 q (hPK ((hK q).2 fun y hy => hy.1 q hq)), f, hfJ, hx.2⟩

end FurtherTheory
