import Canon.Lemmas.RingTheory.AffineDimension.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.MvPolynomial.Localization

/-!
# The dimension of a general rational fibre

For an injective map of domains of finite type over a field, all rational fibres over a non-empty
open of the base have as dimension the transcendence degree of the generic fibre: over that open
the source is, up to integral extension, a space of polynomials over the base.

See more: Stacks Project, Tags 00OY and 02NX.

## Main results

* `LanglandsTheory.exists_integral_away_aeval`: Noether normalisation over an open of the base.
* `LanglandsTheory.exists_forall_ringKrullDim_fibre_eq`: the dimension of the fibres.
-/

universe u

open MvPolynomial

noncomputable section

namespace LanglandsTheory

variable {A B : Type u} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]
  [FaithfulSMul A B] [Algebra.FiniteType A B]

omit [IsDomain A] [IsDomain B] [FaithfulSMul A B] [Algebra.FiniteType A B] in
/-- An element some power multiple of which is integral over a polynomial subring: closure under
the ring operations. -/
theorem exists_pow_smul_isIntegral {d : ℕ} (x : Fin d → B) (g : A) {s : Set B}
    (hs : ∀ b ∈ s, ((aeval x : MvPolynomial (Fin d) A →ₐ[A] B)).toRingHom.IsIntegralElem (g • b))
    {b : B} (hb : b ∈ Algebra.adjoin A s) :
    ∃ n : ℕ, ((aeval x : MvPolynomial (Fin d) A →ₐ[A] B)).toRingHom.IsIntegralElem (g ^ n • b) := by
  let φ := (aeval x : MvPolynomial (Fin d) A →ₐ[A] B)
  have hmul : ∀ (a : A) {c : B}, φ.toRingHom.IsIntegralElem c →
      φ.toRingHom.IsIntegralElem (a • c) := fun a c hc => by
    rw [Algebra.smul_def, ← φ.commutes a]
    exact φ.toRingHom.isIntegralElem_map.mul _ hc
  induction hb using Algebra.adjoin_induction with
  | mem b hb => exact ⟨1, by rw [pow_one]; exact hs b hb⟩
  | algebraMap a =>
    refine ⟨0, ?_⟩
    rw [pow_zero, one_smul, ← φ.commutes a]
    exact φ.toRingHom.isIntegralElem_map
  | add b c _ _ hb hc =>
    obtain ⟨n, hn⟩ := hb
    obtain ⟨m, hm⟩ := hc
    refine ⟨n + m, ?_⟩
    rw [smul_add, pow_add]
    refine RingHom.IsIntegralElem.add _ ?_ ?_
    · rw [mul_comm, ← smul_smul]
      exact hmul _ hn
    · rw [← smul_smul]
      exact hmul _ hm
  | mul b c _ _ hb hc =>
    obtain ⟨n, hn⟩ := hb
    obtain ⟨m, hm⟩ := hc
    exact ⟨n + m, by rw [pow_add, ← smul_mul_smul_comm]; exact hn.mul _ hm⟩

attribute [local instance] FractionRing.liftAlgebra MvPolynomial.algebraMvPolynomial in
/-- **Noether normalisation over an open of the base**: after one non-zero element `g` of the base
is inverted, the source is integral over polynomials in algebraically independent elements. -/
theorem exists_integral_away_aeval :
    ∃ g : A, g ≠ 0 ∧ ∃ (d : ℕ) (x : Fin d → B), AlgebraicIndependent A x ∧ ∀ b : B, ∃ n : ℕ,
      ((aeval x : MvPolynomial (Fin d) A →ₐ[A] B)).toRingHom.IsIntegralElem (g ^ n • b) := by
  classical
  obtain ⟨gens, hgens⟩ := Algebra.FiniteType.out (R := A) (A := B)
  let K := FractionRing A
  let L := FractionRing B
  have : FaithfulSMul A L := .trans A B L
  let ι := IsScalarTower.toAlgHom A B L
  let C := Algebra.adjoin K ((gens.image ι : Finset L) : Set L)
  have : Algebra.FiniteType K C :=
    ⟨(Subalgebra.fg_top C).2 ⟨gens.image ι, rfl⟩⟩
  obtain ⟨d, ψ, hψ, hψi⟩ := exists_integral_inj_algHom_of_fg K C
  -- every element of the generic fibre is a fraction with denominator in the base
  have hden : ∀ c ∈ C, ∃ a : A, a ≠ 0 ∧ ∃ b : B, a • c = ι b := fun c hc => by
    induction hc using Algebra.adjoin_induction with
    | mem c hc =>
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hc
      exact ⟨1, one_ne_zero, b, one_smul _ _⟩
    | algebraMap r =>
      obtain ⟨⟨p, q⟩, hr⟩ := IsLocalization.surj (nonZeroDivisors A) r
      refine ⟨q, nonZeroDivisors.ne_zero q.2, algebraMap A B p, ?_⟩
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply A K L, ← map_mul, mul_comm, hr,
        ← IsScalarTower.algebraMap_apply A K L, ι.commutes]
    | add c c' _ _ hc hc' =>
      obtain ⟨a, ha, b, hb⟩ := hc
      obtain ⟨a', ha', b', hb'⟩ := hc'
      refine ⟨a * a', mul_ne_zero ha ha', a' • b + a • b', ?_⟩
      rw [map_add, map_smul, map_smul, ← hb, ← hb', smul_add, smul_smul, smul_smul, mul_comm a']
    | mul c c' _ _ hc hc' =>
      obtain ⟨a, ha, b, hb⟩ := hc
      obtain ⟨a', ha', b', hb'⟩ := hc'
      exact ⟨a * a', mul_ne_zero ha ha', b * b', by rw [map_mul, ← hb, ← hb', smul_mul_smul_comm]⟩
  choose a ha x hx using fun i => hden (ψ (X i)) (ψ (X i)).2
  -- change the variables by the denominators
  let u : Fin d → K := fun i => algebraMap A K (a i)
  have hu : ∀ i, u i ≠ 0 := fun i => (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 (ha i)
  let σ : MvPolynomial (Fin d) K →ₐ[K] MvPolynomial (Fin d) K :=
    aeval fun i => MvPolynomial.C (u i) * X i
  let σ' : MvPolynomial (Fin d) K →ₐ[K] MvPolynomial (Fin d) K :=
    aeval fun i => MvPolynomial.C (u i)⁻¹ * X i
  have hσ : ∀ p, σ (σ' p) = p := AlgHom.congr_fun (φ₁ := σ.comp σ') (φ₂ := AlgHom.id K _)
    (MvPolynomial.algHom_ext fun i => by
      simp only [σ, σ', AlgHom.comp_apply, AlgHom.id_apply, aeval_X, map_mul, aeval_C,
        algebraMap_eq, ← mul_assoc]
      rw [← map_mul, inv_mul_cancel₀ (hu i), map_one, one_mul])
  have hσ' : ∀ p, σ' (σ p) = p := AlgHom.congr_fun (φ₁ := σ'.comp σ) (φ₂ := AlgHom.id K _)
    (MvPolynomial.algHom_ext fun i => by
      simp only [σ, σ', AlgHom.comp_apply, AlgHom.id_apply, aeval_X, map_mul, aeval_C,
        algebraMap_eq, ← mul_assoc]
      rw [← map_mul, mul_inv_cancel₀ (hu i), map_one, one_mul])
  let Φ : MvPolynomial (Fin d) K →ₐ[K] C := ψ.comp σ
  have hΦi : Φ.toRingHom.IsIntegral :=
    (RingHom.isIntegral_of_surjective σ.toRingHom fun p => ⟨σ' p, hσ p⟩).trans _ _ hψi
  have hΦ : Function.Injective Φ := hψ.comp (Function.LeftInverse.injective hσ')
  have hΦX : ∀ i, (Φ (X i) : L) = ι (x i) := fun i => by
    rw [← hx i]
    simp [Φ, σ, u, IsScalarTower.algebraMap_apply A K L, Algebra.smul_def]
  let R₀ := MvPolynomial (Fin d) A
  let R₁ := MvPolynomial (Fin d) K
  let φ : R₀ →ₐ[A] B := aeval x
  have hcomp :
      ((C.val.comp Φ).toRingHom.comp (algebraMap R₀ R₁)) = ι.toRingHom.comp φ.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
    · change (Φ (MvPolynomial.map (algebraMap A K) (MvPolynomial.C r)) : L) =
        ι (φ (algebraMap A R₀ r))
      rw [map_C, ← algebraMap_eq, Φ.commutes, φ.commutes, ι.commutes]
      exact (IsScalarTower.algebraMap_apply A K L r).symm
    · change (Φ (MvPolynomial.map (algebraMap A K) (X i)) : L) = ι (φ (X i))
      rw [map_X, hΦX, aeval_X]
  let : Algebra R₁ L := (C.val.comp Φ).toRingHom.toAlgebra
  let : Algebra R₀ L := (ι.toRingHom.comp φ.toRingHom).toAlgebra
  have : IsScalarTower R₀ R₁ L := IsScalarTower.of_algebraMap_eq' hcomp.symm
  have hstep : ∀ b : B, ι b ∈ C → ∃ c : A, c ≠ 0 ∧ φ.toRingHom.IsIntegralElem (c • b) := by
    intro b hb
    have hint : IsIntegral R₁ (ι b) := (hΦi ⟨ι b, hb⟩).map C.val.toRingHom
    obtain ⟨⟨_, c, hc, rfl⟩, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
      ((nonZeroDivisors A).map (MvPolynomial.C (σ := Fin d))) (ι b) hint
    refine ⟨c, nonZeroDivisors.ne_zero hc, ?_⟩
    obtain ⟨Q, hQ, hQb⟩ := hm
    have h : (MvPolynomial.C (σ := Fin d) c) • ι b = ι (c • b) := by
      change ι (φ (MvPolynomial.C c)) * ι b = _
      rw [← algebraMap_eq, φ.commutes, ← map_mul, ← Algebra.smul_def]
    refine ⟨Q, hQ, IsFractionRing.injective B L ?_⟩
    rw [map_zero, Polynomial.hom_eval₂]
    exact (congrArg (Q.eval₂ _) h.symm).trans hQb
  choose c hc₀ hc using hstep
  have hmem : ∀ b : gens, ι b.1 ∈ C := fun b =>
    Algebra.subset_adjoin (Finset.mem_image_of_mem _ b.2)
  let g := ∏ b : gens, c b.1 (hmem b)
  refine ⟨g, Finset.prod_ne_zero_iff.2 fun b _ => hc₀ _ _, d, x, ?_, fun b =>
    exists_pow_smul_isIntegral x g (fun b hb => ?_) (hgens.ge (Algebra.mem_top : b ∈ ⊤))⟩
  · have : Function.Injective (ι.toRingHom.comp φ.toRingHom) := by
      rw [← hcomp]
      exact (Subtype.val_injective.comp hΦ).comp
        (MvPolynomial.map_injective (algebraMap A K) (IsFractionRing.injective A K))
    exact Function.Injective.of_comp (f := ι) this
  · obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem (fun b : gens => c b.1 (hmem b))
      (Finset.mem_univ ⟨b, hb⟩)
    rw [show g = r * c b (hmem ⟨b, hb⟩) from hr.trans (mul_comm _ _), ← smul_smul,
      Algebra.smul_def, ← φ.commutes r]
    exact φ.toRingHom.isIntegralElem_map.mul _ (hc _ _)

omit [FaithfulSMul A B] [Algebra.FiniteType A B] in
/-- Noether normalisation over an open of the base computes the transcendence degree. -/
theorem trdeg_eq_of_integral_away {g : A} (hg : g ≠ 0) {d : ℕ} {x : Fin d → B}
    (hx : AlgebraicIndependent A x) (hint : ∀ b : B, ∃ n : ℕ,
      ((aeval x : MvPolynomial (Fin d) A →ₐ[A] B)).toRingHom.IsIntegralElem (g ^ n • b)) :
    Algebra.trdeg A B = d := by
  let φ : MvPolynomial (Fin d) A →ₐ[A] B := aeval x
  let : Algebra (MvPolynomial (Fin d) A) B := φ.toRingHom.toAlgebra
  have : IsScalarTower A (MvPolynomial (Fin d) A) B :=
    IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  have : FaithfulSMul (MvPolynomial (Fin d) A) B :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hx
  have : Algebra.IsAlgebraic (MvPolynomial (Fin d) A) B := ⟨fun b => by
    obtain ⟨n, hn⟩ := hint b
    have h : IsIntegral (MvPolynomial (Fin d) A)
        ((MvPolynomial.C (g ^ n) : MvPolynomial (Fin d) A) • b) := by
      rw [Algebra.smul_def]
      change φ.toRingHom.IsIntegralElem (φ (algebraMap A _ (g ^ n)) * b)
      rw [φ.commutes, ← Algebra.smul_def]
      exact hn
    exact h.isAlgebraic.of_smul (mem_nonZeroDivisors_of_ne_zero
      ((map_ne_zero_iff _ (MvPolynomial.C_injective _ _)).2 (pow_ne_zero n hg)))⟩
  have h := lift_trdeg_add_eq A (MvPolynomial (Fin d) A) B
  rw [trdeg_eq_zero (R := MvPolynomial (Fin d) A) (A := B), MvPolynomial.trdeg_of_isDomain,
    Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_natCast, Cardinal.lift_zero,
    add_zero] at h
  exact Cardinal.lift_eq_nat_iff.1 h.symm

/-- **The dimension of a general rational fibre** is the transcendence degree of the generic
one. -/
theorem exists_forall_ringKrullDim_fibre_eq (k : Type u) [Field k] [Algebra k A] [Algebra k B]
    [IsScalarTower k A B] :
    ∃ g : A, g ≠ 0 ∧ ∃ d : ℕ, Algebra.trdeg A B = d ∧ ∀ s : A →ₐ[k] k, s g ≠ 0 →
      ringKrullDim (B ⧸ (RingHom.ker s).map (algebraMap A B)) = d := by
  obtain ⟨g, hg, d, x, hx, hint⟩ := exists_integral_away_aeval (A := A) (B := B)
  let φ : MvPolynomial (Fin d) A →ₐ[A] B := aeval x
  refine ⟨g, hg, d, ?_, fun s hs => ?_⟩
  · exact trdeg_eq_of_integral_away hg hx hint
  let m := RingHom.ker s
  let J := m.map (algebraMap A B)
  have hmem : ∀ a, a - algebraMap k A (s a) ∈ m := fun a => by simp [m]
  have halg : ∀ a : A, Ideal.Quotient.mk J (algebraMap A B a) =
      algebraMap k (B ⧸ J) (s a) := fun a => by
    rw [IsScalarTower.algebraMap_apply k A (B ⧸ J), ← Ideal.Quotient.mk_algebraMap,
      Ideal.Quotient.eq, ← map_sub]
    exact Ideal.mem_map_of_mem _ (hmem a)
  let θ : MvPolynomial (Fin d) k →ₐ[k] B ⧸ J := aeval fun i => Ideal.Quotient.mk J (x i)
  let π : MvPolynomial (Fin d) A →+* MvPolynomial (Fin d) k := MvPolynomial.map s.toRingHom
  have hθ : θ.toRingHom.comp π = (Ideal.Quotient.mk J).comp φ.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun i => ?_
    · simp [θ, π, φ, halg]
    · simp [θ, π, φ]
  refine Algebra.FiniteType.ringKrullDim_eq_of_integral_inj k θ ?_ ?_
  · refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    obtain ⟨p, rfl⟩ := MvPolynomial.map_surjective s.toRingHom
      (fun c => ⟨algebraMap k A c, s.commutes c⟩) p
    have hpJ : φ p ∈ J := Ideal.Quotient.eq_zero_iff_mem.1
      ((RingHom.congr_fun hθ p).symm.trans hp)
    -- a multiple of `p` lies in the extension of `m` to the elements integral over polynomials
    let : Algebra (MvPolynomial (Fin d) A) B := φ.toRingHom.toAlgebra
    let S := integralClosure (MvPolynomial (Fin d) A) B
    let M : Ideal (MvPolynomial (Fin d) A) := m.map MvPolynomial.C
    have key : ∀ b ∈ J, ∃ n : ℕ, ∃ z ∈ M.map (algebraMap (MvPolynomial (Fin d) A) S),
        g ^ n • b = z.1 := fun b hb => by
      induction hb using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨a, ha, rfl⟩ := hb
        refine ⟨0, algebraMap (MvPolynomial (Fin d) A) S (MvPolynomial.C a),
          Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ha), ?_⟩
        rw [pow_zero, one_smul]
        exact (φ.commutes a).symm
      | zero => exact ⟨0, 0, zero_mem _, by simp⟩
      | add b b' _ _ hb hb' =>
        obtain ⟨n, z, hz, e⟩ := hb
        obtain ⟨n', z', hz', e'⟩ := hb'
        refine ⟨n + n', algebraMap (MvPolynomial (Fin d) A) S (MvPolynomial.C (g ^ n')) * z +
          algebraMap (MvPolynomial (Fin d) A) S (MvPolynomial.C (g ^ n)) * z',
          add_mem (Ideal.mul_mem_left _ _ hz) (Ideal.mul_mem_left _ _ hz'), ?_⟩
        push_cast
        change _ = φ (MvPolynomial.C (g ^ n')) * z.1 + φ (MvPolynomial.C (g ^ n)) * z'.1
        rw [← algebraMap_eq, φ.commutes, φ.commutes, ← Algebra.smul_def, ← Algebra.smul_def, ← e,
          ← e', smul_smul, smul_smul, smul_add, ← pow_add, ← pow_add, add_comm n' n]
      | smul r b _ hb =>
        obtain ⟨n, z, hz, e⟩ := hb
        obtain ⟨n', hn'⟩ := hint r
        exact ⟨n' + n, ⟨g ^ n' • r, hn'⟩ * z, Ideal.mul_mem_left _ _ hz, by
          rw [pow_add, smul_eq_mul, ← smul_mul_smul_comm, e]; rfl⟩
    obtain ⟨n, z, hz, e⟩ := key _ hpJ
    let P : Ideal (MvPolynomial (Fin d) A) := RingHom.ker π
    have : P.IsPrime := RingHom.ker_isPrime π
    obtain ⟨Q, -, -, hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := S) P ⊥ (by
      rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).1
        (fun a b h => hx (congrArg Subtype.val h))]
      exact bot_le)
    have hzQ : algebraMap (MvPolynomial (Fin d) A) S (MvPolynomial.C (g ^ n) * p) ∈ Q := by
      have : algebraMap (MvPolynomial (Fin d) A) S (MvPolynomial.C (g ^ n) * p) = z :=
        Subtype.ext (by
        rw [← e]
        change φ (MvPolynomial.C (g ^ n) * p) = _
        rw [map_mul, ← algebraMap_eq, φ.commutes, Algebra.smul_def])
      rw [this]
      refine Ideal.map_le_iff_le_comap.2 ?_ hz
      rw [hQ]
      exact (MvPolynomial.ker_map s.toRingHom).ge
    have hP : MvPolynomial.C (g ^ n) * p ∈ P := hQ ▸ hzQ
    refine ((Ideal.IsPrime.mem_or_mem ‹P.IsPrime› hP).resolve_left fun h => ?_)
    simp [P, π, hs] at h
  · intro b
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨n, hn⟩ := hint b
    have h₁ : θ.toRingHom.IsIntegralElem (Ideal.Quotient.mk J (g ^ n • b)) := by
      obtain ⟨P, hP, hP'⟩ := hn
      refine ⟨P.map π, hP.map π, ?_⟩
      rw [Polynomial.eval₂_map, hθ, ← Polynomial.hom_eval₂]
      exact (congrArg _ hP').trans (map_zero _)
    have h₂ : Ideal.Quotient.mk J b =
        θ (MvPolynomial.C (s g ^ n)⁻¹) * Ideal.Quotient.mk J (g ^ n • b) := by
      rw [Algebra.smul_def, map_mul, halg, ← algebraMap_eq, θ.commutes, ← mul_assoc, ← map_mul,
        map_pow, inv_mul_cancel₀ (pow_ne_zero n hs), map_one, one_mul]
    rw [h₂]
    exact θ.toRingHom.isIntegralElem_map.mul _ h₁

end LanglandsTheory
