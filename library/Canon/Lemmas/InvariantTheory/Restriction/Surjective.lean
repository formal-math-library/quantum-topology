/-
Restriction of invariant polynomials to a subspace that meets almost every orbit.
-/
import Canon.Lemmas.InvariantTheory.Restriction.GenericPoint
import Canon.Lemmas.InvariantTheory.Restriction.LinearPullback
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Chevalley restriction: injectivity and surjectivity

Let a group act linearly on `ι → k`, let `j : (κ → k) → (ι → k)` be linear, and let `Φ` and `p` be
polynomial families with `Φ z` in the orbit of `j (p z)` and both substitutions injective.
Then an invariant polynomial is determined by its pullback along `j`.  If moreover two points of
`κ → k` off a hypersurface with images in one orbit are related by a family `τ` of maps of
`κ → k`, a polynomial invariant under `τ` that is integral over the restrictions of the invariants
is such a restriction: it defines a function on almost all of `ι → k` with one value at each point
that is integral over the polynomials, hence a polynomial, as the characteristic is zero and the
polynomial ring is integrally closed.

## Main results

* `MvPolynomial.eq_zero_of_linearPullback_eq_zero`: injectivity.
* `MvPolynomial.exists_mem_pointInvariants_linearPullback_eq`: surjectivity.
-/

namespace MvPolynomial

variable {k : Type*} [Field k] {ι κ σ : Type*} [Fintype ι] [Fintype κ]
  {Γ : Type*} [Group Γ] {ρ : Representation k Γ (ι → k)} {j : (κ → k) →ₗ[k] (ι → k)}
  {Φ : ι → MvPolynomial σ k} {p : κ → MvPolynomial σ k}

omit [Fintype ι] in
/-- Along the parametrisation, an invariant polynomial agrees with its pullback. -/
theorem aeval_eq_aeval_linearPullback [Infinite k]
    (hfib : ∀ z, ∃ g, ρ g (j fun l => eval z (p l)) = fun i => eval z (Φ i))
    {F : MvPolynomial ι k} (hF : F ∈ pointInvariants ρ) :
    aeval Φ F = aeval p (linearPullback j F) := funext fun z => by
  obtain ⟨g, hg⟩ := hfib z
  rw [eval_aeval_apply, eval_aeval_apply, eval_linearPullback, ← hg, hF g]

omit [Fintype ι] in
/-- An invariant polynomial that vanishes on the subspace vanishes. -/
theorem eq_zero_of_linearPullback_eq_zero [Infinite k] (hΦ : Function.Injective (aeval (R := k) Φ))
    (hfib : ∀ z, ∃ g, ρ g (j fun l => eval z (p l)) = fun i => eval z (Φ i))
    {F : MvPolynomial ι k} (hF : F ∈ pointInvariants ρ) (h0 : linearPullback j F = 0) : F = 0 :=
  hΦ <| by rw [aeval_eq_aeval_linearPullback hfib hF, h0, map_zero, map_zero]

open Polynomial in
/-- A polynomial on the subspace that is invariant and integral over the restricted invariants is
the restriction of an invariant polynomial. -/
theorem exists_mem_pointInvariants_linearPullback_eq [IsAlgClosed k] [CharZero k] [Finite σ]
    (hΦ : Function.Injective (aeval (R := k) Φ)) (hp : Function.Injective (aeval (R := k) p))
    (hfib : ∀ z, ∃ g, ρ g (j fun l => eval z (p l)) = fun i => eval z (Φ i))
    {W : Type*} (τ : W → (κ → k) → κ → k) {Δ : MvPolynomial κ k} (hΔ : Δ ≠ 0)
    (hconj : ∀ g x y, eval x Δ ≠ 0 → ρ g (j x) = j y → ∃ w, τ w x = y)
    {f : MvPolynomial κ k} (hf : ∀ w x, eval (τ w x) f = eval x f)
    (hint : IsIntegral ((pointInvariants ρ).map (linearPullback j)) f) :
    ∃ F ∈ pointInvariants ρ, linearPullback j F = f := by
  let φ : MvPolynomial ι k →ₐ[k] MvPolynomial σ k := aeval Φ
  let _ : Algebra (MvPolynomial ι k) (MvPolynomial σ k) := φ.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial ι k) (MvPolynomial σ k) :=
    IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  have : FaithfulSMul (MvPolynomial ι k) (MvPolynomial σ k) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hΦ
  set f' := aeval p f with hf'def
  -- the pulled back polynomial is integral over the polynomial ring
  have hf' : IsIntegral (MvPolynomial ι k) f' := by
    obtain ⟨q, hq, hq0⟩ := hint
    let ψ : (pointInvariants ρ).map (linearPullback j) →+* MvPolynomial σ k :=
      (aeval p).toRingHom.comp
        ((pointInvariants ρ).map (linearPullback j)).val.toRingHom
    obtain ⟨P, hP, -, hPm⟩ := lifts_and_natDegree_eq_and_monic
      (f := algebraMap (MvPolynomial ι k) (MvPolynomial σ k)) (p := q.map ψ) (by
        rw [lifts_iff_coeff_lifts]
        intro n
        obtain ⟨F, hF, hFn⟩ := Subalgebra.mem_map.1 (q.coeff n).2
        refine ⟨F, ?_⟩
        simp only [RingHom.algebraMap_toAlgebra, Polynomial.coeff_map]
        change aeval Φ F = aeval p ((q.coeff n : MvPolynomial κ k))
        rw [aeval_eq_aeval_linearPullback hfib hF, hFn]) (hq.map _)
    refine ⟨P, hPm, ?_⟩
    rw [← Polynomial.eval_map, hP, Polynomial.eval_map]
    have h := congrArg (aeval (R := k) p) hq0
    rw [map_zero] at h
    rw [← h]
    exact (Polynomial.hom_eval₂ _ _ (aeval p).toRingHom _).symm
  set P := minpoly (MvPolynomial ι k) f' with hPdef
  have hPm : P.Monic := minpoly.monic hf'
  -- the algebra it generates
  let ψ : AdjoinRoot P →ₐ[k] MvPolynomial σ k := AdjoinRoot.liftAlgHom P φ f' (minpoly.aeval _ f')
  have hψmk : ∀ g, ψ (AdjoinRoot.mk P g) = Polynomial.aeval f' g := fun g =>
    AdjoinRoot.liftAlgHom_mk _ _ _ _ g
  have hψ : Function.Injective ψ := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    induction x using AdjoinRoot.induction_on with
    | ih g =>
      rw [hψmk] at hx
      exact AdjoinRoot.mk_eq_zero.2 (minpoly.isIntegrallyClosed_dvd hf' hx)
  have : IsDomain (AdjoinRoot P) := hψ.isDomain ψ
  have : Module.Finite (MvPolynomial ι k) (AdjoinRoot P) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis' hPm).basis
  have : Algebra.FiniteType k (AdjoinRoot P) :=
    Algebra.FiniteType.trans (S := MvPolynomial ι k) inferInstance inferInstance
  obtain ⟨a, ha, hlift⟩ := ψ.exists_forall_exists_comp_eq hψ (b := aeval p Δ)
    fun h => hΔ (hp (h.trans (map_zero _).symm))
  obtain ⟨N, hN, hN0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Ideal.comap_ne_bot_of_integral_mem (R := MvPolynomial ι k) ha
      (Ideal.mem_span_singleton_self a) (Algebra.IsIntegral.isIntegral a))
  -- over almost every point each root has a regular preimage
  have key : ∀ v c, eval v N ≠ 0 → (P.map (eval v)).IsRoot c →
      ∃ z, (fun i => eval z (Φ i)) = v ∧ eval z f' = c ∧ eval z (aeval p Δ) ≠ 0 := by
    intro v c hv hc
    let χ : AdjoinRoot P →ₐ[k] k := AdjoinRoot.liftAlgHom P (MvPolynomial.aeval v) c (by
      rw [Polynomial.IsRoot, Polynomial.eval_map] at hc
      exact hc)
    have hχ : ∀ F, χ (algebraMap (MvPolynomial ι k) _ F) = eval v F := fun F => by
      rw [AdjoinRoot.algebraMap_eq]
      exact AdjoinRoot.liftAlgHom_of _ _ _ _ F
    obtain ⟨θ, hθ, hθΔ⟩ := hlift χ fun h => hv <| by
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 hN
      rw [← hχ, hb, map_mul, h, zero_mul]
    have hθz : ∀ F, θ F = eval (fun s => θ (X s)) F := fun F => by
      conv_lhs => rw [aeval_unique θ]
      rfl
    refine ⟨fun s => θ (X s), _root_.funext fun i => ?_, ?_, by rwa [← hθz]⟩
    · have h := DFunLike.congr_fun hθ (algebraMap (MvPolynomial ι k) _ (X i))
      rw [AlgHom.comp_apply, hχ, eval_X] at h
      rw [← hθz, ← h, AdjoinRoot.algebraMap_eq,
        show ψ (AdjoinRoot.of P (X i)) = φ (X i) from AdjoinRoot.liftAlgHom_of _ _ _ _ _, aeval_X]
    · have h := DFunLike.congr_fun hθ (AdjoinRoot.root P)
      rw [AlgHom.comp_apply] at h
      rw [← hθz]
      rw [show ψ (AdjoinRoot.root P) = f' from AdjoinRoot.liftAlgHom_root _ _ _ _,
        show χ (AdjoinRoot.root P) = c from AdjoinRoot.liftAlgHom_root _ _ _ _] at h
      exact h
  -- two regular preimages of one point have one value
  have huniq : ∀ z z', (fun i => eval z (Φ i)) = (fun i => eval z' (Φ i)) →
      eval z (aeval p Δ) ≠ 0 → eval z f' = eval z' f' := by
    intro z z' hzz hz
    obtain ⟨g, hg⟩ := hfib z
    obtain ⟨g', hg'⟩ := hfib z'
    rw [eval_aeval_apply] at hz
    obtain ⟨w, hw⟩ := hconj (g'⁻¹ * g) _ (fun l => eval z' (p l)) hz (by
      rw [map_mul, Module.End.mul_apply, hg, hzz, ← hg', Representation.inv_self_apply])
    rw [hf'def, eval_aeval_apply, eval_aeval_apply, ← hw, hf w]
  -- so it is a multiple of the second coefficient
  let F : MvPolynomial ι k := C (-(P.natDegree : k)⁻¹) * P.nextCoeff
  have hd : (P.natDegree : k) ≠ 0 := Nat.cast_ne_zero.2 (minpoly.natDegree_pos hf').ne'
  have hFf : aeval Φ F = f' := by
    refine mul_left_cancel₀ (fun h => hN0 (hΦ (h.trans (map_zero _).symm)))
      (funext fun z => ?_ : aeval Φ N * aeval Φ F = aeval Φ N * f')
    rw [map_mul (eval z), map_mul (eval z)]
    by_cases hz : eval z (aeval Φ N) = 0
    · rw [hz, zero_mul, zero_mul]
    congr 1
    rw [eval_aeval_apply] at hz
    rw [eval_aeval_apply]
    set v := fun i => eval z (Φ i)
    have hroot : (P.map (eval v)).IsRoot (eval z f') := by
      rw [Polynomial.IsRoot, Polynomial.eval_map]
      have h := congrArg (eval z) (minpoly.aeval (MvPolynomial ι k) f')
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero] at h
      rwa [show (eval z).comp (algebraMap (MvPolynomial ι k) (MvPolynomial σ k)) = eval v from
        RingHom.ext fun G => eval_aeval_apply Φ z G] at h
    have hall : ∀ c ∈ (P.map (eval v)).roots, c = eval z f' := fun c hc => by
      obtain ⟨z₁, h₁, h₁c, h₁Δ⟩ := key v c hz ((mem_roots (hPm.map _).ne_zero).1 hc)
      exact h₁c.symm.trans (huniq z₁ z h₁ h₁Δ)
    have hsum := (IsAlgClosed.splits (P.map (eval v))).nextCoeff_eq_neg_sum_roots_of_monic
      (hPm.map _)
    rw [Multiset.eq_replicate_card.2 hall, Multiset.sum_replicate,
      IsAlgClosed.card_roots_eq_natDegree, hPm.natDegree_map, nsmul_eq_mul,
      Polynomial.nextCoeff_map_eq_of_isUnit_leadingCoeff _ (by rw [hPm]; exact isUnit_one)] at hsum
    rw [map_mul, eval_C, hsum]
    field_simp
  have hval : ∀ z, eval (fun i => eval z (Φ i)) F = eval (fun l => eval z (p l)) f := fun z => by
    rw [← eval_aeval_apply, hFf, hf'def, eval_aeval_apply]
  have hinv : F ∈ pointInvariants ρ := by
    intro g v
    have h0 : N * linearPullback (ρ g) N * (linearPullback (ρ g) F - F) = 0 := by
      refine funext fun w => ?_
      simp only [map_mul, map_sub, map_zero, eval_linearPullback]
      by_cases h₁ : eval w N = 0
      · simp [h₁]
      by_cases h₂ : eval (ρ g w) N = 0
      · simp [h₂]
      have hroot : ∀ u, eval u N ≠ 0 → ∃ z, (fun i => eval z (Φ i)) = u ∧
          eval z (aeval p Δ) ≠ 0 := fun u hu => by
        obtain ⟨c, hc⟩ := IsAlgClosed.exists_root (P.map (eval u)) (by
          rw [degree_eq_natDegree (hPm.map _).ne_zero, hPm.natDegree_map]
          exact_mod_cast (minpoly.natDegree_pos hf').ne')
        obtain ⟨z, h, -, h'⟩ := key u c hu hc
        exact ⟨z, h, h'⟩
      obtain ⟨z₁, rfl, hz₁⟩ := hroot w h₁
      obtain ⟨z₂, hz₂', -⟩ := hroot _ h₂
      obtain ⟨g₁, hg₁⟩ := hfib z₁
      obtain ⟨g₂, hg₂⟩ := hfib z₂
      rw [eval_aeval_apply] at hz₁
      obtain ⟨w', hw'⟩ := hconj (g₂⁻¹ * g * g₁) _ (fun l => eval z₂ (p l)) hz₁ (by
        rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hg₁, ← hz₂', ← hg₂,
          Representation.inv_self_apply])
      rw [← hz₂', hval, hval, ← hw', hf w', sub_self, mul_zero]
    have hne : N * linearPullback (ρ g) N ≠ 0 := mul_ne_zero hN0 fun h => hN0 <| funext fun w => by
      have := congrArg (eval (ρ g⁻¹ w)) h
      simpa using this
    have := congrArg (eval v) ((mul_eq_zero.1 h0).resolve_left hne)
    simpa [sub_eq_zero] using this
  exact ⟨F, hinv, hp ((aeval_eq_aeval_linearPullback hfib hinv).symm.trans hFf)⟩

end MvPolynomial
