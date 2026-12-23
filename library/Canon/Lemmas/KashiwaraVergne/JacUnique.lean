/-
The cocycle `j` is determined by its derivative.
-/
import Canon.Lemmas.KashiwaraVergne.JacCocycle
import Canon.Lemmas.KashiwaraVergne.JacSeries

/-!
# The group cocycle that integrates the divergence

Alekseev and Torossian (Proposition 5.1) define `j` as the only map from the tangential
automorphisms to the cyclic words with `j(g h) = j(g) + g · j(h)` and with the derivative `div u` of
`j(exp (s u))` at `s = 0`.  It is the map of the closed formula `KV.jac`.

## Main results

* `KV.eqOn_jac_iff`: the two properties determine `j`.
-/

open GradedCompletion FreeAlgebra Polynomial
open Finset (range)

namespace KV

open Ass

/-- An additive polynomial without linear term vanishes. -/
theorem eval_eq_zero_of_additive {K : Type*} [Field K] [CharZero K] {p : K[X]}
    (h : ∀ s t, p.eval (s + t) = p.eval s + p.eval t) (h0 : p.derivative.eval 0 = 0) (s : K) :
    p.eval s = 0 := by
  have : Infinite K := .of_injective _ (Nat.cast_injective (R := K))
  have h1 (t : K) : p.derivative.eval t = 0 := by
    have h2 : p.comp (X + C t) = p + C (p.eval t) := Polynomial.funext fun s => by simp [h]
    have h3 := congrArg (fun q => q.derivative.eval 0) h2
    simpa [derivative_comp, h0] using h3
  have h2 : p.derivative = 0 := Polynomial.funext fun t => by rw [h1, eval_zero]
  have h3 := eq_C_of_natDegree_eq_zero (derivative_eq_zero.1 h2)
  have h4 := h 0 0
  rw [h3] at h4 ⊢
  simpa using h4

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- A class whose coefficients at the cyclic words shorter than `N` vanish is the class of a series
which starts in degree `N`. -/
theorem tr.exists_mem_degreeGE_mk_eq {N : ℕ} {f : Ass K (Fin n)}
    (h : ∀ w : List (Fin n), w ≠ [] → w.length < N →
      ∑ i ∈ range w.length, coeff (w.rotate i) f = 0) :
    ∃ g ∈ degreeGE (gradedPart K (Fin n)) N, tr.mk f = tr.mk g := by
  obtain ⟨g, hg⟩ := Ass.exists_coeff_eq (K := K) fun w : List (Fin n) =>
    if w.length < N then 0 else coeff w f
  refine ⟨g, mem_degreeGE_iff_coeff.2 fun w hw => by rw [hg, if_pos hw], sub_eq_zero.1 ?_⟩
  rw [← map_sub, tr.mk_eq_zero_iff_sum_coeff_rotate]
  intro w hw
  simp only [map_sub, hg, List.length_rotate]
  split_ifs with hN
  · simpa using h w hw hN
  · simp

omit [CharZero K] in
/-- The coefficient of a cyclic word. -/
theorem tr.exists_cyclicCoeff {w : List (Fin n)} (hw : w ≠ []) : ∃ ψ : tr K (Fin n) →ₗ[K] K,
    ∀ f, ψ (tr.mk f) = ∑ i ∈ range w.length, coeff (w.rotate i) f := by
  obtain ⟨ψ, hψ⟩ := tr.exists_lift (∑ i ∈ range w.length, coeff (K := K) (w.rotate i))
    (by
      rw [LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun i _ => by
        rw [Ass.coeff_one, if_neg (by rwa [List.rotate_eq_nil_iff])])
    fun a b => by
      rw [LinearMap.sum_apply, LinearMap.sum_apply]
      exact Ass.sum_coeff_rotate_mul_comm a b w
  exact ⟨ψ, fun f => by rw [hψ, LinearMap.sum_apply]⟩

/-- **`j` is the group cocycle that integrates the divergence.**  A map `J` from the tangential
automorphisms to the cyclic words is `j` exactly when `J(g h) = J(g) + g · J(h)` and the derivative
of `J(exp (s u))` at `s = 0` is `div u`: the coefficient of `J(exp (s u))` at every cyclic word `w`
is a polynomial in `s` whose derivative at `0` is the coefficient of `div u`. -/
theorem eqOn_jac_iff {J : (Fin n → Ass K (Fin n)) → tr K (Fin n)} :
    Set.EqOn J jac (tder K n) ↔
      (∀ a ∈ tder K n, ∀ b ∈ tder K n, ∀ c ∈ tder K n, tanExp c = tanExp a * tanExp b →
        J c = J a + tr.map (tanExp a) (J b)) ∧
      ∀ a ∈ tder K n, ∀ (w : List (Fin n)) (ψ : tr K (Fin n) →ₗ[K] K),
        (∀ f, ψ (tr.mk f) = ∑ i ∈ range w.length, coeff (w.rotate i) f) →
          ∃ p : K[X], (∀ s, ψ (J (s • a)) = p.eval s) ∧ p.derivative.eval 0 = ψ (div a) := by
  have hpoly : ∀ a ∈ tder K n, ∀ (w : List (Fin n)) (ψ : tr K (Fin n) →ₗ[K] K),
      (∀ f, ψ (tr.mk f) = ∑ i ∈ range w.length, coeff (w.rotate i) f) →
        ∃ p : K[X], (∀ s, ψ (jac (s • a)) = p.eval s) ∧ p.derivative.eval 0 = ψ (div a) := by
    intro a _ w ψ hψ
    set D := ∑ k, Ass.gen k * Ass.partialDeriv k (a k)
    refine ⟨∑ d ∈ range (w.length + 1),
      C (((d + 1).factorial : K)⁻¹ * ψ (tr.mk ((tupleDer a ^ d) D))) * X ^ (d + 1), fun s => ?_, ?_⟩
    · have h1 (m : ℕ) : (tupleDer (s • a) ^ m) (∑ k, Ass.gen k * Ass.partialDeriv k ((s • a) k)) =
          s ^ (m + 1) • (tupleDer a ^ m) D := by
        simp only [Pi.smul_apply, map_smul, mul_smul_comm, ← Finset.smul_sum, tupleDer_smul, D,
          smul_pow, LinearMap.smul_apply, smul_smul, pow_succ']
      simp only [jac, h1, hψ, Ass.coeff_sum, List.length_rotate, map_smul, smul_eq_mul,
        eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun i _ => by ring
    · rw [derivative_sum, eval_finsetSum, Finset.sum_range_succ', Finset.sum_eq_zero fun d _ => ?_]
      · simp [div_apply, -map_sum]
        rfl
      · simp
  refine ⟨fun h => ⟨fun a ha b hb c hc habc => ?_, fun a ha w ψ hψ => ?_⟩, fun ⟨h1, h2⟩ => ?_⟩
  · rw [h ha, h hb, h hc, jac_of_tanExp_eq_mul ha hb hc habc]
  · obtain ⟨p, hp, hp'⟩ := hpoly a ha w ψ hψ
    exact ⟨p, fun s => by rw [h (Submodule.smul_mem _ s ha), hp], hp'⟩
  intro a ha
  have hs (s : K) : s • a ∈ tder K n := Submodule.smul_mem _ s ha
  let D (s : K) : tr K (Fin n) := J (s • a) - jac (s • a)
  have hD (s t : K) : D (s + t) = D s + tr.map (tanExp (s • a)) (D t) := by
    have h3 : tanExp ((s + t) • a) = tanExp (s • a) * tanExp (t • a) := by
      rw [add_smul, tanExp_add_of_commute]
      rw [tupleDer_smul, tupleDer_smul]
      exact ((Commute.refl (tupleDer a)).smul_left s).smul_right t
    simp only [D]
    rw [h1 _ (hs s) _ (hs t) _ (hs _) h3, jac_of_tanExp_eq_mul (hs s) (hs t) (hs _) h3, map_sub]
    abel
  have key (N : ℕ) : ∀ w : List (Fin n), w ≠ [] → w.length < N → ∀ ψ : tr K (Fin n) →ₗ[K] K,
      (∀ f, ψ (tr.mk f) = ∑ i ∈ range w.length, coeff (w.rotate i) f) → ∀ s, ψ (D s) = 0 := by
    induction N with
    | zero => exact fun w _ h => absurd h (Nat.not_lt_zero _)
    | succ N ih =>
      intro w hw hN ψ hψ
      obtain hlt | heq := (Nat.lt_succ_iff.1 hN).lt_or_eq
      · exact ih w hw hlt ψ hψ
      obtain ⟨p, hp, hp'⟩ := h2 a ha w ψ hψ
      obtain ⟨q, hq, hq'⟩ := hpoly a ha w ψ hψ
      have hpq (s : K) : ψ (D s) = (p - q).eval s := by rw [map_sub, hp, hq, eval_sub]
      have hadd (s t : K) : ψ (D (s + t)) = ψ (D s) + ψ (D t) := by
        obtain ⟨f, hf⟩ := tr.mk_surjective (D t)
        obtain ⟨g, hg, hfg⟩ := tr.exists_mem_degreeGE_mk_eq (N := N) (f := f) fun v hv hvN => by
          obtain ⟨χ, hχ⟩ := tr.exists_cyclicCoeff (K := K) hv
          rw [← hχ, hf]
          exact ih v hv hvN χ hχ t
        rw [hD, map_add, ← hf, hfg, tr.map_mk_of_isFilteredAlgHom (isFilteredAlgHom_tanExp _), hψ,
          hψ (g)]
        refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
        refine Ass.coeff_eq_of_sub_mem_degreeGE (N := N + 1) ?_ (by rwa [List.length_rotate])
        have h4 := degreeGE_antitone (show N + 1 ≤ N + 2 by omega)
          (tanExp_sub_add_mem_degreeGE (s • a) hg)
        have h5 := Submodule.add_mem _ h4 (tupleDer_mem_degreeGE_succ (s • a) hg)
        rwa [sub_add_eq_sub_sub, sub_add_cancel] at h5
      intro s
      rw [hpq]
      refine eval_eq_zero_of_additive (fun s t => ?_) ?_ s
      · rw [← hpq, ← hpq, ← hpq, hadd]
      · rw [derivative_sub, eval_sub, hp', hq', sub_self]
  have h3 : D 1 = 0 := by
    obtain ⟨f, hf⟩ := tr.mk_surjective (D 1)
    rw [← hf, tr.mk_eq_zero_iff_sum_coeff_rotate]
    intro v hv
    obtain ⟨χ, hχ⟩ := tr.exists_cyclicCoeff (K := K) hv
    rw [← hχ, hf]
    exact key (v.length + 1) v hv (Nat.lt_succ_self _) χ hχ 1
  simpa [D, sub_eq_zero] using h3

end KV
