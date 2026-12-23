/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Unicity.Density
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Tuples of vectors with a combination that satisfies equations over a curve

Let `N` be a space of vectors over the function field `K` of a curve, given by the equations of a
matrix of functions `M`.  The tuples of constant vectors with a combination that satisfies the
equations at some point of the curve are the values of one generic tuple, so the polynomials that
vanish at the generic tuple form a prime ideal, and it is not zero if `N` is small.

## Main definitions

* `TwistedModuli.genericTuple`: the generic tuple of vectors with a combination in `N`.
* `TwistedModuli.genericIdeal`: the polynomials that vanish there.

## Main results

* `TwistedModuli.genericIdeal_ne_bot`: the ideal is not zero.
* `TwistedModuli.eval_eq_zero_of_mem_genericIdeal`: its members vanish at the tuples with a
  combination that satisfies the equations at a point.
* `TwistedModuli.exists_valuationSubring_of_forall_mem_genericIdeal`: tuples at which they vanish
  are limits of such tuples.
-/

open MvPolynomial Matrix

noncomputable section

namespace TwistedModuli

universe u

/-! ### Matrices of functions -/

/-- **A matrix of functions with independent columns at every point has a left inverse.** -/
theorem exists_mul_eq_one_of_forall {k B : Type*} [Field k] [IsAlgClosed k] [CommRing B]
    [Algebra k B] [Algebra.FiniteType k B] {n m : ℕ} {M : Matrix (Fin n) (Fin m) B}
    (hM : ∀ x : B →ₐ[k] k, Function.Injective (M.map x).mulVec) :
    ∃ T : Matrix (Fin m) (Fin n) B, T * M = 1 := by
  let e (Q : Matrix (Fin m) (Fin n) k) : B := (Q.map (algebraMap k B) * M).det
  have h1 : Ideal.span (Set.range e) = ⊤ := by
    by_contra h0
    obtain ⟨J, hJ, hle⟩ := Ideal.exists_le_maximal _ h0
    obtain ⟨x, hx⟩ := Unicity.exists_algHom_ker_eq (k := k) J
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (toLin' (M.map x))
      (LinearMap.ker_eq_bot.2 (hM x))
    let Q : Matrix (Fin m) (Fin n) k := LinearMap.toMatrix' g
    have hQ : Q * M.map x = 1 := by
      rw [← LinearMap.toMatrix'_id, ← hg, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin']
    have h2 : x (e Q) = 0 := by
      have : e Q ∈ J := hle (Ideal.subset_span ⟨Q, rfl⟩)
      rwa [← hx] at this
    have h3 : x (e Q) = 1 := by
      rw [AlgHom.map_det, AlgHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_map,
        ← det_one (n := Fin m) (R := k), ← hQ]
      congr 2
      ext i j
      exact x.commutes _
    exact one_ne_zero (h3.symm.trans h2)
  suffices h : ∀ b ∈ Ideal.span (Set.range e), ∃ T : Matrix (Fin m) (Fin n) B, T * M = b • 1 by
    obtain ⟨T, hT⟩ := h 1 (h1 ▸ Submodule.mem_top)
    exact ⟨T, hT.trans (one_smul _ _)⟩
  intro b hb
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨Q, rfl⟩ := hb
    exact ⟨adjugate (Q.map (algebraMap k B) * M) * Q.map (algebraMap k B), by
      rw [Matrix.mul_assoc, adjugate_mul]⟩
  | zero => exact ⟨0, by simp⟩
  | add b b' _ _ h h' =>
    obtain ⟨T, hT⟩ := h
    obtain ⟨T', hT'⟩ := h'
    exact ⟨T + T', by rw [Matrix.add_mul, hT, hT', add_smul]⟩
  | smul r b _ h =>
    obtain ⟨T, hT⟩ := h
    exact ⟨r • T, by rw [Matrix.smul_mul, hT, smul_smul, smul_eq_mul]⟩

/-- **Solutions of equations at a point** are values of solutions, if the equations are independent
at the point. -/
theorem exists_mulVec_eq_zero {k B : Type*} [Field k] [CommRing B] [Algebra k B] {n h : ℕ}
    {M : Matrix (Fin n) (Fin h) B} {x : B →ₐ[k] k} (hM : Function.Surjective (M.map x).mulVec)
    {v : Fin h → k} (hv : M.map x *ᵥ v = 0) : ∃ w : Fin h → B, M *ᵥ w = 0 ∧ x ∘ w = v := by
  obtain ⟨P, hP⟩ := mulVec_surjective_iff_exists_right_inverse.1 hM
  let P' : Matrix (Fin h) (Fin n) B := P.map (algebraMap k B)
  let v' : Fin h → B := algebraMap k B ∘ v
  have hP' : (M * P').map x = 1 := by
    rw [Matrix.map_mul, Matrix.map_map]
    convert! hP using 2
    ext i l
    exact x.commutes _
  have hv' : x ∘ v' = v := funext fun l => x.commutes _
  refine ⟨(M * P').det • v' - P' *ᵥ ((M * P').adjugate *ᵥ (M *ᵥ v')), ?_, ?_⟩
  · rw [mulVec_sub, mulVec_smul, mulVec_mulVec, mulVec_mulVec, mul_adjugate, smul_mulVec,
      one_mulVec, sub_self]
  · have hx {p q : ℕ} (Q : Matrix (Fin p) (Fin q) B) (u : Fin q → B) :
        x ∘ (Q *ᵥ u) = Q.map x *ᵥ (x ∘ u) := funext (RingHom.map_mulVec (x : B →+* k) Q u)
    ext l
    show x ((M * P').det * v' l - (P' *ᵥ ((M * P').adjugate *ᵥ (M *ᵥ v'))) l) = v l
    rw [map_sub, map_mul, AlgHom.map_det, AlgHom.mapMatrix_apply, hP', det_one, one_mul,
      show x (v' l) = v l from congrFun hv' l]
    refine (congrArg (_ - ·) (congrFun (hx P' _) l)).trans ?_
    rw [hx, hx, hv', hv, mulVec_zero, mulVec_zero, Pi.zero_apply, sub_zero]

/-- A matrix near one with a left inverse, in the sense of a valuation, has independent columns. -/
theorem eq_zero_of_valuation {L Γ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation L Γ) {h m : ℕ} {D : Matrix (Fin m) (Fin h) L} (hD : ∀ j l, v (D j l) ≤ 1)
    {t a : Matrix (Fin h) (Fin m) L} (hta : ∀ l q, v (t l q - a l q) < 1) (hDa : D * a = 1)
    {c : Fin m → L} (hc : D *ᵥ (t *ᵥ c) = 0) : c = 0 := by
  by_contra h0
  obtain ⟨q, hq⟩ := Function.ne_iff.1 h0
  have : Nonempty (Fin m) := ⟨q⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => v (c j)
  have hj0 : v (c j) ≠ 0 := fun h1 => hq ((v.zero_iff).1 (le_antisymm ((hj q).trans h1.le) zero_le))
  have h1 : c j = - ∑ l, D j l * ∑ q, (t l q - a l q) * c q := by
    have h2 : c = - (D *ᵥ ((t - a) *ᵥ c)) := by
      rw [sub_mulVec, mulVec_sub, hc, mulVec_mulVec, hDa, one_mulVec, zero_sub, neg_neg]
    exact congrFun h2 j
  refine lt_irrefl (v (c j)) ?_
  conv_lhs => rw [h1, Valuation.map_neg]
  refine v.map_sum_lt hj0 fun l _ => ?_
  rw [map_mul]
  refine (mul_le_of_le_one_left' (hD j l)).trans_lt (v.map_sum_lt hj0 fun q _ => ?_)
  rw [map_mul]
  exact (mul_le_mul_right (hj q) _).trans_lt (mul_lt_of_lt_one_left (zero_lt_iff.2 hj0) (hta l q))

/-- A ring with a map to a field and a point that is zero on its kernel has a valuation ring in the
field that dominates it at the point. -/
theorem exists_valuationSubring {k P L : Type*} [Field k] [CommRing P] [Field L] (ψ : P →+* L)
    (ev : P →+* k) (h : ∀ p, ψ p = 0 → ev p = 0) :
    ∃ O : ValuationSubring L, ∀ p, ψ p ∈ O ∧ (ev p = 0 → O.valuation (ψ p) < 1) := by
  let J : Ideal P := RingHom.ker ev
  have : J.IsPrime := RingHom.ker_isPrime _
  have hψ (s : J.primeCompl) : IsUnit (ψ s) := isUnit_iff_ne_zero.2 fun hs => s.2 (h s hs)
  obtain ⟨O, hO, hO'⟩ := IsLocalRing.exists_factor_valuationRing
    (IsLocalization.lift (S := Localization.AtPrime J) hψ)
  have hP (p : P) : ψ p ∈ O := by
    have := hO (algebraMap P _ p)
    rwa [IsLocalization.lift_eq] at this
  refine ⟨O, fun p => ⟨hP p, fun hp => ?_⟩⟩
  refine (O.valuation_lt_one_iff ⟨ψ p, hP p⟩).1 fun hu => ?_
  refine (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime J) J p).1 ?_ hp
  refine isUnit_of_map_unit ((IsLocalization.lift (S := Localization.AtPrime J) hψ).codRestrict
    O.toSubring hO) _ ?_
  convert! hu using 1
  exact Subtype.ext (IsLocalization.lift_eq _ _)

/-! ### The generic tuple -/

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {h m d : ℕ}

/-- The parameters of the generic tuple. -/
abbrev GenericIndex (d h m : ℕ) : Type := Fin d ⊕ (Fin h × Fin m) ⊕ Fin m

/-- **The generic tuple** of `m + 1` vectors with a combination in the space spanned by `b`: the
first vector is the difference of a vector in this space and a combination of the others. -/
def genericTuple (b : Fin d → Fin h → K) (p : Fin h × Fin (m + 1)) :
    MvPolynomial (GenericIndex d h m) K :=
  Fin.cases (∑ i, C (b i p.1) * X (.inl i) - ∑ j, X (.inr (.inl (p.1, j))) * X (.inr (.inr j)))
    (fun j => X (.inr (.inl (p.1, j)))) p.2

/-- The polynomials with constant coefficients that vanish at the generic tuple. -/
def genericIdeal (k : Type u) [Field k] [Algebra k K] (b : Fin d → Fin h → K) (m : ℕ) :
    Ideal (MvPolynomial (Fin h × Fin (m + 1)) k) :=
  RingHom.ker (aeval (genericTuple (m := m) b) :
    _ →ₐ[k] MvPolynomial (GenericIndex d h m) K)

instance (b : Fin d → Fin h → K) : (genericIdeal k b m).IsPrime :=
  RingHom.ker_isPrime _

/-- **The ideal of the generic tuple is not zero**, as it has fewer parameters than coordinates. -/
theorem genericIdeal_ne_bot (b : Fin d → Fin h → K) (hK : Algebra.trdeg k K ≤ 1)
    (hd : d + m + 2 ≤ h) : genericIdeal k b m ≠ ⊥ := fun h0 => by
  have hinj : Function.Injective (aeval (genericTuple (m := m) b) :
      _ →ₐ[k] MvPolynomial (GenericIndex d h m) K) :=
    (RingHom.injective_iff_ker_eq_bot _).2 h0
  have h1 := trdeg_le_of_injective _ hinj
  rw [← trdeg_add_eq k K (A := MvPolynomial (GenericIndex d h m) K), trdeg_of_isDomain,
    trdeg_of_isDomain] at h1
  replace h1 := h1.trans (add_le_add_left hK _)
  simp only [Cardinal.mk_fintype, Fintype.card_prod, Fintype.card_fin, Fintype.card_sum,
    Cardinal.lift_natCast] at h1
  norm_cast at h1
  have h2 : h * (m + 1) = h * m + h := by ring
  omega

variable {N : Submodule K (Fin h → K)} (b : Module.Basis (Fin d) K N)

section Point

variable {n : ℕ} {B : Type*} [CommRing B] [Algebra k B] {j : B →ₐ[k] K} {x : B →ₐ[k] k}
  {M : Matrix (Fin n) (Fin h) B} {a : Matrix (Fin h) (Fin (m + 1)) k} {c : Fin (m + 1) → k}
  {p : MvPolynomial (Fin h × Fin (m + 1)) k}

include b

/-- The case where the first coefficient of the combination is not zero. -/
theorem eval_eq_zero_of_apply_zero_ne (hj : Function.Injective j)
    (hM : Function.Surjective (M.map x).mulVec) (hN : ∀ w, M.map j *ᵥ w = 0 → w ∈ N)
    (hp : p ∈ genericIdeal k (fun i => (b i : Fin h → K)) m) (hc : c 0 ≠ 0)
    (h0 : M.map x *ᵥ (a *ᵥ c) = 0) : eval (fun q => a q.1 q.2) p = 0 := by
  obtain ⟨w, hw, hx⟩ := exists_mulVec_eq_zero hM (v := (c 0)⁻¹ • a *ᵥ c) (by
    rw [mulVec_smul, h0, smul_zero])
  have hw' : j ∘ w ∈ N := hN _ (funext fun i =>
    ((RingHom.map_mulVec (j : B →+* K) M w i).symm.trans (congrArg j (congrFun hw i))).trans
      (map_zero j))
  let c' (i : Fin m) : k := (c 0)⁻¹ * c i.succ
  let y := b.repr ⟨_, hw'⟩
  have hy (l : Fin h) : ∑ i, y i * (b i : Fin h → K) l = j (w l) := by
    have h1 := congrArg (fun v : N => (v : Fin h → K) l) (b.sum_repr ⟨_, hw'⟩)
    rw [Submodule.coe_sum, Finset.sum_apply] at h1
    exact h1
  -- the tuple of functions
  let t (q : Fin h × Fin (m + 1)) : B :=
    Fin.cases (w q.1 - ∑ i, algebraMap k B (c' i * a q.1 i.succ))
      (fun i => algebraMap k B (a q.1 i.succ)) q.2
  have h1 : aeval t p = 0 := hj <| by
    let e : MvPolynomial (GenericIndex d h m) K →ₐ[K] K := aeval
      (Sum.elim y (Sum.elim (fun q => algebraMap k K (a q.1 q.2.succ)) fun i =>
        algebraMap k K (c' i)))
    have h2 : (e.restrictScalars k).comp (aeval (genericTuple (m := m) fun i =>
        (b i : Fin h → K))) = j.comp (aeval t) := by
      refine MvPolynomial.algHom_ext fun q => ?_
      obtain ⟨l, i⟩ := q
      induction i using Fin.cases with
      | zero => simp [genericTuple, e, t, ← hy, mul_comm]
      | succ i => simp [genericTuple, e, t]
    rw [map_zero, ← AlgHom.comp_apply, ← h2, AlgHom.comp_apply,
      show aeval (genericTuple (m := m) fun i => (b i : Fin h → K)) p = 0 from hp, map_zero]
  have ht : x.comp (aeval t) = aeval fun q => a q.1 q.2 := by
    refine MvPolynomial.algHom_ext fun q => ?_
    obtain ⟨l, i⟩ := q
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    induction i using Fin.cases with
    | zero =>
      show x (w l - ∑ i, algebraMap k B (c' i * a l i.succ)) = a l 0
      rw [map_sub, show x (w l) = _ from congrFun hx l]
      simp only [map_sum, AlgHom.commutes, Pi.smul_apply, mulVec, dotProduct,
        Fin.sum_univ_succ, smul_eq_mul, c', Algebra.algebraMap_self, RingHom.id_apply, mul_add,
        Finset.mul_sum]
      rw [add_sub_assoc, ← Finset.sum_sub_distrib, Finset.sum_eq_zero, add_zero, mul_comm (a l 0),
        inv_mul_cancel_left₀ hc]
      intro i _
      ring
    | succ i => exact x.commutes _
  rw [← coe_aeval_eq_eval, RingHom.coe_coe, ← ht, AlgHom.comp_apply, h1, map_zero]

/-- **The members of the ideal vanish at the tuples** with a combination that satisfies the
equations at a point. -/
theorem eval_eq_zero_of_mem_genericIdeal [Infinite k] (hj : Function.Injective j)
    (hM : Function.Surjective (M.map x).mulVec) (hN : ∀ w, M.map j *ᵥ w = 0 → w ∈ N)
    (hp : p ∈ genericIdeal k (fun i => (b i : Fin h → K)) m) (hc : c ≠ 0)
    (h0 : M.map x *ᵥ (a *ᵥ c) = 0) : eval (fun q => a q.1 q.2) p = 0 := by
  by_cases hc0 : c 0 = 0
  swap
  · exact eval_eq_zero_of_apply_zero_ne b hj hM hN hp hc0 h0
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
  have hi0 : i ≠ 0 := by
    rintro rfl
    exact hi hc0
  -- move the tuple
  let e : Matrix (Fin h) (Fin (m + 1)) k := vecMulVec (a.col 0) (Pi.single i (c i)⁻¹)
  let f (q : Fin h × Fin (m + 1)) : Polynomial k := .C (a q.1 q.2) - .C (e q.1 q.2) * .X
  have he (r : k) : Polynomial.eval r (aeval f p) = eval (fun q => (a - r • e) q.1 q.2) p := by
    rw [← Polynomial.coe_aeval_eq_eval, ← coe_aeval_eq_eval, RingHom.coe_coe, ← AlgHom.comp_apply]
    congr 1
    exact MvPolynomial.algHom_ext fun q => by simp [f, mul_comm r]
  have hf : aeval f p = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ((Set.finite_singleton 0).infinite_compl.mono ?_)
    intro r hr
    refine (he r).trans (eval_eq_zero_of_apply_zero_ne b hj hM hN hp (c := c + Pi.single 0 r)
      (by simpa [hc0] using hr) ?_)
    convert h0 using 2
    rw [sub_mulVec, smul_mulVec, vecMulVec_mulVec, mulVec_add, mulVec_single]
    have h1 : Pi.single i (c i)⁻¹ ⬝ᵥ (c + Pi.single 0 r) = 1 := by
      rw [single_dotProduct, Pi.add_apply, Pi.single_eq_of_ne hi0, add_zero, inv_mul_cancel₀ hi]
    rw [h1]
    simp
  have := he 0
  rwa [hf, Polynomial.eval_zero, zero_smul, sub_zero, eq_comm] at this

end Point

/-- **Tuples at which the ideal vanishes are limits** of tuples with a combination that satisfies
the equations at a point: some valuation ring of the function field contains no chart at whose
points the tuple is independent. -/
theorem exists_valuationSubring_of_forall_mem_genericIdeal [IsAlgClosed k]
    {a : Matrix (Fin h) (Fin (m + 1)) k}
    (h0 : ∀ f ∈ genericIdeal k (fun i => (b i : Fin h → K)) m, eval (fun q => a q.1 q.2) f = 0) :
    ∃ O : ValuationSubring K, (∀ r : k, algebraMap k K r ∈ O) ∧
      ∀ {B : Type u} [CommRing B] [Algebra k B] [Algebra.FiniteType k B] {n : ℕ} (j : B →ₐ[k] K)
        (M : Matrix (Fin n) (Fin h) B), (∀ r, j r ∈ O) → (∀ v ∈ N, M.map j *ᵥ v = 0) →
          ∃ x : B →ₐ[k] k, ¬ Function.Injective (M.map x * a).mulVec := by
  let g : MvPolynomial (Fin h × Fin (m + 1)) k →ₐ[k] MvPolynomial (GenericIndex d h m) K :=
    aeval (genericTuple (m := m) fun i => (b i : Fin h → K))
  let L := FractionRing (MvPolynomial (GenericIndex d h m) K)
  obtain ⟨O, hO⟩ := exists_valuationSubring
    ((algebraMap (MvPolynomial (GenericIndex d h m) K) L).comp g.toRingHom)
    (eval fun q => a q.1 q.2) fun p hp =>
      h0 p ((map_eq_zero_iff _
        (IsFractionRing.injective (MvPolynomial (GenericIndex d h m) K) L)).1 hp)
  let γ : K →+* L := (algebraMap (MvPolynomial (GenericIndex d h m) K) L).comp C
  have hγ (r : k) : algebraMap (MvPolynomial (GenericIndex d h m) K) L (g (C r)) =
      γ (algebraMap k K r) := congrArg _ (g.commutes r)
  refine ⟨O.comap γ, fun r => ?_, fun {B} _ _ _ n j M hj hM => ?_⟩
  · rw [ValuationSubring.mem_comap, ← hγ]
    exact (hO (C r)).1
  by_contra! hx
  obtain ⟨T, hT⟩ := exists_mul_eq_one_of_forall (k := k) (M := M * a.map (algebraMap k B))
    fun x => by
      convert! hx x using 2
      rw [Matrix.map_mul, Matrix.map_map]
      congr 1
      ext l i
      exact x.commutes _
  let γ' : B →+* L := γ.comp j.toRingHom
  -- the generic tuple and its combination
  let t : Matrix (Fin h) (Fin (m + 1)) L := fun l i => algebraMap _ L (g (X (l, i)))
  let c : Fin (m + 1) → L := Fin.cons 1 fun i =>
    algebraMap (MvPolynomial (GenericIndex d h m) K) L (X (.inr (.inr i)))
  have htc (l : Fin h) : (t *ᵥ c) l = ∑ i, γ ((b i : Fin h → K) l) *
      algebraMap (MvPolynomial (GenericIndex d h m) K) L (X (.inl i)) := by
    simp only [mulVec, dotProduct, t, g, Fin.sum_univ_succ, aeval_X, genericTuple, c, Fin.cons_zero,
      Fin.cons_succ, Fin.cases_zero, Fin.cases_succ, map_sub, map_sum, map_mul, mul_one]
    exact sub_add_cancel _ _
  have h1 := eq_zero_of_valuation O.valuation (D := (T * M).map γ')
    (t := t) (a := a.map fun r => γ (algebraMap k K r)) (c := c) (fun i l => ?_) (fun l q => ?_) ?_
    ?_
  · exact one_ne_zero (congrFun h1 0)
  · exact (O.valuation_le_one_iff _).2 (hj _)
  · have h2 := (hO (X (l, q) - C (a l q))).2 (by simp)
    rw [map_sub] at h2
    show O.valuation (t l q - γ (algebraMap k K (a l q))) < 1
    rw [← hγ]
    exact h2
  · have h2 := congrArg (fun M => M.map γ') hT
    rw [← Matrix.mul_assoc, Matrix.map_mul, Matrix.map_map,
      Matrix.map_one _ (map_zero _) (map_one _)] at h2
    convert! h2 using 3
    ext r
    exact congrArg γ (j.commutes r).symm
  · have h2 : M.map γ' *ᵥ (t *ᵥ c) = 0 := by
      ext i
      simp only [mulVec, dotProduct] at htc ⊢
      simp only [htc, Finset.mul_sum, Pi.zero_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun q _ => ?_
      have h3 := congrArg γ (congrFun (hM _ (b q).2) i)
      simp only [mulVec, dotProduct, map_sum, map_mul, Pi.zero_apply, map_zero] at h3
      simp only [← mul_assoc, ← Finset.sum_mul]
      exact mul_eq_zero_of_left h3 _
    rw [Matrix.map_mul, ← mulVec_mulVec, h2, mulVec_zero]

end TwistedModuli
