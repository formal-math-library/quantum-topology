/-
Finite quotients of a hyperbolic manifold group in which different cusps are not conjugate.
-/
import Canon.Bridge.Proofs.Hyperbolic.GeneralizedSurgery
import Canon.Lemmas.FurtherProofs.UniversalPairing.Tori.DerivativeQuotients

/-!
# Different cusps are not conjugate in finite quotients

Let `Γ` be the group of a hyperbolic manifold with torus cusps.  The hyperbolic structure can be
deformed so that the meridian of one cusp becomes loxodromic, with traces that change with speed
one, while the elements of the other cusps stay parabolic.  So powers of the meridian are conjugate
to no elements of the other cusps in finite quotients of `Γ` at almost all primes, in which the
elements of all cusps have order dividing the prime.

## Main results

* `UniversalPairing.exists_quotient_not_conj_meridian`
-/

open Matrix Filter Topology
open scoped MatrixGroups

namespace UniversalPairing

open Canon Canon.UpperHalfSpace3

variable {ι : Type*} [Fintype ι] {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {g : ι → SL(2, ℂ)} {h : ι → ℝ} {m l : ι → Γ} {τ : ι → ℂ}

/-- Powers of the meridian of a cusp are not conjugate to elements of other cusps in finite
quotients at almost all primes, in which the elements of the cusps have order dividing the prime. -/
theorem exists_quotient_not_conj_meridian [Group.FG Γ] (hD : IsCuspData Γ g h m l τ)
    (hΓ : IsUniformizingGroup Γ (MulAction.orbitRel.Quotient Γ UpperHalfSpace3))
    (hor : ∀ γ : Γ, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1) (i : ι) {a : ℕ} (ha : a ≠ 0) :
    ∃ N : ℕ, ∀ p : ℕ, p.Prime → N ≤ p → ∃ K : Subgroup Γ, K.Normal ∧ K.FiniteIndex ∧
      (∀ j, ∀ γ ∈ Subgroup.closure {m j, l j}, γ ^ p ∈ K) ∧
      ∀ j ≠ i, ∀ δ ∈ Subgroup.closure {m j, l j}, ∀ γ, γ * δ * γ⁻¹ * (m i ^ a)⁻¹ ∉ K := by
  classical
  obtain ⟨K, ρ, U, ε, -, -, -, hU, hU0, -, hK0, hK, hρ, htr, -⟩ :=
    hD.exists_deformedStructures (𝕜 := ℂ) hΓ
      (CoreCover.actsLinearly_complex fun γ => (hor γ).imp fun _ => Eq.symm)
  have hB : ∀ γ : Γ, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1 ∧
      (A.1.trace ^ 2 = 4 → A.1.trace = 2) := fun γ => by
    obtain ⟨A, hA⟩ := hor γ
    by_cases h2 : A.1.trace = -2
    · exact ⟨-A, (toIsometryEquiv_neg A).trans hA, fun _ => by
        rw [SpecialLinearGroup.coe_neg, trace_neg, h2, neg_neg]⟩
    · refine ⟨A, hA, fun h4 => ?_⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h4.trans (by norm_num : (4 : ℂ) = 2 ^ 2)) with h' | h'
      · exact h'
      · exact absurd h' h2
  choose B hB hB2 using hB
  have h0 : translationMatrix 0 = 1 := by
    have h0 := translationMatrix_add 0 0
    rwa [add_zero, left_eq_mul] at h0
  have hT : ∀ i w, (g i * translationMatrix w * (g i)⁻¹).1.trace = 2 := fun i w => by
    rw [SpecialLinearGroup.coe_mul, trace_mul_comm, ← SpecialLinearGroup.coe_mul,
      inv_mul_cancel_left, translationMatrix_coe, trace_fin_two_of]
    norm_num
  have hpar : ∀ i (γ : Γ) w, (∀ p, γ • g i • p = g i • translationMatrix w • p) →
      B γ = g i * translationMatrix w * (g i)⁻¹ := fun i γ w hγ => by
    have h1 : toIsometryEquiv (B γ) = toIsometryEquiv (g i * translationMatrix w * (g i)⁻¹) := by
      refine IsometryEquiv.ext fun p => ?_
      rw [hB, toIsometryEquiv_apply, mul_smul, mul_smul, ← hγ, smul_inv_smul]
      rfl
    rcases eq_or_eq_neg_of_toIsometryEquiv_eq h1 with h' | h'
    · exact h'
    · have h2 := hB2 γ (by rw [h', SpecialLinearGroup.coe_neg, trace_neg, hT]; norm_num)
      rw [h', SpecialLinearGroup.coe_neg, trace_neg, hT] at h2
      norm_num at h2
  let e := ContinuousLinearMap.single ℂ (fun _ : ι => ℂ) i
  have he : ∀ᶠ s in 𝓝 (0 : ℂ), e s ∈ U :=
    e.continuous.continuousAt.eventually (by rw [map_zero]; exact hU.mem_nhds hU0)
  let A : ℂ → Γ → SL(2, ℂ) := fun s γ => K (e s) γ * B γ
  have hAρ : ∀ s, e s ∈ U → ∀ γ, toIsometryEquiv (A s γ) = ρ (e s) γ := fun s hs γ => by
    refine IsometryEquiv.ext fun p => ?_
    rw [hρ _ hs, toIsometryEquiv_apply, mul_smul]
    exact congrArg (K (e s) γ • ·) (congrArg (· p) (hB γ))
  have hA0 : ∀ γ, A 0 γ = B γ := fun γ => by
    simp only [A, map_zero, hK0, one_mul]
  have hA : ∀ᶠ s in 𝓝 0, ∀ γ δ, A s (γ * δ) = A s γ * A s δ ∨ A s (γ * δ) = -(A s γ * A s δ) := by
    filter_upwards [he] with s hs γ δ
    refine eq_or_eq_neg_of_toIsometryEquiv_eq ?_
    rw [hAρ s hs, map_mul, map_mul, hAρ s hs, hAρ s hs]
  have hAt : ∀ k, ∀ᶠ s in 𝓝 0, (A s (m k)).1.trace = 2 + e 1 k * s := fun k => by
    filter_upwards [he] with s hs
    simp only [A]
    rw [hpar k (m k) 1 (hD.meridian_smul k), htr _ hs,
      show e s = s • e 1 by rw [← map_smul, smul_eq_mul, mul_one], Pi.smul_apply, smul_eq_mul,
      mul_comm]
  have hAm : HasDerivAt (fun s => (A s (m i)).1.trace) 1 0 := by
    refine HasDerivAt.congr_of_eventuallyEq (f := fun s => 2 + e 1 i * s) ?_ (hAt i)
    simpa [e] using (hasDerivAt_id (0 : ℂ)).const_add 2
  have hAm0 : (A 0 (m i)).1.trace = 2 := by
    rw [hA0, hpar i (m i) 1 (hD.meridian_smul i), hT]
  have hd : ∀ γ p q, DifferentiableAt ℂ (fun s => (A s γ).1 p q) 0 := fun γ p q => by
    have h1 : ∀ r, DifferentiableAt ℂ (fun s => K (e s) γ p r) 0 := fun r =>
      DifferentiableAt.comp (f := e) (g := fun z => K z γ p r) 0
        (by rw [map_zero]; exact (hK γ p r 0 hU0).differentiableAt) e.differentiableAt
    refine DifferentiableAt.congr_of_eventuallyEq (f := fun s => ∑ r, K (e s) γ p r * B γ r q)
      (.fun_sum fun r _ => (h1 r).mul_const _) (.of_forall fun s => ?_)
    exact mul_apply
  -- the elements of a cusp are translations
  have hw : ∀ k, ∀ γ ∈ Subgroup.closure {m k, l k},
      ∃ w, ∀ p : UpperHalfSpace3, γ • g k • p = g k • translationMatrix w • p := fun k γ hγ => by
    induction hγ using Subgroup.closure_induction with
    | mem γ hγ =>
      rcases hγ with rfl | rfl
      · exact ⟨1, hD.meridian_smul k⟩
      · exact ⟨τ k, hD.longitude_smul k⟩
    | one => exact ⟨0, fun p => by rw [h0, one_smul, one_smul]⟩
    | mul γ δ _ _ hγ hδ =>
      obtain ⟨v, hv⟩ := hγ
      obtain ⟨w, hw⟩ := hδ
      exact ⟨v + w, fun p => by rw [mul_smul, hw, hv, translationMatrix_add, mul_smul]⟩
    | inv γ _ hγ =>
      obtain ⟨w, hw⟩ := hγ
      refine ⟨-w, fun p => ?_⟩
      rw [inv_smul_eq_iff, hw, ← mul_smul (translationMatrix w), ← translationMatrix_add,
        add_neg_cancel, h0, one_smul]
  -- the elements of the other cusps stay parabolic
  have hstay : ∀ j ≠ i, ∀ δ ∈ Subgroup.closure {m j, l j},
      HasDerivAt (fun s => (A s δ).1.trace ^ 2) 0 0 := fun j hj δ hδ => by
    obtain ⟨w, hw⟩ := hw j δ hδ
    have hδm : δ * m j = m j * δ := Subtype.ext <| IsometryEquiv.ext fun p => by
      have h1 : ∀ q : UpperHalfSpace3, (δ * m j) • g j • q = (m j * δ) • g j • q := fun q => by
        rw [mul_smul, mul_smul, hD.meridian_smul, hw, hw, hD.meridian_smul,
          ← mul_smul (translationMatrix w), ← mul_smul (translationMatrix 1),
          ← translationMatrix_add, ← translationMatrix_add, add_comm]
      have h2 := h1 ((g j)⁻¹ • p)
      rwa [smul_inv_smul] at h2
    obtain ⟨p, q, hpq⟩ : ∃ p q, (A 0 (m j)).1 p q ≠ (1 : Matrix (Fin 2) (Fin 2) ℂ) p q := by
      by_contra! h1
      have h2 : A 0 (m j) = 1 := Subtype.ext (Matrix.ext h1)
      rw [hA0, hpar j (m j) 1 (hD.meridian_smul j), mul_inv_eq_one, mul_eq_left] at h2
      have h3 := congrFun (congrFun (congrArg Subtype.val h2) 0) 1
      simp [translationMatrix_coe] at h3
    refine (hasDerivAt_const (0 : ℂ) (4 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [hA, (hd (m j) p q).continuousAt.eventually_ne hpq, hAt j] with s hs hne ht
    refine trace_sq_eq_four (M := A s (m j)) ?_ (fun h => hne (by rw [h]; rfl)) ?_
    · rw [ht]
      simp [e, hj]
    · rcases hs δ (m j) with h1 | h1 <;> rcases hs (m j) δ with h2 | h2 <;> rw [hδm, h2] at h1
      · exact .inl h1.symm
      · exact .inr h1.symm
      · exact .inr (neg_eq_iff_eq_neg.1 h1.symm)
      · exact .inl (neg_injective h1.symm)
  obtain ⟨N, hN⟩ := exists_quotient_of_hasDerivAt hA hd (hasDerivAt_trace_pow_sq hA hAm hAm0 a)
    (by simpa using ha)
  refine ⟨N, fun p hp hNp => ?_⟩
  obtain ⟨L, hL, hL', hu, hL''⟩ := hN p hp hNp
  refine ⟨L, ‹_›, hL', fun k γ hγ => hu γ ?_, fun j hj δ hδ => hL'' δ (hstay j hj δ hδ)⟩
  obtain ⟨w, hw⟩ := hw k γ hγ
  rw [hA0, hpar k γ w hw, hT]
  norm_num

end UniversalPairing
