/-
Local coordinates on a weighted blow-up.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.BlowUpRing
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.Chart

/-!
# Local coordinates on a weighted blow-up

The weighted blow-up of local coordinates `y i` has local coordinates at each point: the function
`T`, the quotients of the `y i` by powers of `T` and the remaining coordinates, up to constants.
For a ring that agrees with the ring of the blow-up only up to powers of a function `f`, this holds
where `f` does not vanish.

## Main definitions

* `FurtherNotions.WeightFiltration.saturation R f`: what belongs to `R` up to powers of `f`.

## Main results

* `FurtherNotions.WeightFiltration.IsChart.blowUp`
-/

open LaurentPolynomial

namespace FurtherNotions.WeightFiltration

variable {A : Type*} [CommRing A]

/-- The derivation `T d/dT` of the Laurent polynomials. -/
noncomputable def eulerDerivation : Derivation A A[T;T⁻¹] A[T;T⁻¹] :=
  .mk' ((AddMonoidAlgebra.coeffLinearEquiv A).symm.toLinearMap ∘ₗ
      Finsupp.lsum A (fun n : ℤ => (n : A) • Finsupp.lsingle n) ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv A).toLinearMap) fun p q => by
    induction p using LaurentPolynomial.induction_on' with
    | add p p' hp hp' =>
      rw [add_mul, map_add, hp, hp', map_add, smul_add, add_smul]
      abel
    | C_mul_T m a =>
      induction q using LaurentPolynomial.induction_on' with
      | add q q' hq hq' =>
        rw [mul_add, map_add, hq, hq', map_add, smul_add, add_smul]
        abel
      | C_mul_T n b =>
        have h : ∀ (n : ℤ) (a : A), ((AddMonoidAlgebra.coeffLinearEquiv A).symm.toLinearMap ∘ₗ
            Finsupp.lsum A (fun n : ℤ => (n : A) • Finsupp.lsingle n) ∘ₗ
            (AddMonoidAlgebra.coeffLinearEquiv A).toLinearMap) (C a * T n) = C (n * a) * T n := by
          intro n a
          rw [← single_eq_C_mul_T, ← single_eq_C_mul_T]
          ext m
          simp [-single_eq_C_mul_T]
        rw [mul_mul_mul_comm, ← map_mul, ← T_add, h, h, h]
        simp only [smul_eq_mul, map_mul, T_add, Int.cast_add, map_add]
        ring

/-- The derivation `T d/dT` multiplies `Tⁿ` by `n`. -/
@[simp]
theorem eulerDerivation_T (n : ℤ) : eulerDerivation (T n : A[T;T⁻¹]) = C (n : A) * T n := by
  change ((AddMonoidAlgebra.coeffLinearEquiv A).symm.toLinearMap ∘ₗ
    Finsupp.lsum A (fun n : ℤ => (n : A) • Finsupp.lsingle n) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv A).toLinearMap) (.single n 1) = _
  rw [← single_eq_C_mul_T]
  ext m
  simp [-single_eq_C_mul_T]

/-- The Laurent polynomials that belong to the subalgebra `R` up to powers of `f`. -/
noncomputable def saturation (R : Subalgebra A A[T;T⁻¹]) (f : A) : Subalgebra A A[T;T⁻¹] where
  carrier := {z | ∃ n : ℕ, C (f ^ n) * z ∈ R}
  algebraMap_mem' a := ⟨0, by simpa using R.algebraMap_mem a⟩
  add_mem' := by
    rintro z w ⟨m, hz⟩ ⟨n, hw⟩
    have : C (f ^ (m + n)) * (z + w) =
        C (f ^ n) * (C (f ^ m) * z) + C (f ^ m) * (C (f ^ n) * w) := by
      rw [pow_add, map_mul]
      ring
    refine ⟨m + n, this ▸ ?_⟩
    exact add_mem (mul_mem (R.algebraMap_mem _) hz) (mul_mem (R.algebraMap_mem _) hw)
  mul_mem' := by
    rintro z w ⟨m, hz⟩ ⟨n, hw⟩
    refine ⟨m + n, ?_⟩
    rw [pow_add, map_mul, mul_mul_mul_comm]
    exact mul_mem hz hw

/-- A subalgebra is contained in its saturation. -/
theorem le_saturation (R : Subalgebra A A[T;T⁻¹]) (f : A) : R ≤ saturation R f :=
  fun z hz => ⟨0, by simpa using hz⟩

/-- If `R` is contained in the saturation of `R'`, then so is the saturation of `R`. -/
theorem saturation_le {R R' : Subalgebra A A[T;T⁻¹]} {f : A} (h : R ≤ saturation R' f) :
    saturation R f ≤ saturation R' f := by
  rintro z ⟨n, hn⟩
  obtain ⟨m, hm⟩ := h hn
  exact ⟨m + n, by rwa [pow_add, map_mul, mul_assoc]⟩

variable [Algebra ℂ A] {f : A}

/-- A derivation that maps a subalgebra into itself does so with its saturation. -/
theorem derivation_mem_saturation {D : Derivation ℂ A[T;T⁻¹] A[T;T⁻¹]} {R : Subalgebra A A[T;T⁻¹]}
    (hD : ∀ z ∈ R, D z ∈ R) {z : A[T;T⁻¹]} (hz : z ∈ saturation R f) : D z ∈ saturation R f := by
  obtain ⟨n, hn⟩ := hz
  refine saturation_le le_rfl ⟨n, ?_⟩
  have : C (f ^ n) * D z = D (C (f ^ n) * z) - z * D (C (f ^ n)) := by
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, add_sub_cancel_right]
  rw [this]
  exact sub_mem (le_saturation R f (hD _ hn))
    (mul_mem ⟨n, hn⟩ (le_saturation R f (hD _ (R.algebraMap_mem _))))

/-- **Local coordinates on a weighted blow-up**: if `y i` and `x j` are local coordinates on the
variety, then `T`, the quotients of the `y i` and the `x j` are local coordinates on the blow-up, up
to constants; so the differential of `T` is not zero.  This is also so when `T` is inverted. -/
theorem IsChart.blowUp {ι κ : Type*} [Finite ι] {y : ι → A} {r : ι → ℕ} (hr : ∀ i, 0 < r i)
    {x : κ → A} {G : Set (A × ℕ)} (hG : ∀ p ∈ G, p = (1, 1)) {R S : Subalgebra A A[T;T⁻¹]}
    (hR : R = blowUpRing (Set.range (fun i => (y i, r i)) ∪ G)) (hS : S = saturation R f)
    {ψ : S →ₐ[ℂ] ℂ} (hf : ψ (algebraMap A S f) ≠ 0)
    (hx : IsChart (ψ.comp (IsScalarTower.toAlgHom ℂ A S)) (Sum.elim y x)) :
    (∃ z : Option (ι ⊕ κ) → S, IsChart ψ z) ∧
      ∃ D : Derivation ℂ S S, ∀ t : S, (t : A[T;T⁻¹]) = T 1 → ψ (D t) ≠ 0 := by
  classical
  have := Fintype.ofFinite ι
  have hRS : R ≤ S := hS ▸ le_saturation R f
  have hT : ∀ {n : ℤ}, 0 ≤ n → T n ∈ R :=
    fun hn => hR ▸ T_mem_of_nonneg (T_mem_blowUpRing _) hn
  have hY : ∀ i, C (y i) * T (-r i) ∈ R :=
    fun i => hR ▸ C_mul_T_mem_blowUpRing (p := (y i, r i)) (.inl ⟨i, rfl⟩)
  obtain ⟨hx0, ⟨u, D, hu, hD, hD'⟩, hgen⟩ := hx
  have hDyy : ∀ i k, D (.inl i) (y k) = if i = k then u else 0 := fun i k => by
    split_ifs with h
    · exact h ▸ hD (.inl i)
    · exact hD' (.inl i) (.inl k) (by simpa using h)
  have hDyx : ∀ i k, D (.inl i) (x k) = 0 := fun i k => hD' (.inl i) (.inr k) (by simp)
  have hDxy : ∀ i k, D (.inr i) (y k) = 0 := fun i k => hD' (.inr i) (.inl k) (by simp)
  have hDxx : ∀ i k, D (.inr i) (x k) = if i = k then u else 0 := fun i k => by
    split_ifs with h
    · exact h ▸ hD (.inr i)
    · exact hD' (.inr i) (.inr k) (by simpa using h)
  -- the derivations
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : Derivation ℂ A[T;T⁻¹] A[T;T⁻¹], ∀ z, Δ z = T (-1) *
      (C u * eulerDerivation z + ∑ i, C (r i * y i) * coeffDerivation (D (.inl i)) z) :=
    ⟨T (-1) • (C u • eulerDerivation.restrictScalars ℂ +
      ∑ i, C (r i * y i) • coeffDerivation (D (.inl i))), fun z => by
      rw [Derivation.smul_apply, Derivation.add_apply, sum_smul_derivation_apply, smul_eq_mul,
        Derivation.smul_apply, Derivation.restrictScalars_apply, smul_eq_mul]⟩
  have hΔC : ∀ a, Δ (C a) = ∑ i, C (r i * D (.inl i) a) * (C (y i) * T (-r i)) * T (r i - 1) := by
    intro a
    rw [hΔ, C_eq_algebraMap a, Derivation.map_algebraMap, mul_zero, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← C_eq_algebraMap, coeffDerivation_C, mul_assoc, mul_assoc, ← T_add, map_mul, map_mul]
    rw [show -(r i : ℤ) + (r i - 1) = -1 by ring]
    ring
  have hΔT : Δ (T 1) = C u := by
    rw [hΔ]
    simp only [eulerDerivation_T, coeffDerivation_T, mul_zero, Finset.sum_const_zero, add_zero]
    rw [Int.cast_one, map_one, one_mul, mul_left_comm, ← T_add]
    simp
  have hΔY : ∀ i, Δ (C (y i) * T (-r i)) = 0 := by
    intro i
    rw [hΔ, Derivation.leibniz, C_eq_algebraMap (y i), Derivation.map_algebraMap, smul_zero,
      add_zero, eulerDerivation_T]
    have : ∀ k, C (r k * y k) *
        coeffDerivation (D (.inl k)) (algebraMap A A[T;T⁻¹] (y i) * T (-r i)) =
          if k = i then C (r i * y i) * (C u * T (-r i)) else 0 := by
      intro k
      rw [Derivation.leibniz, coeffDerivation_T, smul_zero, zero_add, ← C_eq_algebraMap,
        coeffDerivation_C, hDyy]
      split_ifs with h
      · rw [h, smul_eq_mul, mul_comm (T _)]
      · simp
    simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [← C_eq_algebraMap, smul_eq_mul, Int.cast_neg, Int.cast_natCast, map_neg, map_mul]
    ring
  let E : Option (ι ⊕ κ) → Derivation ℂ A[T;T⁻¹] A[T;T⁻¹]
    | none => Δ
    | some (.inl i) => (T (r i) : A[T;T⁻¹]) • coeffDerivation (D (.inl i))
    | some (.inr j) => (T (0 : ℕ) : A[T;T⁻¹]) • coeffDerivation (D (.inr j))
  let w : Option (ι ⊕ κ) → A[T;T⁻¹]
    | none => T 1
    | some (.inl i) => C (y i) * T (-r i)
    | some (.inr j) => C (x j)
  have hw : ∀ p, w p ∈ S
    | none => hRS (hT zero_le_one)
    | some (.inl i) => hRS (hY i)
    | some (.inr j) => S.algebraMap_mem _
  have hE : ∀ p, ∀ z ∈ R, E p z ∈ R
    | none, z, hz => by
      rw [hR] at hz hY hT ⊢
      refine derivation_mem_adjoin Δ (fun a => ?_) ?_ hz
      · rw [← C_eq_algebraMap, hΔC]
        exact sum_mem fun i _ => mul_mem (mul_mem (Subalgebra.algebraMap_mem _ _) (hY i))
          (hT (by have := hr i; lia))
      · rintro _ (rfl | ⟨_, ⟨i, rfl⟩ | hp, rfl⟩)
        · rw [hΔT]
          exact Subalgebra.algebraMap_mem _ u
        · rw [hΔY]
          exact zero_mem _
        · have hT' := C_mul_T_mem_blowUpRing
            (Set.mem_union_right (Set.range fun i => (y i, r i)) hp)
          rw [hG _ hp] at hT' ⊢
          simp only [map_one, one_mul, Nat.cast_one] at hT' ⊢
          rw [hΔ]
          simp only [eulerDerivation_T, coeffDerivation_T, mul_zero, Finset.sum_const_zero,
            add_zero]
          exact mul_mem hT' (mul_mem (Subalgebra.algebraMap_mem _ _)
            (mul_mem (Subalgebra.algebraMap_mem _ _) hT'))
    | some (.inl i), z, hz => by
      obtain ⟨δ, hδ⟩ := exists_derivation_blowUpRing (G := Set.range (fun i => (y i, r i)) ∪ G)
        (D (.inl i)) (r := r i) (by
          rintro _ (⟨k, rfl⟩ | hp)
          · rcases eq_or_ne i k with rfl | h
            · exact .inr le_rfl
            · exact .inl ((hDyy i k).trans (if_neg h))
          · simp [hG _ hp])
      have := (δ ⟨z, hR ▸ hz⟩).2
      rw [hδ] at this
      rwa [hR]
    | some (.inr j), z, hz => by
      obtain ⟨δ, hδ⟩ := exists_derivation_blowUpRing (G := Set.range (fun i => (y i, r i)) ∪ G)
        (D (.inr j)) (r := 0) (by
          rintro _ (⟨k, rfl⟩ | hp)
          · exact .inl (hDxy j k)
          · simp [hG _ hp])
      have := (δ ⟨z, hR ▸ hz⟩).2
      rw [hδ] at this
      rwa [hR]
  have hEw : ∀ p q, E p (w q) = if p = q then C u else 0 := by
    rintro (_ | i | j) (_ | k | k)
    · exact hΔT
    · exact hΔY k
    · refine (hΔC _).trans (Finset.sum_eq_zero fun i _ => ?_)
      rw [hDyx, mul_zero, map_zero, zero_mul, zero_mul]
    · simp [E, w]
    · rcases eq_or_ne i k with rfl | h
      · change T (r i) * coeffDerivation (D (.inl i)) (C (y i) * T (-r i)) = _
        rw [Derivation.leibniz, coeffDerivation_T, smul_zero, zero_add, coeffDerivation_C, hDyy,
          if_pos rfl, if_pos rfl, smul_eq_mul, ← mul_assoc, ← T_add, add_neg_cancel, T_zero,
          one_mul]
      · simp [E, w, hDyy, h]
    · simp [E, w, hDyx]
    · simp [E, w]
    · simp [E, w, hDxy]
    · rcases eq_or_ne j k with rfl | h
      · simp [E, w, hDxx]
      · simp [E, w, hDxx, h]
  -- the coordinates
  have hδ : ∀ p, ∀ z ∈ S, E p z ∈ S := by
    rw [hS]
    exact fun p z hz => derivation_mem_saturation (hE p) hz
  have hδT : ∀ t : S, (t : A[T;T⁻¹]) = T 1 → ψ (restrictDerivation S (E none) (hδ none) t) ≠ 0 := by
    intro t ht
    have h : restrictDerivation S (E none) (hδ none) t = algebraMap A S u := Subtype.ext <| by
      change E none t = C u
      rw [ht]
      exact hEw none none
    rwa [h]
  refine ⟨⟨fun p => ⟨w p, hw p⟩ - algebraMap ℂ S (ψ ⟨w p, hw p⟩), fun p => by simp,
    ⟨algebraMap A S u, fun p => restrictDerivation S (E p) (hδ p), hu, fun p => ?_,
      fun p q hpq => ?_⟩, fun z hz => ?_⟩, restrictDerivation S (E none) (hδ none), hδT⟩
  · rw [map_sub, Derivation.map_algebraMap, sub_zero]
    exact Subtype.ext ((hEw p p).trans (if_pos rfl))
  · rw [map_sub, Derivation.map_algebraMap, sub_zero]
    exact Subtype.ext ((hEw p q).trans (if_neg hpq))
  -- they generate the maximal ideal locally
  set J := Ideal.span (Set.range fun p => (⟨w p, hw p⟩ : S) - algebraMap ℂ S (ψ ⟨w p, hw p⟩))
  have hJ : ∀ p, (⟨w p, hw p⟩ : S) - algebraMap ℂ S (ψ ⟨w p, hw p⟩) ∈ J :=
    fun p => Ideal.subset_span ⟨p, rfl⟩
  have hJψ : J ≤ RingHom.ker ψ := Ideal.span_le.2 <| by
    rintro _ ⟨p, rfl⟩
    simp
  have hmul : ∀ {s t : S}, s - algebraMap ℂ S (ψ s) ∈ J → t - algebraMap ℂ S (ψ t) ∈ J →
      s * t - algebraMap ℂ S (ψ (s * t)) ∈ J := fun {s t} hs ht => by
    have : s * t - algebraMap ℂ S (ψ (s * t)) = s * (t - algebraMap ℂ S (ψ t)) +
        algebraMap ℂ S (ψ t) * (s - algebraMap ℂ S (ψ s)) := by
      rw [map_mul, map_mul]
      ring
    rw [this]
    exact add_mem (J.mul_mem_left _ ht) (J.mul_mem_left _ hs)
  have hconst : ∀ s ∈ R, ∃ (a : A) (t : S), t ∈ J ∧ s = C a + t := by
    intro s hs
    have hgen : ∀ {s : S}, s - algebraMap ℂ S (ψ s) ∈ J →
        ∃ (a : A) (t : S), t ∈ J ∧ (s : A[T;T⁻¹]) = C a + t := fun {s} hs =>
      ⟨algebraMap ℂ A (ψ s), _, hs, by
        rw [AddSubgroupClass.coe_sub, C_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
        exact (add_sub_cancel _ _).symm⟩
    refine Algebra.adjoin_induction (p := fun s _ => ∃ (a : A) (t : S), t ∈ J ∧ s = C a + t)
      ?_ (fun a => ⟨a, 0, J.zero_mem, by rw [ZeroMemClass.coe_zero, add_zero, C_eq_algebraMap]⟩)
      ?_ ?_ (hR.le hs)
    · rintro _ (rfl | ⟨_, ⟨i, rfl⟩ | hp, rfl⟩)
      · exact hgen (hJ none)
      · exact hgen (hJ (some (.inl i)))
      · have hT' := hRS (hR.ge (C_mul_T_mem_blowUpRing (.inr hp)))
        rw [hG _ hp] at hT' ⊢
        refine hgen (s := ⟨_, hT'⟩) ?_
        have h1 : (⟨_, hT'⟩ : S) * ⟨w none, hw none⟩ = 1 := Subtype.ext (by
          change C 1 * T (-(1 : ℕ)) * T 1 = 1
          rw [map_one, one_mul, ← T_add, Nat.cast_one, neg_add_cancel, T_zero])
        generalize (⟨_, hT'⟩ : S) = t at h1 ⊢
        have h2 : algebraMap ℂ S (ψ t) * algebraMap ℂ S (ψ ⟨w none, hw none⟩) = 1 := by
          rw [← map_mul, ← map_mul, h1, map_one, map_one]
        have h3 : t - algebraMap ℂ S (ψ t) = -(algebraMap ℂ S (ψ t) * t) *
            (⟨w none, hw none⟩ - algebraMap ℂ S (ψ ⟨w none, hw none⟩)) := by
          linear_combination algebraMap ℂ S (ψ t) * h1 - t * h2
        rw [h3]
        exact J.mul_mem_left _ (hJ none)
    · rintro _ _ - - ⟨a, t, ht, rfl⟩ ⟨a', t', ht', rfl⟩
      exact ⟨a + a', t + t', add_mem ht ht', by simp; ring⟩
    · rintro _ _ - - ⟨a, t, ht, rfl⟩ ⟨a', t', ht', rfl⟩
      refine ⟨a * a', algebraMap A S a * t' + (algebraMap A S a' + t') * t,
        add_mem (J.mul_mem_left _ ht') (J.mul_mem_left _ ht), ?_⟩
      simp [← C_eq_algebraMap]
      ring
  have hxJ : Ideal.span (Set.range (Sum.elim y x)) ≤ J.comap (algebraMap A S) := by
    rw [Ideal.span_le]
    rintro _ ⟨i | i, rfl⟩
    · have hpow : ∀ n : ℕ, (⟨w none, hw none⟩ : S) ^ n -
          algebraMap ℂ S (ψ ((⟨w none, hw none⟩ : S) ^ n)) ∈ J := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ]
          exact hmul ih (hJ none)
      have h := hmul (hpow (r i)) (hJ (some (.inl i)))
      have h' : (⟨w none, hw none⟩ : S) ^ r i * ⟨w (some (.inl i)), hw (some (.inl i))⟩ =
          algebraMap A S (y i) := (T_pow_mul_eq_iff _).2 rfl
      rw [h', show ψ (algebraMap A S (y i)) = 0 from hx0 (.inl i), map_zero, sub_zero] at h
      exact h
    · have h := hJ (some (.inr i))
      rw [show ψ ⟨w (some (.inr i)), hw (some (.inr i))⟩ = 0 from hx0 (.inr i), map_zero,
        sub_zero] at h
      exact h
  obtain ⟨n, hn⟩ : (z : A[T;T⁻¹]) ∈ saturation R f := hS ▸ z.2
  obtain ⟨a, t, ht, hat⟩ := hconst _ hn
  have hat' : algebraMap A S (f ^ n) * z = algebraMap A S a + t := Subtype.ext hat
  obtain ⟨v, hv, hva⟩ := hgen a (by
    have h := congrArg ψ hat'
    rw [map_mul, map_add, hz, mul_zero, (hJψ ht : ψ t = 0), add_zero] at h
    exact h.symm)
  refine ⟨algebraMap A S (v * f ^ n), ?_, ?_⟩
  · rw [map_mul, map_mul, map_pow, map_pow]
    exact mul_ne_zero hv (pow_ne_zero _ hf)
  · rw [map_mul, mul_assoc, hat', mul_add, ← map_mul]
    exact add_mem (hxJ hva) (J.mul_mem_left _ ht)

end FurtherNotions.WeightFiltration
