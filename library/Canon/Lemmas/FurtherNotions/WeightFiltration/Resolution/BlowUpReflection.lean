/-
Reflections on weighted blow-ups.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.BlowUpStage
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.Reflection

/-!
# Reflections on weighted blow-ups

If the weights are even, then the number `-1` in the new factor of the torus changes on a weighted
blow-up only the sign of `T`, so it is a reflection at the exceptional divisor.  Reflections of the
variety that is blown up remain reflections.
-/

open LaurentPolynomial

namespace FurtherNotions.WeightFiltration

variable {A : Type*} [CommRing A] [Algebra ℂ A] {G : Set (A × ℕ)}
  {τ : blowUpRing G →ₐ[ℂ] blowUpRing G} {ψ : blowUpRing G →ₐ[ℂ] ℂ}

/-- The function `T` is anti-invariant under the change of its sign. -/
theorem apply_T_eq_neg (hτ : ∀ x, (τ x : A[T;T⁻¹]) = laurentAct (AlgHom.id ℂ A) (-1) x) :
    τ ⟨T 1, T_mem_blowUpRing G⟩ = -⟨T 1, T_mem_blowUpRing G⟩ := Subtype.ext <| by
  rw [hτ]
  refine (laurentAct_T _ _ _).trans ?_
  simp

/-- When the sign of `T` is changed, each function on a weighted blow-up with even weights is the
sum of an invariant function and a multiple by `T` of an invariant function. -/
theorem exists_eq_add_T_mul (hG : ∀ p ∈ G, Even p.2)
    (hτ : ∀ x, (τ x : A[T;T⁻¹]) = laurentAct (AlgHom.id ℂ A) (-1) x) {x : A[T;T⁻¹]}
    (hx : x ∈ blowUpRing G) : ∃ b₀ b₁, τ b₀ = b₀ ∧ τ b₁ = b₁ ∧
      x = (b₀ : A[T;T⁻¹]) + T 1 * (b₁ : A[T;T⁻¹]) := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain rfl | ⟨p, hp, rfl⟩ := hx
    · exact ⟨0, 1, map_zero τ, map_one τ, by simp⟩
    · refine ⟨⟨_, C_mul_T_mem_blowUpRing hp⟩, 0, Subtype.ext ?_, map_zero τ, by simp⟩
      rw [hτ]
      refine (laurentAct_C_mul_T _ _ _ _).trans ?_
      rw [neg_neg, zpow_natCast, (hG p hp).neg_one_pow, Units.val_one, one_smul, AlgHom.id_apply]
  | algebraMap a =>
    refine ⟨algebraMap A _ a, 0, Subtype.ext ?_, map_zero τ, by simp⟩
    rw [hτ]
    exact laurentAct_C _ _ _
  | add x y _ _ hx hy =>
    obtain ⟨b₀, b₁, h₀, h₁, rfl⟩ := hx
    obtain ⟨c₀, c₁, h₀', h₁', rfl⟩ := hy
    refine ⟨b₀ + c₀, b₁ + c₁, by rw [map_add, h₀, h₀'], by rw [map_add, h₁, h₁'], ?_⟩
    push_cast
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨b₀, b₁, h₀, h₁, rfl⟩ := hx
    obtain ⟨c₀, c₁, h₀', h₁', rfl⟩ := hy
    obtain ⟨t, ht, hT⟩ : ∃ t : blowUpRing G, (t : A[T;T⁻¹]) = T 1 ∧ τ t = -t :=
      ⟨_, rfl, apply_T_eq_neg hτ⟩
    refine ⟨b₀ * c₀ + t ^ 2 * (b₁ * c₁), b₀ * c₁ + b₁ * c₀, ?_, ?_, ?_⟩
    · rw [map_add, map_mul, map_mul, map_mul, map_pow, hT, h₀, h₁, h₀', h₁']
      ring
    · rw [map_add, map_mul, map_mul, h₀, h₁, h₀', h₁']
    · push_cast [ht]
      ring

/-- **The exceptional divisor is a mirror**: if the weights are even, then the change of the sign of
`T` is a reflection where the differential of `T` is not zero. -/
theorem isReflectionAt_neg (hG : ∀ p ∈ G, Even p.2)
    (hτ : ∀ x, (τ x : A[T;T⁻¹]) = laurentAct (AlgHom.id ℂ A) (-1) x)
    {D : Derivation ℂ (blowUpRing G) (blowUpRing G)} (hD : ψ (D ⟨T 1, T_mem_blowUpRing G⟩) ≠ 0) :
    IsReflectionAt τ ψ := by
  have hT := apply_T_eq_neg hτ
  refine ⟨_, hT, ⟨D, hD⟩, fun b hb => ⟨1, by simp, ?_⟩⟩
  obtain ⟨b₀, b₁, h₀, h₁, hb'⟩ := exists_eq_add_T_mul hG hτ b.2
  obtain rfl : b = b₀ + ⟨T 1, T_mem_blowUpRing G⟩ * b₁ := Subtype.ext hb'
  rw [map_add, map_mul, h₀, h₁, hT] at hb
  have h2 : (2 : ℂ) • b₀ = 0 := by
    rw [two_smul]
    linear_combination hb
  rw [(smul_eq_zero.1 h2).resolve_left two_ne_zero, zero_add, one_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

/-- A point is fixed under the change of the sign of `T` exactly when `T` vanishes there. -/
theorem forall_apply_neg_iff (hG : ∀ p ∈ G, Even p.2)
    (hτ : ∀ x, (τ x : A[T;T⁻¹]) = laurentAct (AlgHom.id ℂ A) (-1) x) :
    (∀ b, ψ (τ b) = ψ b) ↔ ψ ⟨T 1, T_mem_blowUpRing G⟩ = 0 := by
  have hT := apply_T_eq_neg hτ
  refine ⟨fun h => ?_, fun h b => ?_⟩
  · rw [← self_eq_neg, ← map_neg, ← hT, h]
  · obtain ⟨b₀, b₁, h₀, h₁, hb'⟩ := exists_eq_add_T_mul hG hτ b.2
    obtain rfl : b = b₀ + ⟨T 1, T_mem_blowUpRing G⟩ * b₁ := Subtype.ext hb'
    rw [map_add, map_mul, h₀, h₁, hT, map_add, map_add, map_mul, map_mul, map_neg, h, neg_zero]

omit [Algebra ℂ A] in
/-- Polynomials in `T` are functions on a weighted blow-up. -/
theorem toLaurent_mem_blowUpRing (G : Set (A × ℕ)) (q : Polynomial A) :
    Polynomial.toLaurent q ∈ blowUpRing G := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | monomial n a =>
    rw [Polynomial.toLaurent_C_mul_T]
    exact mul_mem ((blowUpRing G).algebraMap_mem a)
      (T_mem_of_nonneg (T_mem_blowUpRing G) (Nat.cast_nonneg n))

/-- Reflections remain reflections on a weighted blow-up where `T` does not vanish. -/
theorem IsReflectionAt.blowUp_of_ne_zero (hG : G.Finite) {σ : A →ₐ[ℂ] A} (hσ : ∀ a, σ (σ a) = a)
    (hτ : ∀ x, (τ x : A[T;T⁻¹]) = laurentAct σ 1 x) (hψ : ψ ⟨T 1, T_mem_blowUpRing G⟩ ≠ 0)
    (h : IsReflectionAt σ (ψ.comp (IsScalarTower.toAlgHom ℂ A _))) : IsReflectionAt τ ψ := by
  obtain ⟨a, ha, ⟨D, hD⟩, hspan⟩ := h
  refine ⟨algebraMap A _ a, Subtype.ext ?_, ?_, fun b hb => ?_⟩
  · rw [hτ]
    refine (laurentAct_C _ _ _).trans ?_
    rw [ha, map_neg]
    rfl
  · obtain ⟨r, hr⟩ := (hG.image Prod.snd).bddAbove
    obtain ⟨δ, hδ⟩ := exists_derivation_blowUpRing (G := G) D (r := r)
      fun p hp => .inr (hr ⟨p, hp, rfl⟩)
    refine ⟨δ, ?_⟩
    have h1 : δ (algebraMap A _ a) = ⟨T 1, T_mem_blowUpRing G⟩ ^ r * algebraMap A _ (D a) :=
      Subtype.ext <| by
        rw [hδ]
        change T r * coeffDerivation D (C a) = T 1 ^ r * C (D a)
        rw [coeffDerivation_C, T_pow, mul_one]
    rw [h1, map_mul, map_pow]
    exact mul_ne_zero (pow_ne_zero _ hψ) hD
  · -- the anti-invariant parts of polynomials in `T` are multiples of `a` near the point
    have key : ∀ p : Polynomial A, ∃ u, ψ (algebraMap A _ u) ≠ 0 ∧ ∃ q : Polynomial A,
        C u * (p.toLaurent - laurentAct σ 1 p.toLaurent) = C a * q.toLaurent := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p p' hp hp' =>
        obtain ⟨u, hu, q, hq⟩ := hp
        obtain ⟨u', hu', q', hq'⟩ := hp'
        refine ⟨u * u', by rw [map_mul, map_mul]; exact mul_ne_zero hu hu',
          .C u' * q + .C u * q', ?_⟩
        simp only [map_add, map_mul, Polynomial.toLaurent_C]
        linear_combination C u' * hq + C u * hq'
      | monomial n c =>
        obtain ⟨u, hu, hc⟩ := hspan (c - σ c) (by rw [map_sub, hσ, neg_sub])
        obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 hc
        refine ⟨u, hu, .monomial n e, ?_⟩
        rw [Polynomial.toLaurent_C_mul_T, laurentAct_C_mul_T, one_zpow, Units.val_one, one_smul,
          ← sub_mul, ← map_sub, ← mul_assoc, ← map_mul, ← he, Polynomial.toLaurent_C_mul_T,
          map_mul]
        ring
    obtain ⟨n, p, hp⟩ := exists_T_pow (b : A[T;T⁻¹])
    obtain ⟨u, hu, q, hq⟩ := key p
    refine ⟨algebraMap A _ u * ⟨T 1, T_mem_blowUpRing G⟩ ^ n, ?_, ?_⟩
    · rw [map_mul, map_pow]
      exact mul_ne_zero hu (pow_ne_zero _ hψ)
    · have hb' : laurentAct σ 1 (b : A[T;T⁻¹]) = -(b : A[T;T⁻¹]) := by rw [← hτ, hb]; rfl
      have h2 : (2 : ℂ) • (algebraMap A _ u * ⟨T 1, T_mem_blowUpRing G⟩ ^ n * b) =
          algebraMap A _ a * ⟨_, toLaurent_mem_blowUpRing G q⟩ := Subtype.ext <| by
        rw [two_smul]
        change C u * T 1 ^ n * (b : A[T;T⁻¹]) + C u * T 1 ^ n * (b : A[T;T⁻¹]) = C a * _
        rw [← hq, hp, map_mul, laurentAct_T, hb', one_zpow, Units.val_one, one_smul, T_pow, mul_one]
        ring
      refine (Submodule.smul_mem_iff ((Ideal.span {algebraMap A _ a}).restrictScalars ℂ)
        (two_ne_zero (α := ℂ))).1 ?_
      rw [h2]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

end FurtherNotions.WeightFiltration
