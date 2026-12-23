/-
The weights of the centres increase under weighted blow-ups.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.BlowUpLift
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.Rees
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.StageCentre

/-!
# The weights increase under weighted blow-ups

At the points of the weighted blow-up of the centre of a weighted set `E` at which not all blown-up
functions vanish, the quotients of the members of `E` are less singular than `E` was: their centres
have greater lists of weights.

## Main results

* `FurtherNotions.WeightFiltration.IsChain.lt_of_blowUp`: the local form.
* `FurtherNotions.WeightFiltration.IsGlobalCentre.lt_of_blowUp`: the global form.
-/

open IsLocalRing LaurentPolynomial

namespace FurtherNotions.WeightFiltration

/-- **The weights increase.** Let `l` be a chain of `E` at a point of `A`, and let `R` be the local
ring of a point of the weighted blow-up at which some quotient `Y` of a member of `l` by its power
of `s` does not vanish. Then each list of functions that vanish at this point, for which the
quotients of the members of `E` have at least their weights, has greater weights than `l`. -/
theorem IsChain.lt_of_blowUp {A R : Type*} [CommRing A] [Algebra ℚ A] [CommRing R] [Algebra ℚ R]
    [IsLocalRing R] (φ : A →+* R) {s : R} (hs : s ∈ nonZeroDivisors R) {N : ℕ} {E : Set (ℚ × A)}
    {l : List (A × ℚ)}
    (lift : ∀ (D : Derivation ℚ A A) (w : ℚ) (r : ℕ), (r : ℚ) = N * w →
      (∀ p ∈ l, D p.1 = 0 ∨ p.2 ≤ w) →
        ∃ δ : Derivation ℚ R R, δ s = 0 ∧ ∀ a, δ (φ a) = s ^ r * φ (D a))
    (h : IsChain [] E l) {E' : Set (ℚ × R)}
    (hE : ∀ p ∈ E, ∃ (n : ℕ) (x : R), (n : ℚ) = N * p.1 ∧ s ^ n * x = φ p.2 ∧ (p.1, x) ∈ E')
    (hl : ∀ p ∈ l, ∃ (r : ℕ) (Y : R), (r : ℚ) = N * p.2 ∧ s ^ r * Y = φ p.1)
    (hunit : ∃ p ∈ l, ∃ (r : ℕ) (Y : R), (r : ℚ) = N * p.2 ∧ s ^ r * Y = φ p.1 ∧ IsUnit Y)
    {l₂ : List (R × ℚ)} (hsort : l₂.Pairwise fun p q ↦ q.2 ≤ p.2)
    (hl₂ : ∀ q ∈ l₂, q.1 ∈ maximalIdeal R ∧ 0 < q.2) (hE₂ : ∀ p ∈ E', p.2 ∈ weightIdeal l₂ p.1) :
    l.map Prod.snd < l₂.map Prod.snd := by
  obtain ⟨l', hl'⟩ : ∃ l' : List (R × ℚ), List.Forall₂ (fun p' p ↦ p'.2 = p.2 ∧
      ∃ r : ℕ, (r : ℚ) = N * p.2 ∧ s ^ r * p'.1 = φ p.1) l' l := by
    clear lift h hunit
    induction l with
    | nil => exact ⟨[], .nil⟩
    | cons p l ih =>
      obtain ⟨r, Y, hr, hY⟩ := hl p (by simp)
      obtain ⟨l', hl'⟩ := ih fun q hq ↦ hl q (by simp [hq])
      exact ⟨(Y, p.2) :: l', .cons ⟨rfl, r, hr, hY⟩ hl'⟩
  have hw : l'.map Prod.snd = l.map Prod.snd := by
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact hl'.imp fun _ _ h ↦ h.1
  have key := (h.blowUp φ hs lift (fun p hp ↦ .inr hp) (P' := []) (by simp) hE hl').lt_or_eq
    (by simp) hsort hl₂ (fun p hp ↦ Ideal.mem_sup_left (hE₂ p hp))
  rw [hw] at key
  refine key.resolve_right fun h' ↦ ?_
  obtain ⟨p, hp, r, Y, hr, hY, hYu⟩ := hunit
  obtain ⟨p', hp', -, r', hr', hY'⟩ : ∃ p' ∈ l', p'.2 = p.2 ∧
      ∃ r : ℕ, (r : ℚ) = N * p.2 ∧ s ^ r * p'.1 = φ p.1 := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    have hi' : i < l'.length := hl'.length_eq ▸ hi
    exact ⟨l'[i], List.getElem_mem hi', (List.forall₂_iff_get.1 hl').2 i hi' hi⟩
  obtain rfl : r' = r := by exact_mod_cast hr'.trans hr.symm
  obtain rfl : p'.1 = Y :=
    (mul_cancel_left_mem_nonZeroDivisors (pow_mem hs r')).1 (hY'.trans hY.symm)
  exact (h'.2.1 p' hp') hYu

/-- The function `T` is not a zero divisor in the localisations of the functions on a weighted
blow-up. -/
theorem mem_nonZeroDivisors_of_blowUpRing {A R : Type*} [CommRing A] {G : Set (A × ℕ)} [CommRing R]
    [Algebra (blowUpRing G) R] (M : Submonoid (blowUpRing G)) [IsLocalization M R] {s : R}
    (hs : s = algebraMap (blowUpRing G) R ⟨T 1, T_mem_blowUpRing G⟩) : s ∈ nonZeroDivisors R := by
  refine IsLocalization.map_nonZeroDivisors_le M R ⟨_, ?_, hs.symm⟩
  refine mem_nonZeroDivisors_iff_right.2 fun b hb ↦ Subtype.ext ?_
  exact (isUnit_T 1).mul_left_eq_zero.1 (congrArg Subtype.val hb)

section Local

variable {A A' R : Type*} [CommRing A] [Algebra ℚ A] {G : Set (A × ℕ)} [CommRing A'] [Algebra ℚ A']
  [Algebra A A'] (M : Submonoid A) [IsLocalization M A'] [CommRing R] [Algebra ℚ R] [IsLocalRing R]
  [Algebra (blowUpRing G) R] [IsScalarTower ℚ (blowUpRing G) R] (M' : Submonoid (blowUpRing G))
  [IsLocalization M' R] (Φ : A' →+* R)
  (hΦ : ∀ a, Φ (algebraMap A A' a) = algebraMap (blowUpRing G) R (algebraMap A _ a))
  {s : R} (hs : s = algebraMap (blowUpRing G) R ⟨T 1, T_mem_blowUpRing G⟩)
  {E : Set (ℚ × A')} {l : List (A' × ℚ)} (h : IsChain [] E l)
  {l₂ : List (R × ℚ)} (hsort : l₂.Pairwise fun p q ↦ q.2 ≤ p.2)
  (hl₂ : ∀ q ∈ l₂, q.1 ∈ maximalIdeal R ∧ 0 < q.2)

include M M' hΦ hs h hsort hl₂

/-- The weights increase at the points of a weighted blow-up that lie over the centre, if not all
blown-up functions vanish there. -/
theorem IsChain.lt_of_blowUpRing {N : ℕ} (hN : 0 < N)
    (hG : ∀ p ∈ G, 0 < p.2 ∧ algebraMap A A' p.1 ∈ weightIdeal l (p.2 / N))
    (hl : ∀ p ∈ l, ∃ (r : ℕ) (Y : R), (r : ℚ) = N * p.2 ∧ s ^ r * Y = Φ p.1)
    (hu : ∃ p ∈ G, ∃ x, IsUnit x ∧ s ^ p.2 * x = Φ (algebraMap A A' p.1)) {E' : Set (ℚ × R)}
    (hE : ∀ p ∈ E, ∃ (n : ℕ) (x : R), (n : ℚ) = N * p.1 ∧ s ^ n * x = Φ p.2 ∧ (p.1, x) ∈ E')
    (hE₂ : ∀ p ∈ E', p.2 ∈ weightIdeal l₂ p.1) : l.map Prod.snd < l₂.map Prod.snd := by
  have hN' : (0 : ℚ) < N := by exact_mod_cast hN
  have hs₀ := mem_nonZeroDivisors_of_blowUpRing M' hs
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := R) M'
  refine h.lt_of_blowUp Φ hs₀ (fun D w r hr hD ↦ ?_) hE hl ?_ hsort hl₂ hE₂
  · refine exists_derivation_localRing_blowUp M Φ hΦ hs hs₀ D r fun p hp ↦ ?_
    have hw : 0 ≤ w := nonneg_of_mul_nonneg_right (hr ▸ Nat.cast_nonneg r) hN'
    have hD' := apply_mem_weightIdeal hw D (fun q hq ↦ (hD q hq).symm) (hG p hp).2
    rcases le_or_gt p.2 r with hpr | hpr
    · exact ⟨s ^ (r - p.2) * Φ (D (algebraMap A A' p.1)), by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hpr]⟩
    · have hk : (p.2 : ℚ) / N - w = (p.2 - r : ℕ) / N := by
        rw [Nat.cast_sub hpr.le, hr]
        field_simp
      rw [hk] at hD'
      obtain ⟨x, -, hx⟩ := exists_mem_pow_mul_eq Φ (s := s) hN ⊤ (fun q hq ↦ by
        obtain ⟨r, Y, hr, hY⟩ := hl q hq
        exact ⟨r, hr, Y, Submodule.mem_top, hY⟩) (Nat.sub_pos_of_lt hpr) hD'
      exact ⟨x, by rw [← hx, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hpr.le]⟩
  · by_contra! hcon
    obtain ⟨p, hp, x, hx, hxp⟩ := hu
    obtain ⟨y, hy, hyp⟩ := exists_mem_pow_mul_eq Φ (s := s) hN (maximalIdeal R) (fun q hq ↦ by
      obtain ⟨r, Y, hr, hY⟩ := hl q hq
      exact ⟨r, hr, Y, hcon q hq r Y hr hY, hY⟩) (hG p hp).1 (hG p hp).2
    obtain rfl : y = x :=
      (mul_cancel_left_mem_nonZeroDivisors (pow_mem hs₀ p.2)).1 (hyp.trans hxp.symm)
    exact hy hx

/-- The weights do not decrease at the points of a weighted blow-up at which `T` does not vanish. -/
theorem IsChain.le_of_blowUpRing (hsu : IsUnit s) (hE₂ : ∀ p ∈ E, Φ p.2 ∈ weightIdeal l₂ p.1) :
    l.map Prod.snd ≤ l₂.map Prod.snd := by
  have hs₀ := mem_nonZeroDivisors_of_blowUpRing M' hs
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := R) M'
  have hlift (D : Derivation ℚ A' A') (w : ℚ) (r : ℕ) (hr : (r : ℚ) = (0 : ℕ) * w)
      (_ : ∀ p ∈ l, D p.1 = 0 ∨ p.2 ≤ w) :
      ∃ δ : Derivation ℚ R R, δ s = 0 ∧ ∀ a, δ (Φ a) = s ^ r * Φ (D a) := by
    refine exists_derivation_localRing_blowUp M Φ hΦ hs hs₀ D r fun p _ ↦ ?_
    obtain ⟨t, ht⟩ := (hsu.pow p.2).exists_right_inv
    exact ⟨t * (s ^ r * Φ (D (algebraMap A A' p.1))), by rw [← mul_assoc, ht, one_mul]⟩
  have hl' : List.Forall₂ (fun p' p ↦ p'.2 = p.2 ∧ ∃ r : ℕ, (r : ℚ) = (0 : ℕ) * p.2 ∧
      s ^ r * p'.1 = Φ p.1) (l.map (Prod.map Φ id)) l :=
    List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun p _ ↦ ⟨rfl, 0, by simp, by simp⟩)
  have key := (h.blowUp Φ hs₀ hlift (fun p hp ↦ .inr hp) (P' := []) (by simp)
    (E' := Prod.map id Φ '' E) (fun p hp ↦ ⟨0, Φ p.2, by simp, by simp, p, hp, rfl⟩)
    hl').lt_or_eq (by simp) hsort hl₂ (by
      rintro _ ⟨p, hp, rfl⟩
      exact Ideal.mem_sup_left (hE₂ p hp))
  rw [List.map_map] at key
  exact key.elim le_of_lt fun h ↦ h.1.le

end Local

attribute [local instance] RingHom.ker_isPrime

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A] [Algebra ℚ A]

/-- **The weights increase under the weighted blow-up of the centre.** Let `v` be the weights of the
centre of `E` in `X`, with the ideals `I c`, and let `G` be a set of functions with weights
`m = N w`, members of `I w`, that generate `I w` for `w = 1` and the weights `w` in `v`. Let `ψ` be
a point of the weighted blow-up over a point of `X` at which not all quotients of members of `G`
vanish. Then each list of functions that vanish at `ψ`, for which the quotients of the members of
`E` have at least their weights, has weights greater than `v`. -/
theorem IsGlobalCentre.lt_of_blowUp {X : Set (A →ₐ[K] K)} {E : Set (ℚ × A)} {v : List ℚ}
    {I : ℚ → Ideal A} (h : IsGlobalCentre X E v I)
    (hpos : ∀ p ∈ E, 0 < p.1)
    (hE : ∀ q ∈ X, (∀ p ∈ E, q p.2 = 0) → ∃ f l, IsCentreNear E q f l) {N : ℕ} (hN : 0 < N)
    {G : Set (A × ℕ)} (hG : ∀ p ∈ G, 0 < p.2 ∧ p.1 ∈ I (p.2 / N))
    (hGI : ∀ w ∈ 1 :: v, ∃ m : ℕ, (m : ℚ) = N * w ∧ I w ≤ Ideal.span {g | (g, m) ∈ G})
    {ψ : blowUpRing G →ₐ[K] K} {φ : A →ₐ[K] K} (hφ : ∀ a, φ a = ψ (algebraMap A _ a)) (hφX : φ ∈ X)
    (hψ : ∃ p, ∃ hp : p ∈ G, ψ ⟨C p.1 * T (-p.2), C_mul_T_mem_blowUpRing hp⟩ ≠ 0)
    {E' : Set (ℚ × blowUpRing G)}
    (hEE' : ∀ p ∈ E, ∃ n : ℕ, (n : ℚ) = N * p.1 ∧
      ∃ x : blowUpRing G, (p.1, x) ∈ E' ∧ (x : A[T;T⁻¹]) = C p.2 * T (-n))
    {l₂ : List (Localization.AtPrime (RingHom.ker ψ) × ℚ)}
    (hsort : l₂.Pairwise fun p q ↦ q.2 ≤ p.2)
    (hl₂ : ∀ q ∈ l₂, q.1 ∈ maximalIdeal (Localization.AtPrime (RingHom.ker ψ)) ∧ 0 < q.2)
    (hE₂ : ∀ p ∈ E', algebraMap _ (Localization.AtPrime (RingHom.ker ψ)) p.2 ∈ weightIdeal l₂ p.1) :
    v < l₂.map Prod.snd := by
  have hker : RingHom.ker φ = (RingHom.ker ψ).comap (algebraMap A (blowUpRing G)) := by
    ext a
    simp [RingHom.mem_ker, hφ]
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Localization.AtPrime (RingHom.ker φ) →+*
      Localization.AtPrime (RingHom.ker ψ), ∀ a, Φ (algebraMap A _ a) =
        algebraMap (blowUpRing G) _ (algebraMap A _ a) :=
    ⟨Localization.localRingHom _ _ _ hker, Localization.localRingHom_to_map _ _ _ hker⟩
  obtain ⟨s, hs⟩ : ∃ s, s = algebraMap (blowUpRing G) (Localization.AtPrime (RingHom.ker ψ))
      ⟨T 1, T_mem_blowUpRing G⟩ := ⟨_, rfl⟩
  have hsb (b : blowUpRing G) (a : A) (n : ℕ) (hb : (b : A[T;T⁻¹]) = C a * T (-n)) :
      s ^ n * algebraMap (blowUpRing G) _ b = Φ (algebraMap A _ a) := by
    rw [hΦ, hs, ← map_pow, ← map_mul, (T_pow_mul_eq_iff _).2 hb]
  have hunit {a : A} (ha : φ a ≠ 0) :
      IsUnit (algebraMap A (Localization.AtPrime (RingHom.ker φ)) a) :=
    IsLocalization.map_units _ (⟨a, ha⟩ : (RingHom.ker φ).primeCompl)
  by_cases hC : ∀ a ∈ I 1, φ a = 0
  · obtain ⟨f, l, hl, -, hlv, hlI⟩ := h.exists_isCentreNear φ hφX hC
    have hI {c : ℚ} {a : A} (ha : a ∈ I c) :
        algebraMap A (Localization.AtPrime (RingHom.ker φ)) a ∈
          weightIdeal (l.map (Prod.map (algebraMap A _) id)) c := by
      obtain ⟨n, hn⟩ := (hlI c).1 a ha
      have := Ideal.mem_map_of_mem (algebraMap A (Localization.AtPrime (RingHom.ker φ))) hn
      rw [← weightIdeal_map, map_mul, map_pow] at this
      exact (Ideal.unit_mul_mem_iff_mem _ ((hunit hl.apply_ne_zero).pow n)).1 this
    have hlv' : (l.map (Prod.map (algebraMap A (Localization.AtPrime (RingHom.ker φ)))
        id)).map Prod.snd = v := by
      rw [← hlv, List.map_map]
      rfl
    have hquot : ∀ p ∈ l.map (Prod.map (algebraMap A (Localization.AtPrime (RingHom.ker φ))) id),
        ∃ (r : ℕ) (Y : Localization.AtPrime (RingHom.ker ψ)),
          (r : ℚ) = N * p.2 ∧ s ^ r * Y = Φ p.1 := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      obtain ⟨m, hm, hIm⟩ := hGI p.2 (List.mem_cons_of_mem _ (hlv ▸ List.mem_map_of_mem hp))
      obtain ⟨n, hn⟩ := (hlI p.2).2 p.1 (mem_weightIdeal_of_mem hp)
      obtain ⟨t, ht⟩ := (((hunit hl.apply_ne_zero).pow n).map Φ).exists_right_inv
      refine ⟨m, t * algebraMap (blowUpRing G) _ ⟨_, C_mul_T_mem_of_mem_span (hIm hn)⟩, hm, ?_⟩
      rw [mul_left_comm, hsb _ _ m rfl, map_mul, map_pow, map_mul, ← mul_assoc, mul_comm t, ht,
        one_mul]
      rfl
    have hu : ∃ p ∈ G, ∃ x, IsUnit x ∧ s ^ p.2 * x = Φ (algebraMap A _ p.1) := by
      obtain ⟨p, hp, hψp⟩ := hψ
      exact ⟨p, hp, _, IsLocalization.map_units _ (⟨_, hψp⟩ : (RingHom.ker ψ).primeCompl),
        hsb _ _ _ rfl⟩
    have hE₁ : ∀ p ∈ Prod.map id (algebraMap A (Localization.AtPrime (RingHom.ker φ))) '' E,
        ∃ (n : ℕ) (x : Localization.AtPrime (RingHom.ker ψ)), (n : ℚ) = N * p.1 ∧
          s ^ n * x = Φ p.2 ∧ (p.1, x) ∈ Prod.map id (algebraMap (blowUpRing G) _) '' E' := by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨n, hn, x, hx, hxp⟩ := hEE' p hp
      exact ⟨n, _, hn, hsb x p.2 n hxp, _, hx, rfl⟩
    rw [← hlv']
    refine (hl.isCentre φ hl.apply_ne_zero).isChain.lt_of_blowUpRing (RingHom.ker φ).primeCompl
      (RingHom.ker ψ).primeCompl Φ hΦ hs hsort hl₂ hN (fun p hp ↦ ⟨(hG p hp).1, hI (hG p hp).2⟩)
      hquot hu hE₁ ?_
    rintro _ ⟨p, hp, rfl⟩
    exact hE₂ p hp
  · push Not at hC
    obtain ⟨a, haI, ha⟩ := hC
    -- the function `T` does not vanish at the point
    have hsu : IsUnit s := by
      obtain ⟨m, hm, hIm⟩ := hGI 1 List.mem_cons_self
      obtain ⟨g, hg, hφg⟩ : ∃ g, (g, m) ∈ G ∧ φ g ≠ 0 := by
        by_contra! hcon
        exact ha ((Ideal.span_le (I := RingHom.ker φ)).2 hcon (hIm haI))
      have h₁ := (hunit hφg).map Φ
      rw [← hsb ⟨_, C_mul_T_mem_blowUpRing hg⟩ g m rfl] at h₁
      exact (isUnit_pow_iff (hG _ hg).1.ne').1 (isUnit_of_mul_isUnit_left h₁)
    have hEl₂ (p) (hp : p ∈ E) : Φ (algebraMap A _ p.2) ∈ weightIdeal l₂ p.1 := by
      obtain ⟨n, -, x, hx, hxp⟩ := hEE' p hp
      rw [← hsb x p.2 n hxp]
      exact Ideal.mul_mem_left _ _ (hE₂ _ hx)
    have hφE (p) (hp : p ∈ E) : φ p.2 = 0 := by
      by_contra hφp
      exact weightIdeal_le_of_pos (fun q hq ↦ (hl₂ q hq).1) (hpos p hp) (hEl₂ p hp)
        ((hunit hφp).map Φ)
    obtain ⟨f, l, hl⟩ := hE φ hφX hφE
    refine (h.lt φ hφX f l hl ⟨a, haI, ha⟩).trans_le ?_
    have key := (hl.isCentre φ hl.apply_ne_zero).isChain.le_of_blowUpRing (RingHom.ker φ).primeCompl
      (RingHom.ker ψ).primeCompl Φ hΦ hs hsort hl₂ hsu (by
        rintro _ ⟨p, hp, rfl⟩
        exact hEl₂ p hp)
    rwa [List.map_map] at key

/-- The centres of the quotients of the members of `E` at the points of the weighted blow-up have
weights greater than those of the centre of `E`. -/
theorem IsGlobalCentre.lt_of_isCentre_blowUp {X : Set (A →ₐ[K] K)} {E : Set (ℚ × A)} {v : List ℚ}
    {I : ℚ → Ideal A} (h : IsGlobalCentre X E v I) (hpos : ∀ p ∈ E, 0 < p.1)
    (hE : ∀ q ∈ X, (∀ p ∈ E, q p.2 = 0) → ∃ f l, IsCentreNear E q f l) {N : ℕ} (hN : 0 < N)
    {G : Set (A × ℕ)} (hG : ∀ p ∈ G, 0 < p.2 ∧ p.1 ∈ I (p.2 / N))
    (hGI : ∀ w ∈ 1 :: v, ∃ m : ℕ, (m : ℚ) = N * w ∧ I w ≤ Ideal.span {g | (g, m) ∈ G})
    {ψ : blowUpRing G →ₐ[K] K} {φ : A →ₐ[K] K} (hφ : ∀ a, φ a = ψ (algebraMap A _ a)) (hφX : φ ∈ X)
    (hψ : ∃ p, ∃ hp : p ∈ G, ψ ⟨C p.1 * T (-p.2), C_mul_T_mem_blowUpRing hp⟩ ≠ 0)
    {E' : Set (ℚ × Localization.AtPrime (RingHom.ker ψ))}
    (hEE' : ∀ p ∈ E, ∃ n : ℕ, (n : ℚ) = N * p.1 ∧ ∃ x : blowUpRing G,
      (p.1, algebraMap _ _ x) ∈ E' ∧ (x : A[T;T⁻¹]) = C p.2 * T (-n))
    {l : List (Localization.AtPrime (RingHom.ker ψ) × ℚ)} (hl : IsCentre [] E' l)
    (hlψ : ∀ q ∈ l, q.1 ∈ maximalIdeal (Localization.AtPrime (RingHom.ker ψ))) :
    v < l.map Prod.snd := by
  refine h.lt_of_blowUp hpos hE hN hG hGI hφ hφX hψ
    (E' := {p | (p.1, algebraMap _ (Localization.AtPrime (RingHom.ker ψ)) p.2) ∈ E'}) hEE'
    hl.isChain.pairwise (fun q hq ↦ ⟨hlψ q hq, hl.isChain.pos q hq⟩) fun p hp ↦ ?_
  simpa using hl.mem_weightIdeal hp

end FurtherNotions.WeightFiltration
