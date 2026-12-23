/-
Components of codimension one under a map of affine spaces with rational inverses.
-/
import Canon.Lemmas.AlgebraicSet.Hypersurface
import Mathlib.RingTheory.Nullstellensatz

/-!
# Hypersurface components and inverse images

* `FurtherTheory.mem_purePart_iff_exists_prime`: a point is on a component of codimension one of
  the closure of a set exactly when it is a zero of a prime polynomial that divides every
  polynomial vanishing on the set.
* `FurtherTheory.Pullback.mem_purePart_iff`: for a polynomial map that has, through each point
  outside a coordinate hyperplane, a section with denominators powers of one polynomial, the
  components of codimension one of an inverse image are those of the set, pulled back.
-/

noncomputable section

namespace FurtherTheory

open MvPolynomial

variable {σ τ : Type*} [Fintype σ] {K : Type*} [Field K] {d d' : ℕ}

/-- A point lies on a component of codimension one of the Zariski closure of a set that is not
dense exactly when some prime polynomial vanishes at it and divides every polynomial that vanishes
on the set. -/
theorem mem_purePart_iff_exists_prime (hd : Fintype.card σ = d + 1) {V : Set (σ → K)}
    (hV : vanishingIdeal K V ≠ ⊥) (x : σ → K) :
    x ∈ purePart K d V ↔
      ∃ f : MvPolynomial σ K, Prime f ∧ aeval x f = 0 ∧ ∀ g ∈ vanishingIdeal K V, f ∣ g := by
  simp only [purePart, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨P, ⟨hP, hdim⟩, hx⟩
    obtain ⟨g, hgV, hg⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
    obtain ⟨f, hfP, hf⟩ := hP.1.1.exists_mem_prime_of_ne_bot
      fun e => hg (by simpa [e] using hP.1.2 hgV)
    have hle : Ideal.span {f} ≤ P := (Ideal.span_singleton_le_iff_mem P).2 hfP
    have : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).2 hf
    refine ⟨f, hf, hx f hfP, fun a ha => Ideal.mem_span_singleton.1 ?_⟩
    by_contra hfa
    -- a larger prime would cut down the dimension of the hypersurface
    have hdrop := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor hle)
      (Ideal.Quotient.factor_surjective hle)
      (mem_nonZeroDivisors_of_ne_zero fun e => hfa (Ideal.Quotient.eq_zero_iff_mem.1 e))
      (by rw [Ideal.Quotient.factor_mk]; exact Ideal.Quotient.eq_zero_iff_mem.2 (hP.1.2 ha))
    rw [hdim, ringKrullDim_quotient_span_singleton hd hf.ne_zero (hx f hfP)] at hdrop
    have : d + 1 ≤ d := by exact_mod_cast hdrop
    omega
  · rintro ⟨f, hf, hx, hdvd⟩
    have hle : vanishingIdeal K V ≤ Ideal.span {f} :=
      fun g hg => Ideal.mem_span_singleton.2 (hdvd g hg)
    have hp : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).2 hf
    refine ⟨Ideal.span {f}, ⟨⟨⟨hp, hle⟩, fun Q hQ hQf => ?_⟩,
      ringKrullDim_quotient_span_singleton hd hf.ne_zero hx⟩, fun g hg => ?_⟩
    · obtain ⟨g, hgQ, hg⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (fun h => hV (le_bot_iff.1 (h ▸ hQ.2)) : Q ≠ ⊥)
      obtain ⟨p, hpQ, hp⟩ := hQ.1.exists_mem_prime_of_ne_bot
        fun e => hg (by simpa [e] using hgQ)
      have : Associated f p := hf.associated_of_dvd hp (Ideal.mem_span_singleton.1 (hQf hpQ))
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Q.mem_of_dvd this.symm.dvd hpQ
    · obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.1 hg
      rw [map_mul, hx, zero_mul]

/-- With a dense set there is no component of codimension one. -/
theorem purePart_eq_empty_of_vanishingIdeal_eq_bot (hd : Fintype.card σ = d + 1)
    {V : Set (σ → K)} (hV : vanishingIdeal K V = ⊥) : purePart K d V = ∅ := by
  rw [purePart, hV, Ideal.minimalPrimes_eq_subsingleton_self]
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  simp only [Set.mem_iUnion, exists_prop] at hx
  obtain ⟨P, ⟨rfl, hdim⟩, -⟩ := hx
  have h : ringKrullDim (MvPolynomial σ K ⧸ (⊥ : Ideal (MvPolynomial σ K))) =
      ((d + 1 : ℕ) : WithBot ℕ∞) := by
    rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
      MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
      Nat.card_eq_fintype_card, hd, zero_add]
  rw [h] at hdim
  have : d + 1 = d := by exact_mod_cast hdim
  omega

/-- A polynomial map `F` of affine spaces, a set `S` and an inverse image `S'`: every point off the
zeros of the coordinate `j` lies on the image of a section `L` of `F`, which sends the points of
`S` to `S'` and whose coordinates are polynomials divided by powers of `s`. -/
structure Pullback (F : σ → MvPolynomial τ K) (s : MvPolynomial σ K) (j : τ)
    (S : Set (σ → K)) (S' : Set (τ → K)) : Prop where
  /-- The map sends the inverse image into the set. -/
  mapsTo : ∀ x ∈ S', (fun i => aeval x (F i)) ∈ S
  /-- There is a section through each point off the hyperplane. -/
  section_ : ∀ x : τ → K, x j ≠ 0 → ∃ L : (σ → K) → τ → K,
    L (fun i => aeval x (F i)) = x ∧ aeval (fun i => aeval x (F i)) s ≠ 0 ∧
      (∀ q, aeval q s ≠ 0 → (fun i => aeval (L q) (F i)) = q) ∧
      (∀ q ∈ S, L q ∈ S' ∧ aeval q s ≠ 0) ∧
      ∀ i, ∃ (l : MvPolynomial σ K) (k : ℕ), ∀ q, aeval q s ≠ 0 →
        aeval q l = aeval q s ^ k * L q i

omit [Fintype σ] in
/-- A polynomial followed by a section with denominators is a polynomial up to a power of the
denominator. -/
theorem exists_clear {s : MvPolynomial σ K} {L : (σ → K) → τ → K}
    (hL : ∀ i, ∃ (l : MvPolynomial σ K) (k : ℕ), ∀ q, aeval q s ≠ 0 →
      aeval q l = aeval q s ^ k * L q i) (g : MvPolynomial τ K) :
    ∃ (h : MvPolynomial σ K) (k : ℕ), ∀ q, aeval q s ≠ 0 →
      aeval q h = aeval q s ^ k * aeval (L q) g := by
  induction g using MvPolynomial.induction_on with
  | C c => exact ⟨C c, 0, fun q _ => by simp⟩
  | add f g hf hg =>
    obtain ⟨a, k, ha⟩ := hf
    obtain ⟨b, m, hb⟩ := hg
    refine ⟨a * s ^ m + b * s ^ k, k + m, fun q hq => ?_⟩
    simp only [map_add, map_mul, map_pow, ha q hq, hb q hq]
    ring
  | mul_X f i hf =>
    obtain ⟨a, k, ha⟩ := hf
    obtain ⟨b, m, hb⟩ := hL i
    refine ⟨a * b, k + m, fun q hq => ?_⟩
    simp only [map_mul, aeval_X, ha q hq, hb q hq]
    ring

omit [Fintype σ] in
/-- Two polynomials that agree off a hypersurface are equal. -/
theorem eq_of_forall_aeval_eq [Infinite K] {s f g : MvPolynomial σ K} (hs : s ≠ 0)
    (h : ∀ q : σ → K, aeval q s ≠ 0 → aeval q f = aeval q g) : f = g := by
  have : s * (f - g) = 0 := by
    refine MvPolynomial.funext fun q => ?_
    rw [map_mul, map_zero, mul_eq_zero]
    by_cases hq : aeval q s = 0
    · exact Or.inl (by simpa using hq)
    · exact Or.inr (by simpa [sub_eq_zero] using h q hq)
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hs)

omit [Fintype σ] in
/-- A polynomial with a zero at a point has a prime divisor with a zero there. -/
theorem exists_prime_dvd_aeval_eq_zero {f : MvPolynomial σ K} (hf : f ≠ 0) {x : σ → K}
    (hx : aeval x f = 0) : ∃ p, Prime p ∧ p ∣ f ∧ aeval x p = 0 := by
  obtain ⟨s, hs, u, hu⟩ := UniqueFactorizationMonoid.exists_prime_factors f hf
  have hu' : aeval x (u : MvPolynomial σ K) ≠ 0 := (u.isUnit.map (aeval x)).ne_zero
  have h0 : aeval x s.prod = 0 :=
    (mul_eq_zero.1 (by rw [← map_mul, hu, hx])).resolve_right hu'
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h0
  obtain ⟨p, hp, hpx⟩ := h0
  exact ⟨p, hs p hp, (Multiset.dvd_prod hp).trans ⟨u, hu.symm⟩, hpx⟩

namespace Pullback

variable {F : σ → MvPolynomial τ K} {s : MvPolynomial σ K} {j : τ} {S : Set (σ → K)}
  {S' : Set (τ → K)}

omit [Fintype σ] in
/-- A polynomial vanishing on `S` gives one vanishing on the inverse image. -/
theorem aeval_mem (h : Pullback F s j S S') {g : MvPolynomial σ K}
    (hg : g ∈ vanishingIdeal K S) : aeval F g ∈ vanishingIdeal K S' := by
  intro x hx
  rw [comp_aeval_apply]
  exact hg _ (h.mapsTo x hx)

omit [Fintype σ] in
/-- Through a point off the hyperplane a polynomial vanishing on the inverse image gives one
vanishing on `S`, with the same value up to a non-zero factor. -/
theorem exists_mem_aeval (h : Pullback F s j S S') {x : τ → K} (hx : x j ≠ 0)
    {g : MvPolynomial τ K} (hg : g ∈ vanishingIdeal K S') :
    ∃ g' ∈ vanishingIdeal K S,
      aeval (fun i => aeval x (F i)) g' = 0 ↔ aeval x g = 0 := by
  obtain ⟨L, hLx, hsx, -, hLS, hL⟩ := h.section_ x hx
  obtain ⟨g', k, hg'⟩ := exists_clear hL g
  refine ⟨g', fun q hq => ?_, ?_⟩
  · rw [hg' q (hLS q hq).2, hg _ (hLS q hq).1, mul_zero]
  · rw [hg' _ hsx, hLx, mul_eq_zero, or_iff_right (pow_ne_zero _ hsx)]

omit [Fintype σ] in
/-- The inverse image is dense only with the set. -/
theorem vanishingIdeal_ne_bot_iff [Infinite K] (h : Pullback F s j S S') :
    vanishingIdeal K S ≠ ⊥ ↔ vanishingIdeal K S' ≠ ⊥ := by
  simp only [Submodule.ne_bot_iff]
  constructor
  · rintro ⟨g, hg, hg0⟩
    refine ⟨aeval F g, h.aeval_mem hg, fun he => hg0 ?_⟩
    obtain ⟨L, hLx, hsx, hFL, -, -⟩ := h.section_ (fun _ => 1) one_ne_zero
    have hs : s ≠ 0 := fun e => hsx (by rw [e, map_zero])
    refine eq_of_forall_aeval_eq hs fun q hq => ?_
    have := congrArg (aeval (L q)) he
    rwa [comp_aeval_apply, hFL q hq, map_zero] at this
  · rintro ⟨g, hg, hg0⟩
    obtain ⟨x, hx⟩ : ∃ x : τ → K, aeval x (g * X j) ≠ 0 := by
      by_contra! he
      exact mul_ne_zero hg0 (X_ne_zero j) (MvPolynomial.funext fun x => by simpa using he x)
    rw [map_mul, aeval_X, mul_ne_zero_iff] at hx
    obtain ⟨g', hg', he⟩ := h.exists_mem_aeval hx.2 hg
    exact ⟨g', hg', fun e => hx.1 (he.1 (by rw [e, map_zero]))⟩

/-- Off the hyperplane the components of codimension one of the closure of the inverse image are
those of the closure of the set, pulled back. -/
theorem mem_purePart_iff [Fintype τ] [IsAlgClosed K] (h : Pullback F s j S S')
    (hd : Fintype.card σ = d + 1) (hd' : Fintype.card τ = d' + 1) {x : τ → K} (hx : x j ≠ 0) :
    x ∈ purePart K d' S' ↔ (fun i => aeval x (F i)) ∈ purePart K d S := by
  by_cases hS : vanishingIdeal K S = ⊥
  · have hS' : vanishingIdeal K S' = ⊥ := by
      by_contra hne
      exact h.vanishingIdeal_ne_bot_iff.2 hne hS
    simp [purePart_eq_empty_of_vanishingIdeal_eq_bot hd hS,
      purePart_eq_empty_of_vanishingIdeal_eq_bot hd' hS']
  have hS' := h.vanishingIdeal_ne_bot_iff.1 hS
  rw [mem_purePart_iff_exists_prime hd hS, mem_purePart_iff_exists_prime hd' hS']
  obtain ⟨L, hLx, hsx, hFL, hLS, hL⟩ := h.section_ x hx
  have hs : s ≠ 0 := fun e => hsx (by rw [e, map_zero])
  constructor
  · rintro ⟨f, hf, hfx, hdvd⟩
    obtain ⟨f', m, hf'⟩ := exists_clear hL f
    have key : ∀ g ∈ vanishingIdeal K S, ∃ k, f' ∣ g * s ^ k := fun g hg => by
      obtain ⟨e, he⟩ := hdvd _ (h.aeval_mem hg)
      obtain ⟨e', k, he'⟩ := exists_clear hL e
      refine ⟨m + k, e', eq_of_forall_aeval_eq hs fun q hq => ?_⟩
      have := congrArg (aeval (L q)) he
      rw [comp_aeval_apply, hFL q hq, map_mul] at this
      simp only [map_mul, map_pow, hf' q hq, he' q hq, this]
      ring
    obtain ⟨g₀, hg₀, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
    obtain ⟨k₀, hk₀⟩ := key g₀ hg₀
    have hf'0 : f' ≠ 0 := fun e => mul_ne_zero hne (pow_ne_zero k₀ hs) (by simpa [e] using hk₀)
    have hzero : aeval (fun i => aeval x (F i)) f' = 0 := by rw [hf' _ hsx, hLx, hfx, mul_zero]
    obtain ⟨p, hp, hpf, hpx⟩ := exists_prime_dvd_aeval_eq_zero hf'0 hzero
    refine ⟨p, hp, hpx, fun g hg => ?_⟩
    obtain ⟨k, hk⟩ := key g hg
    refine (hp.dvd_or_dvd (hpf.trans hk)).resolve_right fun hps => hsx ?_
    obtain ⟨c, hc⟩ := hp.dvd_of_dvd_pow hps
    rw [hc, map_mul, hpx, zero_mul]
  · rintro ⟨f, hf, hfx, hdvd⟩
    have hne : aeval F f ≠ 0 := fun e => hf.ne_zero <| eq_of_forall_aeval_eq hs fun q hq => by
      have := congrArg (aeval (L q)) e
      rwa [comp_aeval_apply, hFL q hq, map_zero] at this
    obtain ⟨p, hp, hpf, hpx⟩ := exists_prime_dvd_aeval_eq_zero hne
      (x := x) (by rw [comp_aeval_apply]; exact hfx)
    refine ⟨p, hp, hpx, fun g hg => ?_⟩
    have hm : g * X j ∈ vanishingIdeal K (zeroLocus K (Ideal.span {p})) := by
      intro y hy
      rw [map_mul, aeval_X]
      by_cases hyj : y j = 0
      · rw [hyj, mul_zero]
      · obtain ⟨g', hg', he⟩ := h.exists_mem_aeval hyj hg
        have hfy : aeval (fun i => aeval y (F i)) f = 0 := by
          obtain ⟨c, hc⟩ := hpf
          rw [← comp_aeval_apply, hc, map_mul, hy p (Ideal.mem_span_singleton_self p), zero_mul]
        obtain ⟨c, rfl⟩ := hdvd g' hg'
        rw [he.1 (by rw [map_mul, hfy, zero_mul]), zero_mul]
    have hprime : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp
    rw [vanishingIdeal_zeroLocus_eq_radical, hprime.radical, Ideal.mem_span_singleton] at hm
    refine (hp.dvd_or_dvd hm).resolve_right fun hpj => hx ?_
    obtain ⟨c, hc⟩ := hpj
    have := congrArg (aeval x) hc
    rwa [aeval_X, map_mul, hpx, zero_mul] at this

end Pullback

end FurtherTheory
