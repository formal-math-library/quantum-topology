/-
Points of Poisson surfaces at which two functions generate the maximal ideal.
-/
import Canon.Lemmas.Poisson.PlaneBracket
import Canon.Lemmas.RingTheory.RegularLocal.Domain
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Points of Poisson surfaces with two coordinates

Let two functions generate a maximal ideal after multiplication by a function that does not vanish
at the point.  If their bracket does not vanish there, the bracket is nondegenerate at the point;
if the algebra is a domain and some nonzero prime lies strictly inside the maximal ideal, the
point is smooth.

## Main results

* `HamiltonianWitness.mul_mem_of_adjoin_eq_top`: generation from algebra generators.
* `HamiltonianWitness.nondegenerate_of_pair`: nondegeneracy at such a point.
* `HamiltonianWitness.isRegularLocalRing_of_pair`: smoothness at such a point.
* `HamiltonianWitness.not_isRegularLocalRing_of_sq`: a criterion for a singular point.
-/

noncomputable section

namespace HamiltonianWitness

variable {A : Type} [CommRing A] [Algebra ℂ A] {m I : Ideal A} {s u v : A}

/-- If `s` carries each generator, less its value at the point, into an ideal inside the prime
`m`, it carries all of `m` there. -/
theorem mul_mem_of_adjoin_eq_top {S : Set A} (hS : Algebra.adjoin ℂ S = ⊤) [m.IsPrime]
    (hI : I ≤ m) (hs : s ∉ m) (c : A → ℂ)
    (h : ∀ g ∈ S, s * (g - algebraMap ℂ A (c g)) ∈ I) {a : A} (ha : a ∈ m) : s * a ∈ I := by
  have key : ∀ x : A, ∃ k : ℂ, s * (x - algebraMap ℂ A k) ∈ I := fun x ↦ by
    have hx : x ∈ Algebra.adjoin ℂ S := hS ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem g hg => exact ⟨c g, h g hg⟩
    | algebraMap r => exact ⟨r, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨k, hk⟩ := hx
      obtain ⟨l, hl⟩ := hy
      refine ⟨k + l, ?_⟩
      convert I.add_mem hk hl using 1
      rw [map_add]
      ring
    | mul x y _ _ hx hy =>
      obtain ⟨k, hk⟩ := hx
      obtain ⟨l, hl⟩ := hy
      refine ⟨k * l, ?_⟩
      convert I.add_mem (I.mul_mem_left y hk) (I.mul_mem_left (algebraMap ℂ A k) hl) using 1
      rw [map_mul]
      ring
  obtain ⟨k, hk⟩ := key a
  have hmem : algebraMap ℂ A k ∈ m := by
    simpa using m.sub_mem ha ((Ideal.IsPrime.mem_or_mem ‹m.IsPrime› (hI hk)).resolve_left hs)
  have hk0 : k = 0 := by
    by_contra h0
    exact ‹m.IsPrime›.ne_top (m.eq_top_of_isUnit_mem hmem ((IsUnit.mk0 k h0).map _))
  simpa [hk0] using hk

/-- The bracket is nondegenerate at a maximal ideal generated near the point by two functions
whose bracket does not vanish there. -/
theorem nondegenerate_of_pair (P : PoissonAlgebra ℂ A) [hm : m.IsMaximal] (hu : u ∈ m)
    (hv : v ∈ m) (huv : P.bracket u v ∉ m)
    (hgen : ∀ a ∈ m, ∃ t ∉ m, t * a ∈ Ideal.span {u, v}) :
    ∀ a ∈ m, (∀ b, P.bracket a b ∈ m) → a ∈ m ^ 2 := by
  intro a ha hab
  obtain ⟨t, ht, hta⟩ := hgen a ha
  obtain ⟨g, h, hgh⟩ := Ideal.mem_span_pair.1 hta
  -- the bracket of `g u + h v` with anything vanishes at the point
  have hzero : ∀ b, g * P.bracket u b + h * P.bracket v b ∈ m := fun b ↦ by
    have h1 : P.bracket (t * a) b ∈ m := by
      rw [PoissonPlane.bracket_mul_left]
      exact m.add_mem (m.mul_mem_left _ ha) (m.mul_mem_left _ (hab b))
    rw [← hgh, map_add, LinearMap.add_apply, PoissonPlane.bracket_mul_left,
      PoissonPlane.bracket_mul_left] at h1
    have h2 := m.sub_mem h1 (m.add_mem (m.mul_mem_left (P.bracket g b) hu)
      (m.mul_mem_left (P.bracket h b) hv))
    convert h2 using 1
    ring
  have hg : g ∈ m := by
    have h1 := hzero v
    rw [P.bracket_self, mul_zero, add_zero] at h1
    exact (hm.isPrime.mem_or_mem h1).resolve_right huv
  have hh : h ∈ m := by
    have h1 := hzero u
    rw [P.bracket_self, mul_zero, zero_add, PoissonPlane.bracket_swap, mul_neg, m.neg_mem_iff]
      at h1
    exact (hm.isPrime.mem_or_mem h1).resolve_right huv
  have hta2 : t * a ∈ m ^ 2 := by
    rw [← hgh, pow_two]
    exact add_mem (Ideal.mul_mem_mul hg hu) (Ideal.mul_mem_mul hh hv)
  obtain ⟨r, i, hi, hri⟩ := hm.exists_inv ht
  have hia : i * a ∈ m ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul hi ha
  convert add_mem (Ideal.mul_mem_left _ r hta2) hia using 1
  calc a = (r * t + i) * a := by rw [hri, one_mul]
    _ = r * (t * a) + i * a := by ring

omit [Algebra ℂ A] in
/-- A point of a domain near which two functions generate the maximal ideal is smooth if a
nonzero prime ideal lies strictly inside that ideal. -/
theorem isRegularLocalRing_of_pair [IsDomain A] [IsNoetherianRing A] [m.IsMaximal] (hu : u ∈ m)
    (hv : v ∈ m) (hgen : ∀ a ∈ m, ∃ t ∉ m, t * a ∈ Ideal.span {u, v}) (Q : Ideal A) [Q.IsPrime]
    (hQ : Q ≠ ⊥) (hQm : Q < m) : IsRegularLocalRing (Localization.AtPrime m) := by
  let R := Localization.AtPrime m
  have hmax : IsLocalRing.maximalIdeal R =
      Ideal.span {algebraMap A R u, algebraMap A R v} := by
    refine le_antisymm (fun x hx ↦ ?_) ?_
    · obtain ⟨⟨a, w⟩, rfl⟩ := IsLocalization.mk'_surjective m.primeCompl x
      obtain ⟨t, ht, hta⟩ := hgen a ((IsLocalization.AtPrime.mk'_mem_maximal_iff R m a w).1 hx)
      have himg : algebraMap A R a ∈ (Ideal.span {u, v}).map (algebraMap A R) :=
        (IsLocalization.algebraMap_mem_map_algebraMap_iff m.primeCompl R _ a).2 ⟨t, ht, hta⟩
      rw [Ideal.map_span, Set.image_pair] at himg
      show IsLocalization.mk' R a w ∈ _
      rw [IsLocalization.mk'_eq_mul_mk'_one]
      exact Ideal.mul_mem_right _ _ himg
    · rw [Ideal.span_le]
      rintro x (rfl | rfl)
      · exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R m u).2 hu
      · exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R m v).2 hv
  have : IsNoetherianRing R := IsLocalization.isNoetherianRing m.primeCompl R inferInstance
  refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height m R]
  have h2 : (IsLocalRing.maximalIdeal R).spanFinrank ≤ 2 := by
    rw [hmax]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)).trans ?_
    exact (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
  have : (⊥ : Ideal A).IsPrime := Ideal.isPrime_bot
  have h01 : (⊥ : Ideal A).height < Q.height :=
    Ideal.height_strict_mono_of_isPrime (bot_lt_iff_ne_bot.2 hQ)
  have h12 : Q.height < m.height := Ideal.height_strict_mono_of_isPrime hQm
  have h3 : (2 : ℕ∞) ≤ m.height := by
    have hQ1 : (1 : ℕ∞) ≤ Q.height := Order.one_le_iff_ne_zero.2 h01.ne_bot
    calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ Q.height + 1 := add_le_add hQ1 le_rfl
      _ ≤ m.height := Order.add_one_le_of_lt h12
  calc ((IsLocalRing.maximalIdeal R).spanFinrank : WithBot ℕ∞)
      ≤ ((2 : ℕ) : WithBot ℕ∞) := by exact_mod_cast h2
    _ ≤ m.height := WithBot.coe_le_coe.2 h3

omit [Algebra ℂ A] in
/-- In a regular local ring an element off the square of the maximal ideal is prime, so a point
is singular when such an element divides `b²` and not `b` there. -/
theorem not_isRegularLocalRing_of_sq [IsDomain A] [m.IsPrime] {a b c : A} (ha : a ∈ m)
    (ha2 : ∀ t ∉ m, t * a ∉ m ^ 2) (hac : a * c = b * b)
    (hb : ∀ g w, g * a = b * w → w ∈ m) : ¬ IsRegularLocalRing (Localization.AtPrime m) := by
  intro hreg
  let R := Localization.AtPrime m
  have hmax : algebraMap A R a ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff R m a).2 ha
  have hmax2 : algebraMap A R a ∉ IsLocalRing.maximalIdeal R ^ 2 := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m R, ← Ideal.map_pow]
    intro h
    obtain ⟨t, ht, hta⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff m.primeCompl R _ a).1 h
    exact ha2 t ht hta
  have hquot : IsRegularLocalRing (R ⧸ Ideal.span {algebraMap A R a}) :=
    (IsRegularLocalRing.quotient_span_singleton_of_notMem_sq hmax hmax2).1
  have hprime : (Ideal.span {algebraMap A R a}).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).1 (IsRegularLocalRing.isDomain _)
  have hdvd : algebraMap A R b * algebraMap A R b ∈ Ideal.span {algebraMap A R a} := by
    rw [← map_mul, ← hac, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.1 ((hprime.mem_or_mem hdvd).elim id id)
  obtain ⟨⟨g, w⟩, hgw⟩ := IsLocalization.surj m.primeCompl q
  refine w.2 (hb g w (IsLocalization.injective R (Ideal.primeCompl_le_nonZeroDivisors m) ?_))
  rw [map_mul, map_mul, ← hgw, ← hq]
  ring

end HamiltonianWitness

end
