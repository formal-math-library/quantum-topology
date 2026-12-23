/-
Lemmas only: the windings along circles that are exchanged for dual ones.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.IntersectionForm
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.OneTorsionClass
import Canon.Lemmas.FurtherProofs.GradingAgreement.Proofs.SystemChain

/-!
# Circles exchanged for dual ones

Some circles of a handlebody are exchanged for dual circles, which bound in a second handlebody.
Then windings along the old circles that come from the new ones and the second handlebody are
windings along the new ones, and the windings along old and new circles split off.

## Main definitions

* `FurtherProofs.FloerNaturality.IsDualExchange`: circles exchanged for dual ones.
* `FurtherProofs.FloerNaturality.HasExchangeSpan`: the windings along the circles.

## Main results

* `FurtherProofs.FloerNaturality.IsDualExchange.hasExchangeSpan`.
-/

open Set HeegaardFloer FloerAnalysis Bruschlinsky FloerTheory.AbsoluteGrading
open FloerTheory.GradingAgreement
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {a b b' c : Fin d → Circle → S}
  {z : S}

/-- The circles `b'` are those of `b`, but for some that are exchanged for circles that cross them
once and wind like combinations of the circles `a`. -/
structure IsDualExchange (a b b' : Fin d → Circle → S) : Prop where
  /-- Circles with different numbers are disjoint. -/
  disjoint : ∀ i j, i ≠ j → Disjoint (range (b i)) (range (b' j))
  /-- A circle is kept or exchanged. -/
  exchange : ∀ i, range (b i) = range (b' i) ∨
    (∀ δ : C(Circle, S), δ = b' i → degree δ ∈ windingSpan (range (range ∘ a))) ∧
      (∀ s t, b i s = b' i t → crossingSign (b i) (b' i) s t ≠ 0) ∧
        ∃ x, range (b i) ∩ range (b' i) = {x}

/-- The windings along the upper families `b` and `b'` of two handlebodies and the lower one `a`:
those along `b` that come from the two others are windings along `b'`, and the span of the upper
ones is pure. -/
structure HasExchangeSpan (a b b' : Fin d → Circle → S) : Prop where
  /-- The windings along the first upper circles. -/
  span : windingSpan (range (range ∘ b)) ⊓
    (windingSpan (range (range ∘ a)) ⊔ windingSpan (range (range ∘ b'))) ≤
      windingSpan (range (range ∘ b'))
  /-- The windings along the upper circles. -/
  pure : IsPureIn (windingSpan (range (range ∘ b)) ⊔ windingSpan (range (range ∘ b')))

/-- The windings in the span of smooth circles. -/
theorem mem_windingSpan_iff_exists_sum
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i)) {L : H1 S →ₗ[ℤ] ℤ} :
    L ∈ windingSpan (range (range ∘ c)) ↔
      ∃ p : Fin d → ℤ, ∑ k, p k • degree (circleMap (hc k)) = L :=
  mem_windingSpan_iff fun k => (hc k).isEmbedding

/-- Disjoint circles have dual classes of degree zero. -/
theorem degree_eq_zero_of_disjoint {γ δ : Circle → S} {u : H1 S} (hu : IsDualClass γ u)
    (hδ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ δ) (h : Disjoint (range γ) (range δ)) :
    degree (circleMap hδ) u = 0 :=
  (hu δ hδ fun s t e => (disjoint_left.1 h (mem_range_self s) ⟨t, e.symm⟩).elim).trans
    (algebraicIntersection_eq_zero_of_disjoint h)

namespace IsDualExchange

variable (h : IsDualExchange a b b')
include h

/-- The dual classes of an exchanged circle along the old ones. -/
theorem exists_degree_fst (hb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i)) {j : Fin d}
    {u : H1 S} (hu : IsDualClass (b' j) u) (hb' : Function.Injective (b' j))
    (hj : range (b j) ≠ range (b' j)) : ∃ ε : ℤ, ε * ε = 1 ∧
      ∀ i, degree (circleMap (hb i)) u = if i = j then ε else 0 := by
  obtain ⟨-, htr, x, hx⟩ := (h.exchange j).resolve_left hj
  have htr' : ∀ s t, b' j s = b j t → crossingSign (b' j) (b j) s t ≠ 0 := fun s t e h0 =>
    htr t s e.symm (by rw [Reflection.crossingSign_swap, h0, neg_zero])
  refine ⟨algebraicIntersection (b' j) (b j), algebraicIntersection_mul_self_of_meet_once hb'
    (hb j).isEmbedding.injective ((inter_comm _ _).trans hx) htr', fun i => ?_⟩
  split_ifs with hij
  · subst hij
    exact hu _ (hb i) htr'
  · exact degree_eq_zero_of_disjoint hu (hb i) (h.disjoint i j hij).symm

/-- The dual classes of an exchanged circle along the new ones. -/
theorem exists_degree_snd (hb' : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b' i))
    {j : Fin d} {u : H1 S} (hu : IsDualClass (b j) u) (hb : Function.Injective (b j))
    (hj : range (b j) ≠ range (b' j)) : ∃ ε : ℤ, ε * ε = 1 ∧
      ∀ i, degree (circleMap (hb' i)) u = if i = j then ε else 0 := by
  obtain ⟨-, htr, x, hx⟩ := (h.exchange j).resolve_left hj
  refine ⟨algebraicIntersection (b j) (b' j), algebraicIntersection_mul_self_of_meet_once hb
    (hb' j).isEmbedding.injective hx htr, fun i => ?_⟩
  split_ifs with hij
  · subst hij
    exact hu _ (hb' i) htr
  · exact degree_eq_zero_of_disjoint hu (hb' i) (h.disjoint j i (Ne.symm hij))

end IsDualExchange

variable [RiemannSurface S] [CompactSpace S]

/-- The dual class of a circle that winds like circles of a system vanishes along the system. -/
theorem apply_eq_zero_of_mem_windingSpan (ha : IsAttachingFamily a z) {δ : Circle → S}
    (hδ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ δ)
    (h : degree (circleMap hδ) ∈ windingSpan (range (range ∘ a))) {u : H1 S} (hu : IsDualClass δ u)
    {L : H1 S →ₗ[ℤ] ℤ} (hL : L ∈ windingSpan (range (range ∘ a))) : L u = 0 := by
  have key : ∀ k, degree (circleMap (ha.1 k)) u = 0 := fun k => by
    obtain ⟨v, hv, hv0⟩ := exists_isDualClass (ha.1 k)
    obtain ⟨p, hp⟩ := (mem_windingSpan_iff_exists_sum ha.1).1 h
    rw [hu.degree_eq_neg hv hδ (ha.1 k), ← hp, LinearMap.sum_apply, neg_eq_zero]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [LinearMap.smul_apply]
    by_cases hkl : k = l
    · subst hkl
      rw [hv0, smul_zero]
    · rw [degree_eq_zero_of_disjoint hv (ha.1 l) (ha.2.1 hkl), smul_zero]
  obtain ⟨p, rfl⟩ := (mem_windingSpan_iff_exists_sum ha.1).1 hL
  simp [LinearMap.sum_apply, key]

/-- **Circles exchanged for dual ones** have good spans. -/
theorem IsDualExchange.hasExchangeSpan (h : IsDualExchange a b b') (hS : Surface.IsOfType S d 0 0)
    (ha : IsAttachingFamily a z) (hb : IsAttachingFamily b z) (hb' : IsAttachingFamily b' z) :
    HasExchangeSpan a b b' where
  span := by
    rintro L ⟨hL, hL'⟩
    obtain ⟨p, rfl⟩ := (mem_windingSpan_iff_exists_sum hb.1).1 hL
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hj : range (b j) = range (b' j)
    · exact Submodule.smul_mem _ _ (degree_mem_windingSpan (γ := circleMap (hb.1 j))
        (hb.1 j).isEmbedding ⟨j, hj.symm⟩)
    · obtain ⟨u, hu, hu0⟩ := exists_isDualClass (hb'.1 j)
      obtain ⟨ε, hε, hu'⟩ := h.exists_degree_fst hb.1 hu (hb'.1 j).isEmbedding.injective hj
      obtain ⟨A, hA, B, hB, hAB⟩ := Submodule.mem_sup.1 hL'
      have hA0 := apply_eq_zero_of_mem_windingSpan ha (hb'.1 j)
        (((h.exchange j).resolve_left hj).1 (circleMap (hb'.1 j)) rfl) hu hA
      obtain ⟨q, rfl⟩ := (mem_windingSpan_iff_exists_sum hb'.1).1 hB
      have e := LinearMap.congr_fun hAB u
      have h0 : ∀ k, degree (circleMap (hb'.1 k)) u = 0 := fun k => by
        by_cases hkj : j = k
        · exact hkj ▸ hu0
        · exact degree_eq_zero_of_disjoint hu (hb'.1 k) (hb'.2.1 hkj)
      simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, hA0, h0, hu',
        smul_eq_mul, mul_zero, Finset.sum_const_zero, mul_ite, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, add_zero] at e
      have : p j = 0 := by
        have := congrArg (· * ε) e
        simp only [mul_assoc, hε] at this
        omega
      rw [this, zero_smul]
      exact Submodule.zero_mem _
  pure := by
    intro L n hn hL
    obtain ⟨A, hA, B, hB, hAB⟩ := Submodule.mem_sup.1 hL
    obtain ⟨p, rfl⟩ := (mem_windingSpan_iff_exists_sum hb.1).1 hA
    obtain ⟨q, rfl⟩ := (mem_windingSpan_iff_exists_sum hb'.1).1 hB
    obtain ⟨δ, hδ, hd⟩ := GradingAgreement.exists_dual_system hS hb
    obtain ⟨v, hv, -⟩ := hd.exists_dual_classes hb hδ
    -- the new circles are multiples of the old ones, or are taken a multiple of `n` times
    have key : ∀ k, ∃ s r : ℤ, q k • degree (circleMap (hb'.1 k)) =
        s • degree (circleMap (hb.1 k)) + (n * r) • degree (circleMap (hb'.1 k)) := fun k => by
      by_cases hk : range (b k) = range (b' k)
      · obtain ⟨ε, hε⟩ := exists_degree_eq_smul (hb'.1 k).isEmbedding (γ := circleMap (hb'.1 k))
          (γ' := circleMap (hb.1 k)) (hb.1 k).isEmbedding hk.symm
        exact ⟨q k * ε, 0, by rw [mul_zero, zero_smul, add_zero, hε, smul_smul]⟩
      · obtain ⟨u, hu, hu0⟩ := exists_isDualClass (hb.1 k)
        obtain ⟨ε, hε, hu'⟩ := h.exists_degree_snd hb'.1 hu (hb.1 k).isEmbedding.injective hk
        have e := LinearMap.congr_fun hAB u
        have h0 : ∀ l, degree (circleMap (hb.1 l)) u = 0 := fun l => by
          by_cases hlk : k = l
          · exact hlk ▸ hu0
          · exact degree_eq_zero_of_disjoint hu (hb.1 l) (hb.2.1 hlk)
        simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, h0, hu',
          smul_eq_mul, mul_zero, Finset.sum_const_zero, mul_ite, Finset.sum_ite_eq',
          Finset.mem_univ, if_true, zero_add] at e
        refine ⟨0, L u * ε, ?_⟩
        have : q k = n * (L u * ε) := by
          rw [← mul_assoc, ← e, mul_assoc, hε, mul_one]
        rw [zero_smul, zero_add, ← this]
    choose s r hsr using key
    have hsum : n • L = ∑ k, (p k + s k) • degree (circleMap (hb.1 k)) +
        n • ∑ k, r k • degree (circleMap (hb'.1 k)) := by
      rw [← hAB, Finset.sum_congr rfl fun k _ => hsr k, Finset.sum_add_distrib, ← add_assoc,
        ← Finset.sum_add_distrib, Finset.smul_sum]
      simp only [add_smul, mul_smul]
    have hdiv : ∀ i, n ∣ p i + s i := fun i => by
      have e := LinearMap.congr_fun hsum (v i)
      have hv' : ∀ k, degree (circleMap (hb.1 k)) (v i) = if k = i then 1 else 0 := fun k => hv k i
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, hv', smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at e
      exact ⟨L (v i) - ∑ k, r k * degree (circleMap (hb'.1 k)) (v i), by rw [mul_sub]; linarith⟩
    choose t ht using hdiv
    have hL' : L = ∑ k, t k • degree (circleMap (hb.1 k)) +
        ∑ k, r k • degree (circleMap (hb'.1 k)) := by
      refine smul_right_injective _ hn ?_
      simp only [hsum, ht, mul_smul, smul_add, Finset.smul_sum]
    rw [hL']
    exact Submodule.add_mem_sup ((mem_windingSpan_iff_exists_sum hb.1).2 ⟨t, rfl⟩)
      ((mem_windingSpan_iff_exists_sum hb'.1).2 ⟨r, rfl⟩)

end FurtherProofs.FloerNaturality
