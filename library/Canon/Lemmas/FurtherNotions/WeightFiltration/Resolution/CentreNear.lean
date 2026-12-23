/-
Centres near the points of a variety.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.Unique
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Centres near points

Let `A` be an algebra over a field `K`.  The points are the homomorphisms from `A` to `K`.  A
function belongs to an ideal `I` **at** the point `q` if a multiple `u a`, with `q u ≠ 0`, belongs
to `I`.

## Main definitions

* `FurtherNotions.WeightFiltration.IsCentreNear E q f l`: the list `l` is a centre of the weighted set
  `E` that contains `q`, in the neighbourhood of `q` in which `f` does not vanish.

## Main results

* `FurtherNotions.WeightFiltration.IsCentreNear.lt_or_eq`: the weights of the centre are the least ones
  at each point of this neighbourhood.
-/

namespace FurtherNotions.WeightFiltration

/-- The ideals of functions of a given weight are compatible with homomorphisms of rings. -/
theorem weightIdeal_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (l : List (A × ℚ))
    (c : ℚ) : weightIdeal (l.map (Prod.map φ id)) c = (weightIdeal l c).map φ := by
  induction l generalizing c with
  | nil =>
    by_cases hc : c ≤ 0
    · simp [weightIdeal, hc, Ideal.map_top]
    · simp [weightIdeal, hc]
  | cons p l ih => simp [weightIdeal, ih, Ideal.map_iSup, Ideal.map_mul, Ideal.map_span]

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A] [Algebra ℚ A]

attribute [local instance] RingHom.ker_isPrime

/-- `IsCentreNear E q f l`: where the function `f` does not vanish, the list `l` is a centre of the
weighted set `E`; this is so at the point `q`, and the centre contains `q`. -/
structure IsCentreNear (E : Set (ℚ × A)) (q : A →ₐ[K] K) (f : A) (l : List (A × ℚ)) : Prop where
  apply_ne_zero : q f ≠ 0
  pairwise : l.Pairwise fun p p' => p'.2 ≤ p.2
  pos : ∀ p ∈ l, 0 < p.2
  apply_eq_zero : ∀ p ∈ l, q p.1 = 0
  isCentre : ∀ r : A →ₐ[K] K, r f ≠ 0 →
    IsCentre [] (Prod.map id (algebraMap A (Localization.AtPrime (RingHom.ker r))) '' E)
      (l.map (Prod.map (algebraMap A (Localization.AtPrime (RingHom.ker r))) id))

variable {E : Set (ℚ × A)} {q r : A →ₐ[K] K} {f : A} {l : List (A × ℚ)}

omit [Algebra ℚ A] in
/-- Membership in the local ring at a point. -/
theorem algebraMap_mem_map_atPrime (r : A →ₐ[K] K) (I : Ideal A) (a : A) :
    algebraMap A (Localization.AtPrime (RingHom.ker r)) a ∈
      I.map (algebraMap A (Localization.AtPrime (RingHom.ker r))) ↔ ∃ u, r u ≠ 0 ∧ u * a ∈ I := by
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff (RingHom.ker r).primeCompl]
  rfl

omit [Algebra ℚ A] in
/-- Functions of positive weight vanish at the points at which the members of the list vanish. -/
theorem apply_eq_zero_of_mem_weightIdeal (hl : ∀ p ∈ l, r p.1 = 0) {c : ℚ} (hc : 0 < c) {a : A}
    (ha : a ∈ weightIdeal l c) : r a = 0 :=
  weightIdeal_le_of_pos (J := RingHom.ker r) hl hc ha

/-- Centres are admissible where they are defined. -/
theorem IsCentreNear.exists_mul_mem (h : IsCentreNear E q f l) (hr : r f ≠ 0) {p : ℚ × A}
    (hp : p ∈ E) : ∃ u, r u ≠ 0 ∧ u * p.2 ∈ weightIdeal l p.1 := by
  have := (h.isCentre r hr).mem_weightIdeal ⟨p, hp, rfl⟩
  rw [weightIdeal_map] at this
  rw [← algebraMap_mem_map_atPrime]
  simpa using this

/-- **The weights of a centre are the least ones**: at a point `r` of the neighbourhood in which `l`
is a centre, each list `l₂` of functions that vanish at `r` for which the members of `E` have at
least their weights has greater weights in the lexicographic order, or the same weights; in the
second case `l` contains `r` and gives at `r` the same ideals as `l₂`. -/
theorem IsCentreNear.lt_or_eq (h : IsCentreNear E q f l) (hr : r f ≠ 0) {l₂ : List (A × ℚ)}
    (hsort : l₂.Pairwise fun p p' => p'.2 ≤ p.2) (hpos : ∀ p ∈ l₂, 0 < p.2)
    (hl₂ : ∀ p ∈ l₂, r p.1 = 0) (hE : ∀ p ∈ E, ∃ u, r u ≠ 0 ∧ u * p.2 ∈ weightIdeal l₂ p.1) :
    l.map Prod.snd < l₂.map Prod.snd ∨ l.map Prod.snd = l₂.map Prod.snd ∧ (∀ p ∈ l, r p.1 = 0) ∧
      ∀ c a, (∃ u, r u ≠ 0 ∧ u * a ∈ weightIdeal l c) ↔
        ∃ u, r u ≠ 0 ∧ u * a ∈ weightIdeal l₂ c := by
  have hmem : ∀ a, algebraMap A (Localization.AtPrime (RingHom.ker r)) a ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime (RingHom.ker r)) ↔ r a = 0 := fun a => by
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff _ (RingHom.ker r), RingHom.mem_ker]
  have key := (h.isCentre r hr).isChain.lt_or_eq (by simp)
    (l₂ := l₂.map (Prod.map (algebraMap A (Localization.AtPrime (RingHom.ker r))) id))
    (List.pairwise_map.2 hsort) (fun p hp => ?_) (fun p hp => ?_)
  · rw [List.map_map, List.map_map] at key
    refine key.imp id fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, fun p hp => ?_, fun c a => ?_⟩
    · exact (hmem p.1).1 (h₂ _ (List.mem_map_of_mem hp))
    · rw [← algebraMap_mem_map_atPrime, ← algebraMap_mem_map_atPrime, ← weightIdeal_map,
        ← weightIdeal_map]
      have := h₃ c
      simp only [List.not_mem_nil, Set.ofPred_false, Ideal.span_empty, sup_bot_eq] at this
      rw [this]
  · obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hp
    exact ⟨(hmem p.1).2 (hl₂ p hp'), hpos p hp'⟩
  · obtain ⟨p, hp, rfl⟩ := hp
    refine Ideal.mem_sup_left ?_
    rw [weightIdeal_map]
    exact (algebraMap_mem_map_atPrime r _ _).2 (hE p hp)

end FurtherNotions.WeightFiltration
