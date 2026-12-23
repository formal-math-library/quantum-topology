/-
The second-order congruences of the functional of the power sum element.
-/
import Canon.Lemmas.LMOV.Congruence.CentralValue
import Canon.Lemmas.LMOV.Congruence.StandardTrace
import Canon.Lemmas.LMOV.Congruence.WeightedSum

/-!
# The functional of the power sum element

Let `X` stand for `[n]` times the power sum of degree `n` and let `θ c = tr (c X)` on central
elements.  Then `θ c` is the sum over the hooks of their weights times the values of `c`.  At a
root of unity of order `n` the weights, and the values of a central element, agree modulo `[n]`,
and this gives congruences modulo `e ^ 2` and `e ^ 4`.

The two inputs on diagrams, the list of the hooks with the values of the character at the cycle
and the divisibility of the alternating sum of the block traces by `[n]`, are hypotheses here.

## Main results

* `LMOV.Congruence.sq_dvd_stdTrace_mul_sub`: `θ 1 θ (c d) = θ c θ d` modulo `e ^ 2`.
* `LMOV.Congruence.sq_dvd_stdTrace_bundleTwist_mul_sub`, and for the inverse twist.
* `LMOV.Congruence.exists_casimir_eq_sq_smul`: the Casimir sum of `X` is divisible by `e ^ 2`.
* `LMOV.Congruence.pow_four_dvd_stdTrace_casimir_sub`: the congruence modulo `e ^ 4`.
-/

noncomputable section

namespace LMOV.Congruence

open Finset HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram

/-- The list of the hooks with `n` cells by their legs, with the values of the character at the
cycle of length `n`. -/
structure IsHookFamily (n : ℕ) (H : Fin n → YoungDiagram) : Prop where
  /-- The hooks have `n` cells. -/
  card : ∀ j, (H j).card = n
  /-- The hook of the corner cell is the whole diagram. -/
  hookLength_eq : ∀ j, (H j).hookLength (0, 0) = n
  /-- The leg of the hook `j` has `j` cells. -/
  colLen_eq : ∀ j : Fin n, (H j).colLen 0 = j + 1
  /-- The content sum. -/
  content_eq : ∀ j : Fin n,
    2 * ∑ c ∈ (H j).cells, ((c.2 : ℤ) - c.1) = (n : ℤ) * ((n : ℤ) - 1 - 2 * j)
  /-- The value at the cycle on a hook. -/
  cycleCharacter_eq : ∀ j : Fin n, cycleCharacter n (H j) = (-1) ^ (j : ℕ)
  /-- The value at the cycle on the other diagrams. -/
  cycleCharacter_eq_zero : ∀ ν : YoungDiagram, ν.card = n → (∀ j, H j ≠ ν) →
    cycleCharacter n ν = 0

/-- Different indices give different hooks. -/
theorem IsHookFamily.injective {n : ℕ} {H : Fin n → YoungDiagram} (h : IsHookFamily n H) :
    Function.Injective H := fun i j hij => by
  have hi := h.colLen_eq i
  rw [hij, h.colLen_eq j] at hi
  exact Fin.ext (by omega)

variable {R : Type*} [CommRing R] (s : Rˣ) {K : Type*} [Field K] [CharZero K] (f : R →+* K)
  (ht : Admissible (Units.map (f : R →* K) (s ^ 2))) [DecidableEq YoungDiagram] {m : ℕ}

/-- The element `y` multiplies the block trace at every diagram by the image of `ω`. -/
def HasValue (y : Hk s (m + 1)) (ω : YoungDiagram → R) : Prop :=
  ∀ ν : YoungDiagram, ν.card = m + 1 → ∀ g,
    Matrix.blockTrace (seminormalRep ht (m + 1) (mapUnit f (s ^ 2) (m + 1) (y * g))) Std.shape ν =
      f (ω ν) *
        Matrix.blockTrace (seminormalRep ht (m + 1) (mapUnit f (s ^ 2) (m + 1) g)) Std.shape ν

variable {s f ht}

omit [CharZero K] in
/-- The values multiply. -/
theorem HasValue.mul {y y' : Hk s (m + 1)} {ω ω' : YoungDiagram → R}
    (h : HasValue s f ht y ω) (h' : HasValue s f ht y' ω') :
    HasValue s f ht (y * y') fun ν => ω ν * ω' ν := fun ν hν g => by
  rw [mul_assoc, h ν hν, h' ν hν, map_mul, mul_assoc]

variable {H : Fin (m + 1) → YoungDiagram} {X : Hk s (m + 1)} {ε : R}

omit [CharZero K] in
/-- The sum of the block traces against the character at the cycle runs over the hooks. -/
theorem IsHookFamily.sum_eq (hH : IsHookFamily (m + 1) H) (F : YoungDiagram → K) :
    ∑ ν ∈ diagramsOfSize (m + 1), (cycleCharacter (m + 1) ν : K) * F ν =
      ∑ j : Fin (m + 1), (-1) ^ (j : ℕ) * F (H j) := by
  rw [← sum_subset (s₁ := univ.image H) (fun ν hν => by
      obtain ⟨j, -, rfl⟩ := mem_image.1 hν
      exact mem_diagramsOfSize.2 (hH.card j)) fun ν hν hn => by
      rw [hH.cycleCharacter_eq_zero ν (mem_diagramsOfSize.1 hν) fun j hj =>
        hn (mem_image.2 ⟨j, mem_univ j, hj⟩), Rat.cast_zero, zero_mul],
    sum_image fun i _ j _ h => hH.injective h]
  exact sum_congr rfl fun j _ => by rw [hH.cycleCharacter_eq, Rat.cast_pow, Rat.cast_neg,
    Rat.cast_one]

omit [Field K] [CharZero K] [DecidableEq YoungDiagram] in
/-- The weight of a hook times its scalar is `[n]` with the sign of the leg. -/
theorem IsHookFamily.hookWeight_mul (hH : IsHookFamily (m + 1) H)
    (hp : IsRootParam s (m + 1) ε) (j : Fin (m + 1)) :
    hookWeight s (m + 1) j * hookScalar s (H j) = (-1) ^ (j : ℕ) * bundleNum s (m + 1) := by
  have h := hp.hookWeight_mul_hookScalar s (hH.card j) (hH.hookLength_eq j)
  rwa [hH.colLen_eq, Nat.add_sub_cancel] at h

/-- **The functional through the hooks.** -/
theorem HasValue.stdTrace_mul (hf : Function.Injective f) (hp : IsRootParam s (m + 1) ε)
    (hX : IsPowerSumElt s f ht (m + 1) X) (hH : IsHookFamily (m + 1) H) {y : Hk s (m + 1)}
    {ω : YoungDiagram → R} (h : HasValue s f ht y ω) :
    stdTrace s (m + 1) (y * X) = ∑ j : Fin (m + 1), hookWeight s (m + 1) j * ω (H j) := by
  apply hf
  rw [map_stdTrace_eq_sum s f ht, map_sum]
  refine (sum_congr rfl fun ν hν => ?_).trans ((hH.sum_eq fun ν =>
    f (bundleNum s (m + 1)) * f (ω ν) * (f (hookScalar s ν))⁻¹).trans (sum_congr rfl fun j _ => ?_))
  · rw [h ν (mem_diagramsOfSize.1 hν), hX.blockTrace_eq ν (mem_diagramsOfSize.1 hν)]
    ring
  · have hw := congrArg f (hH.hookWeight_mul hp j)
    rw [map_mul, map_mul, map_pow, map_neg, map_one] at hw
    rw [← mul_assoc, ← mul_assoc, ← hw, map_mul, mul_right_comm _ (f (ω _)),
      mul_inv_cancel_right₀ (map_hookScalar_ne_zero s f ht _)]

/-- **The functional at `1`.** -/
theorem stdTrace_powerSumElt (hf : Function.Injective f) (hp : IsRootParam s (m + 1) ε)
    (hX : IsPowerSumElt s f ht (m + 1) X) (hH : IsHookFamily (m + 1) H) :
    stdTrace s (m + 1) X = ∑ j : Fin (m + 1), hookWeight s (m + 1) j := by
  have h1 : HasValue s f ht (1 : Hk s (m + 1)) fun _ => 1 := fun ν _ g => by
    rw [one_mul, map_one, one_mul]
  have h := h1.stdTrace_mul hf hp hX hH
  simpa using h

omit [Field K] [CharZero K] [DecidableEq YoungDiagram] in
/-- The weights of any two hooks agree modulo `[n]`. -/
theorem dvd_hookWeight_sub_hookWeight (hp : IsRootParam s (m + 1) ε) (i j : Fin (m + 1)) :
    bundleNum s (m + 1) ∣ hookWeight s (m + 1) i - hookWeight s (m + 1) j := by
  simpa using dvd_sub (hp.dvd_hookWeight_sub s i.isLt) (hp.dvd_hookWeight_sub s j.isLt)

omit [Field K] [CharZero K] [DecidableEq YoungDiagram] in
/-- `e = z [n]`. -/
theorem skeinE_eq_mul : skeinE s (m + 1) = skeinZ s * bundleNum s (m + 1) := by
  have h := sub_one_mul_qnum (s ^ 2) ((m + 1 : ℕ) : ℤ)
  rw [zp_natCast] at h
  have h1 : ((s⁻¹ : Rˣ) : R) * s = 1 := s.inv_mul
  rw [skeinE, skeinZ, bundleNum, Nat.add_sub_cancel, ← inv_pow, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  rw [Units.val_pow_eq_pow_val] at h
  have h2 : ((s⁻¹ : Rˣ) : R) ^ (m + 1) * (s : R) ^ (m + 1) = 1 := by rw [← mul_pow, h1, one_pow]
  linear_combination -((s⁻¹ : Rˣ) : R) ^ (m + 1) * h +
    ((s⁻¹ : Rˣ) : R) ^ m * qnum (s ^ 2) ((m + 1 : ℕ) : ℤ) * (s : R) * h1 -
      (s : R) ^ (m + 1) * h2

omit [Field K] [CharZero K] [DecidableEq YoungDiagram] in
/-- Divisibility by a power of `e` is divisibility by that power of `[n]`. -/
theorem skeinE_pow_dvd_iff (hp : IsRootParam s (m + 1) ε) (k : ℕ) (x : R) :
    skeinE s (m + 1) ^ k ∣ x ↔ bundleNum s (m + 1) ^ k ∣ x := by
  rw [skeinE_eq_mul, mul_pow, (hp.isUnit_z.pow k).mul_left_dvd]

omit [Field K] [CharZero K] [DecidableEq YoungDiagram] in
/-- Half the order gives a unit `y = 1` modulo `[n]` with `s ^ (n k) = ε ^ (n - 1) y ^ k` for `k`
of the parity of `n - 1`. -/
theorem exists_unit_zpow_eq (hp : IsRootParam s (m + 1) ε) :
    ∃ y : Rˣ, bundleNum s (m + 1) ∣ (y : R) - 1 ∧ ∀ k : ℤ, Even (k - (m : ℤ)) →
      ((s ^ (((m + 1 : ℕ) : ℤ) * k) : Rˣ) : R) = ε ^ m * ((y ^ k : Rˣ) : R) := by
  obtain ⟨u, hu⟩ : ∃ u : Rˣ, (u : R) = ε :=
    ⟨⟨ε, ε, hp.mul_self, hp.mul_self⟩, rfl⟩
  have huu : u * u = 1 := Units.ext (by rw [Units.val_mul, hu, hp.mul_self, Units.val_one])
  refine ⟨s ^ (m + 1) * u, ?_, fun k hk => ?_⟩
  · rw [bundleNum_dvd_iff, Units.val_mul, hu, Units.val_pow_eq_pow_val]
    obtain ⟨c, hc⟩ := hp.dvd_pow_sub
    exact ⟨c * ε, by linear_combination ε * hc + hp.mul_self⟩
  · obtain ⟨l, hl⟩ := hk
    have h2 : u ^ k = u ^ m := by
      rw [show k = (m : ℤ) + 2 * l by omega, zpow_add, zpow_natCast, zpow_mul,
        show u ^ (2 : ℤ) = u * u from zpow_two u, huu, one_zpow, mul_one]
    rw [← hu, ← Units.val_pow_eq_pow_val, ← Units.val_mul, mul_zpow, h2, ← mul_assoc,
      mul_comm (u ^ m), mul_assoc, ← mul_pow, huu, one_pow, mul_one, zpow_mul, zpow_natCast]

omit [Field K] [CharZero K] [DecidableEq YoungDiagram] in
/-- The sum over the hooks with a power of a twist is unchanged modulo `[n] ^ 2`. -/
theorem IsHookFamily.sq_dvd_sum_twist_sub (hH : IsHookFamily (m + 1) H)
    (hp : IsRootParam s (m + 1) ε) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (a : Fin (m + 1) → R)
    (ha : ∀ i j, bundleNum s (m + 1) ∣ a i - a j) :
    bundleNum s (m + 1) ^ 2 ∣ ∑ j, a j *
        (((s ^ (2 * ∑ c ∈ (H j).cells, ((c.2 : ℤ) - c.1))) ^ σ : Rˣ) : R) - ε ^ m * ∑ j, a j := by
  obtain ⟨y, hy, hyk⟩ := exists_unit_zpow_eq hp
  have hk : ∀ j : Fin (m + 1), (((s ^ (2 * ∑ c ∈ (H j).cells, ((c.2 : ℤ) - c.1))) ^ σ : Rˣ) : R) =
      ε ^ m * ((y ^ (σ * ((m : ℤ) - 2 * j)) : Rˣ) : R) := fun j => by
    rw [← zpow_mul, hH.content_eq, ← hyk (σ * ((m : ℤ) - 2 * j))]
    · congr 2
      push_cast
      ring
    · rcases hσ with rfl | rfl
      · exact ⟨-(j : ℤ), by ring⟩
      · exact ⟨(j : ℤ) - m, by ring⟩
  have hsum : ∑ j : Fin (m + 1), σ * ((m : ℤ) - 2 * j) = 0 := by
    have h : ∑ j : Fin (m + 1), (j : ℤ) * 2 = (m : ℤ) * (m + 1) := by
      have h := sum_range_id_mul_two (m + 1)
      rw [sum_range, Nat.add_sub_cancel, Finset.sum_mul] at h
      exact_mod_cast h.trans (mul_comm _ _)
    rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [mul_comm (2 : ℤ)]
    rw [h]
    push_cast
    ring
  have h := WeightedSum.sq_dvd_sum_mul_zpow_sub y hy _ hsum a ha
  simp only [hk]
  have he : ∑ j, a j * (ε ^ m * ((y ^ (σ * ((m : ℤ) - 2 * j)) : Rˣ) : R)) - ε ^ m * ∑ j, a j =
      ε ^ m * (∑ j, a j * ((y ^ (σ * ((m : ℤ) - 2 * j)) : Rˣ) : R) - ∑ j, a j) := by
    rw [mul_sub, mul_sum _ _ (ε ^ m)]
    exact congrArg (· - _) ((sum_congr rfl fun j _ => by ring).trans (mul_sum _ _ _).symm)
  rw [he]
  exact dvd_mul_of_dvd_right h _

variable (s f ht) in
/-- The hypothesis on central elements: their values at the hooks agree modulo `[n]`. -/
def HasHookCongruence (H : Fin (m + 1) → YoungDiagram) : Prop :=
  ∀ (c : Hk s (m + 1)) (ω : YoungDiagram → R), (∀ g, c * g = g * c) → HasValue s f ht c ω →
    ∀ i j, bundleNum s (m + 1) ∣ ω (H i) - ω (H j)

variable (hf : Function.Injective f) (hp : IsRootParam s (m + 1) ε)
  (hX : IsPowerSumElt s f ht (m + 1) X) (hH : IsHookFamily (m + 1) H)
  (hC : HasHookCongruence s f ht H) {c d : Hk s (m + 1)}

include hf hp hX hH hC in
/-- **The functional is multiplicative modulo `e ^ 2`.** -/
theorem sq_dvd_stdTrace_mul_sub (hc : ∀ g, c * g = g * c) (hd : ∀ g, d * g = g * d) :
    skeinE s (m + 1) ^ 2 ∣ stdTrace s (m + 1) X * stdTrace s (m + 1) (c * d * X) -
      stdTrace s (m + 1) (c * X) * stdTrace s (m + 1) (d * X) := by
  obtain ⟨ω, hω⟩ := exists_centralValue s f ht hc
  obtain ⟨η, hη⟩ := exists_centralValue s f ht hd
  rw [skeinE_pow_dvd_iff hp, stdTrace_powerSumElt hf hp hX hH,
    (HasValue.mul hω hη).stdTrace_mul hf hp hX hH, HasValue.stdTrace_mul hf hp hX hH hω,
    HasValue.stdTrace_mul hf hp hX hH hη]
  exact WeightedSum.sq_dvd_sum_mul_sum_sub _ _ _ (hC c ω hc hω) (hC d η hd hη)

omit [Field K] [CharZero K] [DecidableEq YoungDiagram] in
include hp in
/-- The products of weights and congruent values are congruent. -/
theorem dvd_weight_mul_sub {ω : YoungDiagram → R}
    (hω : ∀ i j, bundleNum s (m + 1) ∣ ω (H i) - ω (H j)) (i j : Fin (m + 1)) :
    bundleNum s (m + 1) ∣
      hookWeight s (m + 1) i * ω (H i) - hookWeight s (m + 1) j * ω (H j) := by
  have h : hookWeight s (m + 1) i * ω (H i) - hookWeight s (m + 1) j * ω (H j) =
      (hookWeight s (m + 1) i - hookWeight s (m + 1) j) * ω (H i) +
        hookWeight s (m + 1) j * (ω (H i) - ω (H j)) := by ring
  rw [h]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_hookWeight_sub_hookWeight hp i j) _)
    (dvd_mul_of_dvd_right (hω i j) _)

include hf hp hX hH hC in
/-- **The full twist acts as `ε ^ (n - 1)` modulo `e ^ 2`.** -/
theorem sq_dvd_stdTrace_bundleTwist_mul_sub (hc : ∀ g, c * g = g * c) :
    skeinE s (m + 1) ^ 2 ∣
      stdTrace s (m + 1) ((bundleTwist s (m + 1) : Hk s (m + 1)) * c * X) -
        ε ^ m * stdTrace s (m + 1) (c * X) := by
  obtain ⟨ω, hω⟩ := exists_centralValue s f ht hc
  have hT : HasValue s f ht (bundleTwist s (m + 1) : Hk s (m + 1)) fun ν =>
      ((s ^ (2 * ∑ c ∈ ν.cells, ((c.2 : ℤ) - c.1)) : Rˣ) : R) :=
    fun ν _ g => blockTrace_bundleTwist_mul s f ht g ν
  rw [skeinE_pow_dvd_iff hp, (hT.mul hω).stdTrace_mul hf hp hX hH,
    HasValue.stdTrace_mul hf hp hX hH hω]
  have h := hH.sq_dvd_sum_twist_sub hp 1 (Or.inl rfl) _ (dvd_weight_mul_sub hp (hC c ω hc hω))
  simpa only [zpow_one, mul_assoc, mul_left_comm, mul_comm] using h

include hf hp hX hH hC in
/-- **The inverse full twist acts as `ε ^ (n - 1)` modulo `e ^ 2`.** -/
theorem sq_dvd_stdTrace_bundleTwist_inv_mul_sub (hc : ∀ g, c * g = g * c) :
    skeinE s (m + 1) ^ 2 ∣
      stdTrace s (m + 1)
          ((((bundleTwist s (m + 1))⁻¹ : (Hk s (m + 1))ˣ) : Hk s (m + 1)) * c * X) -
        ε ^ m * stdTrace s (m + 1) (c * X) := by
  obtain ⟨ω, hω⟩ := exists_centralValue s f ht hc
  have hT : HasValue s f ht (((bundleTwist s (m + 1))⁻¹ : (Hk s (m + 1))ˣ) : Hk s (m + 1))
      fun ν => (((s ^ (2 * ∑ c ∈ ν.cells, ((c.2 : ℤ) - c.1))) ^ (-1 : ℤ) : Rˣ) : R) :=
    fun ν _ g => by simpa only [zpow_neg_one] using blockTrace_bundleTwist_inv_mul s f ht g ν
  rw [skeinE_pow_dvd_iff hp, (hT.mul hω).stdTrace_mul hf hp hX hH,
    HasValue.stdTrace_mul hf hp hX hH hω]
  have h := hH.sq_dvd_sum_twist_sub hp (-1) (Or.inr rfl) _
    (dvd_weight_mul_sub hp (hC c ω hc hω))
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h

include hf hp hX in
/-- **The Casimir sum of the power sum element is divisible by `e ^ 2`**, as soon as `[n]` divides
the sum of the block traces against the character at the cycle. -/
theorem exists_casimir_eq_sq_smul
    (hL : ∀ g : Hk s (m + 1), ∃ L : R, ∑ ν ∈ diagramsOfSize (m + 1),
      (cycleCharacter (m + 1) ν : K) *
        Matrix.blockTrace (seminormalRep ht (m + 1) (mapUnit f (s ^ 2) (m + 1) g)) Std.shape ν =
      f (bundleNum s (m + 1) * L)) :
    ∃ Y, casimir s X = skeinE s (m + 1) ^ 2 • Y := by
  choose L hL using hL
  obtain ⟨u, hu⟩ := hp.isUnit_z
  refine ⟨∑ w, (((u ^ 2)⁻¹ : Rˣ) : R) • L (permCross s w⁻¹) • permCross s w, ?_⟩
  have hcoef : ∀ w, stdTrace s (m + 1) (casimir s X * permCross s w) =
      bundleNum s (m + 1) ^ 2 * L (permCross s w) := fun w => by
    apply hf
    rw [map_stdTrace_casimir_mul s f ht, pow_two (bundleNum s (m + 1)), mul_assoc, map_mul, ← hL,
      mul_sum]
    refine sum_congr rfl fun ν hν => ?_
    rw [hX.blockTrace_eq ν (mem_diagramsOfSize.1 hν), mul_assoc]
  conv_lhs => rw [← sum_stdTrace_smul_permCross s (casimir s X)]
  rw [smul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [hcoef, smul_smul, smul_smul, skeinE_eq_mul, ← hu, mul_pow, ← Units.val_pow_eq_pow_val]
  congr 1
  rw [mul_comm _ (((u ^ 2)⁻¹ : Rˣ) : R), Units.inv_mul_cancel_left]

include hf hp hX hH hC in
/-- **The congruence modulo `e ^ 4`.** -/
theorem pow_four_dvd_stdTrace_casimir_sub (hc : ∀ g, c * g = g * c) :
    skeinE s (m + 1) ^ 4 ∣ -(-skeinZ s) ^ (m + 1) * skeinZ s ^ 2 *
        stdTrace s (m + 1) (c * (((bundleTwist s (m + 1))⁻¹ : (Hk s (m + 1))ˣ) : Hk s (m + 1)) *
          casimir s X * X) -
      ε ^ m * ((m + 1 : ℕ) : R) * skeinZ s * skeinE s (m + 1) ^ 2 *
        stdTrace s (m + 1) (c * X) := by
  obtain ⟨ω, hω⟩ := exists_centralValue s f ht hc
  obtain ⟨γ, hγ⟩ := exists_centralValue s f ht fun g => (casimir_commute s X g).eq
  have hT : HasValue s f ht (((bundleTwist s (m + 1))⁻¹ : (Hk s (m + 1))ˣ) : Hk s (m + 1))
      fun ν => (((s ^ (2 * ∑ c ∈ ν.cells, ((c.2 : ℤ) - c.1))) ^ (-1 : ℤ) : Rˣ) : R) :=
    fun ν _ g => by simpa only [zpow_neg_one] using blockTrace_bundleTwist_inv_mul s f ht g ν
  -- the value of the Casimir sum at a hook
  have hcas : ∀ j : Fin (m + 1),
      hookWeight s (m + 1) j * γ (H j) = bundleNum s (m + 1) ^ 2 := fun j => by
    obtain ⟨y, -, -, hy⟩ := exists_shapeElt s f ht (hH.card j)
    have h1 := map_stdTrace_casimir_mul s f ht X y
    rw [map_stdTrace_eq_sum s f ht,
      sum_eq_single_of_mem (H j) (mem_diagramsOfSize.2 (hH.card j)) fun ν hν hne => by
        rw [hγ ν (mem_diagramsOfSize.1 hν), hy, if_neg hne, mul_zero, zero_mul],
      sum_eq_single_of_mem (H j) (mem_diagramsOfSize.2 (hH.card j)) fun ν _ hne => by
        rw [hy, if_neg hne, mul_zero],
      hγ _ (hH.card j), hy, if_pos rfl, hX.blockTrace_eq _ (hH.card j), hH.cycleCharacter_eq,
      mul_inv_cancel_right₀ (map_hookScalar_ne_zero s f ht _)] at h1
    apply hf
    rw [map_mul, h1, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, sq, map_mul]
    have hw := congrArg f (hH.hookWeight_mul hp j)
    rw [map_mul, map_mul, map_pow, map_neg, map_one] at hw
    have hsq : (-1 : K) ^ (j : ℕ) * (-1) ^ (j : ℕ) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    linear_combination f (bundleNum s (m + 1)) * (-1) ^ (j : ℕ) * hw +
      f (bundleNum s (m + 1)) ^ 2 * hsq
  have htr : stdTrace s (m + 1) (c *
      (((bundleTwist s (m + 1))⁻¹ : (Hk s (m + 1))ˣ) : Hk s (m + 1)) * casimir s X * X) =
      bundleNum s (m + 1) ^ 2 * ∑ j : Fin (m + 1), ω (H j) *
        (((s ^ (2 * ∑ c ∈ (H j).cells, ((c.2 : ℤ) - c.1))) ^ (-1 : ℤ) : Rˣ) : R) := by
    rw [((HasValue.mul hω hT).mul hγ).stdTrace_mul hf hp hX hH, mul_sum]
    exact sum_congr rfl fun j _ => by
      linear_combination (ω (H j) *
        (((s ^ (2 * ∑ c ∈ (H j).cells, ((c.2 : ℤ) - c.1))) ^ (-1 : ℤ) : Rˣ) : R)) * hcas j
  obtain ⟨p, hp1⟩ := hH.sq_dvd_sum_twist_sub hp (-1) (Or.inr rfl) _ (hC c ω hc hω)
  obtain ⟨q, hq⟩ := WeightedSum.sq_dvd_sum_mul_sum_sub_card
    (fun j : Fin (m + 1) => hookWeight s (m + 1) j) (fun j => ω (H j))
    (dvd_hookWeight_sub_hookWeight hp) (hC c ω hc hω)
  rw [Fintype.card_fin] at hq
  have hw0 : ∑ j : Fin (m + 1), hookWeight s (m + 1) (j : ℕ) = (-skeinZ s) ^ m := by
    rw [← sum_range fun j => hookWeight s (m + 1) j, hp.sum_hookWeight, Nat.add_sub_cancel]
  rw [hw0] at hq
  obtain ⟨u, hu⟩ := hp.isUnit_z
  have hzu : skeinZ s * ((u⁻¹ : Rˣ) : R) = 1 := by rw [← hu, Units.mul_inv]
  rw [htr, HasValue.stdTrace_mul hf hp hX hH hω, pow_succ (-skeinZ s), skeinE_eq_mul]
  refine ⟨((u⁻¹ : Rˣ) : R) * ((-skeinZ s) ^ m * p + ε ^ m * q), ?_⟩
  linear_combination ((-skeinZ s) ^ m * skeinZ s ^ 3 * bundleNum s (m + 1) ^ 2) * hp1 +
    (ε ^ m * skeinZ s ^ 3 * bundleNum s (m + 1) ^ 2) * hq -
    (skeinZ s ^ 3 * bundleNum s (m + 1) ^ 4 * ((-skeinZ s) ^ m * p + ε ^ m * q)) * hzu

end LMOV.Congruence
