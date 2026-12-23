/-
The weight polynomials of regular spaces are additive.
-/
import Canon.Lemmas.Bordism.ComponentRestriction
import Canon.Lemmas.FurtherNotions.WeightFiltration.Algebra.WeightPolynomial
import Canon.Lemmas.FurtherNotions.WeightFiltration.RegularSpace.Agreement
import Canon.Lemmas.FurtherNotions.WeightFiltration.RegularSpace.PushOut

/-!
# Additivity of the weight polynomial

Let `f : T' → T` be a regular map of spaces that is bijective off the closed subspace `B` of `T`,
with preimage `B'`.  Then the weight polynomials of `T` and `B` differ by as much as those of `T'`
and `B'`.

## Main results

* `FurtherNotions.WeightFiltration.RegularSpace.exists_isHypercovering`: hypercoverings exist.
* `FurtherNotions.WeightFiltration.IsBlowUpSquare.weightPolynomial_add`
-/

open AlgebraicTopology FurtherTheory IncreasingFiltration Module Module.Grassmannian Finset

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

variable {T T' B B' : Type} [TopologicalSpace T] [TopologicalSpace T'] [TopologicalSpace B]
  [TopologicalSpace B']

namespace RegularSpace

variable (𝓡 : RegularSpace T)

/-- Every regular space has hypercoverings with any number of levels. -/
theorem exists_isHypercovering (m : ℕ) : ∃ (X : SmoothTruncation pointPair m)
    (ε : (levelSpace X).Augmentation T), (∀ h, 𝓡.IsRegular (ε.toFun h)) ∧ ε.IsHypercovering := by
  obtain ⟨S, ε₀, hε₀, -⟩ := 𝓡.exists_surjective
  let R : SmoothTruncation pointPair m :=
    { obj := fun _ => S
      face := fun _ _ _ => id
      isRegular_face := fun _ _ _ => isRegularPairMap_inclusion subset_rfl
      continuous_face := fun _ _ _ => continuous_id
      face_face := fun _ _ _ _ _ _ => rfl
      toBase := fun _ _ => point
      isRegular_toBase := fun _ => isRegularPairMap_pointPair _
      continuous_toBase := fun _ => continuous_const
      toBase_face := fun _ _ _ _ => rfl }
  obtain ⟨E, ε, hε, hE, -⟩ := 𝓡.exists_extension (R := R)
    (η := ⟨fun _ => ⟨ε₀, 𝓡.continuous hε₀⟩, fun _ _ => rfl⟩) fun _ => hε₀
  exact ⟨E.total, ε, hε, hE⟩

include 𝓡 in
/-- The homology of a regular space is finite. -/
theorem exists_isHomologyFinite : ∃ N, IsHomologyFinite T N := by
  obtain ⟨n, P, hP, ⟨e⟩⟩ := 𝓡.exists_homeomorph
  obtain ⟨N, hN⟩ := RealAlgebraic.exists_isHomologyFinite_zeroSet P hP
  exact ⟨N, hN.of_homeomorph e.symm⟩

/-- The weights of `H^i` are at most `i`. -/
theorem weightFiltration_eq_top {i k : ℕ} (h : i ≤ k) : 𝓡.weightFiltration i k = ⊤ := by
  refine eq_top_iff.2 fun c _ => 𝓡.mem_weightFiltration.2 fun r hr D ε _ => ?_
  obtain rfl : r = 0 := by omega
  have : IsEmpty (levelSpace D).Realisation := ⟨Quot.ind fun u => u.1.elim0⟩
  exact (singularCohomologyB.subsingleton_of_isEmpty ℚ ℚ i).elim _ _

/-- The graded pieces of weight above the degree of the cohomology are zero. -/
theorem finrank_gr_weightFiltration_of_lt {i k : ℕ} (h : i < k) :
    finrank ℚ ((𝓡.weightFiltration i).gr k) = 0 := by
  obtain ⟨N, hN⟩ := 𝓡.exists_isHomologyFinite
  have := hN.finite_singularCohomologyB_rat i
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt h)
  have h1 := finrank_gr (𝓡.weightFiltration i) (k + 1)
  have h2 : 𝓡.weightFiltration i (k + 1) = (𝓡.weightFiltration i).below (k + 1) :=
    (𝓡.weightFiltration_eq_top h.le).trans (𝓡.weightFiltration_eq_top (by omega)).symm
  rwa [congrArg (fun S : Submodule ℚ _ => (finrank ℚ S : ℤ)) h2, sub_self, Nat.cast_eq_zero] at h1

/-- The weight polynomial as a finite sum. -/
theorem eventually_weightPolynomial_eq : ∀ᶠ N in Filter.atTop,
    (∀ i, N ≤ i → Subsingleton (singularCohomologyB ℚ T ℚ i)) ∧ ∀ᶠ M in Filter.atTop,
      weightPolynomial 𝓡.weightFiltration = ∑ q ∈ range M, (∑ p ∈ range (N + 1),
        (-1) ^ p * (finrank ℚ ((𝓡.weightFiltration (p + q)).gr q) : ℤ)) •
          LaurentPolynomial.T (q : ℤ) := by
  obtain ⟨N₀, h⟩ := 𝓡.exists_isHomologyFinite
  have := h.finite_singularCohomologyB_rat
  filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
  have h0 i (hi : N ≤ i) := h.subsingleton_singularCohomologyB_rat (hN.trans hi)
  obtain ⟨M₀, hM₀⟩ := exists_weightPolynomial_eq 𝓡.weightFiltration fun i hi =>
    have := h0 i hi
    finrank_zero_of_subsingleton
  refine ⟨h0, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop M₀] with M hM
  rw [hM₀ M hM]
  refine sum_congr rfl fun q _ => congrArg (· • _) ?_
  let g (i : ℕ) : ℤ := finrank ℚ ((𝓡.weightFiltration i).gr q)
  change (-1) ^ q * ∑ i ∈ range N, (-1) ^ i * g i = ∑ p ∈ range (N + 1), (-1) ^ p * g (p + q)
  have h1 : ∑ i ∈ range N, (-1) ^ i * g i = ∑ i ∈ range (q + (N + 1)), (-1) ^ i * g i := by
    refine sum_subset (range_subset_range.2 (by omega)) fun i _ hi => ?_
    have := h0 i (by simpa using hi)
    rw [show g i = 0 from congrArg Nat.cast finrank_zero_of_subsingleton, mul_zero]
  have h2 : ∑ i ∈ range q, (-1) ^ i * g i = 0 := sum_eq_zero fun i hi => by
    rw [show g i = 0 from congrArg Nat.cast
      (𝓡.finrank_gr_weightFiltration_of_lt (mem_range.1 hi)), mul_zero]
  rw [h1, sum_range_add, h2, zero_add, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [add_comm q p, ← mul_assoc, ← pow_add, add_left_comm, pow_add, Even.neg_one_pow ⟨q, rfl⟩,
    mul_one]

end RegularSpace

namespace IsBlowUpSquare

variable {𝓡 : RegularSpace T} {𝓡' : RegularSpace T'} {𝓑 : RegularSpace B} {𝓑' : RegularSpace B'}
  {f : C(T', T)} {g : C(B', B)} {i : C(B, T)} {i' : C(B', T')}
  (h : IsBlowUpSquare 𝓡 𝓡' 𝓑 𝓑' f g i i')

include h

/-- The dimensions of the pieces of one weight are additive. -/
theorem sum_finrank_gr {N : ℕ} (hN : ∀ i, N ≤ i → Subsingleton (singularCohomologyB ℚ B' ℚ i))
    (q : ℕ) : ∑ p ∈ range (N + 1), (-1 : ℤ) ^ p *
      (finrank ℚ ((𝓡.weightFiltration (p + q)).gr q) +
        finrank ℚ ((𝓑'.weightFiltration (p + q)).gr q) -
          (finrank ℚ ((𝓡'.weightFiltration (p + q)).gr q) +
            finrank ℚ ((𝓑.weightFiltration (p + q)).gr q))) = 0 := by
  obtain ⟨m, hm⟩ : ∃ m, N + q + 1 < m := ⟨_, Nat.lt_succ_self _⟩
  -- the hypercoverings
  obtain ⟨R, ρ, hρ, hR⟩ := 𝓑'.exists_isHypercovering m
  obtain ⟨Q, κ, hκ, hQ, hψ⟩ := 𝓑.exists_extension (η := ρ.push g) fun h0 => h.isRegular_g (hρ h0)
  obtain ⟨P, π, hπ, hP, hi'⟩ := 𝓡'.exists_extension (η := ρ.push i') fun h0 =>
    h.isRegular_i' (hρ h0)
  have hψ h0 x : κ.toFun h0 (Q.incl.toFun 0 h0 x) = g (ρ.toFun h0 x) :=
    DFunLike.congr_fun (congrFun (congrArg TruncatedSpace.Augmentation.toFun hψ) h0) x
  have hi' h0 x : π.toFun h0 (sumInr _ _ x) = i' (ρ.toFun h0 x) :=
    DFunLike.congr_fun (congrFun (congrArg TruncatedSpace.Augmentation.toFun hi') h0) x
  -- the push-out
  obtain ⟨σ, hσ, h1, h2⟩ := h.exists_augmentation hκ hπ hψ hi'
  have hex {k : Type} [CommRing k] := h.isExactBelow_pushOut k k hR hQ hP hψ hi' h1 h2
  have hS {k : Type} [CommRing k] {j : ℕ} (hj : j + 1 < m) :=
    σ.map_realisationMap_bijective (hex (k := k)) hj
  -- the second pages
  have h₁ p (hp : p + 1 < m) (hpN : p ≤ N) :=
    (𝓡.nonempty_gr_linearEquiv (p := p) (q := q) hσ (by omega) (hS (by omega))
      (hS (by omega)).1).some
  have h₂ p (hp : p + 1 < m) (hpN : p ≤ N) :=
    (𝓑'.nonempty_gr_linearEquiv_of_isHypercovering (p := p) (q := q) hρ hR (by omega)).some
  have h₃ p (hp : p + 1 < m) (hpN : p ≤ N) :=
    (𝓡'.nonempty_gr_linearEquiv_of_isHypercovering (p := p) (q := q) hπ hP (by omega)).some
  have h₄ p (hp : p + 1 < m) (hpN : p ≤ N) :=
    (𝓑.nonempty_gr_linearEquiv_of_isHypercovering (p := p) (q := q) hκ hQ (by omega)).some
  have : Subsingleton (secondPage R q N (by omega)) := by
    have := hN (N + q) (by omega)
    exact (h₂ N (by omega) le_rfl).symm.injective.subsingleton
  exact P.sum_finrank_secondPage Q.incl q _
    (g₁ := fun p => finrank ℚ ((𝓡.weightFiltration (p + q)).gr q))
    (g₂ := fun p => finrank ℚ ((𝓑'.weightFiltration (p + q)).gr q))
    (g₃ := fun p => finrank ℚ ((𝓡'.weightFiltration (p + q)).gr q))
    (g₄ := fun p => finrank ℚ ((𝓑.weightFiltration (p + q)).gr q))
    (fun p hp hpN => (h₁ p hp hpN).finrank_eq.symm) (fun p hp hpN => (h₂ p hp hpN).finrank_eq.symm)
    (fun p hp hpN => (h₃ p hp hpN).finrank_eq.symm) fun p hp hpN => (h₄ p hp hpN).finrank_eq.symm

/-- **Weight polynomials are additive.**  If `f : T' → T` is bijective off `B`, with preimage `B'`,
the weight polynomials of `T` and `B'` have the same sum as those of `T'` and `B`. -/
theorem weightPolynomial_add :
    weightPolynomial 𝓡.weightFiltration + weightPolynomial 𝓑'.weightFiltration =
      weightPolynomial 𝓡'.weightFiltration + weightPolynomial 𝓑.weightFiltration := by
  obtain ⟨N, ⟨-, h₁⟩, ⟨h₀, h₂⟩, ⟨-, h₃⟩, -, h₄⟩ := (𝓡.eventually_weightPolynomial_eq.and
    (𝓑'.eventually_weightPolynomial_eq.and (𝓡'.eventually_weightPolynomial_eq.and
      𝓑.eventually_weightPolynomial_eq))).exists
  obtain ⟨M, h₁, h₂, h₃, h₄⟩ := (h₁.and (h₂.and (h₃.and h₄))).exists
  rw [h₁, h₂, h₃, h₄, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [← add_smul, ← add_smul, ← sum_add_distrib, ← sum_add_distrib, ← sub_eq_zero, ← sub_smul,
    ← sum_sub_distrib]
  refine (congrArg (· • _) (Eq.trans (sum_congr rfl fun p _ => ?_)
    (h.sum_finrank_gr h₀ q))).trans (zero_smul _ _)
  ring

end IsBlowUpSquare

end FurtherNotions.WeightFiltration
