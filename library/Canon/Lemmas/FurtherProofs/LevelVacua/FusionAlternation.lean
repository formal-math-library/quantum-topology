/-
Sums of alternants over an orbit of small weights.
-/
import Canon.Lemmas.FurtherProofs.PushPull.Verlinde.RowOrthogonality

/-!
# Alternation for small weights

Let `C` be the Cartan datum of a simple Lie algebra, `k` a level and `ℓ = k + h^∨`.  Let `S` be a
finite set of weights, stable under the Weyl group.  The sum over `ν` in `S` of the alternants of
`μ + ν` is a multiple of the alternant of `μ` (`Verlinde.sum_alternant_add`).  Suppose that a
weight `ν` of `S` has pairings at least `-1` with the coroots `α^∨` of the walls of the alcove,
except for `ν = -α`.  For `μ = x + ρ`, with `x` of level `k`, the weight `μ + ν` is then of the
form `z + ρ`, with `z` of level `k`, or it lies on a wall and its alternant vanishes, or it is the
image of `μ` under the reflection in a wall.  So the sum can be written over the weights of level
`k` (`Verlinde.sum_alternant_levelWeights`).
-/

namespace Verlinde

open QuantumGroup QuantumGroup.CartanDatum AlcoveComplex

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The sum of the alternants of the translates of `μ` by the weights of a set that is stable
under the Weyl group. -/
theorem sum_alternant_add (hC : C.IsSimple) (ℓ : ℕ) {S : Finset (I → ℤ)}
    (hS : ∀ w ∈ C.weylGroup, ∀ ν ∈ S, w ν ∈ S) (μ y : I → ℤ) :
    ∑ ν ∈ S, alternant C ℓ (μ + ν) y =
      (∑ ν ∈ S, character C ℓ ν y) * alternant C ℓ μ y := by
  have := hC.1.finite_weylGroup
  have := Fintype.ofFinite C.weylGroup
  simp only [alternant, finsum_eq_sum_of_fintype, map_add, character_add]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h : ∑ ν ∈ S, character C ℓ ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) ν) y =
      ∑ ν ∈ S, character C ℓ ν y :=
    Finset.sum_bijective (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) (LinearEquiv.bijective _)
      (fun ν => ⟨hS _ w.2 ν, fun h => by
        simpa using hS _ (inv_mem w.2) _ h⟩) fun _ _ => rfl
  rw [← h, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ν _ => by ring

variable (hC : C.IsSimple)

include hC

/-- The roots of the walls of the alcove are distinct. -/
theorem wallRoot_injective : Function.Injective (wallRoot C) := by
  have hθ (i : I) : wallRoot C none ≠ wallRoot C (some i) := fun h => by
    have h1 := congrFun h i
    have h2 := (hC.1.isGreatest_highestRoot hC.2.1).2 (C.single_mem_roots i) i
    simp only [wallRoot, Pi.neg_apply, Pi.single_eq_same] at h1 h2
    omega
  rintro (_ | i) (_ | j) h
  · rfl
  · exact absurd h (hθ j)
  · exact absurd h.symm (hθ i)
  · by_contra hij
    have h1 := congrFun h i
    rw [wallRoot, wallRoot, Pi.single_eq_same, Pi.single_eq_of_ne fun h => hij (congrArg _ h)] at h1
    exact one_ne_zero h1

/-- The pairing of the opposite of the root of a wall with its coroot. -/
theorem corootPairing_neg_toWeight_wallRoot (i : Option I) :
    C.corootPairing (wallRoot C i) (-C.toWeight (wallRoot C i)) = -2 := by
  rw [← neg_one_zsmul, C.corootPairing_smul_of_mem_roots (wallRoot_mem hC i),
    corootPairing_toWeight_self (wallRoot_mem hC i), neg_one_mul]

/-- The affine function of a wall has the pairing with the coroot of its root as linear part. -/
theorem wallValue_add (ℓ : ℤ) (i : Option I) (y ν : I → ℤ) :
    wallValue C ℓ i (y + ν) = wallValue C ℓ i y + C.corootPairing (wallRoot C i) ν := by
  cases i with
  | some i => rw [wallRoot, corootPairing_single_left]; rfl
  | none =>
    rw [wallRoot, C.corootPairing_neg_of_mem_roots (highestRoot_mem hC), wallValue, wallValue,
      C.corootPairing_add_of_mem_roots (highestRoot_mem hC)]
    ring

/-- **The alternants of the neighbours of a weight of level `k`.** -/
theorem sum_alternant_levelWeights {k : ℕ} {S : Finset (I → ℤ)}
    (hS : ∀ w ∈ C.weylGroup, ∀ ν ∈ S, w ν ∈ S)
    (hwall : ∀ ν ∈ S, ∀ i : Option I, ν ≠ -C.toWeight (wallRoot C i) →
      -1 ≤ C.corootPairing (wallRoot C i) ν)
    {x : I → ℤ} (hx : x ∈ levelWeights C k) (y : I → ℤ) :
    ∑ z ∈ levelWeights C k with z - x ∈ S,
        alternant C (k + C.dualCoxeterNumber) (z + C.rho) y =
      (∑ ν ∈ S, character C (k + C.dualCoxeterNumber) ν y +
        (Finset.univ.filter fun i : Option I => -C.toWeight (wallRoot C i) ∈ S ∧
          wallValue C (k + C.dualCoxeterNumber : ℕ) i (x + C.rho) = 1).card) *
        alternant C (k + C.dualCoxeterNumber) (x + C.rho) y := by
  set ℓ := k + C.dualCoxeterNumber
  have hℓ : ℓ ≠ 0 := (Nat.add_pos_right k (Nat.succ_pos _)).ne'
  have hmem (x : I → ℤ) : x ∈ levelWeights C k ↔
      ∀ i, 0 < wallValue C (ℓ : ℤ) i (x + C.rho) :=
    mem_levelWeights_iff_forall_wallValue_pos (J := Unit) (C := fun _ => C)
      (k := fun _ => k) (fun _ => hC) () x
  set O := Finset.univ.filter fun i : Option I => -C.toWeight (wallRoot C i) ∈ S ∧
    wallValue C (ℓ : ℤ) i (x + C.rho) = 1
  -- the reflection of `x + ρ` in a wall next to it
  have hrefl {i : Option I} (hi : wallValue C (ℓ : ℤ) i (x + C.rho) = 1) :
      wallMap C ℓ i (x + C.rho) = x + C.rho + -C.toWeight (wallRoot C i) := by
    rw [wallMap, hi, one_smul, sub_eq_add_neg]
  have h1 : ∑ z ∈ levelWeights C k with z - x ∈ S, alternant C ℓ (z + C.rho) y =
      ∑ ν ∈ S with x + ν ∈ levelWeights C k, alternant C ℓ (x + C.rho + ν) y := by
    refine Finset.sum_nbij' (· - x) (x + ·) ?_ ?_ ?_ ?_ ?_
    · intro z hz
      simpa [and_comm] using hz
    · intro ν hν
      simpa [and_comm] using hν
    · intro z _
      simp
    · intro ν _
      simp
    · intro z _
      rw [add_right_comm, add_sub_cancel]
  have h2 : ∑ ν ∈ S with x + ν ∉ levelWeights C k, alternant C ℓ (x + C.rho + ν) y =
      -(O.card * alternant C ℓ (x + C.rho) y) := by
    rw [← Finset.sum_subset (s₁ := O.image fun i => -C.toWeight (wallRoot C i)),
      Finset.sum_image, Finset.sum_congr rfl fun i hi => ?_, Finset.sum_const, nsmul_eq_mul,
      mul_neg]
    · rw [← hrefl (Finset.mem_filter.1 hi).2.2, alternant_wallMap hC hℓ]
    · intro i _ j _ h
      exact wallRoot_injective hC (hC.1.toWeight_injective (neg_injective h))
    · intro ν hν
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hν
      obtain ⟨-, hiS, hi⟩ := Finset.mem_filter.1 hi
      refine Finset.mem_filter.2 ⟨hiS, fun h => ?_⟩
      have h3 := (hmem _).1 h i
      rw [add_right_comm, ← hrefl hi, wallValue_wallMap hC, hi] at h3
      omega
    · intro ν hν hν'
      obtain ⟨hνS, hν⟩ := Finset.mem_filter.1 hν
      rw [hmem] at hν
      push Not at hν
      obtain ⟨i, hi⟩ := hν
      have hxi := (hmem x).1 hx i
      rw [add_right_comm, wallValue_add hC] at hi
      have h4 : wallValue C (ℓ : ℤ) i (x + C.rho) + C.corootPairing (wallRoot C i) ν = 0 := by
        by_cases hne : ν = -C.toWeight (wallRoot C i)
        · have h5 : C.corootPairing (wallRoot C i) ν = -2 :=
            hne ▸ corootPairing_neg_toWeight_wallRoot hC i
          have h6 : wallValue C (ℓ : ℤ) i (x + C.rho) ≠ 1 := fun h => hν' (Finset.mem_image.2
            ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hne ▸ hνS, h⟩, hne.symm⟩)
          omega
        · have := hwall ν hνS i hne
          omega
      have h5 : wallMap C ℓ i (x + C.rho + ν) = x + C.rho + ν := by
        rw [wallMap, wallValue_add hC, h4, zero_smul, sub_zero]
      have h6 := alternant_wallMap hC hℓ i (x + C.rho + ν) y
      rw [h5] at h6
      exact self_eq_neg.1 h6
  have h3 := Finset.sum_filter_add_sum_filter_not S (fun ν => x + ν ∈ levelWeights C k)
    fun ν => alternant C ℓ (x + C.rho + ν) y
  rw [h2, ← h1, sum_alternant_add hC ℓ hS] at h3
  linear_combination h3

end Verlinde
