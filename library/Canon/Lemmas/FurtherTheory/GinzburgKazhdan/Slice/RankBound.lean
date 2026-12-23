/-
Centralisers in a semisimple Lie algebra have at least the dimension of a Cartan subalgebra.
-/
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.Algebra.Lie.Weights.Killing
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Centralisers have at least the rank

For a regular element of a Lie algebra with nondegenerate Killing form the Engel subalgebra is an
abelian Cartan subalgebra, so it is the centraliser, of dimension the rank.  Regular elements are
dense and the rank of `ad x` can only drop in a limit, so every centraliser has at least this
dimension.

## Main results

* `FurtherTheory.GinzburgKazhdan.rank_le_finrank_ker_ad`: the bound.
-/

open Module LieAlgebra LieSubalgebra

namespace FurtherTheory.GinzburgKazhdan

attribute [local instance 100] LieRing.ofAssociativeRing

variable (K : Type*) {L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L]

/-- A regular element has a centraliser of dimension at least the rank. -/
theorem rank_le_finrank_ker_ad_of_isRegular {x : L} (hx : IsRegular K x) :
    rank K L ≤ finrank K (LinearMap.ker (ad K L x)) := by
  have hinf : Infinite K := .of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hcard : (finrank K L : Cardinal) ≤ Cardinal.mk K :=
    Cardinal.natCast_le_aleph0.trans <| Cardinal.infinite_iff.mp hinf
  have hcartan : IsCartanSubalgebra (engel K x) := by
    refine ⟨?_, normalizer_engel _ _⟩
    apply isNilpotent_of_forall_le_engel
    intro y hy
    let Ex : {engel K z | z ∈ engel K x} := ⟨engel K x, x, self_mem_engel _ _, rfl⟩
    suffices hbot : IsBot Ex from @hbot ⟨engel K y, y, hy, rfl⟩
    refine engel_isBot_of_isMin hcard (engel K x) Ex le_rfl ?_
    rintro ⟨_, y, hy, rfl⟩ hyx
    suffices hle : finrank K (engel K x) ≤ finrank K (engel K y) from
      (LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_le hyx hle)).ge
    rw [(isRegular_iff_finrank_engel_eq_rank K x).mp hx]
    exact rank_le_finrank_engel K y
  rw [← (isRegular_iff_finrank_engel_eq_rank K x).mp hx]
  refine Submodule.finrank_mono fun y hy ↦ ?_
  exact congrArg Subtype.val (trivial_lie_zero (engel K x) (engel K x)
    ⟨x, self_mem_engel _ _⟩ ⟨y, hy⟩)

/-- **Every centraliser has at least the dimension of a Cartan subalgebra.** -/
theorem rank_le_finrank_ker_ad (y : L) : rank K L ≤ finrank K (LinearMap.ker (ad K L y)) := by
  classical
  have hinf : Infinite K := .of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  by_contra! hlt
  let b := finBasis K L
  let c := finBasis K (LinearMap.range (ad K L y))
  choose x hx using fun i ↦ (c i).2
  have hli : LinearIndependent K fun i ↦ ad K L y (x i) := by
    simp only [hx]
    exact c.linearIndependent.map' (LinearMap.range (ad K L y)).subtype (Submodule.ker_subtype _)
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective
    (Fintype.linearCombination K fun i ↦ ad K L y (x i))
    (LinearMap.ker_eq_bot.2 (linearIndependent_iff_injective_fintypeLinearCombination.1 hli))
  have hφ' : ∀ i, φ (ad K L y (x i)) = Pi.single i 1 := fun i ↦ by
    have := LinearMap.congr_fun hφ (Pi.single i 1)
    rwa [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul] at this
  let P : MvPolynomial (Fin (finrank K L)) K :=
    (Matrix.of fun i j ↦ ∑ k, MvPolynomial.C (φ ⁅b k, x i⁆ j) * MvPolynomial.X k).det
  have hP : ∀ w, MvPolynomial.eval (b.repr w) P = (Matrix.of fun i ↦ φ ⁅w, x i⁆).det := fun w ↦ by
    have h : ∀ i j, φ ⁅w, x i⁆ j = ∑ k, φ ⁅b k, x i⁆ j * b.repr w k := fun i j ↦ by
      conv_lhs => rw [← b.sum_repr w]
      simp only [sum_lie, smul_lie, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, mul_comm]
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.map_apply, h]
  have hP0 : P ≠ 0 := fun h0 ↦ by
    have h1 := hP y
    rw [h0, map_zero, show (Matrix.of fun i ↦ φ ⁅y, x i⁆) = 1 from by
      ext i j
      rw [Matrix.of_apply, ← ad_apply K, hφ', Matrix.one_apply, Pi.single_apply]
      simp [eq_comm], Matrix.det_one] at h1
    exact zero_ne_one h1
  have hQ0 := polyCharpoly_coeff_rank_ne_zero K L b
  obtain ⟨a, ha⟩ : ∃ a, MvPolynomial.eval a (P *
      (LinearMap.polyCharpoly (ad K L).toLinearMap b).coeff (rank K L)) ≠ 0 := by
    by_contra! h0
    exact mul_ne_zero hP0 hQ0 (MvPolynomial.funext fun a ↦ by rw [h0, map_zero])
  rw [map_mul] at ha
  obtain ⟨w, rfl⟩ : ∃ w, ⇑(b.repr w) = a :=
    ⟨b.equivFun.symm a, by rw [← b.equivFun_apply, LinearEquiv.apply_symm_apply]⟩
  -- at `w` the centraliser is both large and small
  have hw := rank_le_finrank_ker_ad_of_isRegular K
    ((isRegular_iff_coeff_polyCharpoly_rank_ne_zero K b w).2 (right_ne_zero_of_mul ha))
  have hdet := left_ne_zero_of_mul ha
  rw [hP] at hdet
  have hli' : LinearIndependent K fun i ↦ ad K L w (x i) :=
    LinearIndependent.of_comp φ (Matrix.linearIndependent_rows_of_det_ne_zero hdet)
  have h1 : finrank K (LinearMap.range (ad K L y)) ≤ finrank K (LinearMap.range (ad K L w)) := by
    have hspan := finrank_span_eq_card hli'
    rw [Fintype.card_fin] at hspan
    rw [← hspan]
    exact Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 fun i ↦ ⟨x i, rfl⟩))
  have h2 := LinearMap.finrank_range_add_finrank_ker (ad K L y)
  have h3 := LinearMap.finrank_range_add_finrank_ker (ad K L w)
  omega

end FurtherTheory.GinzburgKazhdan
