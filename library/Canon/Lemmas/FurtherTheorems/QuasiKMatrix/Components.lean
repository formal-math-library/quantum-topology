/-
Sums of homogeneous elements of the positive part of a quantum group in the completion.
-/
import Canon.Lemmas.QuantumGroup.KMatrix.QuasiK
import Canon.QuantumGroup.Triangular

/-!
# Sums of elements of `U⁺`

An element of the completion `𝒰` that is a sum of elements of `U⁺`, one of each degree, with `1` in
degree `0`, fixes the vectors killed by all `E_i`.
-/

universe u

namespace FurtherTheorems.QuasiKMatrix

open QuantumGroup QuantumGroup.OIntRep

variable {I : Type*} [Fintype I] {C : CartanDatum I} {k : Type u} [Field k] {q : kˣ}
  [Fact C.IsFiniteType] [Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]

/-- A sum of elements of `U⁺`, one of each degree, with `1` in degree `0`, fixes the vectors killed
by all `E_i`. -/
theorem apply_eq_self_of_components {𝔛 : completion C q}
    (h : ∃ x : (I →₀ ℤ) → Uq k q (RootDatum.rootLattice C),
      x 0 = 1 ∧ (∀ μ, x μ ∈ Uq.posPart k q _ ∧ x μ ∈ Uq.gradedPart k q _ μ) ∧
        ∀ (M : OIntRep C q) (v : M.V), {μ | M.ρ (x μ) v ≠ 0}.Finite ∧
          𝔛.1 M v = ∑ᶠ μ, M.ρ (x μ) v)
    {M : OIntRep C q} {v : M.V} (hv : ∀ i, M.ρ (Uq.E k q _ i) v = 0) : 𝔛.1 M v = v := by
  obtain ⟨x, h0, hx, h1⟩ := h
  rw [(h1 M v).2, finsum_eq_single _ 0 fun μ hμ => ?_]
  · rw [h0, map_one, Module.End.one_apply]
  · exact rho_apply_eq_zero_of_mem_posSub M hμ (by rw [Uq.posSub_eq_posPart]; exact (hx μ).1)
      (hx μ).2 hv

/-- On an object of `O_int` the element `1 + y` of `U` is the sum of the family with `1` in degree
`0` and `y` in degree `μ`. -/
theorem finite_and_ofUq_one_add_apply [DecidableEq I] (y : Uq k q (RootDatum.rootLattice C))
    (μ : I →₀ ℤ) (M : OIntRep C q) (v : M.V) :
    {ν | M.ρ ((Pi.single 0 1 + Pi.single μ y : (I →₀ ℤ) → Uq k q _) ν) v ≠ 0}.Finite ∧
      (ofUq C q (1 + y)).1 M v =
        ∑ᶠ ν, M.ρ ((Pi.single 0 1 + Pi.single μ y : (I →₀ ℤ) → Uq k q _) ν) v := by
  have h (ν : I →₀ ℤ) : M.ρ ((Pi.single 0 1 + Pi.single μ y : (I →₀ ℤ) → Uq k q _) ν) v =
      (Pi.single 0 v : (I →₀ ℤ) → M.V) ν + (Pi.single μ (M.ρ y v) : (I →₀ ℤ) → M.V) ν := by
    rw [Pi.add_apply, map_add, LinearMap.add_apply]
    congr 1
    · obtain rfl | h := eq_or_ne ν 0
      · rw [Pi.single_eq_same, Pi.single_eq_same, map_one, Module.End.one_apply]
      · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero, LinearMap.zero_apply]
    · obtain rfl | h := eq_or_ne ν μ
      · rw [Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero, LinearMap.zero_apply]
  have hs (ν : I →₀ ℤ) (w : M.V) : (Function.support (Pi.single ν w : (I →₀ ℤ) → M.V)).Finite :=
    (Set.finite_singleton ν).subset Pi.support_single_subset
  constructor
  · refine ((hs 0 v).union (hs μ (M.ρ y v))).subset fun ν hν => ?_
    by_contra h'
    rw [Set.mem_union, not_or, Function.notMem_support, Function.notMem_support] at h'
    exact hν (by rw [h, h'.1, h'.2, add_zero])
  · rw [finsum_congr h, finsum_add_distrib (hs 0 v) (hs μ _), finsum_eq_single _ 0 fun ν hν =>
      Pi.single_eq_of_ne hν _, finsum_eq_single _ μ fun ν hν => Pi.single_eq_of_ne hν _,
      Pi.single_eq_same, Pi.single_eq_same]
    change M.ρ (1 + y) v = _
    rw [map_add, map_one]
    rfl

end FurtherTheorems.QuasiKMatrix
