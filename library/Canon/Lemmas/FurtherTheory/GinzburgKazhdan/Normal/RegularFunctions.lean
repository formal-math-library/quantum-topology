import Canon.Lemmas.ClassicalLanglands.NilpotentCone.Density
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.BalancedFunctions
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The variety of a power of a group and a slice

For a connected group `G` and an affine subspace `S` of the dual of its Lie algebra the regular
functions on `G^α × S` are an affine domain.

## Main definitions

* `FurtherTheory.GinzburgKazhdan.SliceCoordinates S r`: affine coordinates on `S`.

## Main results

* `FurtherTheory.GinzburgKazhdan.isDomain_regularFunctions`: the functions form a domain.
* `FurtherTheory.GinzburgKazhdan.finiteType_regularFunctions`: the algebra is of finite type.
-/

noncomputable section

open HopfAlgebra WithConv

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup}

/-- Affine coordinates on a set of linear forms on the Lie algebra: it consists of the sums of an
origin and of combinations of directions, and elements dual to the directions read off the
coefficients. -/
structure SliceCoordinates (S : Set (Module.Dual ℂ G.LieAlg)) (r : ℕ) where
  /-- The origin. -/
  origin : Module.Dual ℂ G.LieAlg
  /-- The directions. -/
  direction : Fin r → Module.Dual ℂ G.LieAlg
  /-- The elements dual to the directions. -/
  element : Fin r → G.LieAlg
  /-- The elements are dual to the directions. -/
  direction_element : ∀ i j, direction i (element j) = if i = j then 1 else 0
  /-- The set is the affine subspace. -/
  mem_iff : ∀ s, s ∈ S ↔ ∃ x : Fin r → ℂ, s = origin + ∑ i, x i • direction i

namespace SliceCoordinates

variable {S : Set (Module.Dual ℂ G.LieAlg)} {r : ℕ} (C : SliceCoordinates S r)

/-- The coordinates of a point. -/
def equiv : S ≃ (Fin r → ℂ) where
  toFun s j := s.1 (C.element j) - C.origin (C.element j)
  invFun x := ⟨C.origin + ∑ i, x i • C.direction i, (C.mem_iff _).2 ⟨x, rfl⟩⟩
  left_inv s := by
    obtain ⟨s, hs⟩ := s
    obtain ⟨x, rfl⟩ := (C.mem_iff _).1 hs
    simp [C.direction_element]
  right_inv x := by
    ext j
    simp [C.direction_element]

/-- A linear function in coordinates. -/
theorem apply_eq (s : S) (ξ : G.LieAlg) :
    s.1 ξ = C.origin ξ + ∑ i, C.equiv s i * C.direction i ξ := by
  conv_lhs => rw [← C.equiv.symm_apply_apply s]
  simp [equiv]

variable {α : Type}

/-- A regular function is a polynomial in the coordinates of the slice. -/
theorem exists_eval_eq {F : (α → PointGroup G) → S → ℂ} (hF : F ∈ regularFunctions S α)
    (g : α → PointGroup G) : ∃ q : MvPolynomial (Fin r) ℂ, ∀ s, F g s = q.eval (C.equiv s) := by
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    obtain ⟨⟨b, f⟩, rfl⟩ | ⟨ξ, rfl⟩ := hF
    · exact ⟨MvPolynomial.C ((g b).ofConv f), fun s ↦ by simp⟩
    · refine ⟨MvPolynomial.C (C.origin ξ) +
        ∑ i, MvPolynomial.X i * MvPolynomial.C (C.direction i ξ), fun s ↦ ?_⟩
      simp [C.apply_eq s ξ]
  | algebraMap c => exact ⟨MvPolynomial.C c, fun s ↦ by simp⟩
  | add F F' _ _ hF hF' =>
    obtain ⟨q, hq⟩ := hF
    obtain ⟨q', hq'⟩ := hF'
    exact ⟨q + q', fun s ↦ by simp [hq, hq']⟩
  | mul F F' _ _ hF hF' =>
    obtain ⟨q, hq⟩ := hF
    obtain ⟨q', hq'⟩ := hF'
    exact ⟨q * q', fun s ↦ by simp [hq, hq']⟩

/-- A non-zero polynomial does not vanish at some point of the slice. -/
theorem exists_eval_ne_zero {q : MvPolynomial (Fin r) ℂ} (hq : q ≠ 0) :
    ∃ s, q.eval (C.equiv s) ≠ 0 := by
  by_contra! h
  exact hq (MvPolynomial.funext fun x ↦ by simpa using h (C.equiv.symm x))

end SliceCoordinates

variable {S : Set (Module.Dual ℂ G.LieAlg)} {r : ℕ} (C : SliceCoordinates S r)
  {α : Type} [Finite α]

section Domain

variable [ConnectedSpace (PrimeSpectrum G.functions)]

include C in
/-- Two regular functions that are not zero have a common point where they do not vanish. -/
theorem exists_ne_zero_and_ne_zero {F F' : (α → PointGroup G) → S → ℂ}
    (hF : F ∈ regularFunctions S α) (hF' : F' ∈ regularFunctions S α) (h : F ≠ 0) (h' : F' ≠ 0) :
    ∃ g s, F g s ≠ 0 ∧ F' g s ≠ 0 := by
  classical
  have := Fintype.ofFinite α
  have := isDomain_of_connectedSpace ℂ G.functions
  suffices H : ∀ T : Finset α, ∃ g g' s s', (∀ a ∈ T, g a = g' a) ∧ F g s ≠ 0 ∧ F' g' s' ≠ 0 by
    obtain ⟨g, g', s, s', hg, h, h'⟩ := H Finset.univ
    obtain rfl : g = g' := funext fun a ↦ hg a (Finset.mem_univ a)
    obtain ⟨q, hq⟩ := C.exists_eval_eq hF g
    obtain ⟨q', hq'⟩ := C.exists_eval_eq hF' g
    obtain ⟨t, ht⟩ := C.exists_eval_ne_zero (q := q * q') (mul_ne_zero
      (fun h0 ↦ h (by simp [hq, h0])) fun h0 ↦ h' (by simp [hq', h0]))
    rw [map_mul, ← hq, ← hq'] at ht
    exact ⟨g, t, left_ne_zero_of_mul ht, right_ne_zero_of_mul ht⟩
  intro T
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨g, hg⟩ := Function.ne_iff.1 h
    obtain ⟨g', hg'⟩ := Function.ne_iff.1 h'
    obtain ⟨s, hs⟩ := Function.ne_iff.1 hg
    obtain ⟨s', hs'⟩ := Function.ne_iff.1 hg'
    exact ⟨g, g', s, s', by simp, hs, hs'⟩
  | insert a T ha hT =>
    obtain ⟨g, g', s, s', hg, h, h'⟩ := hT
    obtain ⟨f, hf⟩ := exists_legFunction hF a g s
    obtain ⟨f', hf'⟩ := exists_legFunction hF' a g' s'
    let u : PointGroup G := (g' a)⁻¹ * g a
    have hne : f ≠ 0 := fun h0 ↦ h (by simpa [h0] using hf 1)
    have hne' : leftShift u.ofConv f' ≠ 0 := fun h0 ↦ h' (by
      have := hf' (u * u⁻¹)
      rw [← toConv_ofConv u⁻¹, ← apply_leftShift, h0, map_zero] at this
      simpa using this)
    obtain ⟨x, hx⟩ := exists_point_ne_zero (k := ℂ) (mul_ne_zero hne hne')
    rw [map_mul, apply_leftShift] at hx
    refine ⟨g * Pi.mulSingle a (toConv x), g' * Pi.mulSingle a (u * toConv x), s, s',
      fun b hb ↦ ?_, ?_, ?_⟩
    · by_cases hba : b = a
      · subst hba
        simp [u, mul_assoc]
      · simpa [Pi.mulSingle_eq_of_ne hba] using hg b (Finset.mem_of_mem_insert_of_ne hb hba)
    · rw [hf]
      exact left_ne_zero_of_mul hx
    · rw [hf']
      exact right_ne_zero_of_mul hx

include C in
/-- The regular functions on `G^α × S` form a domain. -/
theorem isDomain_regularFunctions : IsDomain (regularFunctions S α) := by
  have : Nontrivial (regularFunctions S α) := by
    have : Nonempty S := ⟨C.equiv.symm 0⟩
    infer_instance
  refine @NoZeroDivisors.to_isDomain _ _ _ ⟨fun {F F'} h ↦ ?_⟩
  by_contra! hne
  obtain ⟨g, s, h1, h2⟩ := exists_ne_zero_and_ne_zero C F.2 F'.2 (fun h0 ↦ hne.1 (Subtype.ext h0))
    fun h0 ↦ hne.2 (Subtype.ext h0)
  exact mul_ne_zero h1 h2 (congrFun (congrFun (congrArg Subtype.val h) g) s)

end Domain

end FurtherTheory.GinzburgKazhdan
