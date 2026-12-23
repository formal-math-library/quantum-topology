import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Convolution.Total
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.Maps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.Ranks

/-!
# The degrees of the pieces of a coloured diagram

For all levels of several letters let complexes be given. On the strata where the square matrices of
the letters have constant ranks, the levels determine the degrees of their restrictions. So there
are no maps that change the level of one letter by two.

## Main definition

* `FurtherNotions.WebsterWilliamson.HasRankDegrees φ ε I X`: the degrees of a piece of the level `I`.

## Main results

* `FurtherNotions.WebsterWilliamson.HasRankDegrees.exists_degree`: the restrictions `i^*` of all pieces
  lie in smaller degrees than their restrictions `i^!`.
* `FurtherNotions.WebsterWilliamson.isLetterFamily_of_comm`: maps of several letters, if those of
  different letters commute.
-/

open CategoryTheory DerivedCategory Limits WebsterWilliamson QuotientStack
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section Integers

variable {ε : ℤˣ} {c I J : ℕ}

theorem two_mul_add_le (h : I ≤ c) : 2 * (I * (c - I) : ℕ) + I * (I - ε : ℤ) ≤ c * (c - ε) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have hd : (d : ℤ) ≤ d * d := by exact_mod_cast Nat.le_mul_self d
  rw [Nat.add_sub_cancel_left]
  obtain h | h := Int.units_eq_one_or ε <;> rw [h] <;> push_cast <;> nlinarith

theorem le_two_mul_add : (c * (c - ε) : ℤ) ≤ 2 * (c * (c - J) : ℕ) + J * (J - ε) := by
  obtain h | h := le_total J c
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have hd : (d : ℤ) ≤ d * d := by exact_mod_cast Nat.le_mul_self d
    rw [Nat.add_sub_cancel_left]
    obtain h | h := Int.units_eq_one_or ε <;> rw [h] <;> push_cast <;> nlinarith
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have hd : (d : ℤ) ≤ d * d := by exact_mod_cast Nat.le_mul_self d
    rw [Nat.sub_eq_zero_of_le h]
    obtain h | h := Int.units_eq_one_or ε <;> rw [h] <;> push_cast <;> nlinarith

theorem two_mul_add_lt (h : I ≤ c) (hJ : (J : ℤ) = I + 2 * ε) :
    2 * (I * (c - I) : ℕ) + I * (I - ε : ℤ) < 2 * (c * (c - J) : ℕ) + J * (J - ε) := by
  have h₁ : (c * (c - J) : ℤ) ≤ (c * (c - J) : ℕ) := by
    push_cast
    exact mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg c)
  have h₂ : (0 : ℤ) ≤ (c * (c - J) : ℕ) := Int.natCast_nonneg _
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  obtain h | h := Int.units_eq_one_or ε <;> rw [h] at hJ ⊢ <;> rw [hJ] at h₁ ⊢ <;>
    push_cast at h₁ h₂ ⊢
  · obtain rfl | hd := eq_or_ne d 1
    · push_cast at *
      nlinarith
    · have hd' : 0 < ((d : ℤ) - 1) * (d - 1) := mul_self_pos.2 (by omega)
      nlinarith
  · nlinarith

end Integers

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {ι : Type*} [Fintype ι] {m : ι → ℕ}

/-- The degrees of a piece `X` of the level `I` of several letters. The matrix `φ t` of a letter `t`
has `m t` rows and columns. Let it have the rank `a t` on a closed part of an open substack, so its
kernel has the rank `m t - a t`. The piece has the degrees of the Grassmannians of the subspaces of
rank `I t` of the kernels, up to a shift. -/
structure HasRankDegrees (φ : ∀ t, QuotientStack.Map S (matrixStack (m t) k)) (ε : ι → ℤˣ)
    (I : ι → ℕ) (X : Plus (Charts.WeilSheaf S F R)) : Prop where
  restriction {U V : OpenPart S} {a : ι → ℕ} (h : ∀ (L : Type) [Field L] [Algebra k L]
    (x : S.Points L), x ∈ V.1 L → x ∉ U.1 L → ∀ t,
      (matrixStack.points L ((φ t).onPoints x)).rank = a t) {j : ℤ}
    (hj : (∀ t, I t ≤ m t - a t) →
      ∑ t, (2 * (I t * (m t - a t - I t) : ℕ) + I t * (I t - ε t) : ℤ) < j) :
    IsZero ((closedCohomology F R U V false j).obj X)
  support {U V : OpenPart S} {a : ι → ℕ} (h : ∀ (L : Type) [Field L] [Algebra k L]
    (x : S.Points L), x ∈ V.1 L → x ∉ U.1 L → ∀ t,
      (matrixStack.points L ((φ t).onPoints x)).rank = a t) {j : ℤ}
    (hj : j < ∑ t, (2 * ((m t - a t) * (m t - a t - I t) : ℕ) + I t * (I t - ε t) : ℤ)) :
    IsZero ((closedCohomology F R U V true j).obj X)

namespace HasRankDegrees

variable {φ : ∀ t, QuotientStack.Map S (matrixStack (m t) k)} {ε : ι → ℤˣ} {I J : ι → ℕ}
  {X Y : Plus (Charts.WeilSheaf S F R)} (hX : HasRankDegrees φ ε I X) (hY : HasRankDegrees φ ε J Y)

include hX hY

/-- On an open part of every closed substack, the restriction `i^*` of a piece lies in smaller
degrees than the restriction `i^!` of every other one. -/
theorem exists_degree {U : OpenPart S} (hU : U.1 ≠ ⊤) : ∃ (V : OpenPart S) (e : ℤ), ¬ V.1 ≤ U.1 ∧
    (∀ j > e, IsZero ((closedCohomology F R U V false j).obj X)) ∧
    ∀ j < e, IsZero ((closedCohomology F R U V true j).obj Y) := by
  obtain ⟨V, a, hV, ha⟩ := exists_rank_eq φ hU
  refine ⟨V, ∑ t, ((m t - a t : ℕ) * ((m t - a t : ℕ) - ε t) : ℤ), hV,
    fun j hj ↦ hX.restriction ha fun h ↦ (Finset.sum_le_sum fun t _ ↦ ?_).trans_lt hj,
    fun j hj ↦ hY.support ha (hj.trans_le (Finset.sum_le_sum fun t _ ↦ le_two_mul_add))⟩
  exact two_mul_add_le (h t)

/-- There are no maps that change the level of a letter by two. -/
theorem eq_zero (hS : WellFounded fun U V : OpenPart S ↦ V.1 < U.1) {t : ι}
    (ht : (J t : ℤ) = I t + 2 * ε t) (f : X ⟶ Y) : f = 0 := by
  refine eq_zero_of_forall_closedPart hS (fun U hU ↦ ?_) f
  obtain ⟨V, a, hV, ha⟩ := exists_rank_eq φ hU
  refine ⟨V, ∑ t, (2 * ((m t - a t) * (m t - a t - J t) : ℕ) + J t * (J t - ε t) : ℤ) - 1, hV,
    fun j hj ↦ hX.restriction ha fun h ↦ (Finset.sum_lt_sum (fun s _ ↦ ?_)
      ⟨t, Finset.mem_univ t, ?_⟩).trans_le (Int.le_of_sub_one_lt hj),
    fun j hj ↦ hY.support ha (Int.lt_of_le_sub_one hj)⟩
  · exact (two_mul_add_le (h s)).trans le_two_mul_add
  · exact two_mul_add_lt (h t) ht

end HasRankDegrees

/-- Maps between the pieces that change the level of one letter form a family of maps of several
letters, if those of different letters commute. -/
theorem isLetterFamily_of_comm [LinearOrder ι] {Λ : Type} [Fintype Λ] {l : Λ → ι → ℕ} {ε : ι → ℤˣ}
    {φ : ∀ t, QuotientStack.Map S (matrixStack (m t) k)} {X : Λ → Plus (Charts.WeilSheaf S F R)}
    (hS : WellFounded fun U V : OpenPart S ↦ V.1 < U.1)
    (hX : ∀ I, HasRankDegrees φ ε (l I) (X I)) {f : ι → ∀ I J, X I ⟶ X J}
    (h₀ : ∀ t I J, (fun s ↦ (l J s : ℤ)) ≠ (fun s ↦ (l I s : ℤ)) + Pi.single t (ε t : ℤ) →
      f t I J = 0)
    (comm : ∀ t s I J, t ≠ s → ∑ L, f t I L ≫ f s L J = ∑ L, f s I L ≫ f t L J) :
    IsLetterFamily ε (fun I t ↦ (l I t : ℤ)) f where
  eq_zero := h₀
  comp_eq_zero t I J L := by
    by_cases h₁ : f t I L = 0
    · rw [h₁, zero_comp]
    by_cases h₂ : f t L J = 0
    · rw [h₂, comp_zero]
    have h₃ := congrFun (not_not.1 (mt (h₀ t I L) h₁)) t
    have h₄ := congrFun (not_not.1 (mt (h₀ t L J) h₂)) t
    simp only [Pi.add_apply, Pi.single_eq_same] at h₃ h₄
    exact (hX I).eq_zero (hX J) hS (by rw [h₄, h₃]; ring) _
  comm t s I J := by
    obtain rfl | hts := eq_or_ne t s
    · rfl
    · exact comm t s I J hts

end FurtherNotions.WebsterWilliamson
