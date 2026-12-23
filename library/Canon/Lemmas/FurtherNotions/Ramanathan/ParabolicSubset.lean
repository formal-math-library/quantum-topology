/-
Closed sets of roots that contain the positive ones.
-/
import Canon.Lemmas.SatakeTheory.Parabolic.Standard

/-!
# Parabolic sets of roots

A set of roots that is closed under sums and contains the positive roots of a base consists of the
roots on which some cocharacter is non-negative.

Original citation: Bourbaki, Lie Groups and Lie Algebras.
See more: Loos, Neher, Locally finite root systems, Lemma 11.1 (i)⇔(iii); Conrad, Reductive group
schemes.

## Main results

* `RootPairing.Base.exists_forall_mem_iff_nonneg`: the statement.
-/

universe u

namespace RootPairing.Base

variable {X ι Y : Type*} [AddCommGroup X] [AddCommGroup Y] {R : RootDatum ι X Y} [Finite ι]
  [R.IsReduced]

/-- **Parabolic sets of roots.** A set of roots that is closed under sums and contains the positive
roots of a base consists of the roots on which some cocharacter is non-negative. -/
theorem exists_forall_mem_iff_nonneg [Module.Free ℤ X] [Module.Finite ℤ X] (b : R.Base)
    {S : Set ι} (hpos : ∀ i, b.IsPos i → i ∈ S)
    (hadd : ∀ i ∈ S, ∀ j ∈ S, ∀ m, R.root m = R.root i + R.root j → m ∈ S) :
    ∃ l : X →+ ℤ, ∀ i, i ∈ S ↔ 0 ≤ l (R.root i) := by
  let ν (i : ι) : ι := R.reflectionPerm i i
  have hν (i : ι) : R.root (ν i) = -R.root i := by
    rw [root_reflectionPerm, reflection_apply_self]
  obtain ⟨l, hl⟩ := SatakeTheory.Parabolic.exists_face b {i | ν i ∈ S}
  have hsucc {i j m : ι} (h : R.root m = R.root i + R.root j) (hi : b.IsPos i)
      (hj : j ∈ b.support) : b.IsPos m := by
    rw [isPos_iff] at hi ⊢
    have := b.height_add h
    have := b.height_one_of_mem_support hj
    omega
  have key {i : ι} (hi : b.IsPos i) :
      b.IsPos i ∧ 0 ≤ l (R.root i) ∧ (l (R.root i) = 0 ↔ ν i ∈ S) := by
    refine hi.induction_on_add (p := fun i ↦ b.IsPos i ∧ 0 ≤ l (R.root i) ∧
      (l (R.root i) = 0 ↔ ν i ∈ S)) (fun j hj ↦ ⟨?_, hl j hj⟩) fun i j m hm hi hj ↦ ?_
    · rw [isPos_iff, b.height_one_of_mem_support hj]
      exact one_pos
    obtain ⟨hip, hi0, hiS⟩ := hi
    obtain ⟨hj0, hjS⟩ := hl j hj
    have hjp : b.IsPos j := by
      rw [isPos_iff, b.height_one_of_mem_support hj]
      exact one_pos
    refine ⟨hsucc hm hip hj, by rw [hm, map_add]; exact add_nonneg hi0 hj0, ?_⟩
    rw [hm, map_add]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · refine hadd _ (hiS.1 (by omega)) _ (hjS.1 (by omega)) _ ?_
      rw [hν, hν, hν, hm]
      abel
    · have h1 : ν i ∈ S := hadd _ h _ (hpos j hjp) _ (by rw [hν, hν, hm]; abel)
      have h2 : ν j ∈ S := hadd _ h _ (hpos i hip) _ (by rw [hν, hν, hm]; abel)
      rw [hiS.2 h1, hjS.2 h2, add_zero]
  refine ⟨l, fun i ↦ ?_⟩
  by_cases hi : b.IsPos i
  · exact iff_of_true (hpos i hi) (key hi).2.1
  let := R.indexNeg
  obtain ⟨-, h1, h2⟩ := key ((Base.IsPos.neg_iff_not b i).2 hi)
  have h3 : ν (-i) = i := R.root.injective (by
    rw [hν]
    exact (congrArg Neg.neg (hν i)).trans (neg_neg _))
  have h4 : R.root (-i) = -R.root i := hν i
  rw [h3] at h2
  rw [h4, map_neg] at h1 h2
  rw [← h2]
  omega

end RootPairing.Base
