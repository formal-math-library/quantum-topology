import Canon.Lemmas.LieSuper.Kac.RootDatumMixed
import Canon.Published2.ClassicalRoots

/-!
# The root system of type `C` on a frame

The proofs about the classification of Lie superalgebras describe the even roots of `osp(1 | 2n)` as
the vectors `±δ_j ± δ_l` with `j ≠ l` and `±2δ_j` of a frame `δ`, with signs in the ground field.
They form the official root system of type `C` in that frame.
-/

open LieSuperalgebraB Published2.ClassicalRoots

namespace Published2.Links.RootSystem

/-- The vectors `±δ_j ± δ_l` and `±2δ_j` of the proofs are the official roots of type `C` in the
frame `δ`, for every family `δ` of vectors over every field. -/
theorem isFrameRootC_iff {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] (δ : ι → V)
    (v : V) : IsFrameRootC K δ v ↔ v ∈ typeC δ := by
  have hs {s : K} (h : IsSign s) : ∃ u : ℤˣ, ∀ x : V, s • x = u • x := by
    rcases h with rfl | rfl
    · exact ⟨1, fun x => by simp⟩
    · exact ⟨-1, fun x => by simp⟩
  have hu (u : ℤˣ) : ∃ s : K, IsSign s ∧ ∀ x : V, s • x = u • x := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, Or.inl rfl, fun x => by simp⟩
    · exact ⟨-1, Or.inr rfl, fun x => by simp⟩
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨j, l, s, t, hjl, h1, h2, rfl⟩
    obtain ⟨a, ha⟩ := hs h1
    obtain ⟨b, hb⟩ := hs h2
    exact ⟨j, l, hjl, a, b, by rw [ha, hb]⟩
  · rintro ⟨j, l, hjl, a, b, rfl⟩
    obtain ⟨s, h1, hs⟩ := hu a
    obtain ⟨t, h2, ht⟩ := hu b
    exact ⟨j, l, s, t, hjl, h1, h2, by rw [hs, ht]⟩
  · rintro ⟨j, s, h1, rfl⟩
    obtain ⟨a, ha⟩ := hs h1
    exact ⟨j, a, by rw [← ha, mul_comm, mul_smul, ofNat_smul_eq_nsmul K]⟩
  · rintro ⟨j, a, rfl⟩
    obtain ⟨s, h1, hs⟩ := hu a
    exact ⟨j, s, h1, by rw [← hs, mul_comm, mul_smul, ofNat_smul_eq_nsmul K]⟩

end Published2.Links.RootSystem
