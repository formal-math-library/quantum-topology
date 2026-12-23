/-
The pairs of signs of the proofs and the root system of type `D`.
-/
import Canon.Lemmas.LieSuper.Kac.RootDatumFrame
import Canon.Published2.ClassicalRoots

/-!
# Pairs of signs and the root system of type `D`

The proofs about root data of Lie superalgebras describe even roots by their coefficients in a
frame.  The coefficient vectors with two coefficients `1` or `-1` and all others zero form the
official root system of type `D` in the standard frame.
-/

open LieSuperalgebraB Published2.ClassicalRoots

namespace Published2.Links.RootSystem

/-- The vectors of the proofs with two coefficients `1` or `-1` and all others zero are the official
roots of type `D` in the frame of the unit vectors, for every set of indices and every field. -/
theorem signPair_eq_typeD (K ι : Type*) [Field K] [DecidableEq ι] :
    SuperRootDatum.signPair K ι = typeD fun i : ι => (Pi.single i 1 : ι → K) := by
  have hs {s : K} (h : IsSign s) : ∃ u : ℤˣ, ∀ i, (Pi.single i s : ι → K) = u • Pi.single i 1 := by
    rcases h with rfl | rfl
    exacts [⟨1, fun i => by simp⟩, ⟨-1, fun i => by simp [Pi.single_neg]⟩]
  have hu (u : ℤˣ) : ∃ s : K, IsSign s ∧ ∀ i, (Pi.single i s : ι → K) = u • Pi.single i 1 := by
    rcases Int.units_eq_one_or u with rfl | rfl
    exacts [⟨1, Or.inl rfl, fun i => by simp⟩, ⟨-1, Or.inr rfl, fun i => by simp [Pi.single_neg]⟩]
  ext l
  refine exists₂_congr fun i j => ⟨?_, ?_⟩
  · rintro ⟨s, t, hij, h1, h2, rfl⟩
    obtain ⟨a, ha⟩ := hs h1
    obtain ⟨b, hb⟩ := hs h2
    exact ⟨hij, a, b, by rw [ha, hb]⟩
  · rintro ⟨hij, a, b, rfl⟩
    obtain ⟨s, h1, hs⟩ := hu a
    obtain ⟨t, h2, ht⟩ := hu b
    exact ⟨s, t, hij, h1, h2, by rw [hs, ht]⟩

end Published2.Links.RootSystem
