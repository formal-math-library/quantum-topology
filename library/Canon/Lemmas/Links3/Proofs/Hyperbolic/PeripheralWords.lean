import Canon.Other.Proofs.Lemmas.QuantumInvariant.TwistMonodromy.Integral
import Canon.Published3.Hyperbolic.ThricePuncturedSphere

/-!
# Peripheral words of the thrice-punctured sphere

A proof of the library calls a word in two twists parabolic when it is conjugate to a power of one
of the twists or of their product. With the twists as the loops around two of the punctures of the
thrice-punctured sphere these are the official peripheral elements of its group.
-/

namespace Published3.Links

/-- **Peripheral words.** A word in the two twists is parabolic exactly when it is peripheral as an
element of the group of the thrice-punctured sphere. -/
theorem twistMonodromy_isParabolic_iff (w : FreeGroup Bool) :
    Canon.TwistMonodromy.IsParabolic w ↔
      ThricePuncturedSphere.IsPeripheral (FreeGroup.freeGroupCongr finTwoEquiv.symm w) := by
  set e := FreeGroup.freeGroupCongr finTwoEquiv.symm
  have h0 : e (FreeGroup.of false) = FreeGroup.of 0 := FreeGroup.map.of
  have h1 : e (FreeGroup.of true) = FreeGroup.of 1 := FreeGroup.map.of
  constructor
  · rintro ⟨u, g, k, rfl, hg⟩
    obtain ⟨i, hi⟩ : ∃ i, ThricePuncturedSphere.loop i = e g := by
      rcases hg with rfl | rfl | rfl
      · exact ⟨0, h0.symm⟩
      · exact ⟨1, h1.symm⟩
      · exact ⟨2, by rw [map_mul, h0, h1]; rfl⟩
    exact ⟨i, k, isConj_iff.2 ⟨e u, by rw [hi]; simp⟩⟩
  · rintro ⟨i, k, h⟩
    obtain ⟨u, hu⟩ := isConj_iff.1 h
    obtain ⟨u, rfl⟩ := e.surjective u
    obtain ⟨g, hg, hi⟩ : ∃ g ∈ ({FreeGroup.of false, FreeGroup.of true,
        FreeGroup.of false * FreeGroup.of true} : Set (FreeGroup Bool)),
        e g = ThricePuncturedSphere.loop i := by
      fin_cases i
      · exact ⟨_, .inl rfl, h0⟩
      · exact ⟨_, .inr (.inl rfl), h1⟩
      · exact ⟨_, .inr (.inr rfl), by rw [map_mul, h0, h1]; rfl⟩
    exact ⟨u, g, k, e.injective (by rw [← hu, ← hi]; simp), hg⟩

end Published3.Links
