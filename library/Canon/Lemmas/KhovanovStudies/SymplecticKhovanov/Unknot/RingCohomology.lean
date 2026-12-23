import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.Unknot.Data
import Canon.Lemmas.FurtherNotions.KahlerFloer.FreeCohomology
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.SignedStabilisation

/-!
# The cohomology of the unknot over rings

Three braids have the unknot as their closure: the braid on one strand, the generator on two strands
and its inverse.  Over a field all their data have the Floer cohomology of a two-sphere, up to a
shift.  The ranks are the same for all fields, so this holds over every commutative ring.

## Main results

* `KhovanovStudies.SymplecticKhovanov.floer_cohomologyOver_one`
* `KhovanovStudies.SymplecticKhovanov.floer_cohomologyOver_generator`
-/

open Module EmbeddedKahler SymplecticKhovanov Braid HeegaardFloer SeidelSmith
open FurtherNotions.KahlerFloer

namespace KhovanovStudies.SymplecticKhovanov

/-- Data with the cohomology of a two-sphere over all fields have it over all commutative rings. -/
theorem floer_cohomologyOver_of_fields {n : ℕ} (hn : 1 ≤ n) {β : BraidGroup n}
    (D : InvariantData n β) {m : ℤ}
    (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet)
    (h : ∀ (K : Type) [Field K] (k : ℤ),
      (k = m ∨ k = m + 2 → Nonempty (D.floer.cohomologyOver K o k ≃ₗ[K] K)) ∧
        (k ≠ m → k ≠ m + 2 → Subsingleton (D.floer.cohomologyOver K o k)))
    (R : Type) [CommRing R] (k : ℤ) :
    (k = m ∨ k = m + 2 → Nonempty (D.floer.cohomologyOver R o k ≃ₗ[R] R)) ∧
      (k ≠ m → k ≠ m + 2 → Subsingleton (D.floer.cohomologyOver R o k)) := by
  obtain ⟨e⟩ := nonempty_cohomologyOver_equiv_of_fields
    (differentialOver_comp_differentialOver hn D ℚ o)
    (b := fun k => if k = m ∨ k = m + 2 then 1 else 0) (fun K _ k => by
      split_ifs with hk
      · obtain ⟨e⟩ := (h K k).1 hk
        exact e.finrank_eq.trans (finrank_self K)
      · have := (h K k).2 (fun h => hk (.inl h)) fun h => hk (.inr h)
        exact finrank_zero_of_subsingleton) R k
  refine ⟨fun hk => ?_, fun h0 h2 => ?_⟩
  · rw [if_pos hk] at e
    exact ⟨e.trans (LinearEquiv.funUnique (Fin 1) R R)⟩
  · rw [if_neg (not_or.2 ⟨h0, h2⟩)] at e
    exact e.injective.subsingleton

/-- **The Floer cohomology over a ring of all data on one strand.** -/
theorem floer_cohomologyOver_one {β : BraidGroup 1} (D : InvariantData 1 β) (R : Type) [CommRing R]
    (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet) (k : ℤ) :
    (k = 0 ∨ k = 2 → Nonempty (D.floer.cohomologyOver R o k ≃ₗ[R] R)) ∧
      (k ≠ 0 → k ≠ 2 → Subsingleton (D.floer.cohomologyOver R o k)) := by
  have := BraidGroup.subsingleton_of_le_one (n := 1) le_rfl
  obtain rfl := Subsingleton.elim β 1
  obtain ⟨D₀, h⟩ := exists_invariantData_one
  obtain ⟨o₀⟩ := SeidelSmith.nonempty_orientations le_rfl D₀
  refine floer_cohomologyOver_of_fields (m := 0) le_rfl D o (fun K _ k => ?_) R k
  obtain ⟨e⟩ := nonempty_cohomologyOver_equiv_of_data le_rfl K D D₀ o o₀ k
  exact ⟨fun hk => ((h K o₀ k).1 hk).map e.trans, fun h0 h2 =>
    have := (h K o₀ k).2 h0 h2
    e.injective.subsingleton⟩

/-- **The Floer cohomology over a ring of all data of the generator on two strands** (`b = true`)
and of its inverse. -/
theorem floer_cohomologyOver_generator {b : Bool}
    (D : InvariantData 2 (BraidGroup.mk 2 (FreeGroup.mk [(0, b)]))) (R : Type) [CommRing R]
    (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet) {m : ℤ}
    (hm : m = if b then 2 else 0) (k : ℤ) :
    (k = m ∨ k = m + 2 → Nonempty (D.floer.cohomologyOver R o k ≃ₗ[R] R)) ∧
      (k ≠ m → k ≠ m + 2 → Subsingleton (D.floer.cohomologyOver R o k)) := by
  obtain ⟨D₀, -⟩ := exists_invariantData_one
  obtain ⟨o₀⟩ := SeidelSmith.nonempty_orientations le_rfl D₀
  refine floer_cohomologyOver_of_fields one_le_two D o (fun K _ k => ?_) R k
  have key : ∀ (g : BraidGroup 2) (D : InvariantData 2 g) (o),
      BraidGroup.inclSucc 1 1 * BraidGroup.mk 2 (FreeGroup.mk [(0, b)]) = g →
        Nonempty (D₀.floer.cohomologyOver K o₀ (k - m) ≃ₗ[K] D.floer.cohomologyOver K o k) := by
    rintro _ D o rfl
    have h := nonempty_cohomologyOver_equiv_stabilise K b 0 rfl D₀ D o₀ o (k - m)
    rwa [← hm, sub_add_cancel] at h
  obtain ⟨e⟩ := key _ D o (by rw [map_one, one_mul])
  have h := floer_cohomologyOver_one D₀ K o₀ (k - m)
  exact ⟨fun hk => (h.1 (by omega)).map e.symm.trans, fun h0 h2 =>
    have := h.2 (by omega) (by omega)
    e.symm.injective.subsingleton⟩

end KhovanovStudies.SymplecticKhovanov
