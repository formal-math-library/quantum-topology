import Canon.Bridge.Proofs.ChordDiagram.Unframed
import Canon.ChordDiagram.WeightSystem
import Canon.Other.Proofs.FiniteType.WeightSystem

/-!
# Weight systems in the two parts of the library

`Canon.FiniteType.weightSystems` consists of functions of the chord diagrams on a skeleton, given by
words in `n` names, and the official `ChordDiagram.unframedWeightSystem` of functions of the chord
diagrams of order `n` on one circle, given by Gauss codes.  For one circle the identification
`ChordDiagram.otherEquiv` of the diagrams carries one module to the other; the same holds for the
framed weight systems.
-/

noncomputable section

open Canon.FiniteType (Skeleton FramedChordSpace)

namespace Published3.Links.WeightSystem

open ChordDiagram

variable {k n : ℕ}

/-- Corresponding chord diagrams have isolated chords at the same time. -/
theorem hasIsolatedChord_ofOther_iff {D : Canon.FiniteType.ChordDiagram (Skeleton.circles k) n} :
    (OnCircles.ofOther D).HasIsolatedChord ↔ D.HasIsolatedChord := by
  refine ⟨fun h => ?_, OnCircles.hasIsolatedChord_ofOther⟩
  obtain ⟨w, hwD, c, a, s, v, hc, hs⟩ := OnCircles.hasIsolatedChord_iff_exists.1 h
  obtain ⟨hw, hD⟩ := OnCircles.exists_mk_of_mem hwD
  have hS : (flat w).toFinset.card = n := by
    have h1 := OnCircles.order_ofOther D
    rw [← hD, OnCircles.order_mk, ← length_flat] at h1
    rw [List.card_toFinset]
    have := hw.length_flat
    omega
  obtain ⟨_, f, hf, hfS, hsurj⟩ := exists_naming hS
  obtain ⟨u, hu⟩ := exists_words (fun a ha => (hsurj a ha).imp fun _ h => h.2) w
    fun a ha => List.mem_toFinset.2 ha
  let W : Canon.FiniteType.ChordWord (Skeleton.circles k) (Fin n) := ⟨u, fun a => by
    rw [sum_circles, ← isCode_iff_flat.1 hw (f a) (List.mem_toFinset.1 (hfS a).1), count_flat]
    exact Finset.sum_congr rfl fun c _ => by rw [hu c, List.count_map_of_injective _ _ hf]⟩
  obtain rfl : Canon.FiniteType.ChordDiagram.mk W = D :=
    OnCircles.ofOther_injective ((OnCircles.ofOther_mk_eq hw W f hf hu).trans hD)
  have h1 := (hu c).symm.trans hc
  obtain ⟨b, t, h2, rfl, h3⟩ := List.map_eq_cons_iff.1 h1
  obtain ⟨q, t', rfl, rfl, h4⟩ := List.map_eq_append_iff.1 h3
  obtain ⟨b', r, rfl, h5, rfl⟩ := List.map_eq_cons_iff.1 h4
  obtain rfl := hf h5
  refine Canon.FiniteType.ChordDiagram.hasIsolatedChord_mk.2
    ⟨b', Sum.inl c, [], q, r, .of_eq (by simpa using h2), fun x hx => ?_⟩
  rw [← List.count_map_of_injective _ _ hf]
  exact hs _ (List.mem_map_of_mem hx)

variable {R : Type*} [CommRing R]

/-- **Framed weight systems.**  A function of the chord diagrams of order `n` on a circle is an
official weight system exactly when the corresponding function of the diagrams given by words
satisfies the four-term relations. -/
theorem comp_mem_framedWeightSystems_iff {f : {D : OnCircles 1 // D.order = n} → R} :
    f ∘ otherEquiv 1 n ∈ Canon.FiniteType.framedWeightSystems R (Skeleton.circles 1) n ↔
      f ∈ weightSystem R n := by
  rw [Canon.FiniteType.mem_framedWeightSystems]
  constructor
  · intro h x hx
    have key : Finsupp.linearCombination R (extendByZero R n f) =
        FramedChordSpace.lift _ h ∘ₗ Finsupp.linearCombination R (Space.framedOf 1 n R) := by
      refine Finsupp.lhom_ext' fun D => LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single,
        one_smul, Space.framedOf, extendByZero]
      split_ifs <;> simp
    rw [key, LinearMap.comp_apply, LinearMap.mem_ker.1 (Space.fourTerm_le_ker_framedOf 1 n R hx),
      map_zero]
  · intro h T
    let φ : Space R 1 →ₗ[R] R :=
      (fourTerm R 1).liftQ (Finsupp.linearCombination R (extendByZero R n f)) fun x hx => h x hx
    have hφ : ∀ D, φ (Space.of R (OnCircles.ofOther D)) = f (otherEquiv 1 n D) := fun D => by
      refine (Submodule.liftQ_apply _ _ _).trans ?_
      rw [Finsupp.linearCombination_single, one_smul, extendByZero,
        dif_pos (OnCircles.order_ofOther D)]
      rfl
    have h1 := congrArg φ (Space.satisfiesFourTerm_ofOther 1 n R T)
    simpa only [map_sum, map_sub, map_zero, hφ, Function.comp_apply] using h1

/-- **Weight systems.**  A function of the chord diagrams of order `n` on a circle is an official
unframed weight system exactly when the corresponding function of the diagrams given by words
satisfies the four-term and the one-term relations. -/
theorem comp_mem_weightSystems_iff {f : {D : OnCircles 1 // D.order = n} → R} :
    f ∘ otherEquiv 1 n ∈ Canon.FiniteType.weightSystems R (Skeleton.circles 1) n ↔
      f ∈ unframedWeightSystem R n := by
  refine and_congr comp_mem_framedWeightSystems_iff ?_
  rw [← (otherEquiv 1 n).forall_congr_right]
  exact forall_congr' fun D => imp_congr hasIsolatedChord_ofOther_iff.symm Iff.rfl

end Published3.Links.WeightSystem

end
