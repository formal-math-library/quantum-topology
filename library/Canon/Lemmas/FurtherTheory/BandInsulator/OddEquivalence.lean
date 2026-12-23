import Canon.Lemmas.FurtherTheory.BandInsulator.OddSystems
import Canon.Lemmas.FurtherTheory.BandInsulator.StableEquivalence
import Canon.Lemmas.KTheory.GradedStable

/-!
# Reduced phases as classes of systems

Two gapped systems have one reduced phase exactly if a homotopy joins them after augmentation by
systems with an odd automorphism.
-/

noncomputable section

open KTheory AltlandZirnbauer

namespace FurtherTheory.BandInsulator

variable {d : ℕ} {σ : LatticeSymmetry d} {A P Q : GappedSystem σ}

/-- A direct sum of systems with odd automorphisms has one. -/
theorem hasOddLinearAutomorphism_of_isDirectSum (h : A.IsDirectSum P Q)
    (hP : P.bandGraded.HasOddLinearAutomorphism) (hQ : Q.bandGraded.HasOddLinearAutomorphism) :
    A.bandGraded.HasOddLinearAutomorphism :=
  (Supplements.iso_of_isDirectSum (bandGraded_isDirectSum h)).symm.hasOddLinearAutomorphism
    (Supplements.hasOddLinearAutomorphism_sumGraded hP hQ)

/-- **The phases that reduction forgets** are the differences of systems with an odd
automorphism. -/
theorem mem_oddSystemPhases {a : PhaseGroup σ} : a ∈ oddSystemPhases σ ↔
    ∃ O O' : GappedSystem σ, O.bandGraded.HasOddLinearAutomorphism ∧
      O'.bandGraded.HasOddLinearAutomorphism ∧ a = PhaseGroup.mk O - PhaseGroup.mk O' := by
  refine ⟨fun ha => ?_, fun ⟨O, O', hO, hO', h⟩ => h ▸ sub_mem
    (AddSubgroup.subset_closure ⟨O, _, O.isBlochTransform_bandGraded, hO, rfl⟩)
    (AddSubgroup.subset_closure ⟨O', _, O'.isBlochTransform_bandGraded, hO', rfl⟩)⟩
  induction ha using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨O, T, h, hT, rfl⟩ := h
    have hO := (O.iso_of_isBlochTransform h).hasOddLinearAutomorphism hT
    obtain ⟨A, hA⟩ := exists_isDirectSum O O
    exact ⟨A, O, hasOddLinearAutomorphism_of_isDirectSum hA hO hO, hO, by
      rw [phase_mk_sum hA, add_sub_cancel_right]⟩
  | zero =>
    obtain ⟨Z, -⟩ := exists_subsingleton_space σ
    obtain ⟨-, O, -, hO⟩ := exists_hasOddInvolution_sum Z
    exact ⟨O, O, hO.hasOddLinearAutomorphism, hO.hasOddLinearAutomorphism, (sub_self _).symm⟩
  | add _ _ _ _ h h' =>
    obtain ⟨O, O', hO, hO', rfl⟩ := h
    obtain ⟨R, R', hR, hR', rfl⟩ := h'
    obtain ⟨A, hA⟩ := exists_isDirectSum O R
    obtain ⟨A', hA'⟩ := exists_isDirectSum O' R'
    exact ⟨A, A', hasOddLinearAutomorphism_of_isDirectSum hA hO hR,
      hasOddLinearAutomorphism_of_isDirectSum hA' hO' hR', by
        rw [phase_mk_sum hA, phase_mk_sum hA']
        abel⟩
  | neg _ _ h =>
    obtain ⟨O, O', hO, hO', rfl⟩ := h
    exact ⟨O', O, hO', hO, neg_sub _ _⟩

/-- **Reduced phases as classes**: two systems have one reduced phase exactly if a homotopy joins
them after augmentation by systems with an odd automorphism. -/
theorem freedMoorePhases_mk_eq_mk_iff : FreedMoorePhases.mk P = FreedMoorePhases.mk Q ↔
    ∃ O O' A B : GappedSystem σ, O.bandGraded.HasOddLinearAutomorphism ∧
      O'.bandGraded.HasOddLinearAutomorphism ∧ A.IsDirectSum P O ∧ B.IsDirectSum Q O' ∧
      A.Homotopic B := by
  refine (QuotientAddGroup.eq_iff_sub_mem.trans mem_oddSystemPhases).trans
    ⟨fun ⟨O, O', hO, hO', h⟩ => ?_,
      fun ⟨O, O', A, B, hO, hO', hA, hB, h⟩ => ⟨O', O, hO', hO, ?_⟩⟩
  · obtain ⟨C, hC⟩ := exists_isDirectSum P O'
    obtain ⟨D, hD⟩ := exists_isDirectSum Q O
    obtain ⟨Y, A, B, hA, hB, hAB⟩ := phase_mk_eq_mk_iff.1 (show PhaseGroup.mk C =
      PhaseGroup.mk D by
        rw [phase_mk_sum hC, phase_mk_sum hD]
        exact (sub_eq_sub_iff_add_eq_add.1 h).trans (add_comm _ _))
    obtain ⟨Y', W, hW, hY⟩ := exists_hasOddInvolution_sum Y
    have hWO := hY.hasOddLinearAutomorphism
    obtain ⟨A', hA'⟩ := exists_isDirectSum A Y'
    obtain ⟨B', hAB', hB'⟩ := exists_homotopic_sum hA' hAB
    obtain ⟨R, hR⟩ := exists_isDirectSum O' W
    obtain ⟨R', hR'⟩ := exists_isDirectSum O W
    exact ⟨R, R', A', B', hasOddLinearAutomorphism_of_isDirectSum hR hO' hWO,
      hasOddLinearAutomorphism_of_isDirectSum hR' hO hWO,
      isDirectSum_assoc (isDirectSum_assoc hA' hA hW) hC hR,
      isDirectSum_assoc (isDirectSum_assoc hB' hB hW) hD hR', hAB'⟩
  · rw [sub_eq_sub_iff_add_eq_add, ← phase_mk_sum hA, add_comm, ← phase_mk_sum hB,
      phase_mk_eq_of_homotopic h]

end FurtherTheory.BandInsulator
