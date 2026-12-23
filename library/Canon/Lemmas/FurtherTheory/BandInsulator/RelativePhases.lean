import Canon.Lemmas.BandInsulator.TopologicalIso
import Canon.Lemmas.FurtherTheory.BandInsulator.PhaseLevels
import Canon.Lemmas.KTheory.KaroubiInverse

/-!
# Relative phases

If no symmetry reverses the sign of the Hamiltonian, the group of topological phases embeds in the
group of phases as the differences of two Hamiltonians on one free system.  Over one momentum and
without symmetry these differences are the integers.
-/

noncomputable section

open KTheory AltlandZirnbauer

namespace FurtherTheory.BandInsulator

section Karoubi

variable {τ : EquivariantTwist}

/-- The gradation with no odd part, where no element is odd. -/
def evenGradation (hτ : ∀ g, τ.paritySign g = 1) (E : TwistedBundle τ) : E.Gradation where
  toFun _ := LinearMap.id
  toFun_toFun _ _ := rfl
  continuous_toFun := continuous_id
  op_toFun e _ _ h v := by simp [hτ]

end Karoubi

variable {d : ℕ} {σ : LatticeSymmetry d}

/-- The class of the negative levels of a phase, where no symmetry reverses the sign of the
Hamiltonian. -/
def phaseToKaroubi (hc : ∀ g, σ.hamiltonian g = 1) : PhaseGroup σ →+ KaroubiK σ.twist :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift fun P =>
    KaroubiK.mk ⟨P.bandGraded.toTwistedBundle, P.bandGraded.grading, evenGradation hc _⟩) <| by
    rw [AddSubgroup.closure_le]
    rintro a (⟨P, Q, ⟨S, a, ha, rfl, rfl⟩, rfl⟩ | ⟨P, Q, R, ⟨e, he, hH⟩, rfl⟩) <;>
      simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, FreeAbelianGroup.lift_apply_of]
    · refine sub_eq_zero.2 (KaroubiK.mk_of_homotopic ⟨S.bandFrame.twisted,
        fun t => S.bandFrame.gradation (a t).isSign_sign.odd (a t).isSign_sign.sq,
        fun _ => evenGradation hc _,
        S.bandFrame.continuous_gradation_path (LatticeSystem.continuous_sign ha)
          (fun t => (a t).isSign_sign.odd) fun t => (a t).isSign_sign.sq,
        continuous_snd, rfl, rfl⟩)
    · obtain ⟨s, hs⟩ := LatticeSystem.exists_splitting he
      obtain ⟨hl, hr⟩ := hs _ _ _ hH
      obtain ⟨f, hf, hfv⟩ := s.exists_sumMap
      rw [sub_sub, sub_eq_zero]
      exact KaroubiK.mk_of_isDirectSum ⟨f, hf, s.sign_comm hl hr hfv, fun _ _ => rfl⟩

/-- The class of the phase of a system. -/
theorem phaseToKaroubi_mk (hc : ∀ g, σ.hamiltonian g = 1) (P : GappedSystem σ) :
    phaseToKaroubi hc (PhaseGroup.mk P) =
      KaroubiK.mk ⟨P.bandGraded.toTwistedBundle, P.bandGraded.grading, evenGradation hc _⟩ :=
  FreeAbelianGroup.lift_apply_of _ _

variable (σ) in
/-- The difference of the phases of two Hamiltonians on one free system. -/
def relativePhase : TopologicalPhases σ →+ PhaseGroup σ :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift fun P =>
    PhaseGroup.mk ⟨P.system, P.first⟩ - PhaseGroup.mk ⟨P.system, P.second⟩) <| by
    rw [insulatorRelations, AddSubgroup.closure_le]
    rintro a ((⟨P, Q, ⟨S, _, a, b, ha, hb, rfl, rfl⟩, rfl⟩ | ⟨P, Q, R, ⟨e, he, h₁, h₂⟩, rfl⟩) |
        ⟨P, h, rfl⟩) <;>
      simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, FreeAbelianGroup.lift_apply_of]
    · rw [phase_mk_eq_of_homotopic (P := ⟨S, a 0⟩) (Q := ⟨S, a 1⟩) ⟨S, a, ha, rfl, rfl⟩,
        phase_mk_eq_of_homotopic (P := ⟨S, b 0⟩) (Q := ⟨S, b 1⟩) ⟨S, b, hb, rfl, rfl⟩,
        sub_self]
    · rw [phase_mk_sum (A := ⟨P.system, P.first⟩) (P := ⟨Q.system, Q.first⟩)
          (Q := ⟨R.system, R.first⟩) ⟨e, he, h₁⟩,
        phase_mk_sum (A := ⟨P.system, P.second⟩) (P := ⟨Q.system, Q.second⟩)
          (Q := ⟨R.system, R.second⟩) ⟨e, he, h₂⟩]
      abel
    · rw [h, sub_self]

/-- The relative phase of a pair. -/
theorem relativePhase_mk (P : InsulatorPair σ) : relativePhase σ (TopologicalPhases.mk P) =
    PhaseGroup.mk ⟨P.system, P.first⟩ - PhaseGroup.mk ⟨P.system, P.second⟩ :=
  FreeAbelianGroup.lift_apply_of _ _

/-- **The topological phases are the differences on one system**, if no symmetry reverses the sign
of the Hamiltonian. -/
theorem injective_relativePhase (hc : ∀ g, σ.hamiltonian g = 1) :
    Function.Injective (relativePhase σ) := by
  obtain ⟨Φ, hΦ⟩ := TopologicalPhases.exists_addEquiv_karoubiK (σ := σ)
  have h : (phaseToKaroubi hc).comp (relativePhase σ) = Φ.toAddMonoidHom :=
    TopologicalPhases.hom_ext fun P => by
      show phaseToKaroubi hc (relativePhase σ (TopologicalPhases.mk P)) =
        Φ (TopologicalPhases.mk P)
      rw [relativePhase_mk, map_sub, phaseToKaroubi_mk, phaseToKaroubi_mk,
        hΦ P _ P.isBlochTransform_bandTriple, sub_eq_add_neg, ← KaroubiK.mk_swap]
      exact KaroubiK.mk_add_mk _ _ _ _
  refine Function.Injective.of_comp (f := phaseToKaroubi hc) ?_
  rw [← AddMonoidHom.coe_comp, h]
  exact Φ.injective

/-- A relative phase has as many levels above zero as it lacks below. -/
theorem phaseLevels_relativePhase (χ : σ.twist.space) (x : TopologicalPhases σ) :
    (phaseLevels χ (relativePhase σ x)).1 + (phaseLevels χ (relativePhase σ x)).2 = 0 := by
  have h : (((AddMonoidHom.fst ℤ ℤ) + (AddMonoidHom.snd ℤ ℤ)).comp (phaseLevels χ)).comp
      (relativePhase σ) = 0 := TopologicalPhases.hom_ext fun P => by
    have hP : ∀ H : P.system.Hamiltonian,
        (levelCount (⟨P.system, H⟩ : GappedSystem σ).bandGraded χ 1 : ℂ) +
          levelCount (⟨P.system, H⟩ : GappedSystem σ).bandGraded χ (-1) =
            Module.finrank ℂ (P.system.bandFrame.twisted.bundle.E χ) := fun H => by
      rw [levelCount_eq, levelCount_eq]
      push_cast
      ring
    have e := (hP P.first).trans (hP P.second).symm
    have e' : (levelCount (⟨P.system, P.first⟩ : GappedSystem σ).bandGraded χ 1 : ℤ) +
          levelCount (⟨P.system, P.first⟩ : GappedSystem σ).bandGraded χ (-1) =
        levelCount (⟨P.system, P.second⟩ : GappedSystem σ).bandGraded χ 1 +
          levelCount (⟨P.system, P.second⟩ : GappedSystem σ).bandGraded χ (-1) := by
      exact_mod_cast e
    show (phaseLevels χ (relativePhase σ (TopologicalPhases.mk P))).1 +
      (phaseLevels χ (relativePhase σ (TopologicalPhases.mk P))).2 = 0
    rw [relativePhase_mk, map_sub, phaseLevels_mk, phaseLevels_mk, Prod.fst_sub, Prod.snd_sub]
    linarith
  exact DFunLike.congr_fun h x

end FurtherTheory.BandInsulator
