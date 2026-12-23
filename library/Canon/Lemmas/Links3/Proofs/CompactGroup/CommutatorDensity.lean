import Canon.Lemmas.WittenVolume.CommutatorLaw
import Canon.Lemmas.WittenVolume.WittenZetaSum
import Canon.Published3.CompactGroup.CommutatorDensity

/-!
# The law of a product of random commutators

`WittenVolume.lawLp` is the series `∑ d ^ (1 - 2 g) χ` over a complete system of irreducible matrix
representations of a compact group.  The official `Published3.commutatorDensity` is the same series
over the irreducible characters, which correspond to the members of the system.

## Main results

* `Published3.Links.CommutatorDensity.lawLp_eq`: the two series agree.
-/

open MeasureTheory WittenVolume

namespace Published3.Links.CommutatorDensity

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The character of an irreducible representation is the sum of the diagonal of its matrices. -/
theorem character_eq (σ : ContinuousIrrep G) (x : G) :
    σ.rep.character x = (irrepMatrix σ x).trace := by
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin σ.n)),
    LinearMap.toMatrix_eq_toMatrix']
  rfl

/-- Every irreducible matrix representation is the one of a continuous irreducible
representation. -/
theorem exists_irrepMatrix_eq {d : ℕ} {π : G →* Matrix (Fin d) (Fin d) ℂ} (h : MatrixIrrep π) :
    ∃ σ : ContinuousIrrep G, ∀ x, σ.rep.character x = (π x).trace := by
  have : Nonempty (Fin d) := ⟨⟨0, h.pos⟩⟩
  let σ : ContinuousIrrep G :=
    { n := d
      rep := Matrix.toLinAlgEquiv'.toAlgHom.toMonoidHom.comp π
      continuous_apply := fun v => h.continuous.matrix_mulVec continuous_const
      isIrreducible :=
        { exists_pair_ne := ⟨⊥, ⊤, fun hbt => bot_ne_top (α := Submodule ℂ (Fin d → ℂ))
            (congrArg Subrepresentation.toSubmodule hbt)⟩
          eq_bot_or_eq_top := fun S =>
            (h.irreducible S.toSubmodule fun x v hv => S.apply_mem_toSubmodule x hv).imp
              (fun hS => Subrepresentation.toSubmodule_injective hS)
              fun hS => Subrepresentation.toSubmodule_injective hS } }
  refine ⟨σ, fun x => (character_eq σ x).trans (congrArg Matrix.trace ?_)⟩
  exact LinearMap.toMatrix'_toLin' (π x)

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
  {J : Type*} {d : J → ℕ} {π : ∀ j, G →* Matrix (Fin (d j)) (Fin (d j)) ℂ}

/-- **The density of a product of commutators** is the same square integrable function, whatever
complete system of irreducible representations is taken. -/
theorem lawLp_eq (hπ : IsIrrepSystem π) (g : ℕ) : lawLp μ hπ g = commutatorDensity μ g := by
  let f (j : J) : irreducibleCharacters G := ⟨charMap (hπ.irrep j).continuous,
    (exists_irrepMatrix_eq (hπ.irrep j)).imp fun σ hσ x => (hσ x).symm⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j hij => ?_, fun χ => ?_⟩
    · refine (orthonormal_charLp μ hπ).linearIndependent.injective ?_
      exact congrArg (ContinuousMap.toLp (E := ℂ) 2 μ ℂ) (congrArg Subtype.val hij)
    · obtain ⟨χ, σ, hσ⟩ := χ
      obtain ⟨j, hj⟩ := hπ.exists_areEquivalent _ _ (matrixIrrep_irrepMatrix σ)
      refine ⟨j, Subtype.ext (ContinuousMap.ext fun x => ?_)⟩
      rw [hσ, character_eq, ← hj.trace_eq]
      rfl
  rw [commutatorDensity, ← (Equiv.ofBijective f hf).tsum_eq, lawLp]
  refine tsum_congr fun j => ?_
  have h1 : (f j).1 1 = d j := by simp [f, charMap]
  have h0 : (d j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hπ.irrep j).pos.ne'
  have hc : ((lawCoeff d g j : ℝ) : ℂ) = (d j : ℂ) ^ (1 - 2 * g : ℤ) := by
    rw [lawCoeff, zpow_sub₀ h0, zpow_one]
    push_cast
    norm_cast
  rw [Equiv.ofBijective_apply, h1, hc]
  rfl

end Published3.Links.CommutatorDensity
