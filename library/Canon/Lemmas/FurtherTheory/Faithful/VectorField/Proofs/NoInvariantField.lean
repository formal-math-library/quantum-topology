/-
The moduli space of coprime rank and degree has no invariant holomorphic vector fields.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Relator.Moduli
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.HeisenbergExistence
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.PeriodicField
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Proofs.Heisenberg
import Canon.Lemmas.QuantumRep.SUnCoprime

/-!
# Invariant holomorphic vector fields for coprime rank and degree

The holomorphic vector fields on the moduli space that are invariant under the twists vanish to
every order along the torus of a Heisenberg representation, for all complex structures of the
surface at once: the leading terms are zero at the representation, hence on the torus.  So these
vector fields are zero.

## Main result

* `FurtherTheory.Faithful.hasNoInvariantField_of_coprime`
-/

open FlatConnection LowDimensionalTopology.TwistedHodge QuantumRep.SUn Set
open scoped Manifold MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

/-- **For coprime rank and degree the only holomorphic vector field on the moduli space that is
invariant under the twists is zero.** -/
theorem hasNoInvariantField_of_coprime (hd : d.val.Coprime n) (Q : QuantumModuli g n d)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) :
    HasNoInvariantField Q hh := by
  let := Q.charted
  have := Q.isManifold
  have hg := Q.two_le_genus
  have : NeZero n := ⟨Q.rank_pos.ne'⟩
  have hirr : irreducibleModuli g n d = univ := irreducibleModuli_eq_univ hd
  have := connectedSpace_irreducibleModuli hg Q.rank_pos hirr
  have hC := (hasHolomorphicFamilies_charted Q.toPrequantumModuli).hasHolomorphicCoordinates
  have hd' : IsUnit d := by
    rw [← ZMod.natCast_zmod_val d]
    exact (ZMod.isUnit_iff_coprime d.val n).2 hd
  obtain ⟨ρ, hρ⟩ := exists_isHeisenberg hirr (⟨0, by lia⟩ : Fin g)
  have T := fun (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h) =>
    (exists_inducedTorus (isProperCocompact_markingHom hg hh) hirr hρ.isMonomial).some
  have key : ∀ l h hh X, IsHolomorphicField (𝓡 (moduliDim g n)) (Q.complexStructure h hh) X →
      (∀ χ m, dSelf (𝓡 (moduliDim g n)) (twistModuli χ) m (X m) = X (twistModuli χ m)) →
      ∀ a, HasZeroOfOrder (𝓡 (moduliDim g n)) (Q.complexStructure h hh) X l
        ((T h hh).rep a).toModuli := fun l => by
    induction l with
    | zero => exact fun h hh X _ _ a => hasZeroOfOrder_zero (hC.hasHolomorphicFunctionsAt hh _) X
    | succ l ih =>
      intro h hh X hX hTX
      have hpc := isProperCocompact_markingHom hg hh
      refine ((T h hh).periodicFamily Q hh (markingHom_of hg hh) hpc).hasZeroOfOrder_succ hX
        (fun s => hTX s.character) (ih h hh X hX hTX) (a₀ := 0) (fun v => ?_)
        (hρ.dense_forall_eq_zero hd' (T h hh) hh (markingHom_of hg hh) hpc l)
      have h0 := hρ.leadingTerm_eq_zero hd
        (fun h hh => ⟨_, isProperCocompact_markingHom hg hh, T h hh, ih h hh⟩) hh hX hTX v
      rwa [← (T h hh).rep_zero] at h0
  exact fun X hX hTX => funext fun m => eq_zero_of_hasZeroOfOrder hX
    (hC.hasHolomorphicFunctionsAt hh) (fun l => key l h hh X hX hTX 0) m

end FurtherTheory.Faithful
