/-
The twists by characters as homeomorphisms of the irreducible locus.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.Twist
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.InvariantField

/-!
# The twists as homeomorphisms

The twist by a character of the surface group is a homeomorphism of the irreducible locus, with
inverse the twist by the inverse character, and holomorphic in both directions.

## Main definition

* `FurtherTheory.Faithful.twistHomeomorph`
-/

open QuantumRep.SUn FlatConnection
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d) (χ : Fin g × Fin 2 → ZMod n)

/-- The twist by the character `χ`. -/
def twistHomeomorph : irreducibleModuli g n d ≃ₜ irreducibleModuli g n d :=
  have hc : ∀ χ : Fin g × Fin 2 → ZMod n,
      Continuous (twistModuli χ : irreducibleModuli g n d → irreducibleModuli g n d) := fun χ =>
    letI := Q.charted
    haveI := Q.isManifold
    (IsModuliAtlas.contMDiff_twistModuli χ Q.smooth_iff
      (two_pos.trans_le Q.two_le_genus)).continuous
  haveI : NeZero n := ⟨Q.rank_pos.ne'⟩
  { toFun := twistModuli χ
    invFun := twistModuli (-χ)
    left_inv := fun m => by rw [twistModuli_add, neg_add_cancel, twistModuli_zero]
    right_inv := fun m => by rw [twistModuli_add, add_neg_cancel, twistModuli_zero]
    continuous_toFun := hc χ
    continuous_invFun := hc (-χ) }

@[simp]
theorem coe_twistHomeomorph : ⇑(twistHomeomorph Q χ) = twistModuli χ :=
  rfl

/-- The twist is holomorphic in both directions. -/
theorem isHolomorphicSelfMap_twistHomeomorph {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) :
    letI := Q.charted
    IsHolomorphicSelfMap (𝓡 (moduliDim g n)) (Q.complexStructure h hh) (twistHomeomorph Q χ) ∧
      IsHolomorphicSelfMap (𝓡 (moduliDim g n)) (Q.complexStructure h hh)
        (twistHomeomorph Q χ).symm :=
  ⟨isHolomorphicSelfMap_twistModuli Q hh χ, isHolomorphicSelfMap_twistModuli Q hh (-χ)⟩

end FurtherTheory.Faithful

end
