/-
Highest weight representations of a compact form and the differentials of representations.
-/
import Canon.Lie.CompactForm
import Canon.Lie.CompactForm.Differential
import Canon.Lemmas.FurtherTheory.DifferentialRepresentation
import Canon.Lemmas.Lie.MatrixGroup.CompactForm
import Mathlib.RepresentationTheory.Irreducible

/-!
# Highest weights read on the differential

For a simply connected compact form the notion of a highest weight representation of the group is
the highest weight notion of `g` applied to the differential.

* `FurtherTheory.representation_isIrreducible_iff`: Mathlib's irreducibility, for a representation
  by matrices.
* `FurtherTheory.exists_differential_of_highest`: from a highest weight representation of the
  group, its differential.
* `FurtherTheory.highest_of_differential`: the converse.
-/

open LieModule Module LieAlgebra.IsKilling
open scoped Matrix.Norms.L2Operator

namespace FurtherTheory

/-- A representation by matrices is irreducible exactly when the space is not zero and no other
subspace than `0` and the whole is stable under all the matrices. -/
theorem representation_isIrreducible_iff {G : Type*} [Monoid G] {k : ℕ}
    (π : G →* Matrix (Fin k) (Fin k) ℂ) :
    Representation.IsIrreducible (Matrix.toLinAlgEquiv'.toMonoidHom.comp π) ↔
      0 < k ∧ ∀ W : Submodule ℂ (Fin k → ℂ), (∀ g : G, ∀ w ∈ W, (π g).mulVec w ∈ W) →
        W = ⊥ ∨ W = ⊤ := by
  constructor
  · intro h
    refine ⟨Nat.pos_of_ne_zero fun hk => ?_, fun W hW => ?_⟩
    · subst hk
      obtain ⟨a, b, hab⟩ := h.exists_pair_ne
      exact hab (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
    · rcases h.eq_bot_or_eq_top ⟨W, fun g w hw => hW g w hw⟩ with h0 | h0
      · exact Or.inl (congrArg Subrepresentation.toSubmodule h0)
      · exact Or.inr (congrArg Subrepresentation.toSubmodule h0)
  · rintro ⟨hk, h⟩
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    have : Nontrivial (Subrepresentation (Matrix.toLinAlgEquiv'.toMonoidHom.comp π)) :=
      ⟨⊥, ⊤, fun h0 => bot_ne_top (congrArg Subrepresentation.toSubmodule h0)⟩
    exact ⟨fun W => (h W.toSubmodule fun g w hw => W.apply_mem_toSubmodule g hw).imp
      (fun h0 => Subrepresentation.toSubmodule_injective h0)
      fun h0 => Subrepresentation.toSubmodule_injective h0⟩

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L]
  [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
  [IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {n : Type*} [Fintype n] [DecidableEq n]
  {G : Submonoid (Matrix n n ℂ)} {φ : L →ₗ[ℂ] Matrix n n ℂ} {k : ℕ}
  {π : G →* Matrix (Fin k) (Fin k) ℂ} {μ : Dual ℂ H}

/-- A highest weight representation of a compact form is irreducible and its differential is a
highest weight representation of `g`. -/
theorem exists_differential_of_highest (hG : IsSimplyConnectedCompactForm G φ)
    (hπ : IsHighestWeightRepresentation H b φ π μ) :
    ∃ ρ, IsDifferentialRepresentation G φ π ρ ∧
      Representation.IsIrreducible (Matrix.toLinAlgEquiv'.toMonoidHom.comp π) ∧
      IsHighestWeightModule H b (Matrix.toLin'.toLinearMap ∘ₗ ρ) μ := by
  obtain ⟨ρ, hd, hm⟩ := hπ.exists_highest
  exact ⟨ρ, ⟨fun g hg => Gauge.exists_inv_mem_of_isCompact hG.isUnit hG.isCompact hg,
    fun g hg _ => hG.isCompact.isClosed.closure_subset hg, hπ.map_lie, hπ.injective, hπ.range_eq,
    fun X hX hIX => by rw [eq_zero_of_I_smul_mem_lieAlgebra hG.isCompact hX hIX, smul_zero],
    hπ.continuous, hd⟩,
    (representation_isIrreducible_iff π).2 ⟨hπ.pos, hπ.irreducible⟩, hm⟩

/-- An irreducible representation of a simply connected compact form whose differential is a
highest weight representation of `g` is a highest weight representation of the group. -/
theorem highest_of_differential (hG : IsSimplyConnectedCompactForm G φ)
    {ρ : L →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ} (hρ : IsDifferentialRepresentation G φ π ρ)
    (hirr : Representation.IsIrreducible (Matrix.toLinAlgEquiv'.toMonoidHom.comp π))
    (hm : IsHighestWeightModule H b (Matrix.toLin'.toLinearMap ∘ₗ ρ) μ) :
    IsHighestWeightRepresentation H b φ π μ := by
  have := hG.simplyConnectedSpace
  obtain ⟨hk, hirr⟩ := (representation_isIrreducible_iff π).1 hirr
  exact ⟨hρ.map_lie, hρ.injective, hρ.range_eq,
    Gauge.closure_exp_lieAlgebra_eq hG.isCompact.isClosed hG.exists_inv, hρ.continuous, hk, hirr,
    ρ, hρ.map_exp, hm⟩

end FurtherTheory
