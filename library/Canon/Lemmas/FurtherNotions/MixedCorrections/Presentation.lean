/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.MixedCorrections.Unit
import Canon.Lemmas.FurtherNotions.UnipotentFiltration
import Canon.Lemmas.StatementNotions.OblomkovRozansky.KoszulPresentation

/-!
# The Koszul matrix of the unit on three strands has no separate corrections

Let `X` be an object that has the Koszul matrix of the unit on three strands.  Some correction of
`X` mixes the two copies of the Borel group, whatever the action of the group on the generators.

## Main results

* `FurtherNotions.MixedCorrections.exists_mixed_correction`: a correction with forms in roots of both
  copies.
-/

noncomputable section

open MatrixFactorization FurtherTheory OblomkovRozansky FurtherTheory.EquivariantSplitting

namespace FurtherNotions.MixedCorrections

variable {X : MixedFactorization (reducedSpace 3) fun z => -reducedPotential 3 z}
  {b : Root 3 1 → (reducedSpace 3).Point → ℂ}

/-- The unit on three strands has a correction that mixes the copies, if the group acts on the
generators through the tori. -/
theorem exists_mixed_of_weightAction {χ : Root 3 1 → StrongGroup Unit 3 2 → ℂˣ}
    (P : KoszulPresentation row b (weightAction χ) X) :
    X.diff {leftRoot, firstRoot} ≠ 0 ∨ X.diff {leftRoot, secondRoot} ≠ 0 := by
  obtain ⟨e, -, hr, hs, hd, -⟩ := P.exists_basis Finset.univ
  have h : IsUnitBasis X e b (fun s => ∏ k, (χ k s)⁻¹) χ (Finset.univ : Finset (Root 3 1)).card :=
    ⟨fun h A => by simpa using hr h A, hs, fun z A A' => by
      have := hd z A A'
      simp only [Finset.mem_univ] at this
      exact this⟩
  exact h.exists_mixed

/-- The weights of the generators. -/
def rowWeight (k : Root 3 1) (s : StrongGroup Unit 3 2) : ℂˣ :=
  s.2.2.2 * (s.2.1 0 k.col)⁻¹ * s.2.1 1 k.row

/-- The tori act on the generators by their weights. -/
theorem action_strongIncl {ρ : EquivGroup Unit 3 2 → (Root 3 1 → ℂ) →ₗ[ℂ] (Root 3 1 → ℂ)}
    (P : KoszulPresentation row b ρ X) (s : StrongGroup Unit 3 2) :
    ρ (strongIncl Unit 3 2 s) = weightAction rowWeight (strongIncl Unit 3 2 s) := by
  have hD : ∀ z, X.diff ∅ z (P.gens 1) = P.gens (ExteriorAlgebra.ι ℂ fun k => row k z) :=
    fun z => by rw [P.diff_gens, mul_one, CliffordAlgebra.contractLeft_one, add_zero]
  refine LinearMap.pi_ext' fun k => LinearMap.ext_ring ?_
  have h1 := X.homogeneous.equivariant s ∅ (pt (lowerUnit k) 0) (P.gens 1)
  rw [P.rep_gens, map_one, hD, hD, P.rep_gens, ExteriorAlgebra.map_apply_ι, ← map_smul, ← map_smul]
    at h1
  have h2 := (ExteriorAlgebra.ι_inj ℂ _ _).1 (P.gens.injective h1)
  have h3 : (fun j => row j (pt (lowerUnit k) 0)) = Pi.single k 1 := funext fun j => by
    rw [row_lowerUnit, Pi.single_apply]
  rw [h3] at h2
  funext j
  have h4 := congrFun h2 j
  rw [row_smul, row_lowerUnit, monomialWeight_empty, MonoidHom.one_apply, Units.val_one, one_mul,
    zpow_one, Pi.smul_apply, smul_eq_mul] at h4
  show ρ (strongIncl Unit 3 2 s) (Pi.single k 1) j =
    (((rowWeight j (strongProj Unit 3 2 (strongIncl Unit 3 2 s)))⁻¹ : ℂˣ) : ℂ) *
      (Pi.single k 1 : Root 3 1 → ℂ) j
  rw [strongProj_strongIncl, Pi.single_apply, ← mul_right_inj' s.2.2.2.ne_zero, ← h4, ← mul_assoc]
  congr 1
  simp only [rowWeight, mul_inv_rev, inv_inv, Units.val_mul, Units.val_inv_eq_inv_val]
  have := s.2.2.2.ne_zero
  field_simp

/-- The two projections to the tori agree. -/
theorem torusProj_eq (h : EquivGroup Unit 3 2) :
    torusProj h = strongIncl Unit 3 2 (strongProj Unit 3 2 h) :=
  congrArg (strongIncl Unit 3 2)
    (Prod.ext rfl (Prod.ext (funext fun _ => funext fun _ => Units.ext rfl) rfl))

/-- **The unit on three strands has a correction that mixes the copies.**  Its Koszul matrix has the
entries of `g` below the diagonal as first column, and the group acts on the generators in any
way. -/
theorem exists_mixed_correction
    {ρ : EquivGroup Unit 3 2 → (Root 3 1 → ℂ) →ₗ[ℂ] (Root 3 1 → ℂ)}
    (P : KoszulPresentation (fun k (z : ReducedPoint 3) => z.g.val k.col k.row) b ρ X) :
    ∃ T, (∃ r ∈ T, ∃ s ∈ T, r.copy ≠ s.copy) ∧ X.diff T ≠ 0 := by
  have : Module.Finite ℂ X.carrier :=
    .of_basis ((Pi.basisFun ℂ (Root 3 1)).ExteriorAlgebra.map P.gens)
  obtain ⟨N, Φ, h⟩ := exists_isUnipotentFiltration X
  have hdiff : ∀ T : Finset (Root 3 2), (∀ a, T ≠ {a}) → (torusForm h).diff T = X.diff T :=
    fun T hT => by
      show X.diff T + actionField (reducedSpace 3) X.rational T = X.diff T
      rw [add_eq_left]
      refine funext fun z => LinearMap.ext fun w => ?_
      rw [actionField_apply]
      exact Finset.sum_eq_zero fun a _ => if_neg (hT a)
  have hd := hdiff ∅ fun a => (Finset.singleton_ne_empty a).symm
  have h' := exists_mixed_of_weightAction (X := torusForm h) (χ := rowWeight)
    (.ofDiff P.gens
      (fun g v => by
        show X.rep (torusProj g) (P.gens v) = _
        rw [torusProj_eq, P.rep_gens, action_strongIncl P, weightAction, strongProj_strongIncl]
        rfl)
      P.sign_gens (hd ▸ P.diff_gens))
  rw [hdiff {leftRoot, firstRoot} (by decide), hdiff {leftRoot, secondRoot} (by decide)] at h'
  rcases h' with h' | h'
  · exact ⟨_, ⟨leftRoot, by simp, firstRoot, by simp, by decide⟩, h'⟩
  · exact ⟨_, ⟨leftRoot, by simp, secondRoot, by simp, by decide⟩, h'⟩

end FurtherNotions.MixedCorrections
