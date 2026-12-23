/-
The characters of a group with finite cyclic abelianisation in each degree of the framed
cohomology.
-/
import Canon.Lemmas.FurtherTheory.SkeinFloer.CyclicDegrees
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# The degrees of the characters of a group with finite cyclic abelianisation

When its reducible representations in `SL₂(ℂ)` are diagonalisable, they are those of the
abelianisation, up to conjugation.  The irreducible ones have orbits of dimension three.  So the
characters of the abelianisation and of the irreducible representations contribute to different
degrees, as for the first homology group and the irreducible characters of a surgery on a knot.

## Main results

* `FurtherTheory.SkeinFloer.exists_conjRep_eq_comp_abelianization`
* `FurtherTheory.SkeinFloer.ncard_degreeCharacters_of_abelianization`
-/

open CharacterVariety FarTopology.SkeinFloer Matrix
open scoped MatrixGroups

namespace FurtherTheory.SkeinFloer

variable {G : Type*} [Group G]

/-- A diagonalisable representation is conjugate to one of the abelianisation. -/
theorem exists_conjRep_eq_comp_abelianization {ρ : G →* SL(2, ℂ)} {P : SL(2, ℂ)}
    (hP : ∀ g, (P * ρ g * P⁻¹).1 0 1 = 0 ∧ (P * ρ g * P⁻¹).1 1 0 = 0) :
    ∃ σ : Abelianization G →* SL(2, ℂ), conjRep P ρ = σ.comp Abelianization.of := by
  have hcomm : ∀ a b, conjRep P ρ a * conjRep P ρ b = conjRep P ρ b * conjRep P ρ a := fun a b => by
    have ha := hP a
    have hb := hP b
    rw [← conjRep_apply_eq] at ha hb
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2, hb.1, hb.2, mul_comm]
  refine ⟨QuotientGroup.lift (commutator G) (conjRep P ρ) ?_, rfl⟩
  refine fun g hg => (Subgroup.commutator_le.2 fun a _ b _ => ?_ :
    commutator G ≤ (conjRep P ρ).ker) hg
  rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, hcomm]

/-- **The characters of a group with finite cyclic abelianisation of order `m`** whose reducible
representations are diagonalisable: all contribute to degree zero, the `(m - 1) / 2` of reducible
representations that are not central to degree `-2`, and those of the irreducible representations,
which are all but `m / 2 + 1`, to degree `-3`. -/
theorem ncard_degreeCharacters_of_abelianization [IsCyclic (Abelianization G)]
    [Finite (Abelianization G)]
    (hd : ∀ τ : G →* SL(2, ℂ), (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ a, ∃ c : ℂ, (τ a).1 *ᵥ v = c • v) →
      ∃ P : SL(2, ℂ), ∀ a, (P * τ a * P⁻¹).1 0 1 = 0 ∧ (P * τ a * P⁻¹).1 1 0 = 0) (i : ℤ) :
    (degreeCharacters G i).ncard =
      if i = 0 then (characterSet G).ncard
      else if i = -2 then (Nat.card (Abelianization G) - 1) / 2
      else if i = -3 then (characterSet G).ncard - (Nat.card (Abelianization G) / 2 + 1)
      else 0 := by
  have hπ : Function.Surjective (Abelianization.of : G →* Abelianization G) :=
    QuotientGroup.mk_surjective
  have hinj : Function.Injective fun χ : Abelianization G → ℂ => χ ∘ Abelianization.of :=
    hπ.injective_comp_right
  have hpull : ∀ σ : Abelianization G →* SL(2, ℂ),
      Module.finrank ℂ (LinearMap.range (commutatorMap (σ.comp Abelianization.of))) =
        Module.finrank ℂ (LinearMap.range (commutatorMap σ)) := fun σ => by
    rw [← finrank_range_commutatorMap_comp _ hπ 1 σ, conjRep_one_eq]
  have hred : ∀ ρ : G →* SL(2, ℂ), (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      ∀ a, ∃ c : ℂ, (ρ a).1 *ᵥ v = c • v) → ∃ σ : Abelianization G →* SL(2, ℂ),
        character ρ = character σ ∘ Abelianization.of ∧
        Module.finrank ℂ (LinearMap.range (commutatorMap ρ)) =
          Module.finrank ℂ (LinearMap.range (commutatorMap σ)) := fun ρ hρ => by
    obtain ⟨P, hP⟩ := hd ρ hρ
    obtain ⟨σ, hσ⟩ := exists_conjRep_eq_comp_abelianization hP
    refine ⟨σ, ?_, ?_⟩
    · rw [← character_conjRep P ρ, hσ]
      rfl
    · rw [← hpull σ, ← hσ, ← finrank_range_commutatorMap_comp (MonoidHom.id G)
        Function.surjective_id P ρ, MonoidHom.comp_id]
  by_cases h0 : i = 0
  · rw [if_pos h0]
    exact congrArg Set.ncard (Set.ext fun χ =>
      ⟨fun ⟨ρ, hρ, _⟩ => ⟨ρ, hρ⟩, fun ⟨ρ, hρ⟩ => ⟨ρ, hρ, Or.inl h0⟩⟩)
  by_cases h3 : i = -3
  · have hfin : (characterSet (Abelianization G)).Finite :=
      Set.finite_of_ncard_pos (by rw [ncard_characterSet_of_isCyclic]; omega)
    have hsub : degreeCharacters (Abelianization G) i ⊆ characterSet (Abelianization G) :=
      fun _ ⟨σ, hσ, _⟩ => ⟨σ, hσ⟩
    have hempty : degreeCharacters (Abelianization G) i = ∅ := by
      rw [← Set.ncard_eq_zero (hfin.subset hsub), ncard_degreeCharacters_of_isCyclic, h3]
      norm_num
    have himg : (fun χ => χ ∘ Abelianization.of) '' characterSet (Abelianization G) ⊆
        characterSet G := by
      rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩
      exact ⟨σ.comp Abelianization.of, rfl⟩
    have hset : degreeCharacters G i = characterSet G \
        (fun χ => χ ∘ Abelianization.of) '' characterSet (Abelianization G) := by
      ext χ
      constructor
      · rintro ⟨ρ, rfl, hρ⟩
        refine ⟨⟨ρ, rfl⟩, fun ⟨_, ⟨σ, rfl⟩, hσ⟩ => ?_⟩
        obtain ⟨σ', -, hf⟩ := hred ρ <| (forall_trace_commutator_eq_two_iff ρ).1 fun a b => by
          refine (congrFun hσ (a * b * a⁻¹ * b⁻¹)).symm.trans ?_
          simp [character]
        exact hempty.le ⟨σ', rfl, hf ▸ hρ⟩
      · rintro ⟨⟨ρ, rfl⟩, hρ⟩
        refine ⟨ρ, rfl, Or.inr ?_⟩
        rw [finrank_range_commutator_irreducible fun h => ?_, h3]
        · rfl
        · obtain ⟨σ, hσ, -⟩ := hred ρ h
          exact hρ ⟨_, ⟨σ, rfl⟩, hσ.symm⟩
    rw [hset, Set.ncard_sdiff himg (hfin.image _), Set.ncard_image_of_injective _ hinj,
      ncard_characterSet_of_isCyclic (Abelianization G), if_neg h0, if_neg (by omega), if_pos h3]
  · have himg : degreeCharacters G i =
        (fun χ => χ ∘ Abelianization.of) '' degreeCharacters (Abelianization G) i := by
      refine Set.Subset.antisymm ?_ (Set.image_subset_iff.2 ?_)
      · rintro _ ⟨ρ, rfl, hρ⟩
        obtain ⟨σ, hσ, hf⟩ := hred ρ <| by
          by_contra h
          rw [finrank_range_commutator_irreducible h] at hρ
          exact hρ.elim h0 h3
        exact ⟨_, ⟨σ, rfl, hf ▸ hρ⟩, hσ.symm⟩
      · rintro _ ⟨σ, rfl, hσ⟩
        exact ⟨σ.comp Abelianization.of, rfl, (hpull σ).symm ▸ hσ⟩
    rw [himg, Set.ncard_image_of_injective _ hinj, ncard_degreeCharacters_of_isCyclic, if_neg h0,
      if_neg h0, if_neg h3]

end FurtherTheory.SkeinFloer
