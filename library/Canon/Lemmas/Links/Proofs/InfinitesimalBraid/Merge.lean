/-
Merging the strands of an infinitesimal braid family is cabling.
-/
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.MergeFamily
import Canon.Published.InfinitesimalBraid.Cabling

/-!
# Merging strands and cabling

A family `T` of elements of an algebra, indexed by the pairs of `n` strands and with the
infinitesimal pure braid relations, is the same as a homomorphism of Lie algebras from the
Drinfeld–Kohno Lie algebra on `n` strands to the algebra.  A map `f` from `n` strands to `m` strands
merges the family `T` to one on `m` strands, `Canon.IsInfinitesimalBraidFamily.merge f T`.  The
homomorphism of the merged family is that of `T` after the cabling map
`Published.InfinitesimalBraid.cabling` of `f`.

## Main definitions

* `Published.Links.InfinitesimalBraid.familyEquiv`: homomorphisms as families.

## Main results

* `Published.Links.InfinitesimalBraid.merge_eq`: merging a family is cabling its homomorphism.
* `Published.Links.InfinitesimalBraid.merge_eq_of_addMonoidHom`: the same for the values of any
  additive map at the generators.
-/

open ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra
open Canon.IsInfinitesimalBraidFamily (merge)

namespace Published.Links.InfinitesimalBraid

open Published.InfinitesimalBraid

variable (R : Type*) [CommRing R] {B : Type*} [Ring B] {m n : ℕ}

/-- Merging along a map `f` of strands the values of an additive map at the generators of the
Drinfeld–Kohno Lie algebra gives its values at the images of the generators under the cabling map
of `f`. -/
theorem merge_eq_of_addMonoidHom (φ : DrinfeldKohnoLieAlgebra R n →+ B) (f : Fin n → Fin m) :
    merge f (fun i j => φ (genFamily R i j)) =
      fun a b => φ (cabling R (fun k => some (f k)) (genFamily R a b)) := by
  funext a b
  unfold merge
  split_ifs with h
  · simp [genFamily, h]
  · rw [genFamily_of_ne R h, cabling_gen]
    simp [map_sum]

variable [Algebra R B]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The values of a homomorphism at the generators of the Drinfeld–Kohno Lie algebra satisfy the
infinitesimal pure braid relations. -/
theorem isInfinitesimalBraidFamily (φ : DrinfeldKohnoLieAlgebra R n →ₗ⁅R⁆ B) :
    Canon.IsInfinitesimalBraidFamily fun i j => φ (genFamily R i j) where
  symm i j := by rw [genFamily_comm]
  diag i := by simp [genFamily]
  disjoint h₁ h₂ h₃ h₄ h₅ h₆ := by
    rw [commute_iff_lie_eq, ← LieHom.map_lie, lie_genFamily_of_disjoint R _ _ _ _ h₁ h₂ h₃ h₄ h₅ h₆,
      map_zero]
  fourTerm h₁ h₂ h₃ := by
    rw [commute_iff_lie_eq, ← map_add, ← LieHom.map_lie, lie_genFamily_add R _ _ _ h₁ h₂ h₃,
      map_zero]

/-- The homomorphisms of Lie algebras from the Drinfeld–Kohno Lie algebra on `n` strands to an
algebra are the families with the infinitesimal pure braid relations: a homomorphism corresponds to
the family of its values at the generators. -/
noncomputable def familyEquiv : (DrinfeldKohnoLieAlgebra R n →ₗ⁅R⁆ B) ≃
    {T : Fin n → Fin n → B // Canon.IsInfinitesimalBraidFamily T} :=
  Equiv.ofBijective (fun φ => ⟨fun i j => φ (genFamily R i j), isInfinitesimalBraidFamily R φ⟩) <| by
    refine ⟨fun φ ψ h => lieHom_ext R fun i j hij => ?_, fun ⟨T, hT⟩ => ?_⟩
    · rw [← genFamily_of_ne R hij]
      exact congrFun (congrFun (congrArg Subtype.val h) i) j
    · obtain ⟨φ, hφ⟩ := exists_lieHom R T (fun i j _ => hT.symm i j)
        (fun _ _ _ _ h₁ h₂ h₃ h₄ h₅ h₆ => commute_iff_lie_eq.1 (hT.disjoint h₁ h₂ h₃ h₄ h₅ h₆))
        (fun _ _ _ h₁ h₂ h₃ => commute_iff_lie_eq.1 (hT.fourTerm h₁ h₂ h₃))
      refine ⟨φ, Subtype.ext (funext fun i => funext fun j => ?_)⟩
      obtain rfl | h := eq_or_ne i j
      · simp [genFamily, hT.diag]
      · exact (congrArg φ (genFamily_of_ne R h)).trans (hφ i j h)

/-- The family of a homomorphism consists of its values at the generators. -/
theorem familyEquiv_apply (φ : DrinfeldKohnoLieAlgebra R n →ₗ⁅R⁆ B) (i j : Fin n) (h : i ≠ j) :
    (familyEquiv R φ).1 i j = φ (gen R i j h) :=
  congrArg φ (genFamily_of_ne R h)

/-- For every map `f` from `n` strands to `m` strands, the merged family of a homomorphism from the
Drinfeld–Kohno Lie algebra is the family of the homomorphism after the cabling map of `f`. -/
theorem merge_familyEquiv (φ : DrinfeldKohnoLieAlgebra R n →ₗ⁅R⁆ B) (f : Fin n → Fin m) :
    merge f (familyEquiv R φ).1 =
      (familyEquiv R (φ.comp (cabling R fun k => some (f k)))).1 :=
  merge_eq_of_addMonoidHom R φ.toLinearMap.toAddMonoidHom f

/-- **`Canon.IsInfinitesimalBraidFamily.merge` agrees with
`Published.InfinitesimalBraid.cabling`.**  For every family `T` with the infinitesimal pure braid
relations on `n` strands and every map `f` from `n` strands to `m` strands, the merged family is the
family of the homomorphism of `T` after the cabling map of `f`. -/
theorem merge_eq (T : Fin n → Fin n → B) (hT : Canon.IsInfinitesimalBraidFamily T)
    (f : Fin n → Fin m) :
    merge f T = (familyEquiv R
      (((familyEquiv R).symm ⟨T, hT⟩).comp (cabling R fun k => some (f k)))).1 := by
  rw [← merge_familyEquiv, Equiv.apply_symm_apply]

end Published.Links.InfinitesimalBraid
