import Canon.Lemmas.Algebra.Lie.FreeGraded
import Canon.Lemmas.FurtherTheory.FilteredLieIso
import Canon.Lemmas.KashiwaraVergne.FreeLie
import Canon.Lemmas.KashiwaraVergne.Friedrichs
import Canon.Lemmas.StatementNotions.CompleteHopf.FreeGroup
import Canon.Lemmas.StatementNotions.CompleteHopf.GroupAlgebra

/-!
# The Malcev Lie algebra of a free group

## Main results

* `FurtherTheory.mem_map_toFreeAlgebra_iff`: the homogeneous Lie polynomials are the homogeneous
  primitive elements of the free algebra.
* `FurtherTheory.exists_isFilteredLieIso_freeGroup`: the Malcev Lie algebra of a free group is the
  completed free Lie algebra.
-/

noncomputable section

open Group GroupAlgebraCompletion GradedCompletion StatementNotions
open scoped TensorProduct

namespace FurtherTheory

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k X : Type*} [Field k] [CharZero k]

/-- **Friedrichs' criterion**: the homogeneous Lie polynomials are the homogeneous primitive
elements of the free algebra. -/
theorem mem_map_toFreeAlgebra_iff {d : ℕ} {p : FreeAlgebra k X} :
    p ∈ (FreeLieAlgebra.gradedPart k X d).map (FreeLieAlgebra.toFreeAlgebra k X).toLinearMap ↔
      p ∈ FreeAlgebra.gradedPart k X d ∧ Associator.freeComul k X p = p ⊗ₜ 1 + 1 ⊗ₜ p := by
  have hrange : (FreeLieAlgebra.toFreeAlgebra k X).range =
      LieSubalgebra.lieSpan k (FreeAlgebra k X) (Set.range (FreeAlgebra.ι k)) :=
    KV.range_lift_ι_eq_lieSpan
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨FreeLieAlgebra.toFreeAlgebra_mem_gradedPart hu, KV.freeComul_eq_of_mem_lieSpan ?_⟩
    exact hrange ▸ ⟨u, rfl⟩
  · rintro ⟨hp, h⟩
    have h1 := KV.mem_lieSpan_of_freeComul_eq hp h
    rw [← hrange] at h1
    obtain ⟨u, rfl⟩ := h1
    have hu : u ∈ ⨆ n, FreeLieAlgebra.gradedPart k X n := by
      rw [FreeLieAlgebra.iSup_gradedPart]
      exact Submodule.mem_top
    obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hu
    refine ⟨f d, hf d, sub_eq_zero.1 ?_⟩
    have h2 := FreeLieAlgebra.toFreeAlgebra_mem_gradedPart (hf d)
    refine Submodule.disjoint_def.1 (FreeAlgebra.iSupIndep_gradedPart (K := k) (X := X) d) _
      (sub_mem h2 hp) ?_
    rw [← neg_mem_iff, neg_sub, ← Finsupp.add_sum_erase' f d (fun _ x => x) fun _ => rfl]
    change FreeLieAlgebra.toFreeAlgebra k X (f d + (f.erase d).sum fun _ x => x) -
      FreeLieAlgebra.toFreeAlgebra k X (f d) ∈ _
    rw [map_add, add_sub_cancel_left, Finsupp.sum, map_sum]
    refine sum_mem fun n hn => ?_
    rw [Finsupp.support_erase, Finset.mem_erase] at hn
    rw [Finsupp.erase_ne hn.1]
    exact Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem hn.1
      (FreeLieAlgebra.toFreeAlgebra_mem_gradedPart (hf n)))

/-- **The Malcev Lie algebra of a free group.**  In characteristic zero the completed group
algebra of the free group on `X` is the algebra of series in non-commuting variables `X_x`, by
`x ↦ exp X_x`, and this gives an isomorphism of filtered Lie algebras from the Malcev Lie algebra
onto the completed free Lie algebra. -/
theorem exists_isFilteredLieIso_freeGroup :
    ∃ φ : GroupAlgebraCompletion k (FreeGroup X) ≃ₐ[k]
        GradedCompletion (FreeAlgebra.gradedPart k X),
      (∀ x, φ (of k _ (MonoidAlgebra.single (.of x) 1)) = exp (FreeGroup.magnusVar k X x)) ∧
      ∃ e : malcevLie k (FreeGroup X) ≃ₗ[k] GradedCompletion.space (FreeLieAlgebra.gradedPart k X),
        IsFilteredLieIso (fun m => (filtration k (FreeGroup X) m).comap
          (SMulMemClass.subtype (malcevLie k (FreeGroup X)))) (FreeLieAlgebra.gradedPart k X) e ∧
        ∀ z d, component _ d (φ z.1) = FreeLieAlgebra.toFreeAlgebra k X ((e z).1 d) := by
  obtain ⟨H, -⟩ := exists_completeHopfAlgebra_groupAlgebra k (FreeGroup X)
  obtain ⟨H', φ, ⟨hφ, hfil, -, -, ψ, hψ, -, hl, hr, hΔ⟩, hx⟩ := exists_isIso_freeGroup H
  refine ⟨AlgEquiv.ofBijective φ hφ, hx, exists_isFilteredLieIso
    FreeLieAlgebra.toFreeAlgebra_injective
    (fun d a ha => FreeLieAlgebra.toFreeAlgebra_mem_gradedPart ha) hφ (fun z m => ?_) fun z => ?_⟩
  · rw [← hfil]
    exact ⟨fun ⟨y, hy, hyz⟩ => hφ.1 hyz ▸ hy, fun h => ⟨z, h, rfl⟩⟩
  · have h1 : z ∈ malcevLie k (FreeGroup X) ↔
        ψ (comul k _ z) = ψ (includeLeft k _ z + includeRight k _ z) := hψ.1.eq_iff.symm
    rw [h1, map_add, ← AlgHom.comp_apply, hΔ, ← AlgHom.comp_apply, hl, ← AlgHom.comp_apply, hr]
    have h2 : ∀ {a b : GradedCompletion (tensorFiltration (FreeAlgebra.gradedPart k X)
        (FreeAlgebra.gradedPart k X))}, a = b ↔ ∀ d, component _ d a = component _ d b :=
      fun {a b} => ⟨fun h d => h ▸ rfl, GradedCompletion.ext⟩
    rw [h2]
    refine forall_congr' fun d => ?_
    rw [mem_map_toFreeAlgebra_iff, map_add, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply,
      component_map, component_gradedLeft, component_gradedRight]
    exact (and_iff_right (component_mem d (φ z))).symm

end FurtherTheory
