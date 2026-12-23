import Canon.Lemmas.SU2Rep.Invariant
import Canon.Lemmas.SU2Rep.RepSpaceTopology
import Canon.Other.Proofs.Lemmas.CharacterVariety.SUTwo.Quotient
import Canon.SU2Rep.SymplecticVolume
import Canon.SU2Rep.TraceCharts

/-!
# Classes of irreducible representations in `SU(2)`

Some proofs form the space of classes of irreducible representations of a group in `SU(2)` by
itself.  Officially it is the irreducible locus in the space of all classes.  The two spaces are
homeomorphic, and the trace functions on them agree.

## Main results

* `Published3.Links.SUTwoClasses.toIrreducibleLocus`: the homeomorphism.
* `Published3.Links.SUTwoClasses.traceAt_eq_trace`: the trace functions agree.
* `Published3.Links.SUTwoClasses.isStandardSurfaceGenerators_iff`: the standard generators of a
  surface group agree.
-/

open Canon.CharacterVariety Matrix Topology

noncomputable section

namespace Published3.Links.SUTwoClasses

variable {π : Type*} [Group π]

/-- A representation in `SU(2)` leaves no line invariant exactly when it is irreducible in the
official sense. -/
theorem isIrreducible_iff (ρ : π →* specialUnitaryGroup (Fin 2) ℂ) :
    IsIrreducible (suTwoToSLTwo.comp ρ) ↔ SU2Rep.IsIrreducible ρ :=
  (isIrreducible_iff_exists_not_commute ρ).trans
    (SU2Rep.forall_invariant_iff_exists_not_commute ρ).symm

/-- The class of an irreducible representation as a class in the official space of all classes. -/
def toRepSpace : SUTwoCharacterSpace π → SU2Rep.RepSpace π :=
  Quotient.map (fun ρ : IrreducibleSUTwoRep π => ρ.1) fun _ _ ⟨k, h⟩ =>
    ⟨k, MonoidHom.ext fun x => (h x).symm⟩

/-- The class of a representation goes to its class. -/
@[simp]
theorem toRepSpace_mk (ρ : IrreducibleSUTwoRep π) :
    toRepSpace (SUTwoCharacterSpace.mk ρ) = SU2Rep.RepSpace.mk ρ.1 :=
  rfl

/-- Classes of irreducible representations that are equal as classes of representations are
equal. -/
theorem toRepSpace_injective : Function.Injective (toRepSpace (π := π)) := by
  rintro ⟨ρ⟩ ⟨σ⟩ h
  obtain ⟨k, hk⟩ := Quotient.exact h
  exact Quotient.sound ⟨k, fun x => (DFunLike.congr_fun hk x).symm⟩

/-- The classes of irreducible representations form the official irreducible locus. -/
theorem range_toRepSpace : Set.range (toRepSpace (π := π)) = SU2Rep.irreducibleLocus π := by
  ext c
  constructor
  · rintro ⟨⟨ρ⟩, rfl⟩
    exact ⟨ρ.1, rfl, (isIrreducible_iff ρ.1).1 ρ.2⟩
  · rintro ⟨ρ, rfl, h⟩
    exact ⟨SUTwoCharacterSpace.mk ⟨ρ, (isIrreducible_iff ρ).2 h⟩, rfl⟩

attribute [local instance] SU2Rep.homTopology

/-- The irreducible representations form an open subspace of the space of representations. -/
theorem isOpenEmbedding_val :
    IsOpenEmbedding (fun ρ : IrreducibleSUTwoRep π => ρ.1) where
  eq_induced := by
    rw [SU2Rep.isInducing_homTopology.eq_induced, induced_compose]
    rfl
  injective := Subtype.val_injective
  isOpen_range := by
    have h : Set.range (fun ρ : IrreducibleSUTwoRep π => ρ.1) =
        ⋃ (x : π) (y : π), {ρ | ρ x * ρ y ≠ ρ y * ρ x} := by
      refine Subtype.range_val.trans (Set.ext fun ρ => ?_)
      simp only [Set.mem_iUnion]
      exact isIrreducible_iff_exists_not_commute ρ
    rw [h]
    exact isOpen_iUnion fun x => isOpen_iUnion fun y => isOpen_ne_fun
      ((SU2Rep.continuous_hom_apply x).mul (SU2Rep.continuous_hom_apply y))
      ((SU2Rep.continuous_hom_apply y).mul (SU2Rep.continuous_hom_apply x))

/-- The space of classes of irreducible representations is an open subspace of the official space
of all classes. -/
theorem isOpenEmbedding_toRepSpace : IsOpenEmbedding (toRepSpace (π := π)) := by
  refine .of_continuous_injective_isOpenMap ?_ toRepSpace_injective fun s hs => ?_
  · exact continuous_coinduced_dom.2
      (SU2Rep.continuous_repSpaceMk.comp isOpenEmbedding_val.continuous)
  · have hm : Function.Surjective (SUTwoCharacterSpace.mk (π := π)) := Quotient.mk_surjective
    have h := SU2Rep.isOpenMap_repSpaceMk _
      (isOpenEmbedding_val.isOpenMap _ (hs.preimage continuous_mk))
    rw [← Set.image_comp] at h
    rw [← Set.image_preimage_eq s hm, ← Set.image_comp]
    exact h

/-- **The spaces of classes.**  The space of classes of irreducible representations used in the
proofs is homeomorphic to the official irreducible locus, by the map that sends the class of a
representation to its class. -/
def toIrreducibleLocus : SUTwoCharacterSpace π ≃ₜ SU2Rep.irreducibleLocus π :=
  isOpenEmbedding_toRepSpace.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr range_toRepSpace)

/-- The homeomorphism sends the class of a representation to its class. -/
@[simp]
theorem coe_toIrreducibleLocus (c : SUTwoCharacterSpace π) :
    (toIrreducibleLocus c : SU2Rep.RepSpace π) = toRepSpace c :=
  rfl

/-- **Trace functions.**  The trace function of an element on the classes of irreducible
representations is the official trace function there. -/
theorem traceAt_eq_trace (x : π) (c : SUTwoCharacterSpace π) :
    c.traceAt x = SU2Rep.RepSpace.trace x (toIrreducibleLocus c) := by
  obtain ⟨ρ, rfl⟩ := Quotient.exists_rep c
  rfl

/-- The letters of a surface relation in pairs and in two rows. -/
def letterEquiv (g : ℕ) : Fin g × Fin 2 ≃ Fin g ⊕ Fin g where
  toFun p := ![Sum.inl p.1, Sum.inr p.1] p.2
  invFun := Sum.elim (·, 0) (·, 1)
  left_inv := by rintro ⟨i, j⟩; fin_cases j <;> rfl
  right_inv := by rintro (i | i) <;> rfl

/-- **Standard generators.**  Two families of elements of a group are standard generators of a
surface group in the sense of the proofs exactly when they are in the official sense. -/
theorem isStandardSurfaceGenerators_iff {g : ℕ} (a b : Fin g → π) :
    IsStandardSurfaceGenerators a b ↔ SU2Rep.IsStandardGenerators a b := by
  set E := FreeGroup.freeGroupCongr (letterEquiv g)
  have hlift : (FreeGroup.lift fun p : Fin g × Fin 2 => ![a p.1, b p.1] p.2) =
      (FreeGroup.lift (Sum.elim a b)).comp E.toMonoidHom := by
    refine FreeGroup.ext_hom _ _ fun ⟨i, j⟩ => ?_
    fin_cases j <;> simp [E, letterEquiv]
  have hword : E (Canon.SurfaceWord.orientableWord g) =
      SU2Rep.commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j : Fin g ⊕ Fin g))
        (fun j => FreeGroup.of (Sum.inr j)) g := by
    rw [SU2Rep.commutatorProd, List.take_of_length_le (by simp), Canon.SurfaceWord.orientableWord,
      map_list_prod, List.map_ofFn]
    rfl
  have hclosure : Subgroup.normalClosure {Canon.SurfaceWord.orientableWord g} =
      (Subgroup.normalClosure {SU2Rep.commutatorProd
        (fun j : Fin g => FreeGroup.of (Sum.inl j : Fin g ⊕ Fin g))
        (fun j => FreeGroup.of (Sum.inr j)) g}).comap (E : _ →* FreeGroup (Fin g ⊕ Fin g)) := by
    rw [← Subgroup.comap_normalClosure, ← hword]
    exact congrArg _ (E.injective.preimage_image {_} ▸ by rw [Set.image_singleton])
  refine Iff.trans ⟨fun h => And.intro h.surjective h.ker_eq, fun h => ⟨h.1, h.2⟩⟩ ?_
  rw [hlift, hclosure, ← MonoidHom.comap_ker]
  exact and_congr (E.surjective.of_comp_iff _)
    (Subgroup.comap_injective (f := E.toMonoidHom) E.surjective).eq_iff

end Published3.Links.SUTwoClasses
