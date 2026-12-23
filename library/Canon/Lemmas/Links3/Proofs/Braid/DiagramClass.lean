/-
The map from horizontal chord diagrams to the graded group algebra of the pure braid group.
-/
import Canon.Lemmas.Braid.DiagramClass
import Canon.Lemmas.Links3.Proofs.Braid.MagnusExpansion
import Canon.Lemmas.Links3.Proofs.Braid.VassilievMaps
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.Realisation

/-!
# Chord diagrams in the graded group algebra of the pure braid group

Let `I` be the augmentation ideal of the group algebra of the pure braid group.  The official
`Braid.diagramClass R m n` sends the diagrams with `n` chords to `I ^ n / I ^ (n + 1)`, while
`Canon.chordHom R m` is one algebra map from all diagrams to the completed graded group algebra.
In degree `n` the two agree, along the isomorphism of the two presentations of the braid group.

## Main results

* `Published3.Links.isBand_pureEquiv_A`: the full twist of two strands is a band element.
* `Published3.Links.gradedPiece`: `I ^ n / I ^ (n + 1)` as the part of degree `n` of the graded
  group algebra.
* `Published3.Links.chordHom_horizontalEquiv`: the two maps agree.
-/

open Braid ChordDiagram MonoidAlgebra

noncomputable section

namespace Published3.Links

variable {m : ℕ}

/-- The full twist `A i j` of two strands is a band element for these strands. -/
theorem isBand_pureEquiv_A {i j : Fin m} (h : i ≠ j) :
    Canon.IsBand i j (pureEquiv m ⟨PureBraidGroup.A i j, PureBraidGroup.A_mem i j⟩) := by
  wlog hij : i < j generalizing i j
  · have h' := (this h.symm (lt_of_le_of_ne (not_lt.1 hij) h.symm)).symm
    convert h' using 3
    exact PureBraidGroup.A_symm i j
  clear h
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  rw [Fin.mk_lt_mk] at hij
  induction j, hij using Nat.le_induction with
  | base =>
    refine ⟨1, ⟨i, by omega⟩, Subtype.ext ?_, by rw [map_one]; rfl⟩
    rw [coe_pureEquiv, Canon.bandElement]
    simp only [Nat.succ_eq_add_one]
    rw [PureBraidGroup.A_adjacent ⟨i, by omega⟩, map_pow, Bridge.Braid.groupEquiv_σ]
    group
  | succ j hij ih =>
    obtain ⟨u, k, hu, hp⟩ := ih (by omega)
    refine ⟨Canon.BraidGroup.σ ⟨j, by omega⟩ * u, k, Subtype.ext ?_, ?_⟩
    · have hu' := congrArg Subtype.val hu
      rw [coe_pureEquiv] at hu' ⊢
      simp only
      rw [PureBraidGroup.A_succ_right (s := ⟨i, hi⟩) (t := ⟨j, by omega⟩)
        (Fin.mk_lt_mk.2 hij) hj, map_mul, map_mul, map_inv, Bridge.Braid.groupEquiv_σ, hu']
      simp only [Canon.bandElement]
      group
    · rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← Sym2.map_mk, hp, Sym2.map_mk,
        Canon.BraidGroup.toPerm_σ]
      refine congrArg₂ (fun a b => s(a, b)) (Equiv.swap_apply_of_ne_of_ne ?_ ?_)
        (Equiv.swap_apply_left _ _) <;>
        simp only [ne_eq, Canon.BraidGroup.left, Canon.BraidGroup.right, Fin.mk.injEq] <;> omega

variable (R : Type*) [CommRing R]

/-- The isomorphism of the pure braid groups, on the group algebras. -/
def pureAlgebraHom (m : ℕ) :
    MonoidAlgebra R ↥(PureBraidGroup m) →ₐ[R] MonoidAlgebra R ↥(Canon.BraidGroup.pureBraidGroup m) :=
  mapDomainAlgHom R R (pureEquiv m).toMonoidHom

variable {R}

/-- The isomorphism of the group algebras of the pure braid groups has the inverse that comes from
the inverse isomorphism of the groups. -/
theorem mapDomain_symm_pureAlgebraHom (x : MonoidAlgebra R ↥(PureBraidGroup m)) :
    mapDomainAlgHom R R (pureEquiv m).symm.toMonoidHom (pureAlgebraHom R m x) = x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single g r => simp [pureAlgebraHom]

/-- The isomorphism of the group algebras of the pure braid groups respects the powers of the
augmentation ideal. -/
theorem pureAlgebraHom_mem_iff {n : ℕ} {x : MonoidAlgebra R ↥(PureBraidGroup m)} :
    pureAlgebraHom R m x ∈ Canon.augmentationPower R _ n ↔ x ∈ GroupAlgebra.augPow R _ n := by
  rw [← augmentationPower_eq]
  refine ⟨fun h => ?_, Canon.mapDomain_mem_augmentationPower _⟩
  have h' := Canon.mapDomain_mem_augmentationPower (pureEquiv m).symm.toMonoidHom h
  rwa [mapDomain_symm_pureAlgebraHom] at h'

/-- An element of the power `n` of the augmentation ideal goes to the power `n`. -/
theorem pureAlgebraHom_mem {n : ℕ}
    (x : ↥((augmentationIdealB R ↥(PureBraidGroup m) ^ n).restrictScalars R)) :
    pureAlgebraHom R m x ∈ Canon.augmentationPower R _ n :=
  pureAlgebraHom_mem_iff.2 (mem_augPow_of_mem_pow x)

variable (R) in
/-- The quotient `I ^ n / I ^ (n + 1)` for the augmentation ideal `I` of the pure braid group, as
the part of degree `n` of the graded group algebra. -/
def gradedPiece (m n : ℕ) :
    ↥((augmentationIdealB R ↥(PureBraidGroup m) ^ n).restrictScalars R) ⧸
        ((augmentationIdealB R ↥(PureBraidGroup m) ^ (n + 1)).restrictScalars R).submoduleOf
          ((augmentationIdealB R ↥(PureBraidGroup m) ^ n).restrictScalars R) →ₗ[R]
      Canon.GradedQuotient R ↥(Canon.BraidGroup.pureBraidGroup m) :=
  Submodule.liftQ _
    { toFun := fun x => Canon.gradedClass n ⟨pureAlgebraHom R m x, pureAlgebraHom_mem x⟩
      map_add' := fun x y => by
        rw [← Canon.gradedClass_add]
        exact congrArg _ (Subtype.ext (map_add _ _ _))
      map_smul' := fun r x => by
        rw [RingHom.id_apply, ← Canon.gradedClass_smul]
        exact congrArg _ (Subtype.ext (map_smul _ _ _)) }
    fun x hx => by
      refine (Canon.gradedClass_eq_iff.2 ?_).trans (Canon.gradedClass_zero n)
      rw [Submodule.coe_zero, sub_zero]
      exact pureAlgebraHom_mem (n := n + 1) ⟨x.1, hx⟩

/-- The class of an element of `I ^ n`, in the graded group algebra. -/
theorem gradedPiece_mk {n : ℕ}
    (x : ↥((augmentationIdealB R ↥(PureBraidGroup m) ^ n).restrictScalars R)) :
    gradedPiece R m n (Submodule.Quotient.mk x) =
      Canon.gradedClass n ⟨pureAlgebraHom R m x, pureAlgebraHom_mem x⟩ :=
  rfl

/-- The part of degree `n` of the graded group algebra is a copy of `I ^ n / I ^ (n + 1)`. -/
theorem gradedPiece_injective (n : ℕ) : Function.Injective (gradedPiece R m n) := by
  intro a b h
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [gradedPiece_mk, gradedPiece_mk, Canon.gradedClass_eq_iff] at h
  rw [Submodule.Quotient.eq]
  change (x - y : MonoidAlgebra R ↥(PureBraidGroup m)) ∈
    (augmentationIdealB R ↥(PureBraidGroup m) ^ (n + 1)).restrictScalars R
  rw [augmentationIdeal_pow_restrictScalars, ← pureAlgebraHom_mem_iff, map_sub]
  exact h

/-- The diagram of a word of chords is realised by the product of the elements `A i j - 1`. -/
theorem realizes_ofWord (w : List (Chord m)) :
    Canon.Realizes w.length (horizontalEquiv R m (HorizontalAlgebra.ofWord R w))
      (pureAlgebraHom R m (wordResolution R w)) := by
  induction w with
  | nil =>
    have h := Canon.Realizes.scalar (m := m) (1 : R)
    rw [map_one, map_one] at h
    rwa [wordResolution_nil, HorizontalAlgebra.ofWord_nil, map_one, map_one]
  | cons c w ih =>
    obtain ⟨i, j, h, rfl⟩ := Chord.exists_eq_mk c
    have h' := (Canon.Realizes.chord (R := R) (isBand_pureEquiv_A h)).mul ih
    rw [Nat.add_comm] at h'
    rw [List.length_cons, HorizontalAlgebra.ofWord_cons, map_mul, wordResolution_cons, map_mul]
    convert h' using 2
    · exact horizontalEquiv_chord i j h
    · exact Canon.mapDomain_groupDelta (R := R) (pureEquiv m).toMonoidHom _

/-- **The two maps from chord diagrams to the graded group algebra agree.**  On the diagrams with
`n` chords the algebra map `Canon.chordHom` is the official map `Braid.diagramClass`. -/
theorem chordHom_horizontalEquiv (n : ℕ) (D : ↥(HorizontalAlgebra.gradedPart R m n)) :
    Canon.chordHom R m (horizontalEquiv R m D) = gradedPiece R m n (diagramClass R m n D) := by
  obtain ⟨f, rfl⟩ := wordDiagram_surjective R m n D
  have h : (Canon.chordHom R m).toLinearMap ∘ₗ (horizontalEquiv R m).toAlgHom.toLinearMap ∘ₗ
      (HorizontalAlgebra.gradedPart R m n).subtype ∘ₗ wordDiagram R m n =
        gradedPiece R m n ∘ₗ diagramClass R m n ∘ₗ wordDiagram R m n := by
    refine Finsupp.lhom_ext fun w r => ?_
    obtain ⟨w, rfl⟩ := w
    simp only [LinearMap.comp_apply]
    rw [wordDiagram, Finsupp.linearCombination_single]
    simp only [map_smul]
    rw [diagramClass_ofWord w rfl, gradedPiece_mk]
    exact congrArg (r • ·) (realizes_ofWord w).2
  exact LinearMap.congr_fun h f

end Published3.Links
