import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.BraidExtension
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.ClosedBraid
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.OpenExtension
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.OpenStratum
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.DiagramSheaf

/-!
# Restrictions of the sheaf of a closed braid to the complements of the cells

Extend the constant `ℓ`-adic sheaf on the quotient stack of the closure of a braid word by the
direct image from the cells of the generators, and then by zero from the cells of the inverse
generators. This complex has no sections with support in the complement of the cell of a generator,
and it vanishes on the complement of the cell of an inverse generator.

## Main results

* `FurtherNotions.WebsterWilliamson.isZero_closedSupport_openExtension`
* `FurtherNotions.WebsterWilliamson.isZero_closedRestriction_openExtension`
-/

open CategoryTheory DerivedCategory Limits WebsterWilliamson QuotientStack
open Supplements.WebsterWilliamson
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {φ : Map S T}
  [Fact φ.IsEquivalence] {hφ : φ.IsSmooth} {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F]
  {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} {U : OpenPart T}
  {K : Plus (Adic.ModuleSystem T F E)} {K' : Plus (Adic.ModuleSystem S F E)}
  (e : (adicInverseImage F hφ E).mapDerivedPlus.obj K ≅ K')

include e

theorem isZero_closedSupport_map_iff :
    IsZero ((Adic.closedSupport F E (openPreimage φ U)).obj K') ↔
      IsZero ((Adic.closedSupport F E U).obj K) := by
  obtain ⟨e'⟩ := nonempty_rightAdjoint_square (closedImageMapIso hφ F E U)
  rw [← isZero_mapDerivedPlus_iff (closedMap hφ F E U)]
  exact ((Adic.closedSupport F E (openPreimage φ U)).mapIso e.symm ≪≫ (e'.app K).symm).isZero_iff

theorem isZero_closedRestriction_map_iff :
    IsZero ((Adic.closedRestriction F E (openPreimage φ U)).obj K') ↔
      IsZero ((Adic.closedRestriction F E U).obj K) := by
  rw [← isZero_mapDerivedPlus_iff (closedMap hφ F E U)]
  exact ((Adic.closedRestriction F E (openPreimage φ U)).mapIso e.symm ≪≫
    ((derivedLeftAdjointSquare (closedImageMapIso hφ F E U)).app K).symm).isZero_iff

end

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

variable (F E) in
/-- The crossings of a closed braid can be treated in any order. So the restriction to the
complement of the cell of a letter kills the extension of the constant sheaf. -/
theorem isZero_adicClosedPart_letterCell (a : Fin w.length) :
    IsZero ((adicClosedPart F E (letterCell w k {a}) (w.get a).2).obj (Adic.openExtension F E
      (letterCell w k {a | (w.get a).2}) (letterCell w k {a | ¬ (w.get a).2}))) := by
  obtain ⟨_, _⟩ := hasFrobeniusForm_padicInt ℓ (IntegerRing E)
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  have ha : letterCell w k {a} = (braidStack.letter w k a).openPart :=
    Subtype.ext (funext fun A ↦ funext fun _ ↦ funext fun _ ↦ SetLike.ext fun x ↦
      (mem_letterCell w k).trans forall_eq)
  obtain ⟨-, L, hL, ⟨e⟩⟩ := exists_openExtension_braidStack_iso (F := F) (E := E)
    (fun _ _ _ _ ↦ mem_letterCell w k) (fun _ _ _ _ ↦ mem_letterCell w k)
  have hd := hL.nodup_iff.1 (List.nodup_finRange _)
  obtain ⟨e₁⟩ := nonempty_foldr_extension_iso_of_perm (k := k) (F := F) (ℓ := ℓ)
    (O := IntegerRing E) 1 (.refl L) hd
  obtain ⟨e₂⟩ := nonempty_foldr_extension_iso_of_perm (k := k) (F := F) (ℓ := ℓ)
    (O := IntegerRing E) 1 (List.perm_cons_erase (hL.mem_iff.1 (List.mem_finRange a))) hd
  obtain ⟨e₃⟩ := nonempty_adicClosedPart_iso F E (braidStack.letter w k a).openPart (w.get a).2
  rw [map_one] at e₁ e₂
  rw [List.foldr_cons] at e₂
  have h := (QuotientStack.isZero_closedPart_extension _ _ _).of_iso
    ((Charts.closedPart F (IntegerRing E) _ _).mapIso (e₁.symm ≪≫ e₂))
  rw [ha, ← isZero_mapDerivedPlus_iff (adicι _ F E)]
  exact ((Weil.closedImage F (IntegerRing E) _).mapDerivedPlus.map_isZero
    ((isZero_closedPart_toSystem_iff _ _ ⟨e.symm⟩).2 h)).of_iso (e₃.app _)

variable (F E) {a : Fin w.length}

/-- The complex has no sections with support in the complement of the cell of a generator. -/
theorem isZero_closedSupport_openExtension (h : (w.get a).2) :
    IsZero ((Adic.closedSupport F E (crossingCells (closedBraid w 1) k {a})).obj
      (Adic.openExtension F E (crossingCells (closedBraid w 1) k {a | (w.get a).2})
        (crossingCells (closedBraid w 1) k {a | ¬ (w.get a).2}))) := by
  have key := isZero_adicClosedPart_letterCell (k := k) F E a
  rw [h] at key
  exact (isZero_closedSupport_map_iff (nonempty_openExtension_map_iso
    (isIsomorphism_closedBraidMap w k).isEquivalence.isSmooth F E _ _).some).1
      ((isZero_mapDerivedPlus_iff (Adic.closedImage F E (letterCell w k {a}))).1 key)

/-- The complex vanishes on the complement of the cell of an inverse generator. -/
theorem isZero_closedRestriction_openExtension (h : ¬ (w.get a).2) :
    IsZero ((Adic.closedRestriction F E (crossingCells (closedBraid w 1) k {a})).obj
      (Adic.openExtension F E (crossingCells (closedBraid w 1) k {a | (w.get a).2})
        (crossingCells (closedBraid w 1) k {a | ¬ (w.get a).2}))) := by
  have key := isZero_adicClosedPart_letterCell (k := k) F E a
  rw [Bool.eq_false_of_not_eq_true h] at key
  exact (isZero_closedRestriction_map_iff (nonempty_openExtension_map_iso
    (isIsomorphism_closedBraidMap w k).isEquivalence.isSmooth F E _ _).some).1
      ((isZero_mapDerivedPlus_iff (Adic.closedImage F E (letterCell w k {a}))).1 key)

end FurtherNotions.WebsterWilliamson
