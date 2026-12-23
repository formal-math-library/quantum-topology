/-
The identification of a quantum group at `q = 1` with an enveloping algebra, on the source's
elements.
-/
import Canon.Lemmas.FurtherTheory.ClassicalLimit.SpecialisationIso
import Canon.FurtherTheorems.SymmetricPair.Identification

/-!
# The specialisation at `q = 1` as an enveloping algebra

* `FurtherTheorems.SymmetricPair.isClassicalIdentification_iff`: the identification is the isomorphism
  of Kolb's article, with the values `e_i`, `f_i` and `ε_i h_i` at the classes of `E_i`, `F_i` and
  `(K_i - 1) / (q - 1)`.
* `FurtherTheorems.SymmetricPair.existsUnique_isClassicalIdentification`: in finite type there is
  exactly one.
-/

noncomputable section

namespace FurtherTheorems.SymmetricPair

open FurtherTheory FurtherTheory.ClassicalLimit FurtherTheory.ClassicalLimit.Uq QuantumGroup
open CartanDatum Finsupp QuantumGroup.Uq

variable {I : Type*} [DecidableEq I] {C : CartanDatum I}

/-- **The identification in the source's form**: it takes the classes of `E_i`, `F_i` and
`(K_i - 1) / (q - 1)` to `e_i`, `f_i` and `ε_i h_i`. -/
theorem isClassicalIdentification_iff {φ : ClassicalSpecialisation C ≃ₐ[ℂ] C.Enveloping} :
    IsClassicalIdentification C φ ↔ ∀ i,
      φ (specialise C ⟨_, E_mem_classicalForm i⟩) = Enveloping.e C i ∧
      φ (specialise C ⟨_, F_mem_classicalForm i⟩) = Enveloping.f C i ∧
      φ (specialise C ⟨((RatFunc.X : RatFunc ℂ) - 1)⁻¹ •
          (K _ (genericParameter ℂ) (RootDatum.rootLattice C) (single i 1) - 1),
        smul_K_sub_one_mem_classicalForm _⟩) = (C.d i : ℂ) • Enveloping.h C i := by
  refine forall_congr' fun i => and_congr Iff.rfl (and_congr Iff.rfl ?_)
  have hd : (C.d i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
  have e : (⟨_, smul_K_sub_one_mem_classicalForm (single i 1)⟩ : classicalForm C) =
      algebraMap ℂ classicalRing (C.d i : ℂ) • classicalGenerator C (.H i) := by
    refine Subtype.ext ?_
    change _ = algebraMap ℂ (RatFunc ℂ) (C.d i : ℂ) •
      (((C.d i : RatFunc ℂ) * (RatFunc.X - 1))⁻¹ •
        (K _ (genericParameter ℂ) (RootDatum.rootLattice C) (single i 1) - 1))
    rw [smul_smul, map_natCast, mul_inv, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 (C.d_pos i).ne')]
  rw [e, map_smul_of_classical specialise_algebraMap, AlgHom.commutes,
    specialise_classicalGenerator_H, Algebra.algebraMap_self, RingHom.id_apply,
    show φ ((C.d i : ℂ) • specialise C _) = _ from φ.toLinearEquiv.map_smul _ _]
  exact (IsUnit.mk0 _ hd).smul_left_cancel.symm

/-- In finite type there is exactly one identification. -/
theorem existsUnique_isClassicalIdentification [Fintype I] (hC : C.IsFiniteType) :
    ∃! φ, IsClassicalIdentification C φ := by
  obtain ⟨sp, hsp⟩ := exists_isQuotientSpecialisation (C := C) hC
  obtain ⟨φ, hφ⟩ := hsp.exists_algEquiv
  have h x := (hφ _).trans (hsp.apply_classicalGenerator x)
  have key (ψ : ClassicalSpecialisation C ≃ₐ[ℂ] C.Enveloping) : IsClassicalIdentification C ψ ↔
      ∀ x, ψ (specialise C (classicalGenerator C x)) = Enveloping.ofGenerator C x := by
    refine ⟨fun h => ?_, fun h i => ⟨h (.E i), h (.F i), ?_⟩⟩
    · rintro (i | i | i)
      exacts [(congrArg ψ (specialise_classicalGenerator_H i)).trans (h i).2.2, (h i).1, (h i).2.1]
    · exact (congrArg ψ (specialise_classicalGenerator_H i)).symm.trans (h (.H i))
  exact ⟨φ, (key φ).2 h, fun ψ hψ =>
    specialise_algEquiv_ext fun x => ((key ψ).1 hψ x).trans (h x).symm⟩

end FurtherTheorems.SymmetricPair

end
