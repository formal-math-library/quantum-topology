/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.TwistAdjoints

/-!
# The right adjoint of the restriction to a parabolic subgroup

The restriction of factorizations to the points with `g` in a parabolic subgroup has a right
adjoint, too.  On two strands without a block its values, twisted and with the other parity, are
those of the left adjoint.

## Main results

* `FurtherTheory.isLeftAdjoint_parabolicInclusion`: the restriction has a right adjoint.
* `FurtherTheory.HasTwistedAdjoints.nonempty_iso`: the two adjoints differ by a twist.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky

namespace FurtherTheory

theorem isLeftAdjoint_parabolicInclusion {n : ℕ} {F : (reducedSpace n).Point → ℂ}
    (hF : F ∈ (reducedSpace n).ring)
    (hF' : ∀ (h : EquivGroup Unit n 2) z, F (h • z) = (h.2.2.2 : ℂ) ^ 2 * F z) {b : Fin n → ℕ}
    (hb : Monotone b) : ((parabolicInclusion b hb).pullbackHomotopy (F := F)).IsLeftAdjoint := by
  obtain ⟨χ, p, h⟩ := exists_hasTwistedAdjoints_lowerLocus _ (isWideClosed_outerRoots hb)
  obtain ⟨_, h⟩ := h.of_eq (lowerLocus_outerRoots hb)
  obtain ⟨R, ⟨a⟩, -⟩ := h F hF hF'
  exact a.isLeftAdjoint

section General

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {Z S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} (i : Morphism Z S) (p : ℕ)

/-- Shifts of the parity commute with the pullback along a map of spaces. -/
def shiftPullback : shiftParityHomotopy p ⋙ i.pullbackHomotopy (F := F) ≅
    i.pullbackHomotopy ⋙ shiftParityHomotopy p :=
  CategoryTheory.Quotient.natIsoLift _ (homotopyNatIso (A := shiftParity p ⋙ i.pullback)
    (B := i.pullback ⋙ shiftParity p)
    (fun X =>
      { toEquiv := LinearEquiv.refl ℂ X.carrier
        isConstant :=
          { map_rep := fun _ _ => rfl
            map_sign := fun _ => rfl
            map_total := fun v T z => congrFun (congrFun
              ((total_pullbackObj i ((shiftParity p).obj X) v).trans
                ((congrArg i.comap (congrFun (totalOp_pow_smul p X.diff) _)).trans
                  ((total_pullbackObj i X v).symm.trans
                    (congrFun (totalOp_pow_smul p (i.pullbackObj X).diff) _).symm))) T) z } })
    fun f => BorelSpace.Intertwines.refl (i.comap f.field))

variable {i p} {χ : EquivGroup G n ℓ →* ℂˣ}

/-- The left adjoint of a pullback is the right one, twisted and shifted. -/
theorem HasTwistedAdjoints.nonempty_iso (h : HasTwistedAdjoints i χ p) (hF : F ∈ S.ring)
    (hF' : ∀ (h : EquivGroup G n ℓ) z, F (h • z) = (h.2.2.2 : ℂ) ^ 2 * F z)
    [(i.pullbackHomotopy (F := F)).IsLeftAdjoint] [(i.pullbackHomotopy (F := F)).IsRightAdjoint] :
    ∃ hχ, Nonempty ((i.pullbackHomotopy (F := F)).rightAdjoint ⋙ characterTwistHomotopy χ hχ ⋙
      shiftParityHomotopy p ≅ (i.pullbackHomotopy (F := F)).leftAdjoint) := by
  obtain ⟨hχ, h⟩ := h
  obtain ⟨R, ⟨a⟩, ⟨b⟩⟩ := h F hF hF'
  let T := twistEquivalence F hχ (inv_character_mem (S := S) hχ) p
  have e : T.functor ⋙ i.pullbackHomotopy (F := F) ≅
      i.pullbackHomotopy ⋙ characterTwistHomotopy χ hχ ⋙ shiftParityHomotopy p :=
    Functor.isoWhiskerLeft (characterTwistHomotopy χ hχ) (shiftPullback i p) ≪≫
      Functor.isoWhiskerRight (twistPullback hχ i) (shiftParityHomotopy p)
  have c := ((Adjunction.ofIsRightAdjoint (i.pullbackHomotopy (F := F))).comp
    T.symm.toAdjunction).ofNatIsoRight e
  exact ⟨hχ, ⟨Functor.isoWhiskerRight (((Adjunction.ofIsLeftAdjoint _).rightAdjointUniq a) ≪≫
    b.leftAdjointUniq c) T.functor ≪≫ Functor.isoWhiskerLeft _ T.counitIso⟩⟩

end General

theorem exists_hasTwistedAdjoints_two :
    ∃ χ, HasTwistedAdjoints ((reducedSpace 2).inclusion (blockLocus 0 0 2)) χ 1 := by
  have hb := monotone_blockLabel (n := 2) 0 0
  have hA := isWideClosed_outerRoots hb
  let a : Root 2 1 := ⟨0, 0, 1, zero_lt_one⟩
  have hu : outerRoots (blockLabel 0 0) = {a} := by decide
  have ha : a ∈ outerRoots (blockLabel 0 0) := by rw [hu]; exact Finset.mem_singleton_self a
  have he : (outerRoots (blockLabel 0 0)).erase a = ∅ := by rw [hu]; exact Finset.erase_singleton a
  have hB : IsWideClosed ((outerRoots (blockLabel 0 0)).erase a) := by
    rw [he]
    exact fun _ h => absurd h (Finset.notMem_empty _)
  obtain ⟨lift, h₁, h₂, -⟩ := exists_equivariantLift (lowerIncl _ hA hB)
    (by
      rintro _ ⟨b, hb, rfl⟩
      exact ⟨b, hb, rfl⟩)
    (by
      rintro _ ⟨b, hb, rfl⟩
      exact ⟨_, ⟨b, hb, rfl⟩, fun _ => rfl⟩) (fun _ _ => rfl) (fun k : Empty => k.elim)
    (fun k => k.elim) linearIndependent_empty_type
  have h := (lowerStep ha hB lift h₁ h₂).hasTwistedAdjoints.comp
    (hasTwistedAdjoints_inclusion _ fun z b hb => absurd (he ▸ hb) (Finset.notMem_empty b))
  exact ⟨_, h.of_eq (lowerLocus_outerRoots hb)⟩

end FurtherTheory
