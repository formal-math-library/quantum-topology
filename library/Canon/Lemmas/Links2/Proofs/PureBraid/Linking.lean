/-
Crossing counts of pure braids and the classes of the full twists of two strands.
-/
import Canon.Lemmas.Links2.Proofs.Braid.CrossingCount
import Canon.Lemmas.Links2.Proofs.PureBraid.Combing
import Canon.Other.Proofs.Lemmas.FiniteType.PureBraid.Linking
import Canon.Published2.PureBraid.Linking

/-!
# The abelianisation of the pure braid group

The crossing counts of pure braids that the proofs use are the official ones, and the class that
they choose for two strands is the official class of the full twist of these strands.

## Main results

* `Published2.Links.PureBraid.pureCrossingCount_pureGroupEquiv`
* `Published2.Links.PureBraid.bandClass_eq_twistClass`
-/

namespace Published2.Links.PureBraid

open _root_.Braid _root_.Braid.BraidGroup Bridge.Braid
open Canon (IsBand)
open Canon.BraidGroup (pureBraidGroup)

variable {n : ℕ}

/-- **The crossing counts of pure braids agree**, for every colouring of the strands and every pair
of colours. -/
theorem pureCrossingCount_pureGroupEquiv {κ : Type*} (f : Fin n → κ) (z : Sym2 κ)
    (β : ↥(PureBraidGroup n)) :
    Canon.BraidGroup.pureCrossingCount f z (pureGroupEquiv n β) =
      Published2.PureBraid.crossingHom f z β := by
  refine congrArg Multiplicative.ofAdd ((CrossingCount.crossingCount_eq _ f z).trans ?_)
  rw [coe_pureGroupEquiv, MulEquiv.symm_apply_apply]

/-- The full twist of two strands is a band element of the proofs for this pair. -/
theorem isBand_pureGroupEquiv_A {i j : Fin n} (h : i < j) :
    IsBand i j (pureGroupEquiv n ⟨PureBraidGroup.A i j, PureBraidGroup.A_mem i j⟩) := by
  refine PureBraidGroup.A_induction (C := fun i j x => ∀ hx, IsBand i j (pureGroupEquiv n ⟨x, hx⟩))
    (fun i hx => ?_) (fun i j hij hj x hx hx' => ?_) h _
  · refine ⟨1, i, Subtype.ext ?_, ?_⟩
    · simp [coe_pureGroupEquiv, Canon.bandElement]
    · rw [map_one]
      rfl
  · have hx₀ : x ∈ PureBraidGroup n := by
      have := (PureBraidGroup.instNormal n).conj_mem _ hx' (σ ⟨j, by omega⟩)⁻¹
      simpa [mul_assoc] using this
    have := (hx hx₀).conj_of_eq (groupEquiv n (σ ⟨j, by omega⟩)) (pureGroupEquiv n ⟨_, hx'⟩)
      (by simp [coe_pureGroupEquiv])
    rw [toPerm_groupEquiv] at this
    have h2 : toPerm n (σ ⟨j.val, by omega⟩) = Equiv.swap j ⟨j.val + 1, hj⟩ := rfl
    rwa [h2, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hij.ne] at this
    exact fun e => absurd (congrArg Fin.val e) (by simp; omega)

/-- **The classes of two strands agree.**  The isomorphism of the abelianised pure braid groups
takes the official class of the full twist of two strands, equal or not, to the class of the
proofs. -/
theorem bandClass_eq_twistClass (i j : Fin n) :
    Canon.BraidGroup.bandClass i j =
      .ofMul (Abelianization.map (pureGroupEquiv n).toMonoidHom
        (Published2.PureBraid.twistClass i j)) := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact Canon.BraidGroup.bandClass_eq (isBand_pureGroupEquiv_A h)
  · have h1 : (⟨PureBraidGroup.A i i, PureBraidGroup.A_mem i i⟩ : ↥(PureBraidGroup n)) = 1 :=
      Subtype.ext (PureBraidGroup.A_self i)
    rw [Canon.BraidGroup.bandClass, dif_neg (by simp), Published2.PureBraid.twistClass, h1, map_one,
      map_one, ofMul_one]
  · rw [Canon.BraidGroup.bandClass_eq (isBand_pureGroupEquiv_A h).symm]
    have h1 : (⟨PureBraidGroup.A i j, PureBraidGroup.A_mem i j⟩ : ↥(PureBraidGroup n)) =
        ⟨PureBraidGroup.A j i, PureBraidGroup.A_mem j i⟩ := Subtype.ext (PureBraidGroup.A_symm i j)
    rw [Published2.PureBraid.twistClass, h1]
    rfl

end Published2.Links.PureBraid
