/-
Products of closed braids in the skein of the annulus.
-/
import Canon.Lemmas.Homfly.Annulus.SideBySide
import Canon.Lemmas.Homfly.Annulus.ClosureHecke
import Canon.Lemmas.Homfly.SkeinOfHecke

/-!
# The product of two closed braids

The product in the skein of the annulus of the closures of two braids is the closure of the two
braids side by side, and the braid without strands closes to the empty link.

## Main results

* `Homfly.Annulus.mul_braidClosure`: the product of two closures.
* `Homfly.Annulus.braidClosure_cast_mul_cycle`: a positive cycle beside a braid multiplies its
  closure by the closure of the cycle.
* `Homfly.Annulus.braidClosure_zero`: the empty link.
-/

noncomputable section

namespace Homfly.Annulus

open Set Braid

variable {R : Type*} [CommRing R] (x v : Rˣ) (z : R) {m n : ℕ}

/-- A link whose class is the closure of a braid has the class of the closure in the skein. -/
theorem mk_eq_braidClosure {β : BraidGroup n} {D : ClosedLink region}
    (h : Quot.mk _ D = AnnulusLoop.braidClass AnnulusLoop.mem_interior_region_of β) :
    ClosedSkein.mk x v z D = braidClosure x v z β :=
  congrArg (fun q => ClosedSkein.proj region x v z (Finsupp.single q 1))
    (h.trans (closureClass_eq_braidClass β).symm)

/-- **The product of two closed braids is the closure of the two braids side by side.** -/
theorem mul_braidClosure (a : BraidGroup m) (b : BraidGroup n) :
    mul x v z (braidClosure x v z a) (braidClosure x v z b) =
      braidClosure x v z (BraidGroup.shiftHom 0 (show 0 + m ≤ m + n by omega) a *
        BraidGroup.shiftHom m (le_refl (m + n)) b) := by
  obtain ⟨D₁, D₂, h₁, h₂, h⟩ := AnnulusLoop.exists_stack_closure a b
  rw [← mk_eq_braidClosure x v z h₁, ← mk_eq_braidClosure x v z h₂, mul_mk,
    mk_eq_braidClosure x v z h]

/-- The braid without strands closes to the empty link. -/
theorem braidClosure_zero :
    braidClosure x v z (1 : BraidGroup 0) = ClosedSkein.mk x v z (ClosedLink.empty region) := by
  refine congrArg (fun q => ClosedSkein.proj region x v z (Finsupp.single q 1)) ?_
  rw [closureClass_eq_braidClass]
  have h1 : (1 : BraidGroup 0) = BraidGroup.mk 0 (FreeGroup.mk []) := (map_one _).symm
  rw [h1, AnnulusLoop.braidClass_mk]
  refine (AnnulusLoop.mk_eq_loopClass (Braid.ClosedBraid.isConfLoop_strandPos _) ?_).symm
  show (⋃ i : Fin 0, _) ∪ (⋃ j : Fin 0, _) = ⋃ a : Fin 0, _
  simp

/-- The list of the generators of a cycle beside `p` strands. -/
theorem finRange_drop (p j : ℕ) :
    (List.finRange (p + j)).drop p = (List.finRange j).map (Fin.natAdd p) := by
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  simp [List.getElem_drop]

/-- **A positive cycle beside a braid multiplies its closure by the closure of the cycle.** -/
theorem braidClosure_cast_mul_cycle (p m : ℕ) (hp : p ≤ m) (β : BraidGroup p) :
    braidClosure x v z (SkeinAlgebra.castBraid (hp.trans (Nat.le_succ m)) β *
        SkeinAlgebra.cycleBraid m p) =
      mul x v z (braidClosure x v z β) (braidClosure x v z
        ((List.finRange (m - p + 1 - 1)).map (BraidGroup.σ (n := m - p + 1))).prod) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = p + j := ⟨m - p, by omega⟩
  rw [show p + j - p = j by omega]
  rw [mul_braidClosure]
  congr 2
  · refine DFunLike.congr_fun (BraidGroup.hom_ext fun i => ?_) β
    rw [SkeinAlgebra.castBraid, BraidGroup.lift_σ, BraidGroup.shiftHom_σ]
    exact congrArg BraidGroup.σ (Fin.ext (Nat.zero_add i.val).symm)
  · rw [SkeinAlgebra.cycleBraid, finRange_drop, map_list_prod, List.map_map, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
    rw [Function.comp_apply, Function.comp_apply, BraidGroup.shiftHom_σ]
    rfl

end Homfly.Annulus
