import Canon.Lemmas.Links.Proofs.QuantumGroup.PBWCoord
import Canon.Lemmas.Links.Proofs.QuantumGroup.PlusMinus
import Canon.Lemmas.Links.QuantumGroup.PlusMinus

/-!
# The PBW coordinates on the two parts of the quantum group

For a longest word, `QuantumGroup.Uq.posPBWCoord` and `QuantumGroup.Uq.negPBWCoord` give coordinates
of an element of the positive part, and of the negative part, of the generic quantum group of the
root lattice.  The coordinates of `x⁺` and of `x⁻`, for an element `x` of Lusztig's algebra `f`, are
those of `x` in the basis `Published.QuantumGroup.pbwBasis` of the opposite word.

## Main results

* `Published.Links.PBWCoordParts.posPBWCoord`: the coordinates on the positive part.
* `Published.Links.PBWCoordParts.negPBWCoord`: the coordinates on the negative part.
-/

namespace Published.Links.PBWCoordParts

open _root_.QuantumGroup PBWMonomial

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} (hC : C.IsFiniteType)
  {w : List I} (hw : C.IsLongestWord w) (c : Fin w.length → ℕ) (x : LusztigAlgebraB C)

/-- **The positive part.**  The functional `QuantumGroup.Uq.posPBWCoord` takes at `x⁺` the value of
the coordinate of `x` in the basis `Published.QuantumGroup.pbwBasis` of the opposite word at the
opposite exponents. -/
theorem posPBWCoord : Uq.posPBWCoord hC hw c
    (Published.QuantumGroup.plusEquiv (Or.inl rfl) (RootDatum.rootLattice C) x) =
      (Published.QuantumGroup.pbwBasis hC (isLongestWord_oppositeWord hw)).coord
        (oppositeExponents hw c) x :=
  (congrArg (Uq.pbwCoord hC hw c) ((AlgEquiv.symm_apply_eq _).mpr (Subtype.ext
    (DFunLike.congr_fun (PlusMinus.posFormMap_eq_plusHom hC) x).symm))).trans
      (DFunLike.congr_fun (PBWCoord.pbwCoord_eq hC hw c) x)

/-- **The negative part.**  The functional `QuantumGroup.Uq.negPBWCoord` takes at `x⁻` the value of
the coordinate of `x` in the basis `Published.QuantumGroup.pbwBasis` of the opposite word at the
opposite exponents. -/
theorem negPBWCoord : Uq.negPBWCoord hC hw c
    (Published.QuantumGroup.minusEquiv (Or.inl rfl) (RootDatum.rootLattice C) x) =
      (Published.QuantumGroup.pbwBasis hC (isLongestWord_oppositeWord hw)).coord
        (oppositeExponents hw c) x :=
  (congrArg (Uq.pbwCoord hC hw c) ((AlgEquiv.symm_apply_eq _).mpr (Subtype.ext
    (DFunLike.congr_fun (PlusMinus.negFormMap_eq_minusHom hC) x).symm))).trans
      (DFunLike.congr_fun (PBWCoord.pbwCoord_eq hC hw c) x)

end Published.Links.PBWCoordParts
