import Canon.Lemmas.Links2.Proofs.Subfactor.OnL2
import Canon.Other.Proofs.Lemmas.Subfactor.RightFrame

/-!
# The number of a right frame of a subfactor

A right frame of a subfactor `N` of `M` resolves the identity of `L²(M)` by maps from `L²(N)` that
commute with the right actions of `N`.  The proofs attach to it the sum `d` of the squared norms of
the images of the unit vector.  This number does not depend on the frame: it is the official Jones
index of the inclusion.  Frames exist exactly when the index is finite.

## Main results

* `Published2.Links.Subfactor.ofReal_dim_eq`: the number of a right frame is the Jones index.
* `Published2.Links.Subfactor.nonempty_rightFrame_iff`: there are frames exactly for finite index.
-/

open ContinuousLinearMap
open scoped InnerProductSpace

universe u

namespace Published2.Links.Subfactor

open Canon.FiniteVonNeumannAlgebra Canon.Subfactor

variable {M : Type u} [CStarAlgebra M] [Canon.FiniteVonNeumannAlgebra M] [Canon.IIOneFactor M]
  {N : Canon.Subfactor M}

/-- Conjugating the maps of a right frame gives maps that commute with the left actions of `N`
and still resolve the identity. -/
theorem isModuleBasis_conj (F : N.RightFrame) :
    IsModuleBasis N.leftAction fun i =>
      (conjL2 (M := M)).comp ((F.map i).comp (conjL2 (M := N))) := by
  have hadj (i : F.ι) (η : L2 M) :
      adjoint ((conjL2 (M := M)).comp ((F.map i).comp (conjL2 (M := N)))) η =
        conjL2 (adjoint (F.map i) (conjL2 η)) := by
    refine ext_inner_left ℂ fun ζ => ?_
    rw [adjoint_inner_right]
    show ⟪conjL2 (F.map i (conjL2 ζ)), η⟫_ℂ = _
    conv_lhs => rw [← conjL2_conjL2 η, inner_conjL2, ← adjoint_inner_left]
    conv_rhs => rw [← conjL2_conjL2 ζ, inner_conjL2]
  refine ⟨fun i a => ContinuousLinearMap.ext fun ζ => ?_, fun η => ?_⟩
  · show conjL2 (F.map i (conjL2 (leftMul a ζ))) = leftMul (a : M) (conjL2 (F.map i (conjL2 ζ)))
    have h := congrArg (fun S : L2 N →L[ℂ] L2 M => S (conjL2 ζ)) (F.comm i (star a))
    simp only [ContinuousLinearMap.comp_apply] at h
    rw [conjL2_leftMul, h, conjL2_rightMul]
    simp
  · have h := (F.hasSum (conjL2 η)).map (conjL2 (M := M)) conjL2.continuous
    rw [conjL2_conjL2] at h
    refine h.congr_fun fun i => ?_
    simp only [Function.comp_apply, hadj]
    show conjL2 (F.map i (conjL2 (conjL2 _))) = _
    rw [conjL2_conjL2]

/-- The number `d` of every right frame of a subfactor is the official Jones index of the inclusion
that the subfactor is on `L²(M)`. -/
theorem ofReal_dim_eq (F : N.RightFrame) :
    ENNReal.ofReal F.dim = VonNeumannAlgebra.subfactorIndex (onL2 N) (onL2 (self M)) := by
  rw [← index_eq, Canon.Subfactor.index, moduleDim_eq_tsum (isModuleBasis_conj F)]
  refine (ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) F.summable).trans
    (tsum_congr fun i => ?_)
  show _ = ENNReal.ofReal (‖conjL2 (F.map i (conjL2 (toL2 1)))‖ ^ 2)
  rw [norm_conjL2, conjL2_toL2, star_one]

/-- The number `d` of every right frame of a subfactor, as a real number, is the official Jones
index. -/
theorem dim_eq_toReal (F : N.RightFrame) :
    F.dim = (VonNeumannAlgebra.subfactorIndex (onL2 N) (onL2 (self M))).toReal := by
  rw [← ofReal_dim_eq F, ENNReal.toReal_ofReal F.dim_pos.le]

/-- A subfactor has a right frame exactly when its official Jones index is finite. -/
theorem nonempty_rightFrame_iff :
    Nonempty N.RightFrame ↔ VonNeumannAlgebra.subfactorIndex (onL2 N) (onL2 (self M)) ≠ ⊤ := by
  refine ⟨fun ⟨F⟩ => ofReal_dim_eq F ▸ ENNReal.ofReal_ne_top, fun h => ?_⟩
  rw [← index_eq] at h
  exact ⟨(N.exists_rightFrame h).choose⟩

end Published2.Links.Subfactor
