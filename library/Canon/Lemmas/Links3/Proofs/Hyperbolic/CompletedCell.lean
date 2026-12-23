import Canon.Lemmas.Links3.Proofs.Hyperbolic.CrossRatio
import Canon.Published3.Hyperbolic.CuspHeight
import Canon.Published3.Hyperbolic.IdealStraightSimplex
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.CellHat
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.Conjugator

/-!
# The cells of ideal tetrahedra

The proofs on the Chern–Simons invariant add the cusps to hyperbolic space and send the standard
simplex to an ideal tetrahedron in this space, by the weighted sums of the null forms of four
vectors. The space is the official one, and the map is the official straight ideal simplex.

## Main definitions

* `Published3.Links.CompletedCell.hatHomeomorph`: the completed spaces are homeomorphic.

## Main results

* `Published3.Links.CompletedCell.formChart_formCoords`: the point of a Hermitian matrix.
* `Published3.Links.CompletedCell.cuspHeight_eq`: the height at a cusp.
* `Published3.Links.CompletedCell.exists_eq_idealStraightSimplex`: the cells of four vectors.
-/

noncomputable section

open Canon.IdealTetrahedron Canon.UpperHalfSpace3 CuspChains Matrix VolumeConjecture.Expansion
open Hyperbolic (CompleteStructure CuspidalHalfSpace UpperHalfSpace)
open Hyperbolic.CompleteStructure (cuspAction IsCuspCoordinates.deepNhd)
open Published2 (HermitianModel.ofHermitian)
open scoped ComplexOrder

namespace Published3.Links.CompletedCell

/-- **The point of a Hermitian matrix.** The coordinates that the proofs compute from a positive
definite Hermitian matrix are those of the official point of the matrix. -/
theorem formChart_formCoords {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.PosDef) :
    formChart (formCoords M) =
      ![(HermitianModel.ofHermitian M hM).z.re, (HermitianModel.ofHermitian M hM).z.im,
        (HermitianModel.ofHermitian M hM).t] := by
  have h1 : M 1 1 = ((M 1 1).re : ℂ) :=
    Complex.ext rfl (Complex.lt_def.1 (hM.diag_pos (i := 1))).2.symm
  have hz : (HermitianModel.ofHermitian M hM).z = M 0 1 / ((M 1 1).re : ℂ) := by rw [← h1]; rfl
  rw [formChart, ← det_re_eq_formCoords hM.isHermitian, hz, Complex.div_ofReal_re,
    Complex.div_ofReal_im]
  rfl

/-- **The height at a cusp.** -/
theorem cuspHeight_eq {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {κ : Type*}
    (C : Canon.CuspCover (Hyperbolic.otherGroup Γ) κ) (i : κ) (p : UpperHalfSpace) :
    VolumeConjecture.Expansion.cuspHeight C i p = Published3.cuspHeight (C.frame i) p :=
  rfl

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {hΓ : S.IsOriented}

/-- Hyperbolic space with the ideal points of a system of balls, if the deep neighbourhoods of an
ideal point are given by the horoballs, is the official completed space. -/
def hatHomeomorph (B : letI := cuspAction hΓ; BallSystem S.Γ UpperHalfSpace S.Cusp)
    (hB : letI := cuspAction hΓ; ∀ q, B.nhd q = IsCuspCoordinates.deepNhd q.1) :
    letI := cuspAction hΓ
    B.Hat ≃ₜ CuspidalHalfSpace S.Γ :=
  letI := cuspAction hΓ
  { toEquiv := Equiv.refl (UpperHalfSpace ⊕ S.Cusp)
    continuous_toFun := continuous_def.2 fun _ hU => ⟨(CuspidalHalfSpace.isOpen_iff.1 hU).1,
      fun q hq => hB q ▸ (CuspidalHalfSpace.isOpen_iff.1 hU).2 q hq⟩
    continuous_invFun := continuous_def.2 fun _ hU =>
      CuspidalHalfSpace.isOpen_iff.2 ⟨hU.1, fun q hq =>
        show _ ∈ IsCuspCoordinates.deepNhd q.1 from hB q ▸ hU.2 q hq⟩ }

/-- The official point of a positive definite Hermitian matrix is that of the proofs. -/
theorem toOther_ofHermitian {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.PosDef) :
    UpperHalfSpace.toOther (HermitianModel.ofHermitian M hM) = formPoint M := by
  have h1 := Complex.lt_def.1 (hM.diag_pos (i := 1))
  have hd := (Complex.lt_def.1 hM.det_pos).1
  refine Canon.UpperHalfSpace3.ext ?_ ?_
  · rw [UpperHalfSpace.toOther_base, formPoint_base h1.1 hd]
    exact congrArg (M 0 1 / ·) (Complex.ext rfl h1.2.symm)
  · rw [UpperHalfSpace.toOther_height, formPoint_height h1.1 hd]
    rfl

/-- **The cells of four vectors.** If the null forms of four vectors are independent and the vectors
belong to cusps, the cell that the proofs attach to them is the official straight ideal simplex. -/
theorem exists_eq_idealStraightSimplex
    (B : letI := cuspAction hΓ; BallSystem S.Γ UpperHalfSpace S.Cusp)
    (hB : letI := cuspAction hΓ; ∀ q, B.nhd q = IsCuspCoordinates.deepNhd q.1)
    {v : Fin 4 → {v : Fin 2 → ℂ // v ≠ 0}} (hv : IsIndependent fun k => (v k).1)
    {p : Fin 4 → S.Cusp} (hp : ∀ k, (p k).1 = vectorPoint (v k).1) :
    ∃ h₁ h₂, ∀ u, hatHomeomorph B hB (cellHat B hB hv hp u) = idealStraightSimplex v h₁ h₂ u := by
  let _ := cuspAction hΓ
  have hpt (k : Fin 4) : (OnePoint.equivProjectivization ℂ).symm (Projectivization.mk' ℂ (v k)) =
      (p k).1 := (CrossRatio.equivProjectivization_symm_mk (v k).2).trans (hp k).symm
  have h₁ : Function.Injective fun k => Projectivization.mk' ℂ (v k) := fun k l h => by
    by_contra hkl
    refine vecDet_ne_zero hv hkl ((vectorPoint_eq_iff (v k).2 (v l).2).1 ?_)
    rw [← hp, ← hp, ← hpt, ← hpt]
    exact congrArg _ h
  refine ⟨h₁, fun k => hpt k ▸ (p k).2, fun u => ?_⟩
  by_cases h : ∃ k, u k = 1
  · refine (cellHatValue_of_eq_single B _ p (eq_single_of_apply_eq_one h.choose_spec)).trans ?_
    refine Eq.trans ?_ (dif_pos h).symm
    exact congrArg Sum.inr (Subtype.ext (hpt _).symm)
  · refine (cellHatValue_of_mem B _ p ⟨u.2, not_exists.1 h⟩).trans ?_
    refine Eq.trans ?_ (dif_neg h).symm
    exact congrArg Sum.inl
      (UpperHalfSpace.toOther.symm_apply_eq.2 (toOther_ofHermitian _).symm)

end Published3.Links.CompletedCell
