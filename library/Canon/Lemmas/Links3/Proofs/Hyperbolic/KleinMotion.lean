import Canon.Lemmas.Links3.Proofs.Hyperbolic.HermitianPoint
import Canon.Published3.Hyperbolic.ProjectiveMotion
import Canon.Published3.Hyperbolic.SpinorVector
import Canon.ThreeDIndex.Invariance.Proofs.Efficient.Shape
import Canon.ThreeDIndex.Invariance.Proofs.Layering.Moebius

/-!
# Möbius transformations of the Klein ball and null vectors

The proofs let a matrix of `SL(2, ℂ)` move the points of the Klein ball by the congruence of
Hermitian matrices. This is the official projective transformation of the isometry of the matrix.
They also write the null vector of a pair of complex numbers as a row of a matrix, which is the
official null vector of the spinor.

## Main results

* `Published3.Links.KleinMotion.nullRow_eq_spinorVector`
* `Published3.Links.KleinMotion.kleinMotion_eq_projectiveMotion`
-/

noncomputable section

open Matrix Published3.HyperboloidModel
open _root_.Hyperbolic (moebius)
open _root_.Hyperbolic.SiteCells
open SpineCalculus SpineCalculus.EpsteinPenner
open scoped MatrixGroups

namespace Published3.Links.KleinMotion

/-- **The null row** of a pair of complex numbers is the null vector of the spinor. -/
theorem nullRow_eq_spinorVector (u w : ℂ) : nullRow u w = spinorVector u w :=
  rfl

/-- The triple of the Hermitian matrix of a vector in Minkowski space, as a linear isomorphism. -/
def triple : (Fin 4 → ℝ) ≃ₗ[ℝ] Space :=
  .ofBijective (ofMatrix ∘ₗ (selfAdjoint.submodule ℝ _).subtype ∘ₗ hermitian.toLinearMap)
    ⟨fun x y h => hermitian.injective (Subtype.ext (by
      rw [← toMatrix_ofMatrix (hermitian x).2, ← toMatrix_ofMatrix (hermitian y).2]
      exact congrArg toMatrix h)),
      fun x => ⟨hermitian.symm ⟨toMatrix x, isHermitian_toMatrix x⟩, by
        change ofMatrix (hermitian (hermitian.symm _)).1 = x
        rw [hermitian.apply_symm_apply, ofMatrix_toMatrix]⟩⟩

/-- The triple in coordinates. -/
theorem triple_apply (v : Fin 4 → ℝ) : triple v = (v 0 + v 3, v 0 - v 3, ⟨v 1, v 2⟩) :=
  HermitianPoint.ofMatrix_hermitian v

/-- The isometry of a matrix acts on Minkowski space by the congruence. -/
theorem triple_lorentzAction (A : SL(2, ℂ)) (v : Fin 4 → ℝ) :
    triple ((lorentzAction (moebius A)).1.1 *ᵥ v) = congruence A (triple v) := by
  have h : LinearMap.toMatrix' (triple.symm.toLinearMap ∘ₗ congruence A ∘ₗ triple.toLinearMap) =
      (lorentzAction (moebius A)).1.1 := by
    refine eq_of_mulVec_eq fun p => triple.injective ?_
    have e : (lorentzAction (moebius A)).1.1 *ᵥ (ofHalfSpace p).1 =
        (ofHalfSpace (moebius A p)).1 := by
      obtain ⟨L, hL⟩ := lorentzAction.symm.surjective (moebius A)
      rw [← hL, lorentzAction.apply_symm_apply]
      exact (ofHalfSpace_isometryOfLorentz L p).symm
    rw [e, LinearMap.toMatrix'_mulVec]
    change triple (triple.symm (congruence A (ofMatrix (hermitian (ofHalfSpace p)).1))) =
      ofMatrix (hermitian (ofHalfSpace (moebius A p))).1
    rw [triple.apply_symm_apply, ← HermitianPoint.ofPoint_eq, ← HermitianPoint.ofPoint_eq]
    exact congruence_ofPoint A p
  rw [← h, LinearMap.toMatrix'_mulVec]
  exact triple.apply_symm_apply _

/-- **The projective map of a Möbius transformation** is the projective transformation of its
isometry. -/
theorem kleinMotion_eq_projectiveMotion (A : SL(2, ℂ)) (u : Fin 3 → ℝ) :
    WithLp.toLp 2 (kleinMotion A u) =
      KleinModel.projectiveMotion (moebius A) (WithLp.toLp 2 u) := by
  have h (v : Fin 4 → ℝ) : klein ((1 / 2 : ℝ) • triple v) = fun i : Fin 3 => v i.succ / v 0 := by
    have h0 : height ((1 / 2 : ℝ) • triple v) = v 0 := by
      rw [triple_apply]
      change 1 / 2 * (v 0 + v 3) + 1 / 2 * (v 0 - v 3) = v 0
      ring
    have h1 : kleinMap ((1 / 2 : ℝ) • triple v) = fun i => v i.succ := by
      rw [triple_apply]
      ext i
      fin_cases i
      · simp [kleinMap]
      · simp [kleinMap]
      · change 1 / 2 * (v 0 + v 3) - 1 / 2 * (v 0 - v 3) = v 3
        ring
    rw [klein, h0, h1]
    exact funext fun i => (div_eq_inv_mul _ _).symm
  have e : ofKlein u = (1 / 2 : ℝ) • triple (Fin.cons 1 u) := by
    rw [triple_apply]
    refine Prod.ext ?_ (Prod.ext ?_ (Complex.ext ?_ ?_)) <;> simp [ofKlein, div_eq_inv_mul] <;> rfl
  rw [kleinMotion, e, map_smul, ← triple_lorentzAction, h]
  rfl

end Published3.Links.KleinMotion

end
