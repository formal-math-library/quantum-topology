import Canon.Lemmas.LinkPoly.ConwayDescent
import Canon.Lemmas.Links3.Proofs.KnotPolynomial.SkeinValue
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ConwayAlexander.Diagram

/-!
# The cut determinant is the symmetrised Alexander polynomial up to a power of the variable

The signs `Canon.SkeinState.crossingSign` of a diagram are the official signs of its crossings.
The cut determinant `Canon.SkeinState.cutDet` of a knot diagram is the determinant of the
abelianised Wirtinger relations with one edge cut, times a power of `u`. It depends on the edge,
but only through a power of `u`: the other factor is the official symmetrised Alexander polynomial
`LinkPoly.symmetrizedAlexander` at `t ^ (1 / 2) = u`.

## Main results

* `Published3.Links.CutDeterminant.crossingSign_upperVisit`: the signs.
* `Published3.Links.CutDeterminant.cutDet_eq`: the determinant.
-/

open Canon Canon.SkeinState Diagram LinkPoly LaurentPolynomial

namespace Published3.Links.CutDeterminant

variable (D : LinkDiagram) (hD : D.IsPlanar)

/-- **The signs of the crossings** are the official ones. -/
theorem crossingSign_upperVisit (c : Fin D.numCrossings) :
    crossingSign D.upperVisit c =
      (PD.ofUnoriented D.toUnorientedDiagram hD).sign (PD.ofLinkOrientation D hD) c := by
  rw [PD.sign_ofLinkOrientation, crossingSign, LinkDiagram.upperVisit, LinkDiagram.sign]
  cases D.isPositive c <;> rfl

/-- With the parameters of the Conway polynomial the skein value of a diagram is its symmetrised
Alexander polynomial. -/
theorem skeinValue_eq_symmetrizedAlexander (h : 0 < D.numCrossings + D.numFreeCircles) :
    D.skeinValue conwayTrivialValue_rule = symmetrizedAlexander
      (PD.ofUnoriented D.toUnorientedDiagram hD) (PD.ofLinkOrientation D hD) := by
  have h₁ := SkeinValue.isHomflyPT_skeinValue conwayTrivialValue_rule (if_pos rfl)
  have h₂ := isHomflyPT_symmetrizedAlexander
  rw [← conwayToAlexander_X] at h₂
  rw [inv_one] at h₁
  exact (LinkDiagram.skeinValue_eq_of_isIso _ (D.isIso_toLinkDiagram_ofUnoriented hD)
    (PD.toLinkDiagram_isPlanar _ _)).symm.trans
      (h₁.eq_of_isPlanar isLeftRegular_conwayToAlexander_X h₂ _ _ (PD.isPlanar _) h)

/-- A ring map applies to the cut determinant through its effect on `u`. -/
theorem map_cutDet {X R R' : Type*} [DecidableEq X] [Fintype X] [CommRing R] [CommRing R']
    (f : R →+* R') (u : Rˣ) (v₀ : X × Bool) (σ : Equiv.Perm (X × Bool)) (S : Finset X)
    (p : X → Bool) : f (cutDet u v₀ σ S p) = cutDet (Units.map (f : R →* R') u) v₀ σ S p := by
  rw [cutDet, map_mul, RingHom.map_det, RingHom.mapMatrix_apply, map_cutMatrix, map_pow, cutDet,
    ← map_zpow]
  rfl

variable {D}

/-- **The cut determinant of a knot diagram**: along the walk through the diagram that starts at
the cut edge, the determinant is the official symmetrised Alexander polynomial at
`t ^ (1 / 2) = u`, times `u` to the writhe of the diagram that is ascending along this walk. -/
theorem cutDet_eq {R : Type*} [CommRing R] (u : Rˣ) (hk : D.IsKnotDiagram)
    {v₀ : Fin D.numCrossings × Bool} {r : List (Fin D.numCrossings × Bool)}
    (hr : IsTraversal D.visitPerm [v₀ :: r]) :
    cutDet u v₀ D.visitPerm Finset.univ D.upperVisit =
      ↑(u ^ ascendingWrithe Finset.univ (v₀ :: r)) * eval₂ (Int.castRingHom R) u
        (symmetrizedAlexander (PD.ofUnoriented D.toUnorientedDiagram hD)
          (PD.ofLinkOrientation D hD)) := by
  have hl := (LinkDiagram.numCycles_visitPerm_eq_one hk v₀).2
  set U : ℤ[T;T⁻¹]ˣ := (isUnit_T (R := ℤ) 1).unit
  have hU : ∀ j : ℤ, ((U ^ j : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T j := fun j => by
    rw [unit_T_zpow, mul_one]
  have hz : conwayToAlexander Polynomial.X = (U : ℤ[T;T⁻¹]) - ↑U⁻¹ := by
    rw [conwayToAlexander_X, ← hU 1, ← hU (-1), zpow_one, zpow_neg_one]
  have key := cutDet_eq_mul U hz (g := fun c => conwayTrivialValue (c + D.numFreeCircles))
    (by rw [hl]; rfl) (fun c hc => if_neg (by omega))
    (LinkDiagram.isSkeinFunction_skeinFunction conwayTrivialValue_rule _ _)
    (D.isFlat_visitPerm hD) (by simp) hr D.upperVisit
  have key' := congrArg (eval₂ (Int.castRingHom R) u) (key.trans (congrArg (_ * ·)
    (skeinValue_eq_symmetrizedAlexander D hD (Nat.add_pos_left (Fin.pos v₀.1) _))))
  have hu : Units.map (eval₂ (Int.castRingHom R) u : ℤ[T;T⁻¹] →* R) U = u := by
    ext
    simp [U]
  rwa [map_cutDet, hu, map_mul, hU, eval₂_T] at key'

end Published3.Links.CutDeterminant
