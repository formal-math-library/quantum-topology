/-
The intersections of the discs of the round circle with the opposite rays over the skew lines.
-/
import Canon.Lemmas.KnotContact.DiscWeight.UnknotCrossing
import Canon.Lemmas.Manifold.IntersectionTransport
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# The discs of the round circle and the opposite rays

The half turn about the first axis carries the skew lines to themselves and reverses their
directions, and it carries each disc over a diameter to another one.  So one of the four discs meets
the rays over the opposite directions of the skew lines, in one point and with the sign `1`.

## Main results

* `Supplements.transverse_oppositeRay`, `Supplements.intersectionNumber_oppositeRay`
-/

open scoped Manifold ContDiff

noncomputable section

namespace Supplements

open KnotContact

/-- The half turn of three-space about the first axis. -/
def axisTurn : Space ≃L[ℝ] Space :=
  (LinearIsometryEquiv.piLpCongrRight 2
    ![LinearIsometryEquiv.refl ℝ ℝ, LinearIsometryEquiv.neg ℝ,
      LinearIsometryEquiv.neg ℝ]).toContinuousLinearEquiv

theorem axisTurn_apply (q : Space) : axisTurn q = !₂[q 0, -q 1, -q 2] := by
  ext i
  fin_cases i <;> simp [axisTurn]

theorem det_axisTurn : LinearMap.det (axisTurn : Space →ₗ[ℝ] Space) = 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, axisTurn_apply]

/-- The half turn reverses the directions of the skew lines. -/
theorem lineField_axisTurn (q : Space) : lineField (axisTurn q) = -axisTurn (lineField q) := by
  rw [axisTurn_apply, axisTurn_apply]
  ext i
  fin_cases i <;> simp [lineField, lineBase]
  ring

/-- The half turn carries the discs to each other. -/
theorem discMap_neg (δ σ : ℝ) (z : ℂ) :
    discMap (-δ) (-σ) z = (axisTurn (discMap δ σ z).1, axisTurn (discMap δ σ z).2) := by
  have hr : KnotContact.realPart (discPoint (-δ) (-σ) z) =
      axisTurn (KnotContact.realPart (discPoint δ σ z)) := by
    rw [axisTurn_apply]
    ext i
    fin_cases i <;> simp [KnotContact.realPart, discPoint, neg_div]
  have hi : KnotContact.imaginaryPart (discPoint (-δ) (-σ) z) =
      axisTurn (KnotContact.imaginaryPart (discPoint δ σ z)) := by
    rw [axisTurn_apply]
    ext i
    fin_cases i <;> simp [KnotContact.imaginaryPart, discPoint, neg_div]
  have hn (v : Space) : ‖axisTurn v‖ = ‖v‖ := by
    simp [axisTurn_apply, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [discMap, quadricCovector, hr, hi, hn]

/-- The rays over the opposite directions of the skew lines. -/
def oppositeRay (b : ℝ × Space) : Phase :=
  (b.2, Real.exp b.1 • -lineField b.2)

/-- A linear automorphism with a positive determinant preserves constant orientations. -/
theorem preserves_ofModel {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (o : _root_.Orientation ℝ V (Fin (Module.finrank ℝ V))) (e : V ≃L[ℝ] V)
    (h : LinearMap.det (e : V →ₗ[ℝ] V) = 1) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, V) o).Preserves (Manifold.Orientation.ofModel 𝓘(ℝ, V) o)
      e.toDiffeomorph := fun z => Manifold.Orientation.preservesAt_ofModel_of_det_pos o (by
  rw [e.coe_toDiffeomorph, e.fderiv]
  exact one_pos.trans_eq h.symm)

/-- The half turn of the 4-cycle. -/
def rayTurn : (ℝ × Space) ≃L[ℝ] ℝ × Space :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr axisTurn

/-- The half turn of phase space. -/
def phaseTurn : Phase ≃L[ℝ] Phase :=
  axisTurn.prodCongr axisTurn

theorem phaseTurn_comp_discInterior (δ σ : ℝ) : phaseTurn.toDiffeomorph ∘ discInterior δ σ =
    discInterior (-δ) (-σ) ∘ (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)).toDiffeomorph :=
  funext fun _ => (discMap_neg δ σ _).symm

theorem phaseTurn_comp_oppositeRay :
    phaseTurn.toDiffeomorph ∘ oppositeRay = lineRay ∘ rayTurn.toDiffeomorph := by
  funext b
  refine Prod.ext rfl ?_
  show axisTurn (Real.exp b.1 • -lineField b.2) = Real.exp b.1 • lineField (axisTurn b.2)
  rw [map_smul, map_neg, lineField_axisTurn]

variable {δ σ : ℝ}

/-- The four discs are transverse to the opposite rays. -/
theorem transverse_oppositeRay (hδ : δ ^ 2 = 1) (hσ : σ ^ 2 = 1) :
    Manifold.Transverse 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × Space) 𝓘(ℝ, Phase) (discInterior δ σ) oppositeRay :=
  (Manifold.transverse_iff_of_diffeomorph (phaseTurn_comp_discInterior δ σ)
    phaseTurn_comp_oppositeRay).2
      (transverse_discInterior (by rwa [neg_sq]) (by rwa [neg_sq]))

/-- **The intersection numbers of the four discs with the opposite rays.** -/
theorem intersectionNumber_oppositeRay (hδ : δ ^ 2 = 1) (hσ : σ ^ 2 = 1)
    {o : _root_.Orientation ℝ Space (Fin (Module.finrank ℝ Space))}
    (ho : o = (Manifold.Orientation.euclidean 3).toFun 0) :
    Manifold.intersectionNumber
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) (lineBasis.orientation.prod lineBasis.orientation))
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × Space) (lineBasis.orientation.prod o))
      (Manifold.Orientation.ofModel 𝓘(ℝ, Phase) (o.prod o)) (discInterior δ σ) oppositeRay =
        if δ = -1 ∧ σ = -1 then 1 else 0 := by
  refine (Manifold.intersectionNumber_eq_of_diffeomorph (phaseTurn_comp_discInterior δ σ)
    phaseTurn_comp_oppositeRay (preserves_ofModel _ _ LinearMap.det_id) (preserves_ofModel _ _ ?_)
      (preserves_ofModel _ _ ?_)).trans ((intersectionNumber_discInterior (by rwa [neg_sq])
        (by rwa [neg_sq]) ho).trans
          (if_congr (and_congr neg_eq_iff_eq_neg neg_eq_iff_eq_neg) rfl rfl))
  · show LinearMap.det ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap (axisTurn : Space →ₗ[ℝ] Space)) = 1
    rw [LinearMap.det_prodMap, LinearMap.det_id, det_axisTurn, one_mul]
  · show LinearMap.det ((axisTurn : Space →ₗ[ℝ] Space).prodMap (axisTurn : Space →ₗ[ℝ] Space)) = 1
    rw [LinearMap.det_prodMap, det_axisTurn, one_mul]

end Supplements
