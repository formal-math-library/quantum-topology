/-
Coordinates of the cylinder over a surface round the banded points.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.SectorLinks
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.WindowLevels
import Canon.Lemmas.Manifold3.FlatCrossing
import Canon.Lemmas.FurtherNotions.QuantumAction.Squeeze
import Canon.Lemmas.Skein.SurfaceChart

/-!
# Coordinates round a banded point

Coordinates of a surface give coordinates of the cylinder over it, in which the second axis runs
down along the line of the thickened surface.  In the coordinates round the interval of a banded
point the strips of pictures are flat.

## Main definitions

* `FurtherNotions.PointAction.spotMap e`: the coordinates of the cylinder.

## Main results

* `FurtherNotions.PointAction.isPositiveEmbedding_spotMap`
-/

open BordismB Function Set
open Canon.BHMVPlanar (slabMap)
open Canon.Skein (IsPositiveEmbedding)
open Canon.Skein.BoxAlgebra (flatPt)
open Canon.Skein.LineKink (Space)
open GilmerMasbaum
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.PointAction

variable {S : ClosedOrientedManifold 2} {e : EuclideanSpace ℝ (Fin 2) → S.carrier}

/-- The change of coordinates of space which turns the second axis into the third one, upside
down. -/
def spotTurn (p : Space) : Space := !₂[(p 0 - 3) / (3 / 2), p 2 - 1 / 2, 7 / 2 - p 1]

/-- The coordinates of the cylinder over a surface given by coordinates `e` of the surface: the
first and the third coordinate of space are those of the surface, the second one goes down along
the thickened surface. -/
def spotMap (e : EuclideanSpace ℝ (Fin 2) → S.carrier) (p : Space) : (cylinder S).carrier :=
  QuantumAction.squeeze S (e !₂[(p 0 - 3) / (3 / 2), p 2 - 1 / 2], 7 / 2 - p 1)

/-- The change of coordinates is smooth. -/
theorem contDiff_spotTurn : ContDiff ℝ ∞ spotTurn := by
  refine contDiff_euclidean.2 fun i => ?_
  have h : ∀ k : Fin 3, ContDiff ℝ ∞ fun p : Space => p k := fun k =>
    (EuclideanSpace.proj k : Space →L[ℝ] ℝ).contDiff
  fin_cases i
  exacts [((h 0).sub contDiff_const).div_const _, (h 2).sub contDiff_const,
    contDiff_const.sub (h 1)]

/-- The change of coordinates preserves the orientation. -/
theorem preserves_spotTurn :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) spotTurn := by
  intro x
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  have hd : ∀ v : Space, fderiv ℝ spotTurn x v = !₂[v 0 / (3 / 2), v 2, -v 1] := fun v => by
    have h := contDiff_spotTurn.differentiable (by simp) x
    have hi : ∀ (k : Fin 3) (D : Space →L[ℝ] ℝ), HasFDerivAt (fun z => spotTurn z k) D x →
        fderiv ℝ spotTurn x v k = D v := fun k D hD =>
      congrArg (fun T : Space →L[ℝ] ℝ => T v)
        (((EuclideanSpace.proj k : Space →L[ℝ] ℝ).hasFDerivAt.comp x h.hasFDerivAt).unique hD)
    have hp : ∀ k : Fin 3, HasFDerivAt (fun p : Space => p k)
        (EuclideanSpace.proj k : Space →L[ℝ] ℝ) x := fun k =>
      (EuclideanSpace.proj k : Space →L[ℝ] ℝ).hasFDerivAt
    ext k
    fin_cases k
    · refine (hi 0 _ (((hp 0).sub_const 3).mul_const (3 / 2 : ℝ)⁻¹)).trans ?_
      simp [div_eq_mul_inv, mul_comm]
    · exact hi 1 _ ((hp 2).sub_const _)
    · exact hi 2 _ ((hp 1).const_sub _)
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  simp [Module.Basis.toMatrix_apply, hd]

/-- The coordinates of the cylinder are smooth. -/
theorem contMDiff_spotMap (he : ContMDiff (𝓡 2) (𝓡 2) ∞ e) :
    ContMDiff (𝓡 3) (𝓡∂ (2 + 1)) ∞ (spotMap e) :=
  (QuantumAction.contMDiff_squeeze S).comp ((he.prodMap contMDiff_id).comp
    (Skein.isOrientedBall_splitEuclidean.1.comp contDiff_spotTurn.contMDiff))

/-- The coordinates of the cylinder preserve the orientation when those of the surface do. -/
theorem preserves_spotMap (he : ContMDiff (𝓡 2) (𝓡 2) ∞ e)
    (ho : (Manifold.Orientation.euclidean 2).Preserves S.orientation e) :
    (Manifold.Orientation.euclidean 3).Preserves (cylinder S).orientation (spotMap e) := fun p => by
  have h1 := Skein.isOrientedBall_splitEuclidean.1.comp contDiff_spotTurn.contMDiff
  have h2 := he.prodMap (contMDiff_id (I := 𝓘(ℝ, ℝ)) (M := ℝ))
  have h3 : ((Manifold.Orientation.euclidean 2).prod Manifold3.realLine).Preserves
      (S.orientation.prod Manifold3.realLine) (Prod.map e id) :=
    Manifold.Orientation.Preserves.prodMap ho (Manifold.Orientation.Preserves.id _)
      (he.mdifferentiable (by simp)) mdifferentiable_id
  exact Manifold.Orientation.PreservesAt.comp (QuantumAction.preserves_squeeze S _)
    (Manifold.Orientation.PreservesAt.comp (h3 _)
      (Manifold.Orientation.PreservesAt.comp (Skein.preserves_splitEuclidean _)
        (preserves_spotTurn p) (Skein.isOrientedBall_splitEuclidean.1.mdifferentiable (by simp) _)
        (contDiff_spotTurn.contMDiff.mdifferentiable (n := ∞) (by simp) _))
      (h2.mdifferentiable (by simp) _) (h1.mdifferentiable (by simp) _))
    ((QuantumAction.contMDiff_squeeze S).mdifferentiable (by simp) _)
    ((h2.comp h1).mdifferentiable (by simp) _)

/-- The coordinates of the cylinder are injective when those of the surface are. -/
theorem injective_spotMap (hi : Injective e) : Injective (spotMap e) := fun p q h => by
  obtain ⟨h1, h2⟩ := Prod.mk.inj (QuantumAction.injective_squeeze S h)
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) (hi h1)
  have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) (hi h1)
  ext k
  fin_cases k
  · simpa using h0
  · simpa using h2
  · simpa using h3

/-- **The coordinates of the cylinder are positive.** -/
theorem isPositiveEmbedding_spotMap (he : ContMDiff (𝓡 2) (𝓡 2) ∞ e) (hi : Injective e)
    (ho : (Manifold.Orientation.euclidean 2).Preserves S.orientation e) :
    IsPositiveEmbedding (cylinder S).toOther.orientation
      ((cylinder S).toOtherDiffeomorph ∘ spotMap e) := by
  have h1 : Canon.IsOrientationPreserving (Canon.standardOrientation 3)
      (cylinder S).orientation.toOther (spotMap e) := by
    rw [← Manifold.Orientation.toOther_euclidean]
    exact (Manifold.Orientation.preserves_toOther_iff _ _ _).2 (preserves_spotMap he ho)
  exact Canon.Skein.isPositiveEmbedding_of_isOrientationPreserving
    ((cylinder S).toOtherDiffeomorph.contMDiff.comp (contMDiff_spotMap he))
    ((cylinder S).toOtherDiffeomorph.injective.comp (injective_spotMap hi))
    ((cylinder S).isOrientationPreserving_toOtherDiffeomorph.comp h1
      ((cylinder S).toOtherDiffeomorph.mdifferentiable (by simp))
      ((contMDiff_spotMap he).mdifferentiable (by simp)))

/-- The level of a point of the coordinates. -/
theorem cylinderDiffeomorph_spotMap (p : Space) :
    ((cylinderDiffeomorph S (spotMap e p)).1 : ℝ) = Real.sigmoid (7 / 2 - p 1) ∧
      (cylinderDiffeomorph S (spotMap e p)).2 = e !₂[(p 0 - 3) / (3 / 2), p 2 - 1 / 2] := by
  have h : cylinderDiffeomorph S (spotMap e p) =
      (projIcc 0 1 zero_le_one (Real.sigmoid (7 / 2 - p 1)),
        e !₂[(p 0 - 3) / (3 / 2), p 2 - 1 / 2]) := (cylinderDiffeomorph S).apply_symm_apply _
  rw [h]
  exact ⟨congrArg Subtype.val (projIcc_of_mem zero_le_one
    (Ioo_subset_Icc_self (QuantumAction.sigmoid_mem_Ioo (7 / 2 - p 1)))), rfl⟩

/-- Coordinates of the cylinder given by disjoint coordinates of the surface are disjoint. -/
theorem disjoint_range_spotMap {e' : EuclideanSpace ℝ (Fin 2) → S.carrier}
    (h : Disjoint (range e) (range e')) : Disjoint (range (spotMap e)) (range (spotMap e')) := by
  rw [disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  exact h.notMem_of_mem_left (mem_range_self _)
    ⟨_, (cylinderDiffeomorph_spotMap q).2.symm.trans (hq ▸ (cylinderDiffeomorph_spotMap p).2)⟩

/-- The coordinates of the cylinder take inner points. -/
theorem isInteriorPoint_spotMap (p : Space) : (𝓡∂ (2 + 1)).IsInteriorPoint (spotMap e p) :=
  isInteriorPoint_of_level ((cylinderDiffeomorph_spotMap p).1 ▸ QuantumAction.sigmoid_mem_Ioo _)

/-- Levels of the strips of pictures which run, in the middle, along the line of the thickened
surface. -/
theorem exists_spotLevels :
    ∃ θ, IsPictureLevels θ 1 ∧ ∀ v ∈ Icc (-22 : ℝ) 22, θ v = Real.sigmoid (7 / 2 - v) := by
  refine exists_isPictureLevels ((contDiff_sigmoid.of_le le_top).comp
    (contDiff_const.sub contDiff_id)) (fun v => ?_) fun v => QuantumAction.sigmoid_mem_Ioo _
  rw [deriv_comp_const_sub]
  exact neg_neg_of_pos (QuantumAction.deriv_sigmoid_pos _)

section Points

variable {S : ExtendedSurface} {P : WRT.BandedPoints S} {θ : ℝ → ℝ}
  {E : Fin P.count → EuclideanSpace ℝ (Fin 2) → S.surface.carrier}

/-- In the coordinates round a banded point the strip of pictures is flat. -/
theorem spotMap_flatPt (hθ : IsPictureLevels θ 1)
    (hθτ : ∀ v ∈ Icc (-22 : ℝ) 22, θ v = Real.sigmoid (7 / 2 - v)) {i : Fin P.count}
    (hE : ∀ t ∈ Icc (-1 : ℝ) 1, E i !₂[t, 0] = P.interval i t) {z : ℝ × ℝ}
    (hz : z ∈ Icc (3 / 2 : ℝ) (9 / 2) ×ˢ Icc (-22 : ℝ) 22) :
    spotMap (E i) (slabMap id (flatPt z)) = pictureChart P θ i z := by
  obtain ⟨c1, c2⟩ := pictureChart_coords (P := P) hθ i (p := z)
    ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
  obtain ⟨s1, s2⟩ := cylinderDiffeomorph_spotMap (e := E i) (slabMap id (flatPt z))
  rw [slabMap_flatPt] at s1 s2 ⊢
  refine cylinder_ext (s1.trans ((hθτ _ hz.2).symm.trans c1.symm)) (s2.trans (Eq.trans ?_ c2.symm))
  rw [← hE _ (window_arg_mem hz.1)]
  simp

/-- The coordinates round the banded points meet the strips of pictures flat. -/
theorem eq_of_spotMap_eq (hθ : IsPictureLevels θ 1) (hEi : ∀ i, Injective (E i))
    (hEd : Pairwise fun i j => Disjoint (range (E i)) (range (E j)))
    (hE : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, E i !₂[t, 0] = P.interval i t) {i j : Fin P.count}
    {z : ℝ × ℝ} (hz : z ∈ pictureWindow) {p : Space} (h : spotMap (E j) p = pictureChart P θ i z) :
    j = i ∧ p 0 = z.1 ∧ p 2 = 1 / 2 ∧ θ z.2 = Real.sigmoid (7 / 2 - p 1) := by
  obtain ⟨c1, c2⟩ := pictureChart_coords (P := P) hθ i hz.2
  obtain ⟨s1, s2⟩ := cylinderDiffeomorph_spotMap (e := E j) p
  rw [h] at s1 s2
  have h2 := s2.symm.trans (c2.trans (hE i _ (window_arg_mem hz.1)).symm)
  obtain rfl : j = i := by
    by_contra hne
    exact (hEd hne).notMem_of_mem_left (mem_range_self _) ⟨_, h2.symm⟩
  have e := hEi j h2
  have e0 : (p 0 - 3) / (3 / 2) = (z.1 - 3) / (3 / 2) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e
  have e1 : p 2 - 1 / 2 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) e
  exact ⟨rfl, by linarith, by linarith, c1.symm.trans s1⟩

end Points

end FurtherNotions.PointAction

end
