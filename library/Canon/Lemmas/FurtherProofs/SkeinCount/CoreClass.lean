/-
The core circle of the annulus in the skein.
-/
import Canon.Lemmas.Homfly.Annulus.CoreNotTrivial
import Canon.Lemmas.Homfly.PlaneValue.OfFramedLink
import Canon.Lemmas.Homfly.Satellite.CoreValue
import Canon.Lemmas.Homfly.Satellite.TubeExistence
import Canon.Lemmas.Knot.PlaneFraming
import Canon.Lemmas.FurtherProofs.SkeinCount.TwistedFraming
import Canon.Lemmas.FurtherProofs.SkeinCount.UnknotSatellite

/-!
# The core circle of the annulus

## Main results

* `SkeinCount.mk_coreCircle_ne_smul_empty`: it is no multiple of the empty link.
-/

noncomputable section

open Set Homfly

namespace SkeinCount

variable {R : Type*} [CommRing R] {v : Rˣ} {z c : R}

/-- If the core circle of the annulus is a multiple of the empty link, so is each framed knot. -/
theorem mk_ofFramedLink_eq_smul_empty
    (h : ClosedSkein.mk 1 v z Annulus.coreCircle =
      c • ClosedSkein.mk 1 v z (ClosedLink.empty Annulus.region))
    (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) :
    ClosedSkein.mk 1 v z (ofFramedLink K) = c • ClosedSkein.mk 1 v z (ClosedLink.empty univ) := by
  obtain ⟨E, hE⟩ := exists_isTubularFamily K
  rw [← pushMap_core_eq_mk 1 v z hE _ (points_ofFramedLink K), Annulus.braidClosure_one_strand, h]
  have h2 := (ClosedSkein.pushMap hE.isEmbeddingFamily 1 v z).map_smul_univ (fun _ => c)
    fun _ => ClosedSkein.mk 1 v z (ClosedLink.empty Annulus.region)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, ClosedSkein.pushMap_mk] at h2
  refine h2.trans (congrArg (c • ·) (congrArg (fun q => ClosedSkein.proj univ 1 v z
    (Finsupp.single q 1)) (IsSurfaceTangle.mk_eq_of_points_eq _ _ ?_)))
  refine (hE.isEmbeddingFamily.points_pushUnion fun _ =>
    (ClosedLink.empty Annulus.region).2).trans ?_
  simp [ClosedLink.empty, FramedCurves.points]

/-- **The core circle of the annulus is no multiple of the empty link.** -/
theorem mk_coreCircle_ne_smul_empty [IsDomain R] (hz : IsUnit z) (hv : (v : R) ^ 2 ≠ 1) (c : R) :
    ClosedSkein.mk 1 v z Annulus.coreCircle ≠
      c • ClosedSkein.mk 1 v z (ClosedLink.empty Annulus.region) := by
  intro h
  have h1 := mk_ofFramedLink_eq_smul_empty h Knot.verticalCircle
  have h2 := mk_ofFramedLink_twist v hz Knot.verticalCircle 1
  rw [mk_ofFramedLink_eq_smul_empty h, h1, smul_smul, zpow_one] at h2
  have h3 := z_smul_mk_eq_of_points_eq 1 v z (ofFramedLink Knot.verticalCircle) (by
    have hv : (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) = vertical := by
      ext i
      fin_cases i <;> simp [vertical]
    rw [points_ofFramedLink, trivialCircle, ← hv]
    exact iUnion_const (ι := Fin 1) (framedPointsOn (Knot.unknot 0) (fun _ => _) univ))
  rw [h1, smul_smul] at h3
  have h4 := smul_empty_injective hz h2
  have h5 := smul_empty_injective hz h3
  have h6 : (v : R) * ↑v⁻¹ = 1 := v.mul_inv
  have h7 : c * (1 - ↑v⁻¹) = 0 := by linear_combination h4
  rcases mul_eq_zero.1 h7 with h | h
  · exact hv (by linear_combination h6 + (v : R) * (h5 - z * h))
  · exact hv (by linear_combination (v + 1 : R) * (h6 + v * h))

end SkeinCount
