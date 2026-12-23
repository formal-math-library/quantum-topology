/-
Links bounding disjoint discs and round circles.
-/
import Canon.Bridge.Proofs.Kirby.DotUnlink
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Bridge.Proofs.QuantumLie.IsotopicVia
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Births.SpatialDiagram
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Closed.Discs
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Handlebody.StandardPosition.Moves
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.SpatialMoves
import Canon.Lemmas.Knot.UnitUnlink
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Presentation.RoundCircles

/-!
# Unlinks in space and round circles

A link of the sphere whose components bound disjoint discs is isotopic to the unit circles of a
plane, so two such links are isotopic.  The round circles over different centres bound disjoint
discs, so a framed link in space with framings zero and this property is isotopic to them.

## Main results

* `HandleCalculus.isotopicB_toSphere_unlink`
* `HandleCalculus.exists_discs_roundFramedLink`
* `HandleCalculus.isIsotopic_roundFramedLink`
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff
open Canon (SpatialFramedLink toSphereThree unitPoint)

namespace HandleCalculus

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {n : ℕ}

/-- Components with disjoint spanning discs make the link of the unit circles. -/
theorem isotopicB_toSphere_unlink (L : Knot.Link (𝓡 3) S3 n)
    (hd : ∃ Δ, IsSpanningDiscFamily L univ Δ) : L.IsotopicB (Knot.unlink n).toSphere := by
  obtain ⟨L', c, hL, hc, -, hdot⟩ := exists_isotopicB_roundDots L hd
  exact hL.trans (Kirby.isotopicB_toSphere_of_dotCircles (fun i => hc i trivial)
    (fun i t => hdot i trivial t) fun i t => congrFun (Knot.unlinkCurve_eq_xyCircle i) t)

variable {A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)} {c : Fin n → ℂ} {δ : ℝ}

/-- The round circles bound disjoint discs in the sphere. -/
theorem exists_discs_roundFramedLink (h : IsCircleSystem A c δ) :
    ∃ Δ, IsSpanningDiscFamily (spatialLink (roundFramedLink h)).toLink univ Δ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 :=
    ⟨Manifold.sphereEquiv A, (Manifold.contMDiff_sphereEquiv A).of_le le_top,
      (Manifold.contMDiff_sphereEquiv A.symm).of_le le_top⟩
  set L₀ : Knot.Link (𝓡 3) S3 n := (spatialLink (roundFramedLink h)).toLink.mapDiffeo g.symm
  have hL : ∀ i t, (L₀ i t : EuclideanSpace ℝ (Fin 4)) =
      Kirby.overDisc ((Circle.exp t : ℂ), c i) := fun i t => by
    show A.symm (Knot.stereoInv (roundTube A c δ i ((2 * Real.pi)⁻¹ * t, 0)) :
      EuclideanSpace ℝ (Fin 4)) = _
    rw [← Knot.toSphereThree_eq_stereoInv, h.toSphereThree_roundTube,
      A.symm_apply_apply, Cerf.squash_zero, smul_zero, add_zero, unitPoint,
      mul_inv_cancel_left₀ Real.two_pi_pos.ne']
  have hi : (Knot.unlink n).toSphere.IsotopicB L₀ :=
    (Kirby.isotopicB_toSphere_of_dotCircles (fun i => by linarith [h.norm_add_lt i, h.pos]) hL
      fun i t => congrFun (Knot.unlinkCurve_eq_xyCircle i) t).symm
  obtain ⟨Δ, hΔ, hdis⟩ := exists_discs_of_isotopicB (exists_discs_unlink n) (Equiv.refl _)
    (fun _ => false) ((Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun _ _ => rfl)).trans hi)
  refine ⟨fun i => g ∘ Δ i, fun i _ => ?_, fun i _ l _ hil => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hΔ i trivial
    refine ⟨g.contMDiff.comp h1, g.injective.comp_injOn h2, fun z hz => ?_, fun t => ?_⟩
    · rw [mfderiv_comp z (g.contMDiff.mdifferentiableAt (by simp))
        (h1.mdifferentiableAt (by simp))]
      exact ((g.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv
        (by simp)).injective.comp (h3 z hz)
    · exact (congrArg g (h4 t)).trans (g.apply_symm_apply _)
  · simp only [image_comp]
    exact disjoint_image_of_injective g.injective (hdis i trivial l trivial hil)

/-- A framed link with framings zero whose components bound disjoint discs is isotopic to round
circles. -/
theorem isIsotopic_roundFramedLink {F : SpatialFramedLink} {c : Fin F.numComponents → ℂ}
    (hF : ∀ i, F.framingNumber i = 0)
    (hd : ∃ Δ, IsSpanningDiscFamily (spatialLink F).toLink univ Δ) (h : IsCircleSystem A c δ) :
    F.IsIsotopic (roundFramedLink h) :=
  ⟨_, Knot.IntFramedLink.isIsotopicVia_of_isotopicB_toLink (F := F) (G := roundFramedLink h)
    (a := Equiv.refl _) (b := Equiv.refl _)
    ((isotopicB_toSphere_unlink _ hd).trans
      (isotopicB_toSphere_unlink _ (exists_discs_roundFramedLink h)).symm)
    fun k => (hF k).trans (framingNumber_roundFramedLink h k).symm⟩

end HandleCalculus

end
