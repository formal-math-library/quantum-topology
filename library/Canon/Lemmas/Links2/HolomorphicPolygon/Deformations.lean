import Canon.Lemmas.FloerApplications.Signs.Triangle.GluedRepresentatives
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.OverTriangle
import Canon.Lemmas.Links2.HolomorphicPolygon.EndFields
import Canon.Lemmas.Links2.HolomorphicPolygon.FrameField

/-!
# Infinitesimal deformations of a triangle

A good unknown of the operator of a triangle on the strip is, in the frame, an infinitesimal
deformation of the triangle: it is smooth up to the sides, tangent to the submanifolds there and
decays at the vertices.

## Main results

* `Published2.Links.HolomorphicPolygon.frameField_mem_deformations`: good unknowns give some.
-/

open scoped Manifold ContDiff Topology Real

open FloerAnalysis hiding triangleStrip
open HeegaardFloer hiding halfPlanePoint
open Metric Set Filter
open Complex (equivRealProdCLM)
open FarFloer.ContactIndependence (triangleStrip triangleSections IsOverTriangle cornerPoint)
open FarFloer.Signs
open FloerTheory.RectangleSigns (isFramedOn_endRegion)

noncomputable section

namespace Published2.Links.HolomorphicPolygon

open Published2.HolomorphicPolygon Published2.WhitneyPolygon

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {ψ : TriangleClass Tα Tβ Tγ x y v}
  {r : StripRep d X} {u : C(closedBall (0 : ℂ) 1, X)}

/-- The point of the disk of a point at the third end. -/
theorem stripPoint_cornerPoint {q : ℝ × ℝ} (hq : q.2 < 0) :
    stripPoint (cornerPoint q) = -Complex.I * stripPoint q :=
  stripPoint_eq_of_halfPlanePoint (FarFloer.ContactIndependence.add_one_ne_zero hq)
    (FarFloer.ContactIndependence.halfPlanePoint_cornerPoint hq)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The vector field of an unknown at the point of the disk of a point of the strip. -/
theorem frameField_stripPoint (w : ℂ → X) (ζ : ℝ × ℝ → Fin d → ℂ) {q : ℝ × ℝ}
    (hq : q ∈ triangleStrip) :
    (show Fin d → ℂ from frameField w r ζ (stripPoint q)) = r.frame q (ζ q) := by
  have h : equivRealProdCLM (stripInv (stripPoint q)) = q := by
    rw [stripPoint_eq, FloerAnalysis.stripInv_stripMap
      (by simpa [Complex.equivRealProdCLM_symm_apply] using hq.1.1)]
    exact equivRealProdCLM.apply_symm_apply q
  show r.frame (equivRealProdCLM (stripInv (stripPoint q))) _ = _
  rw [h]

/-- The vertices of the triangle. -/
theorem exp_triangleVertices :
    Complex.exp (triangleVertices.angle (Fin.castSucc 0) * Complex.I) = 1 * endPoint 1 ∧
    Complex.exp (triangleVertices.angle (Fin.castSucc 1) * Complex.I) = 1 * endPoint (-1) ∧
    Complex.exp (triangleVertices.angle (Fin.castSucc 2) * Complex.I) =
      -Complex.I * endPoint (-1) := by
  have h : Complex.exp ((-π : ℝ) * Complex.I) = -1 := by
    rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg_one]
  exact ⟨Eq.trans ModelDisk.coe_circlePt_pi_div_two (by simp [endPoint]),
    Eq.trans ModelDisk.coe_circlePt_neg_pi_div_two (by simp [endPoint]),
    Eq.trans h (by simp [endPoint])⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Decay at the vertices of the triangle. -/
theorem forall_hasVertexDecay_iff {w : ℂ → X} {ξ : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (w z)} :
    (∀ j : Fin 3, HasVertexDecay w ξ
        (Complex.exp (triangleVertices.angle j.castSucc * Complex.I))) ↔
      (∀ σ : ℤˣ, HasVertexDecay w ξ (1 * endPoint σ)) ∧
        HasVertexDecay w ξ (-Complex.I * endPoint (-1)) := by
  obtain ⟨h0, h1, h2⟩ := exp_triangleVertices
  refine ⟨fun h => ⟨fun σ => ?_, h2 ▸ h 2⟩, fun h j => ?_⟩
  · rcases Int.units_eq_one_or σ with rfl | rfl
    exacts [h0 ▸ h 0, h1 ▸ h 1]
  · fin_cases j
    exacts [h0.symm ▸ h.1 1, h1.symm ▸ h.1 (-1), h2.symm ▸ h.2]

omit [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The values of a triangle at its vertices. -/
theorem diskExtension_endPoint (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u) :
    diskExtension u (1 * endPoint 1) = v ∧ diskExtension u (1 * endPoint (-1)) = x ∧
      diskExtension u (-Complex.I * endPoint (-1)) = y := by
  have h : ∀ {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1), diskExtension u z = u ⟨z, hz⟩ :=
    fun hz => dif_pos hz
  refine ⟨?_, ?_, ?_⟩
  · rw [h (by simp [endPoint])]
    exact hu.2.2.1 _ (by simp [endPoint])
  · rw [h (by simp [endPoint])]
    exact hu.1 _ (by simp [endPoint])
  · rw [h (by simp [endPoint])]
    exact hu.2.1 _ (by simp [endPoint])

/-- **Good unknowns are infinitesimal deformations.** -/
theorem frameField_mem_deformations (hr : IsOverTriangle r K ψ)
    (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u)
    (hmap : ∀ q ∈ triangleStrip, r.map q = diskExtension u (stripPoint q))
    {ζ : ℝ × ℝ → Fin d → ℂ} (hζ : ζ ∈ triangleSections d) :
    frameField (diskExtension u) r ζ ∈
      deformations triangleVertices ![Tα, Tβ, Tγ] (diskExtension u) := by
  obtain ⟨-, hsm, hend, hcorner⟩ := mem_triangleTargets_iff.1 hζ.1
  have hfr := isFramedOn_triangle hr
  have hD := contMDiffOn_frameField hfr hmap hsm
  have hball : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ).tangent ∞ (fun z => (⟨diskExtension u z,
      frameField (diskExtension u) r ζ z⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) (ball 0 1) := by
    refine hD.mono fun z hz => ⟨ball_subset_closedBall hz, ?_⟩
    rintro ⟨j, rfl⟩
    simp [Complex.norm_exp_ofReal_mul_I] at hz
  refine ⟨⟨hD, fun j t ht => frameField_mem_tangentVectors hr hmap hζ.2 j ht⟩,
    forall_hasVertexDecay_iff.2 ⟨fun σ => ?_, ?_⟩⟩
  · refine exists_readField_le norm_one (N := 1) (isFramedOn_endRegion hfr σ) ?_ hball
      (fun q hq _ => ?_) (hend σ)
    · obtain ⟨hv, hx, -⟩ := diskExtension_endPoint hu
      rcases Int.units_eq_one_or σ with rfl | rfl
      exacts [hv.symm ▸ hr.2.2.2.2.2.2.1, hx.symm ▸ hr.2.2.2.2.2.1]
    · rw [one_mul]
      exact ⟨(hmap q (FarFloer.Signs.openStrip_subset_triangleStrip hq)).symm,
        frameField_stripPoint _ ζ (FarFloer.Signs.openStrip_subset_triangleStrip hq)⟩
  · refine exists_readField_le (by simp) (N := 1) (isFramedOn_cornerRep hr) ?_ hball
      (fun q hq hq2 => ?_) hcorner
    · exact (diskExtension_endPoint hu).2.2.symm ▸ hr.2.2.2.2.2.2.2
    · have hq0 : q.2 < 0 := by
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hq2
        linarith
      have hm := (cornerPoint_mem (TR.openStrip_subset_strip hq) hq0).1
      rw [← stripPoint_cornerPoint hq0]
      exact ⟨(hmap _ hm).symm, frameField_stripPoint _ ζ hm⟩

end Published2.Links.HolomorphicPolygon

end
