/-
The projective plane off a tube about a circle of latitude.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.LatitudeRigid
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.LatitudeStabilizer
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.OnlySolution
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Sides
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Solution

/-!
# The projective plane with a tube about a circle of latitude

The connection on the projective plane which is flat in a thin tube about a circle of latitude is
the only solution of the equation with the term of the parallel circles, also if a thinner tube is
missing.

## Main result

* `FurtherProofs.InstantonKnot.exists_isOnlySolution_latitude`
-/

open scoped Manifold Topology
open Set Manifold MeasureTheory Kirby

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **The plane with the tube about a circle of latitude** has only one solution. -/
theorem exists_isOnlySolution_latitude [MeasurableSpace ProjectivePlane]
    [BorelSpace ProjectivePlane] :
    ∃ R₀ > 0, ∃ κ > 0, ∃ η > 0, ∃ C : ℝ, ∀ R ∈ Ioo 0 R₀, ∀ t ∈ Ioo 0 1,
    ∀ G : latitudeFrame.Stretch, IsFrozen t R G →
    ∀ U : FlatTube (latitudeFrame.stretch G) Real.pi √(latitudeScale t) (-1) (2 * R),
      U.gauge = (none : latitudeCover.Index) → U.map = latitudeMap t →
      ∀ r ∈ Ioc 0 (Real.sin (Real.pi * t) / 2),
        U.IsOnlySolution (latitudeBundle.stretch G) (U.circleTerm (latitudeBundle.stretch G) R r)
          (latitudeConnection G t R) (R / 4) (κ * R) η C (Real.pi * t) := by
  obtain ⟨R₁, hR₁, η, hη, C, hC⟩ := exists_isRigid_latitude
  obtain ⟨R₂, hR₂, h₂⟩ := exists_selfDualCurvature_add_eq_zero
  obtain ⟨κ, hκ, h₃⟩ := FlatTube.exists_eq_of_solution (𝓡 4) ProjectivePlane η C hη
  refine ⟨min (min R₁ R₂) (1 / 32), by positivity, κ / 4, by positivity, η, hη, C,
    fun R hR t ht G hG U hU hU' r hr => ?_⟩
  obtain ⟨h0, h1⟩ := hR
  obtain ⟨h1, h2⟩ := lt_min_iff.1 h1
  obtain ⟨h1, h3⟩ := lt_min_iff.1 h1
  have hl : 0 < √(latitudeScale t) :=
    Real.sqrt_pos.2 (mul_pos (mul_pos four_pos ht.1) (sub_pos.2 ht.2))
  have hB := isConnection_latitudeConnection (G := G) ht ⟨h0, h2⟩
  have hU₁ := hC R ⟨h0, h1⟩ t ht G hG U hU hU' r hr
  exact {
    toIsRigid := hU₁
    equation_eq_zero := fun x i => h₂ R ⟨h0, h3⟩ t ht G hG U hU hU' r hr i x
    integral_chargeDensity := integral_chargeDensity_latitudeBundle G hB
    isDetermined := fun {s} hs hs' A hA hs'' hq => h₃ hU₁ (by linarith [Real.pi_gt_three]) hl
      (by linarith) hs (hs'.trans_eq (by ring)) hA hs'' hq
    re_holonomy := fun {v} hv => by
      rw [hG.holonomy_eq U hU hU' ht ⟨h0, h2⟩ (hv.trans (by linarith))]
    exists_extension := fun {σ σ' w} hσ hσσ' hσ' hw => by
      have hT : tubeDomain σ σ' ⊆ tubeDomain (-1) (2 * R) := fun v hv =>
        ⟨by linarith [hv.1], by linarith [hv.2]⟩
      have hv₀ : ((0 : ℝ), EuclideanSpace.single (0 : Fin 3) ((σ + σ') / 2)) ∈
          tubeDomain σ σ' := by
        have h : ‖EuclideanSpace.single (0 : Fin 3) ((σ + σ') / 2)‖ = (σ + σ') / 2 := by
          rw [PiLp.norm_single, Real.norm_of_nonneg (by linarith)]
        exact ⟨by linarith [h], by linarith [h]⟩
      obtain ⟨g, hg, hgw, hgB⟩ := hG.exists_gaugeTransform_eq_self U hU hU' ht ⟨h0, h2⟩
        (v := (0, EuclideanSpace.single (0 : Fin 3) ((σ + σ') / 2)))
        (by linarith [hv₀.2]) (U.isOpen_image hl.ne' (isOpen_tubeDomain σ σ') hT)
        ((isPreconnected_tubeDomain hσ).image _ fun v hv =>
          (U.contMDiffAt_map (hT hv)).continuousAt.continuousWithinAt)
        (fun s => mem_image_of_mem _ hv₀) (w := w)
        (by rintro _ ⟨v, hv, rfl⟩; exact (hw v hv).1)
        (by rintro _ ⟨v, hv, rfl⟩; exact (hw v hv).2.1)
        (by rintro _ ⟨v, hv, rfl⟩; exact (hw v hv).2.2)
      exact ⟨g, hg, hgB, fun v hv => hgw (mem_image_of_mem _ hv)⟩ }

end FurtherProofs.InstantonKnot
