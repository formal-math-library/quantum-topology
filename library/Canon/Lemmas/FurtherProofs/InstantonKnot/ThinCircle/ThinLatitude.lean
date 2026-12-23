/-
Thin tubes about the circles of latitude: the side of the projective plane has one solution.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.CarriedSide
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.LatitudeSide
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.LatitudeSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.ScaledSide

/-!
# Thin tubes about the circles of latitude

The projective plane with the metrics of a sum along the circles of latitude has only one solution
for each of them, if the tube is thin and if the part of it which is missing is much thinner.

## Main result

* `FurtherProofs.InstantonKnot.exists_isOnlySolution_of_isLatitude`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Kirby

noncomputable section

namespace FurtherProofs.InstantonKnot

variable [MeasurableSpace ProjectivePlane] [BorelSpace ProjectivePlane]

/-- **The only solution** for a metric which belongs to a circle of latitude. -/
theorem exists_isOnlySolution_of_isLatitude :
    ∃ R₀ > 0, ∃ κ > 0, ∃ η > 0, ∃ C : ℝ, ∀ R ∈ Ioo 0 R₀, ∀ r₁ ≤ κ * R, ∀ t ∈ Ioo 0 1,
    ∀ {T : MetricFrame (𝓡 4) ProjectivePlane 4} {F : QuaternionBundle T}
      {ψ : ProjectivePlane ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ ProjectivePlane} (U : FlatTube T Real.pi 1 (-1) (2 * R)),
      IsLatitude F U.gauge ψ t R →
      (∀ v : ℝ × EuclideanSpace ℝ (Fin 3), ‖v.2‖ < 2 * R → ψ (U.map v) = latitudeMap t v) →
      ∀ r ∈ Ioc 0 (Real.sin (Real.pi * t) / 2), ∃ B, U.IsOnlySolution F
        (fun A p => latitudeScale t • U.circleTerm F R r A p) B (R / 4) r₁ η C
          (Real.pi * t) := by
  obtain ⟨R₀, hR₀, κ, hκ, η, hη, C, h⟩ := exists_isOnlySolution_latitude
  refine ⟨min R₀ (1 / 32), lt_min hR₀ (by norm_num), min κ (1 / 16), lt_min hκ (by norm_num), η, hη,
    C, fun R hR r₁ hr₁ t ht {T F ψ} U hψ hU r hr => ?_⟩
  obtain ⟨G₀, G, hG₀, hG, hψG⟩ := hψ.exists_isIsometry
  obtain ⟨V, hV, hVc, hVt⟩ := hψ.exists_isCovered
  have hR' : R < 1 / 32 := hR.2.trans_le (min_le_right _ _)
  obtain ⟨U₀, h1, h2⟩ := hG₀.exists_flatTube ht hR'
  have h3 := h R ⟨hR.1, hR.2.trans_le (min_le_left _ _)⟩ t ht G₀ hG₀ U₀ h1 h2 r hr
  have hl : 0 < latitudeScale t := mul_pos (mul_pos four_pos ht.1) (sub_pos.2 ht.2)
  have hs := Real.sqrt_pos.2 hl
  obtain ⟨U₁, h4, h5, h6⟩ := h3.exists_of_smul hs hG
  rw [Real.sq_sqrt hl.le] at h6
  have hc : √(latitudeScale t) / √(latitudeScale t) = 1 := div_self hs.ne'
  revert U₁
  rw [hc]
  intro U₁ h4 h5 h6
  have hκR : min κ (1 / 16) * R ≤ κ * R := mul_le_mul_of_nonneg_right (min_le_left _ _) hR.1.le
  have h7 : min κ (1 / 16) * R ≤ 1 / 16 * R := mul_le_mul_of_nonneg_right (min_le_right _ _) hR.1.le
  refine FlatTube.IsOnlySolution.exists_of_isIsometry (ψ := ψ.toHomeomorph) Real.pi_pos hR.1
    (by linarith [hR.1]) (by linarith [hR.1]) (by linarith [hR.1])
    { h6 with isDetermined := fun h8 h9 => h6.isDetermined h8 (h9.trans (hr₁.trans hκR)) }
    hψG hV hVc U (fun v hv => (hU v hv.2).trans ?_) ?_
  · rw [h4, h2]
  · rintro _ ⟨v, hv, rfl⟩ p
    have hv' : ‖v.2‖ < 2 * R := lt_of_le_of_lt hv (by linarith [hR.1])
    rw [h5, h1]
    refine hVt _ p ?_
    rw [hU v hv']
    have h8 : ‖v.2‖ < 1 / 8 := by linarith
    refine ⟨latitudeMap_mem_source ht h8 v.1, ?_⟩
    exact (congrArg norm (latitudeCoord_latitudeMap ht h8 v.1)).trans_le hv

end FurtherProofs.InstantonKnot
