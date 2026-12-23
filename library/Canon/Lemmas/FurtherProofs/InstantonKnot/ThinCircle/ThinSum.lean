/-
Existence of sums along the circles of latitude with a thin tube.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.ExistsLatitudeSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.ThinLatitude

/-!
# Sums with a thin tube

If the radii of the tubes are well chosen, then for each circle of latitude there is one solution on
the side of the projective plane.

## Main result

* `FurtherProofs.InstantonKnot.exists_isThin`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Kirby

noncomputable section

namespace FurtherProofs.InstantonKnot

open Circuit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]

/-- **Sums with a thin tube.**  There are radii such that each sum of a cylinder and the projective
plane with tubes of these radii has metrics and terms for all circles of latitude, and such that the
tubes are thin. -/
theorem exists_isThin (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    [BoundarylessManifold I M] [MeasurableSpace ProjectivePlane] [BorelSpace ProjectivePlane] :
    ∃ ρ : Fin 3 → ℝ, 0 < ρ 0 ∧ ρ 0 < ρ 1 ∧ 2 * ρ 1 ≤ ρ 2 ∧ ρ 2 < 1 / 16 ∧
      ∀ [MeasurableSpace M] [BorelSpace M] {N : SliceDatum (𝓡 3)} {T : MetricFrame I M 4}
        {F : QuaternionBundle T} {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N} {b : ℝ}
        {V : ProjectivePlane → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
        (S : CircleSum N.Slice ProjectivePlane M (latitudeMap (1 / 2)) Real.pi), S.radius = ρ →
        N.bundle.toMetricBundle.cylinder.IsIdentification F.toMetricBundle S.outer →
        latitudeFrame.IsPositive T S.inner → (∀ x p q, V x (p * q) = V x p * V x q) →
        latitudeBundle.IsCovered F.toMetricBundle S.inner V →
        (∀ p, (W.endAt (.inl 0)).map p = S.outer (p.1 - 1, p.2)) →
        (∀ p, (W.endAt (.inr 0)).map p = S.outer (p.1 + 1, p.2)) → S.size 2 < 1 → S.size 2 < b →
        DependsOn N.term.majorant.toFun (S.tube '' {p | ‖p.2‖ ≤ b})ᶜ →
        ∃ (r : ℝ) (hr : S.radius 0 < r) (hr' : r < S.radius 1)
          (hu : IsClosed (latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ r})) (D : LatitudeSum W),
          D.sum = S.shrink le_rfl (S.strictMono_size (by decide)) hr.le hr' hu ∧ D.IsThin ∧
            (∀ c, ∀ C ⊆ (latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ D.width})ᶜ,
              (D.family c).IsOff (D.sum.inner '' C)) ∧
            (∀ c, (D.family c).IsInside
              (S.inner '' (latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ S.radius 2})ᶜ)) ∧
            ∃ r₀ > 0, r₀ < r ∧ ∃ (hu₀ : IsClosed (latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ r₀}))
              (f : (Fin 3 → ℝ) → ℝ), D.IsJoined (S.inner.restrOpen _ hu₀.isOpen_compl) V
                fun p => f fun j => share j p := by
  obtain ⟨R₀, hR₀, θ, hθ, η, hη, C, hsol⟩ := exists_isOnlySolution_of_isLatitude
  obtain ⟨R₁, hR₁, hG⟩ := exists_isFrozen one_pos
  obtain ⟨R₂, hR₂, φ, hφ⟩ := exists_isLatitudeMotion
  -- the radii of the tubes
  obtain ⟨w, h0, hw⟩ := exists_between (lt_min (lt_min hR₀ hR₁) (lt_min (div_pos hR₂ four_pos)
    (by norm_num : (0 : ℝ) < 1 / 32)))
  obtain ⟨⟨hw₀, hw₁⟩, hw₂, hw₃⟩ := by simpa only [lt_min_iff] using hw
  obtain ⟨r₁, hr₁, hr⟩ := exists_between (lt_min (lt_min (mul_pos hθ h0)
    (mul_pos (thinRatio_pos (𝓡 4) ProjectivePlane η C) (div_pos h0 four_pos)))
      (div_pos h0 (by norm_num : (0 : ℝ) < 256)))
  obtain ⟨⟨hrθ, hrC⟩, hrw⟩ := by simpa only [lt_min_iff] using hr
  refine ⟨![r₁ / 4, w / 16, w / 8], by simpa, by simp; linarith, by simp; linarith,
    by simp; linarith, fun {_ _ N T F W b V} S hSρ hS hV0 hVm hVF hWo hWo' hS1 hSb hN => ?_⟩
  have hρ0 : S.radius 0 = r₁ / 4 := congrFun hSρ 0
  have hρ1 : S.radius 1 = w / 16 := congrFun hSρ 1
  have hρ2 : S.radius 2 = w / 8 := congrFun hSρ 2
  have hr₀ : S.radius 0 < r₁ / 2 := by linarith
  have hr₁' : r₁ / 2 < S.radius 1 := by linarith
  obtain ⟨hu, D, hDw, hDS, hoff, h1⟩ := S.exists_latitudeSum hS hV0 hVm hVF hWo hWo' hS1 hSb hN
    { hφ with apply_latitudeMap := fun ht _ hv =>
        hφ.apply_latitudeMap ht (hv.trans (by linarith : 4 * w ≤ R₂)) }
    h0 hw₃ (fun t ht => (hG w ⟨h0, hw₁⟩ t ht).imp fun _ h => h.1) (by linarith) hr₀ hr₁'
  have hs (s : ℝ) : s.sigmoid ∈ Ioo 0 1 := ⟨s.sigmoid_pos, s.sigmoid_lt_one⟩
  refine ⟨r₁ / 2, hr₀, hr₁', hu, D, hDS, ⟨r₁, ?_, ?_, η, hη, C, hDw ▸ hrC.le, fun s r hr => ?_⟩,
    hDw ▸ hoff, h1⟩
  · exact hDS ▸ half_lt_self hr₁
  · exact hDS ▸ (show 16 * r₁ < S.radius 1 by linarith)
  · refine hsol D.width ⟨hDw ▸ h0, hDw ▸ hw₀⟩ r₁ (hDw ▸ hrθ.le) _ (hs s) (D.tube s)
      (D.gauge_tube s ▸ D.isLatitude s) (fun v hv => ?_) r hr
    rw [D.map_tube]
    exact D.isLatitudeMotion.apply_latitudeMap (hs s) (by linarith)

end FurtherProofs.InstantonKnot
