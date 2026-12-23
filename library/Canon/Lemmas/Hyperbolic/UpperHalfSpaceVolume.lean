/-
The two upper half-space models of hyperbolic 3-space have the same volume.
-/
import Canon.Geometry.Hyperbolic.IdealTetrahedron
import Canon.Hyperbolic.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The volume of the two upper half-space models

* `UpperHalfSpace.map_hyperbolicMeasure`: the models `UpperHalfSpace ⊆ ℝ³` and
  `Hyperbolic.UpperHalfSpace ⊆ ℂ × ℝ` of hyperbolic 3-space have the same volume.
-/

open MeasureTheory Set

namespace UpperHalfSpace

/-- The coordinate change `(x, y, t) ↦ (x + i y, t)` carries the hyperbolic measure of
`UpperHalfSpace` to the hyperbolic volume of `Hyperbolic.UpperHalfSpace`. -/
theorem map_hyperbolicMeasure (φ : UpperHalfSpace → Hyperbolic.UpperHalfSpace)
    (hz : ∀ p, (φ p).z = ⟨p.1 0, p.1 1⟩) (ht : ∀ p, (φ p).t = p.1 2) :
    Measure.map φ hyperbolicMeasure = Hyperbolic.UpperHalfSpace.hyperbolicVolume := by
  let ψ : EuclideanSpace ℝ (Fin 3) ≃ᵐ ℂ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2)).trans
        (MeasurableEquiv.prodComm.trans
          (Complex.measurableEquivPi.symm.prodCongr (MeasurableEquiv.refl ℝ))))
  have hψ : MeasurePreserving ψ volume volume := by
    refine (PiLp.volume_preserving_ofLp (Fin 3)).trans ?_
    refine (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2)).trans ?_
    refine MeasurePreserving.trans (μb := volume) ?_ ?_
    · exact Measure.measurePreserving_swap
    · exact (Complex.volume_preserving_equiv_pi.symm _).prod (MeasurePreserving.id _)
  have hψp : ∀ p : UpperHalfSpace, ψ p.1 = ((φ p).z, (φ p).t) := fun p => by
    rw [hz, ht]
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;>
      simp [ψ, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodComm, MeasurableEquiv.prodCongr,
        Fin.removeNth]
    rfl
  let g : Hyperbolic.UpperHalfSpace → ℂ × ℝ := fun p => (p.z, p.t)
  have hg : MeasurableEmbedding g :=
    MeasurableEmbedding.subtype_coe (isOpen_lt continuous_const continuous_snd).measurableSet
  have e : MeasurableEmbedding (fun p : UpperHalfSpace => p.coe) := by
    have hrange : Set.range (fun p : UpperHalfSpace => p.coe) =
        {v : EuclideanSpace ℝ (Fin 3) | 0 < v (Fin.last 2)} := by
      ext v; exact ⟨fun ⟨p, hp⟩ => hp ▸ p.last_pos, fun hv => ⟨⟨v, hv⟩, rfl⟩⟩
    have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 3) | 0 < v (Fin.last 2)} :=
      isOpen_lt continuous_const (by fun_prop)
    refine ⟨fun p q h => UpperHalfSpace.ext h, Measurable.of_comap_le le_rfl, ?_⟩
    rintro _ ⟨t, ht', rfl⟩
    rw [Set.image_preimage_eq_inter_range, hrange]
    exact ht'.inter hopen.measurableSet
  have hgφ : g ∘ φ = ψ ∘ UpperHalfSpace.coe := funext fun p => (hψp p).symm
  have hφm : Measurable φ := by
    rw [← hg.measurable_comp_iff, hgφ]
    exact ψ.measurable.comp e.measurable

  ext s hs
  have himg : UpperHalfSpace.coe '' (φ ⁻¹' s) = ψ ⁻¹' (g '' s) := by
    ext v
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨φ p, hp, (hψp p).symm⟩
    · rintro ⟨P, hP, hPv⟩
      have hv : 0 < v (Fin.last 2) := by
        have h2 : P.t = v 2 := congrArg Prod.snd hPv
        exact h2 ▸ P.2
      refine ⟨⟨v, hv⟩, ?_, rfl⟩
      have := hg.injective (hPv.trans (hψp ⟨v, hv⟩))
      change φ ⟨v, hv⟩ ∈ s
      exact this ▸ hP
  rw [Measure.map_apply hφm hs, Hyperbolic.UpperHalfSpace.hyperbolicVolume,
    hg.comap_apply, withDensity_apply _ (hg.measurableSet_image.2 hs), hyperbolicMeasure,
    withDensity_apply _ (hφm hs),
    ← hψ.setLIntegral_comp_preimage_emb ψ.measurableEmbedding
      (fun q : ℂ × ℝ => ENNReal.ofReal (1 / q.2 ^ 3)) (g '' s),
    ← himg]
  calc _ = ∫⁻ p in φ ⁻¹' s, (fun v : EuclideanSpace ℝ (Fin 3) =>
        ENNReal.ofReal (1 / (ψ v).2 ^ 3)) p.coe
          ∂Measure.comap (fun p : UpperHalfSpace => p.coe) volume := by
        refine lintegral_congr fun p => ?_
        simp only [hψp, ht, volumeDensity, one_div]
        rfl
    _ = _ := by
        rw [← e.lintegral_map (f := fun v : EuclideanSpace ℝ (Fin 3) =>
            ENNReal.ofReal (1 / (ψ v).2 ^ 3)), e.restrict_comap, e.map_comap,
          Measure.restrict_restrict e.measurableSet_range,
          Set.inter_eq_self_of_subset_right (Set.image_subset_range _ _)]

end UpperHalfSpace
