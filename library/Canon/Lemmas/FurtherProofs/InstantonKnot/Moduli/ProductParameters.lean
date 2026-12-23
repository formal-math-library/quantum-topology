/-
Parametrisations by pairs of parameters.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.Density
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Parametrisations by pairs of parameters

A part of a measure space with parameters in a Euclidean space has pairs of parameters in two
Euclidean spaces as well.

## Main results

* `FurtherProofs.InstantonKnot.IsDensityChart.comp`: other parameters.
* `FurtherProofs.InstantonKnot.measurePreserving_finAddEquivProd`: pairs of parameters.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace FurtherProofs.InstantonKnot

/-- **Other parameters** for a part of a measure space. -/
theorem IsDensityChart.comp {E E' S : Type*} [MeasurableSpace E] [MeasurableSpace E']
    [MeasurableSpace S] {μ : Measure S} {ν : Measure E} {ν' : Measure E'} {V : Set E} {V' : Set E'}
    {φ : E → S} {φ' : E' → S} {g : E → ℝ} {g' : E' → ℝ} (h : IsDensityChart μ ν V φ g) (e : E' ≃ᵐ E)
    (he : MeasurePreserving e ν' ν) (hV' : MeasurableSet V') (hV : MapsTo e V' V)
    (hφ : EqOn φ' (φ ∘ e) V') (hg : EqOn g' (g ∘ e) V') : IsDensityChart μ ν' V' φ' g' where
  measurableSet := hV'
  measurableEmbedding := by
    have h1 : MeasurableEmbedding (hV.restrict e V' V) := by
      refine ⟨fun x y hxy => Subtype.ext (e.injective (congrArg Subtype.val hxy)),
        (e.measurable.comp measurable_subtype_coe).subtype_mk, fun {A} hA =>
          ⟨_, e.measurableEmbedding.measurableSet_image.2 (hV'.subtype_image hA), ?_⟩⟩
      ext x
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, hyx⟩
        exact ⟨y, hy, Subtype.ext hyx⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have h2 : V'.domRestrict φ' = V.domRestrict φ ∘ hV.restrict e V' V := funext fun s => hφ s.2
    rw [h2]
    exact h.measurableEmbedding.comp h1
  nonneg hs := (h.nonneg (hV hs)).trans_eq (hg hs).symm
  aemeasurable := ((h.aemeasurable.comp_quasiMeasurePreserving (he.restrict_preimage
    h.measurableSet).quasiMeasurePreserving).mono_measure (Measure.restrict_mono hV le_rfl)).congr
      (ae_restrict_of_forall_mem hV' fun _ hs => (hg hs).symm)
  measure_image {A} hA hAV := by
    rw [(hφ.mono hAV).image_eq, image_comp, h.measure_image
      (e.measurableEmbedding.measurableSet_image.2 hA) (image_subset_iff.2 fun s hs => hV (hAV hs)),
      ← he.setLIntegral_comp_emb e.measurableEmbedding]
    exact setLIntegral_congr_fun hA fun s hs => congrArg ENNReal.ofReal (hg (hAV hs)).symm

/-- **Pairs of parameters** have the same volume. -/
theorem measurePreserving_finAddEquivProd (m n : ℕ) :
    MeasurePreserving (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := m) (m := n)) :=
  (WithLp.volume_preserving_ofLp _ _).comp ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    finSumFinEquiv.symm).trans (PiLp.sumPiLpEquivProdLpPiLp 2 _)).measurePreserving

/-- Inner products of pairs of parameters. -/
theorem inner_finAddEquivProd {m n : ℕ} (v w : EuclideanSpace ℝ (Fin (m + n))) :
    ⟪(EuclideanSpace.finAddEquivProd v).1, (EuclideanSpace.finAddEquivProd w).1⟫ +
      ⟪(EuclideanSpace.finAddEquivProd v).2, (EuclideanSpace.finAddEquivProd w).2⟫ = ⟪v, w⟫ :=
  ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 _)).inner_map_map v w

end FurtherProofs.InstantonKnot
