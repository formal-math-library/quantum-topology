/-
Translates of forms along the torus.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Family
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.Translation

/-!
# Translates of forms along the torus

The translations of the torus act on the one-forms over its product with a sphere, with values in
the bundle of quaternion algebras.

## Main definition

* `FurtherProofs.InstantonKnot.shiftForm`: the translates.

## Main results

* `FurtherProofs.InstantonKnot.eLpNorm_shiftForm`: translates have the same norms.
* `FurtherProofs.InstantonKnot.isSmoothFamily_shiftForm`: they depend smoothly on the vector.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Metric Real
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open FlatTorus

/-- **The translate of a one-form** along the torus. -/
def shiftForm (τ : EuclideanSpace ℝ (Fin 2))
    (a : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) : FormSpace :=
  WithLp.toLp 2 fun i => lineTurn (shiftPhase τ x.2) (a (wallShift τ x) i)

/-- **Translations preserve the volume.** -/
theorem measurePreserving_wallShift (r : ℝ) (τ : EuclideanSpace ℝ (Fin 2)) :
    MeasurePreserving (wallShift τ) (wallMetric r).volume (wallMetric r).volume where
  measurable := (wallShift τ).continuous.measurable
  map_eq := by
    have h := (isIdentification_wallShift r τ).map_restrict
    simpa using h

theorem norm_shiftForm (τ : EuclideanSpace ℝ (Fin 2))
    (a : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) :
    ‖shiftForm τ a x‖ = ‖a (wallShift τ x)‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  simp [shiftForm]

/-- **Translates have the same norms.** -/
theorem eLpNorm_shiftForm (r : ℝ) (τ : EuclideanSpace ℝ (Fin 2))
    {a : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace}
    (ha : AEStronglyMeasurable a (wallMetric r).volume) (p : ℝ≥0∞) :
    eLpNorm (shiftForm τ a) p (wallMetric r).volume = eLpNorm a p (wallMetric r).volume :=
  (eLpNorm_congr_norm_ae (.of_forall fun x => norm_shiftForm τ a x)).trans
    (eLpNorm_comp_measurePreserving ha (measurePreserving_wallShift r τ))

/-- The real multiples of the imaginary unit in the values of translates. -/
theorem imI_shiftForm (τ : EuclideanSpace ℝ (Fin 2))
    (a : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) (i : Fin 4) :
    (shiftForm τ a x i).imI = (a (wallShift τ x) i).imI := rfl

/-- The values of translates in the gauges. -/
private theorem sum_turn_shiftForm {r : ℝ} {l : (wallMetric r).Index} (m : squareTorus.Index)
    (τ : EuclideanSpace ℝ (Fin 2))
    (a : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) (i : Fin 4) :
    ∑ j, (wallMetric r).turn l x i j • (wallLine r).toQuaternionBundle.turn l x
      (shiftForm τ a x j) =
    lineTurn (shiftPhase τ x.2 * squareLine.phase l.2 x.2 / squareLine.phase m (x.2 + proj τ))
      (∑ j, (wallMetric r).turn (l.1, m) (wallShift τ x) i j •
        (wallLine r).toQuaternionBundle.turn (l.1, m) (wallShift τ x) (a (wallShift τ x) j)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]
  have h1 : (wallMetric r).turn l x = (wallMetric r).turn (l.1, m) (wallShift τ x) := rfl
  rw [h1]
  refine congrArg _ ?_
  show lineTurn (hopfLine.phase l.1 x.1 * squareLine.phase l.2 x.2)
      (lineTurn (shiftPhase τ x.2) _) =
    lineTurn _ (lineTurn (hopfLine.phase l.1 x.1 * squareLine.phase m (x.2 + proj τ)) _)
  rw [lineTurn_lineTurn, lineTurn_lineTurn]
  congr 2
  rw [mul_left_comm, div_mul_cancel, mul_assoc, mul_comm (squareLine.phase _ _)]

/-- **The translates of a smooth family** form a smooth family. -/
theorem isSmoothFamily_shiftForm {r : ℝ} {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {U : Set Q} {a : Q → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace}
    (ha : (wallLine r).toQuaternionBundle.forms.IsSmoothFamily U a)
    {τ : Q → EuclideanSpace ℝ (Fin 2)} (hτ : ContDiffOn ℝ ∞ τ U) :
    (wallLine r).toQuaternionBundle.forms.IsSmoothFamily U fun p => shiftForm (τ p) (a p) := by
  rw [MetricBundle.isSmoothFamily_forms_iff] at ha ⊢
  rintro l i ⟨p, x⟩ ⟨hp, hx⟩
  let m := squareTorus.index (x.2 + proj (τ p))
  have h1 : ContMDiffWithinAt (𝓘(ℝ, Q).prod ((𝓡 2).prod (𝓡 2)))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡 2)) ∞
      (fun z : Q × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 => (τ z.1, z.2.2))
        (U ×ˢ (wallMetric r).source l) (p, x) :=
    ((hτ.contMDiffOn p hp).comp (p, x) contMDiffWithinAt_fst fun z hz => hz.1).prodMk
      contMDiffWithinAt_snd.snd
  have hm : wallShift (τ p) x ∈ (wallMetric r).source (l.1, m) :=
    ⟨hx.1, squareTorus.mem_source_index _⟩
  have h2 : ContMDiffWithinAt (𝓘(ℝ, Q).prod ((𝓡 2).prod (𝓡 2)))
      (𝓘(ℝ, Q).prod ((𝓡 2).prod (𝓡 2))) ∞
      (fun z : Q × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 =>
        (z.1, wallShift (τ z.1) z.2)) (U ×ˢ (wallMetric r).source l) (p, x) :=
    contMDiffWithinAt_fst.prodMk (contMDiffWithinAt_snd.fst.prodMk
      (contMDiff_add_proj.contMDiffAt.comp_contMDiffWithinAt (p, x) h1))
  have h3 := (contMDiffAt_shiftPhase (k := m) (l := l.2) (τ := τ p) hx.2
    hm.2).comp_contMDiffWithinAt (p, x) h1
  have h4 := (ContMDiffWithinAt.comp' (p, x)
    (ha (l.1, m) i (p, wallShift (τ p) x) ⟨hp, hm⟩) h2).mono_of_mem_nhdsWithin
      (t := U ×ˢ (wallMetric r).source l) ?_
  · exact (contMDiffWithinAt_lineTurn h3 h4).congr
      (fun z _ => sum_turn_shiftForm m (τ z.1) (a z.1) z.2 i) (sum_turn_shiftForm m (τ p) (a p) x i)
  · filter_upwards [self_mem_nhdsWithin, h2.continuousWithinAt.preimage_mem_nhdsWithin
      (((wallMetric r).isOpen_source (l.1, m)).preimage continuous_snd |>.mem_nhds hm)]
      with z hz hz'
    exact ⟨hz, hz.1, hz'⟩

end FurtherProofs.InstantonKnot
