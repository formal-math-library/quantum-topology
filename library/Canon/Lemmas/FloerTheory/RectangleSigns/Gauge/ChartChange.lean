/-
Gauges in two chart families along one rectangle.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.Reading

/-!
# Gauges and changes of chart

The fibre derivative of the change between two chart families carries a gauge along a section to a
gauge along the changed section with the same shift: it is the gauge read along the identity map of
the rectangle.

## Main results

* `FloerTheory.RectangleSigns.IsRectangleGauge.change_chart`: the changed gauge.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {h : ℝ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Ta Tb Tc Td : Set X} {x y z v : X}
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ Ψ' : (ℝ × ℝ) × X → Fin d → ℂ}
  {V V' : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W W' : Set ((ℝ × ℝ) × X)} {ρ ρ' R R' : ℝ}
  (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R)
  (H' : IsRectangleChart Ta Tb Tc Td h x y z v Φ' Ψ' V' W' ρ' R')
  {F : FramedQuadruple (d := d) Ta Tb Tc Td}
  {f f' : ℝ × ℝ → Fin d → ℂ} {G : ℝ × ℝ → RealLinearMaps d} {k : ℤ}

include H H' in
/-- **A gauge read in another chart family** is a gauge with the same shift. -/
theorem IsRectangleGauge.change_chart (hG : IsRectangleGauge F h Φ x y z v k f G)
    (hf : ∀ p ∈ rectangleStrip h, f p ∈ ball (0 : Fin d → ℂ) ρ)
    (hf' : ∀ p ∈ rectangleStrip h, f' p ∈ ball (0 : Fin d → ℂ) ρ')
    (hfs : ContDiffOn ℝ ∞ f (rectangleStrip h)) {K κ : ℝ} (hκ : 0 < κ)
    (hfd : Punctured.HasPuncturedDecay ({0, h} : Finset ℝ) K κ f)
    (he : ∀ p ∈ rectangleStrip h, Φ' (p, f' p) = Φ (p, f p)) :
    IsRectangleGauge F h Φ' x y z v k f' fun p => turnField Φ Ψ' ((p, p), f p) * G p := by
  refine hG.read_change H H' hf hf' hfs hκ hfd (T := id) contDiffOn_id (mapsTo_id _) he
    (σ := id) (e := id) (a := fun _ => 1) (c := fun _ => 0) (fun i p hp => ⟨hp, rfl⟩)
    (fun j => rfl) (fun j t ht => by simpa using ht) (fun j t => by simp) fun j => ?_
  refine ⟨id, univ, ContinuousLinearMap.id ℝ (ℝ × ℝ), isOpen_univ, univ_mem,
    fun w hw => ⟨hw.1, rfl⟩, contDiffOn_id, fun u => by simp, fun s hs => ⟨?_, ?_⟩⟩
  · simp only [one_mul, add_zero]
    exact tendsto_id
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [(eventually_mem_nhdsWithin (a := s) (s := Icc (0 : ℝ) 1)).prod_inl
      (rectangleEndFilter j)] with w hw
    exact (fderivWithin_id
      (((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) w ⟨hw, trivial⟩)).symm

end FloerTheory.RectangleSigns

end
