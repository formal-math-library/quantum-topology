/-
A level of tubes that the cores of bands cross transversally.
-/
import Canon.Lemmas.FurtherNotions.FlatCrossing.Tubes
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Transverse levels

Bands run through finitely many tubes. By the lemma of Sard for functions of one variable, their
cores cross almost every level of the tubes transversally.

## Main results

* `FurtherNotions.FlatCrossing.exists_isTransverse`: such a level.
-/

open Function MeasureTheory Set
open scoped Manifold ContDiff Topology

namespace FurtherNotions.FlatCrossing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {ι : Type*}
  [Countable ι]

/-- Countably many tubes have a level that the cores of the bands `b` cross transversally. -/
theorem exists_isTransverse {D : Set ℂ} (hD : IsOpen D) {B : ℝ} (hB : 0 < B)
    {e : ι → ℂ × ℝ → M} (he : IsTubes I (D ×ˢ Ioo (-B) B) e) {n : ℕ} (b : Fin n → ℝ × ℝ → M) :
    ∃ c ∈ Ioo (-B) B, IsTransverse D e c b := by
  -- the height of the core of the band `j` in the tube `i`
  let f (i : ι) (j : Fin n) (τ : ℝ) : ℝ := (invFunOn (e i) (D ×ˢ Ioo (-B) B) (b j (τ, 0))).2
  have hf (i : ι) (j : Fin n) : volume (f i j '' {τ | HasDerivAt (f i j) 0 τ}) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun _ => ContinuousLinearMap.toSpanSingleton ℝ 0)
      (fun τ hτ => (hasDerivAt_iff_hasFDerivAt.1 hτ).hasFDerivWithinAt) fun τ _ => by simp
  obtain ⟨c, hc, hcU⟩ :
      (Ioo (-B) B \ ⋃ i, ⋃ j, f i j '' {τ | HasDerivAt (f i j) 0 τ}).Nonempty := by
    refine nonempty_of_measure_ne_zero (μ := volume) ?_
    rw [measure_sdiff_null (measure_iUnion_null fun i => measure_iUnion_null fun j => hf i j),
      Real.volume_Ioo]
    simpa using hB
  refine ⟨c, hc, fun i v hv j τ g g' _ hgτ hg hg' h0 => hcU ?_⟩
  have hO : ∀ᶠ τ' in 𝓝 τ, g τ' ∈ D ×ˢ Ioo (-B) B :=
    hg'.continuousAt.eventually_mem ((hD.prod isOpen_Ioo).mem_nhds (hgτ ▸ ⟨hv, hc⟩))
  have hinj : InjOn (e i) (D ×ˢ Ioo (-B) B) :=
    fun q hq q' hq' h => (he.eq_of_eq i i q hq q' hq' h).2
  have hfg : ∀ᶠ τ' in 𝓝 τ, f i j τ' = (g τ').2 := by
    filter_upwards [hO, hg] with τ' h1 h2
    change (invFunOn (e i) _ (b j (τ', 0))).2 = _
    rw [h2, hinj.leftInvOn_invFunOn h1]
  refine mem_iUnion₂.2 ⟨i, j, τ, ?_, hfg.self_of_nhds.trans (hgτ ▸ rfl)⟩
  have h1 : HasDerivAt (fun τ' => (g τ').2) g'.2 τ := hg'.snd
  rw [h0] at h1
  exact h1.congr_of_eventuallyEq hfg

end FurtherNotions.FlatCrossing
