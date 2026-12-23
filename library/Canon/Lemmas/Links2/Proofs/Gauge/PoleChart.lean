import Canon.Lemmas.Gauge.NahmPole.AdaptedAtlas
import Canon.Lemmas.Gauge.NahmPole.HalfSpaceModel
import Canon.Published2.NahmPole.PoleChart

/-!
# Charts at a Nahm pole

Both notions of a pole chart ask for an oriented product chart with a gauge and a coframe in which
the fields have a Nahm pole up to terms of order `ε - 1`. The official one also asks that the parts
of the fields in the centraliser of the triple tend to zero at the boundary. So every official pole
chart is one of the proofs. The two notions agree exactly for exponents `ε > 1`.

## Main results

* `Published2.Links.Gauge.exists_isPoleChart`: official pole charts are pole charts of the proofs.
* `Published2.Links.Gauge.isPoleChart_iff`: for `ε > 1` the notions agree.
* `Published2.Links.Gauge.exists_isPoleChart_and_not`: for `ε ≤ 1` they do not.
-/

open Set Filter KapustinWitten
open scoped Manifold ContDiff Bundle Matrix Topology

namespace Published2.Links.Gauge

universe w

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : _root_.Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {o : Manifold.Orientation (𝓡∂ 4) W} {t : Fin 3 → 𝔸} {F : Fields P} {ε : ℝ}
  {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}

/-- An official pole chart is a pole chart of the proofs, in some trivialisation of the bundle. -/
theorem exists_isPoleChart (h : NahmPole.IsPoleChart g o t F ε φ) :
    ∃ i, IsPoleChart g o t F ε φ i := by
  obtain ⟨h1, h2, i, u, v, e, C, h3, h4, h5, h6, -⟩ := h
  exact ⟨i, u, v, e, C, ⟨h1, h2, h3⟩, h4, h5, h6⟩

/-- A term of positive order tends to zero at the boundary. -/
theorem tendsto_of_norm_le (hε : 1 < ε) {f : Coord → 𝔸} {C : ℝ} {D : Set Coord}
    (h : ∀ z ∈ D, 0 < z 3 → ‖f z‖ ≤ C * z 3 ^ (ε - 1)) (ℓ : 𝔸 →L[ℝ] ℝ) {z₀ : Coord}
    (hz₀ : z₀ 3 = 0) : Tendsto (fun z => ℓ (f z)) (𝓝[D ∩ {z | 0 < z 3}] z₀) (𝓝 0) := by
  have h1 : Tendsto (fun z : Coord => C * z 3 ^ (ε - 1)) (𝓝[D ∩ {z | 0 < z 3}] z₀) (𝓝 0) := by
    have h2 : Tendsto (fun z : Coord => z 3) (𝓝[D ∩ {z | 0 < z 3}] z₀) (𝓝 0) :=
      hz₀ ▸ (continuous_apply 3).continuousWithinAt
    simpa [Real.zero_rpow (sub_pos.2 hε).ne'] using
      (h2.rpow_const (.inr (sub_pos.2 hε).le)).const_mul C
  have h3 : Tendsto f (𝓝[D ∩ {z | 0 < z 3}] z₀) (𝓝 0) :=
    squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun z hz => h z hz.1 hz.2) h1
  have h4 := (ℓ.continuous.tendsto 0).comp h3
  rwa [map_zero] at h4

/-- **Pole charts.** For exponents greater than one both notions agree. -/
theorem isPoleChart_iff (hε : 1 < ε) :
    NahmPole.IsPoleChart g o t F ε φ ↔ ∃ i, IsPoleChart g o t F ε φ i := by
  refine ⟨exists_isPoleChart, ?_⟩
  rintro ⟨i, u, v, e, C, ⟨h1, h2, h3⟩, h4, h5, h6⟩
  refine ⟨h1, h2, i, u, v, e, C, h3, h4, h5, h6, fun ℓ _ z₀ _ hz₀ => ⟨fun a => ?_, ?_⟩⟩
  · exact tendsto_of_norm_le hε (fun z hz h => (h6 z hz h a.castSucc).1) ℓ hz₀
  · refine tendsto_of_norm_le (C := C) hε (fun z hz h => ?_) ℓ hz₀
    have h7 := (h6 z hz h (Fin.last 3)).2
    rwa [Fin.snoc_last, smul_zero, sub_zero] at h7

/-- **Exponents up to one.** For `ε ≤ 1` the notions differ: take the half space, no pole, and the
fields `A = 0`, `Φ = y^(ε - 1) dy` with values in the real numbers. The standard chart is a pole
chart of the proofs, but `Φ` does not tend to zero at the boundary. -/
theorem exists_isPoleChart_and_not (hε : ε ≤ 1) :
    ∃ F : Fields (HalfSpace.bundle (⊤ : Submonoid ℝ)),
      (∃ i, IsPoleChart HalfSpace.metric HalfSpace.orientation 0 F ε HalfSpace.chart i) ∧
        ¬ NahmPole.IsPoleChart HalfSpace.metric HalfSpace.orientation 0 F ε HalfSpace.chart := by
  let f (z : Coord) : Fin 4 → ℝ := Pi.single 3 (z 3 ^ (ε - 1))
  have hf : ContDiffOn ℝ ∞ f {z | 0 < z 3} := by
    have h1 : ContDiffOn ℝ ∞ (fun z : Coord => z 3 ^ (ε - 1)) {z | 0 < z 3} :=
      (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn.rpow_const_of_ne fun z hz => ne_of_gt hz
    refine contDiffOn_pi.2 fun μ => ?_
    by_cases h : μ = 3
    · subst h
      exact h1.congr fun z _ => Pi.single_eq_same _ _
    · exact contDiffOn_const.congr fun z _ => Pi.single_eq_of_ne h _
  have hG (z : Coord) (μ : Fin 4) :
      f z μ ∈ Submodule.span ℝ (_root_.Gauge.lieAlgebra (⊤ : Submonoid ℝ)) :=
    Submodule.subset_span fun _ => trivial
  refine ⟨HalfSpace.fields f hf hG, ⟨PUnit.unit, 1, 1, 1, 1, ⟨HalfSpace.isOrientedChart_chart,
    HalfSpace.isProductChart_chart, subset_univ _⟩, ?_, ?_, ?_⟩, ?_⟩
  · exact ⟨contDiffOn_const, contDiffOn_const, fun _ _ => ⟨trivial, trivial, one_mul 1, one_mul 1⟩⟩
  · refine ⟨fun _ _ => contDiffOn_const, fun z hz => ?_⟩
    rw [HalfSpace.gram_chart (HalfSpace.mem_domain_chart.1 hz)]
    simp [Matrix.submatrix_one _ (Fin.castSucc_injective 3)]
  · intro z _ hz μ
    have h0 : 0 ≤ z 3 ^ (ε - 1) := (Real.rpow_pos_of_pos hz _).le
    rw [HalfSpace.connectionIn_fields, HalfSpace.higgsIn_fields hz]
    have hs : (Fin.snoc (fun _ => 0) 0 : Fin 4 → ℝ) = 0 := by
      funext ν
      induction ν using Fin.lastCases with
      | last => exact Fin.snoc_last _ _
      | cast a => exact Fin.snoc_castSucc _ _ _
    refine ⟨by simpa using h0, ?_⟩
    by_cases h : μ = 3
    · subst h
      simp [f, hs, abs_of_nonneg h0]
    · simpa [f, hs, h] using h0
  · rintro ⟨-, -, i, u, v, e, C, -, hu, -, -, h⟩
    have h1 := (h (.id ℝ ℝ) (fun a X _ => by simp) 0 (HalfSpace.mem_domain_chart.2 le_rfl) rfl).2
    have h2 : Tendsto (fun s : ℝ => (Pi.single 3 s : Coord)) (𝓝[>] 0)
        (𝓝[domain HalfSpace.chart ∩ {z | 0 < z 3}] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((continuous_single (A := fun _ : Fin 4 => ℝ) 3).tendsto' 0 0
          (Pi.single_zero 3)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact ⟨HalfSpace.mem_domain_chart.2 (by simpa using hs.le), by simpa using hs⟩
    have h3 := (h1.comp h2).eventually_lt_const one_pos
    obtain ⟨s, hs, hs0, hs1⟩ := (h3.and (Ioo_mem_nhdsGT one_pos)).exists
    have hp : 0 < (Pi.single 3 s : Coord) 3 := by simpa using hs0
    have h4 := (hu.2.2 _ (HalfSpace.mem_domain_chart.2 hp.le)).2.2.2
    have h5 : 1 ≤ s ^ (ε - 1) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs0 hs1.le (by linarith)
    refine hs.not_ge (h5.trans_eq ?_)
    have h6 : (HalfSpace.fields f hf hG).higgsIn HalfSpace.chart i (Pi.single 3 s) =
        f (Pi.single 3 s) := HalfSpace.higgsIn_fields hp
    simp only [Function.comp_apply, ContinuousLinearMap.coe_id', id_eq, h6]
    rw [mul_right_comm, h4]
    simp [f]

end Published2.Links.Gauge
