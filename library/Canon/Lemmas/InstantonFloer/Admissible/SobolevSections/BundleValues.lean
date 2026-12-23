/-
Sections in the weighted Sobolev spaces over the cylinder have values in the bundle.
-/
import Canon.InstantonFloer.Admissible.Orientation.SobolevSections
import Canon.Lemmas.GaugeAnalysis.BifoldSigns
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Values of sections in the weighted Sobolev spaces

A section in `exp (-ε t) L²_k` is given by its values in the charts.  They are limits of the values
of smooth sections, so almost everywhere they lie in `so(3)`, vanish outside the domains of the
charts and are carried into each other by the changes of frames.

## Main results

* `InstantonFloer.Admissible.ae_comp_of_isLift`: changes of charts preserve null sets.
* `InstantonFloer.Admissible.ae_mul_transition_eq`: the changes of frames.
* `InstantonFloer.Admissible.ae_star_eq_neg`: the values in each chart.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
open InstantonWeb

noncomputable section

set_option maxSynthPendingDepth 3

namespace InstantonFloer.Admissible

/-- What holds almost everywhere holds almost everywhere after a map with invertible derivative. -/
theorem ae_comp_of_bijective_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {U : Set E} (hU : IsOpen U) {f : E → E} (hf : ContDiffOn ℝ ∞ f U)
    (hd : ∀ x ∈ U, Function.Bijective (fderiv ℝ f x)) {p : E → Prop} (hp : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ x ∂μ, x ∈ U → p (f x) := by
  rw [ae_iff] at hp ⊢
  refine measure_null_of_locally_null _ fun x hx => ?_
  have hxU : x ∈ U := by
    by_contra h
    exact hx fun h' => absurd h' h
  have hc : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hU.mem_nhds hxU)
  let e : E ≃L[ℝ] E := (LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap
    (hd x hxU)).toContinuousLinearEquiv
  have he : HasFDerivAt f (e : E →L[ℝ] E) x := (hc.differentiableAt (by simp)).hasFDerivAt
  let φ := hc.toOpenPartialHomeomorph f he (by simp)
  have hx' : x ∈ φ.source := hc.mem_toOpenPartialHomeomorph_source he (by simp)
  have hi : ContDiffAt ℝ ∞ φ.symm (f x) := hc.to_localInverse he (by simp)
  obtain ⟨V, hV, hd'⟩ := ((hi.of_le (m := 1) (by exact_mod_cast le_top)).eventually
    (by simp)).exists_mem
  refine ⟨{x | ¬ (x ∈ U → p (f x))} ∩ (φ.source ∩ f ⁻¹' V), inter_mem_nhdsWithin _
    (inter_mem (φ.open_source.mem_nhds hx') (hc.continuousAt.preimage_mem_nhds hV)), ?_⟩
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
    (f := φ.symm) (s := {y | ¬ p y} ∩ V) (fun y hy =>
      ((hd' y hy.2).differentiableAt (by simp)).differentiableWithinAt)
    (measure_mono_null inter_subset_left hp))
  rintro y ⟨hy, hy1, hy2⟩
  exact ⟨f y, ⟨fun h => hy fun _ => h, hy2⟩, φ.left_inv hy1⟩

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A}

/-- All points of the charts of a manifold are free. -/
theorem isFree_of_mem_domain {A : BifoldAtlas 3 I M (∅ : Set M)} {i : A.Index} {x : Coord 3}
    (hx : x ∈ A.domain i) : IsFree (A.axes i) x :=
  not_not.1 fun h => ((A.chart_mem_iff i x hx).2 h).elim

/-- Almost all points of a chart are free. -/
theorem ae_isFree (T : Finset (Fin 3)) : ∀ᵐ x : Coord 3, IsFree T x := by
  have h (k : Fin 3) : ∀ᵐ x : Coord 3, x k ≠ 0 := by
    have hk : (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k).ker ≠ ⊤ := fun h => by
      have h1 : EuclideanSpace.single k (1 : ℝ) ∈ (EuclideanSpace.proj (𝕜 := ℝ) k).ker :=
        h ▸ trivial
      simp at h1
    exact measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_submodule volume _ hk)
  filter_upwards [ae_all_iff.2 h] with x hx s _ hsx
  refine funext fun k => Units.val_eq_one.1 ?_
  have h1 : ((s k : ℤ) : ℝ) * x k = x k := congrArg (fun y : Coord 3 => y k) hsx
  exact_mod_cast (mul_eq_right₀ (hx k)).1 h1

/-- Changes of charts have invertible derivatives at free points. -/
theorem bijective_fderiv_of_isLift {i j : A.Index} {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3}
    (hl : A.IsLift i j U ψ) {r : Coord 3} (hr : r ∈ U) (hf : IsFree (A.axes i) r) :
    Function.Bijective (fderiv ℝ ψ r) := by
  obtain ⟨hU, hUi, hUj, hψ, hc⟩ := hl
  have hf' : IsFree (A.axes j) (ψ r) := not_not.1 fun h => by
    have h1 := (A.chart_mem_iff j (ψ r) (hUj hr)).2 h
    rw [hc r hr] at h1
    exact (A.chart_mem_iff i r (hUi hr)).1 h1 hf
  have h1 : MDifferentiableAt 𝓘(ℝ, Coord 3) 𝓘(ℝ, Coord 3) ψ r :=
    ((hψ.contDiffAt (hU.mem_nhds hr)).differentiableAt (by simp)).mdifferentiableAt
  have h2 := (A.contMDiffAt_chart j (ψ r) (hUj hr) hf').mdifferentiableAt (by simp)
  have h3 : A.chart i =ᶠ[𝓝 r] A.chart j ∘ ψ := by
    filter_upwards [hU.mem_nhds hr] with q hq using (hc q hq).symm
  have h4 := ((h2.hasMFDerivAt.comp r h1.hasMFDerivAt).congr_of_eventuallyEq h3).mfderiv
  have h5 := (A.bijective_mfderiv i r (hUi hr) hf).1
  have h6 : Function.Injective (fderiv ℝ ψ r) := fun v w hvw => h5 <| by
    rw [h4, mfderiv_eq_fderiv]
    exact congrArg (mfderiv 𝓘(ℝ, Coord 3) I (A.chart j) (ψ r)) hvw
  exact ⟨h6, (LinearMap.injective_iff_surjective (f := (fderiv ℝ ψ r).toLinearMap)).1 h6⟩

/-- What holds almost everywhere over one chart holds after a change of charts. -/
theorem ae_comp_of_isLift {i j : A.Index} {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3}
    (hl : A.IsLift i j U ψ) {p : ℝ × Coord 3 → Prop} (hp : ∀ᵐ q, p q) :
    ∀ᵐ q : ℝ × Coord 3, q.2 ∈ U → IsFree (A.axes i) q.2 ∧ p (q.1, ψ q.2) := by
  have h := ae_comp_of_bijective_fderiv ((volume : Measure ℝ).prod (volume : Measure (Coord 3)))
    (isOpen_univ.prod (hl.1.inter (GaugeAnalysis.isOpen_setOf_isFree (A.axes i))))
    (f := fun q => (q.1, ψ q.2)) (contDiffOn_fst.prodMk
      (hl.2.2.2.1.comp contDiffOn_snd fun q hq => hq.2.1)) (fun q hq => ?_) hp
  · filter_upwards [h, Measure.quasiMeasurePreserving_snd.ae (ae_isFree (A.axes i))]
      with q hq hf h' using ⟨hf, hq ⟨mem_univ _, h', hf⟩⟩
  · have h1 : HasFDerivAt ψ (fderiv ℝ ψ q.2) q.2 :=
      ((hl.2.2.2.1.contDiffAt (hl.1.mem_nhds hq.2.1)).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun q : ℝ × Coord 3 => (q.1, ψ q.2))
        ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ ψ q.2)) q :=
      (hasFDerivAt_id q.1).prodMap q h1
    rw [h2.fderiv]
    exact Function.bijective_id.prodMap (bijective_fderiv_of_isLift hl hq.2.1 hq.2.2)

/-- Sections in the weighted Sobolev spaces have values in the bundle: changes of charts carry
their values into each other almost everywhere. -/
theorem ae_mul_transition_eq {u : ℝ → FramePair A} {ε : ℝ} {k : ℕ}
    (hu : (Submodule.Quotient.mk u : SectionClass A) ∈ sobolevSpace P ε k) {i j : A.Index}
    {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3} (hl : A.IsLift i j U ψ) :
    ∀ᵐ p : ℝ × Coord 3, p.2 ∈ U → (valueAt u j (p.1, ψ p.2)).1 * P.transition i j p.2 (ψ p.2) =
      P.transition i j p.2 (ψ p.2) * (valueAt u i p).1 := by
  obtain ⟨v, φ, hv, hφ, ha, -⟩ := hu
  have h (i : A.Index) : ∀ᵐ p, Tendsto (fun n => valueAt (φ n) i p) atTop (𝓝 (valueAt u i p)) := by
    filter_upwards [ha i, (Submodule.Quotient.eq _).1 hv i] with p h h'
    rwa [show valueAt u i p = valueAt v i p from (sub_eq_zero.1 h').symm]
  filter_upwards [h i, ae_comp_of_isLift hl (h j)] with p h1 h2 hp
  refine tendsto_nhds_unique (((continuous_fst.tendsto _).comp (h2 hp).2).mul_const _)
    ((((continuous_fst.tendsto _).comp h1).const_mul _).congr fun n => ?_)
  exact (((hφ n).1 p.1).1.2.2.2 i j U ψ hl p.2 hp (h2 hp).1).symm

/-- The values lie in `so(3)` almost everywhere, and outside the domain of a chart they are zero. -/
theorem ae_star_eq_neg {u : ℝ → FramePair A} {ε : ℝ} {k : ℕ}
    (hu : (Submodule.Quotient.mk u : SectionClass A) ∈ sobolevSpace P ε k) (i : A.Index) :
    ∀ᵐ p, star (valueAt u i p) = -valueAt u i p ∧ (p.2 ∉ A.domain i → valueAt u i p = 0) := by
  obtain ⟨v, φ, hv, hφ, ha, -⟩ := hu
  filter_upwards [ha i, (Submodule.Quotient.eq _).1 hv i] with p h h'
  rw [show valueAt u i p = valueAt v i p from (sub_eq_zero.1 h').symm]
  refine ⟨tendsto_nhds_unique ((continuous_star.tendsto _).comp h) (h.neg.congr fun n => ?_),
    fun hp => tendsto_nhds_unique h (tendsto_const_nhds.congr fun n => ?_)⟩
  · exact Prod.ext (((hφ n).1 p.1).1.2.2.1 i p.2).symm
      (funext fun μ => (((hφ n).1 p.1).2.2.2.1 i p.2 μ).symm)
  · exact (Prod.ext (((hφ n).1 p.1).1.2.1 i p.2 hp) (((hφ n).1 p.1).2.2.1 i p.2 hp)).symm

end InstantonFloer.Admissible
