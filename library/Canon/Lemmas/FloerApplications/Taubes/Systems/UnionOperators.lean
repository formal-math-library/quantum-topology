/-
The linear equations on a union of two surfaces.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.SquareFredholm
import Canon.Lemmas.FloerApplications.Taubes.Systems.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.DisjointUnion

/-!
# The operators on a union of two surfaces

A punctured surface may be the disjoint union of two others. Then the functions of class `L²_1` on
it are the pairs of such functions on the parts, and the same holds for the square integrable
functions. A linear equation on the surface is a pair of equations on the parts.

## Main definition

* `FarFloer.Taubes.IsSubsurface v' v j`: the surface `v'` is an open part of the surface `v`.

## Main result

* `FarFloer.Taubes.exists_unionEquiv`: the operators on the union.
-/

universe u

open Complex EmbeddedContact Manifold MeasureTheory FurtherProofs.InstantonKnot Set
open scoped ContDiff InnerProductSpace

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v v' : Parametrisation M} {j : v'.Domain → v.Domain}

/-- The surface `v'` is an open part of the surface `v`, with the same charts. -/
structure IsSubsurface (v' v : Parametrisation M) (j : v'.Domain → v.Domain) : Prop where
  isOpenEmbedding : Topology.IsOpenEmbedding j
  mem_punctures (z : v'.Domain) : j z ∈ v.punctures ↔ z ∈ v'.punctures
  chartAt_eq (z w : v'.Domain) : chartAt ℂ (j z) (j w) = chartAt ℂ z w

namespace IsSubsurface

variable [T1Space v.Domain] [T1Space v'.Domain] (h : IsSubsurface v' v j)

/-- The map of the punctured surfaces. -/
def map (z : surface v') : surface v := ⟨j z, fun hz => z.2 ((h.mem_punctures z).1 hz)⟩

/-- The punctured part is open. -/
theorem isOpenEmbedding_map : Topology.IsOpenEmbedding h.map :=
  .of_comp _ (surface v).2.isOpenEmbedding_subtypeVal
    (h.isOpenEmbedding.comp (surface v').2.isOpenEmbedding_subtypeVal)

/-- The points of the punctured part. -/
theorem mem_range_map {z : surface v} : z ∈ range h.map ↔ (z : v.Domain) ∈ range j :=
  ⟨fun ⟨y, hy⟩ => ⟨y, hy ▸ rfl⟩, fun ⟨y, hy⟩ =>
    ⟨⟨y, fun hy' => z.2 (hy ▸ (h.mem_punctures y).2 hy')⟩, Subtype.ext hy⟩⟩

/-- The charts of the punctured part. -/
theorem extChartAt_map (z w : surface v') :
    extChartAt 𝓘(ℝ, ℂ) (h.map z) (h.map w) = extChartAt 𝓘(ℝ, ℂ) z w :=
  h.chartAt_eq z w

/-- The inclusion is smooth. -/
theorem contMDiff_map : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h.map := fun z =>
  contMDiffAt_iff_target.2 ⟨h.isOpenEmbedding_map.continuous.continuousAt,
    contMDiffAt_extChartAt.congr_of_eventuallyEq (.of_forall (h.extChartAt_map z))⟩

/-- The derivative of the inclusion in the charts. -/
theorem hasMFDerivAt_map (z : surface v') :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h.map z (ContinuousLinearMap.id ℝ ℂ) := by
  have h1 {ζ : ℂ} (hζ : ζ ∈ (extChartAt 𝓘(ℝ, ℂ) z).target) :
      writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) z h.map ζ = ζ :=
    (h.extChartAt_map z _).trans ((extChartAt 𝓘(ℝ, ℂ) z).right_inv hζ)
  refine ⟨h.isOpenEmbedding_map.continuous.continuousAt,
    (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq ?_ (h1 (mem_extChartAt_target z))⟩
  filter_upwards [extChartAt_target_mem_nhdsWithin z] with ζ hζ using h1 hζ

variable [IsManifold 𝓘(ℂ) ω v.Domain] [IsManifold 𝓘(ℂ) ω v'.Domain] {σ : v.Domain → ℤˣ}
  {l : v.Domain → ℤ} {Y : v.Domain → ℂ} (hY : IsSurfaceField v σ l Y)
  (hY' : IsSurfaceField v' (fun z => σ (j z)) (fun z => l (j z)) fun z => Y (j z))

/-- The inclusion carries the metric of the part to that of the surface. -/
theorem isIdentification [Nonempty (surface v')] : (surfaceMetric hY').IsIdentification
    (surfaceMetric hY) (h.isOpenEmbedding_map.toOpenPartialHomeomorph h.map) where
  contMDiffOn := h.contMDiff_map.contMDiffOn
  contMDiffOn_symm y hy := by
    set k := h.isOpenEmbedding_map.toOpenPartialHomeomorph h.map
    obtain ⟨z, rfl⟩ : ∃ z, h.map z = y := by simpa [k] using hy
    have h1 (w : surface v') : k.symm (h.map w) = w := k.left_inv (mem_univ w)
    refine (contMDiffAt_iff_target.2 ⟨k.continuousAt_symm hy, ?_⟩).contMDiffWithinAt
    refine contMDiffAt_extChartAt.congr_of_eventuallyEq ?_
    filter_upwards [h.isOpenEmbedding_map.isOpen_range.mem_nhds (mem_range_self z)]
    rintro _ ⟨w, rfl⟩
    rw [Function.comp_apply, h1, h1, h.extChartAt_map]
  mfderiv_frame i z _ := DFunLike.congr_fun (h.hasMFDerivAt_map z).mfderiv _

/-- What holds almost everywhere on the surface holds almost everywhere on the part. -/
theorem ae_map [CompactSpace v.Domain] [CompactSpace v'.Domain] [T2Space v.Domain]
    [T2Space v'.Domain] {p : surface v → Prop} (hp : ∀ᵐ z ∂(surfaceMetric hY).volume, p z) :
    ∀ᵐ z ∂(surfaceMetric hY').volume, p (h.map z) := by
  rcases isEmpty_or_nonempty (surface v') with h0 | h0
  · exact .of_forall h0.elim
  · exact ((h.isIdentification hY hY').ae_comp hp).mono fun z hz => hz (mem_univ z)

/-- Restriction to a part, and extension by zero. -/
theorem exists_restriction [CompactSpace v.Domain] [CompactSpace v'.Domain] [T2Space v.Domain]
    [T2Space v'.Domain] (hj : IsClosed (range j)) :
    let F := MetricBundle.trivial (surfaceMetric hY) ℂ
    let F' := MetricBundle.trivial (surfaceMetric hY') ℂ
    ∃ (r : SobolevField hY →L[ℝ] SobolevField hY') (e : SobolevField hY' →L[ℝ] SobolevField hY)
      (r' : SquareField hY →L[ℝ] SquareField hY') (e' : SquareField hY' →L[ℝ] SquareField hY),
      (∀ K, F'.jetValue (r K) = r' (F.jetValue K)) ∧
      (∀ K, F.jetValue (e K) = e' (F'.jetValue K)) ∧
      (∀ K, ∀ᵐ z ∂(surfaceMetric hY').volume, weakJet hY' (r K) z = weakJet hY K (h.map z)) ∧
      (∀ f, r' f =ᵐ[(surfaceMetric hY').volume] fun z => f (h.map z)) ∧ (∀ f, r' (e' f) = f) ∧
      (∀ f, e' (r' f) =ᵐ[(surfaceMetric hY).volume] (range h.map).indicator f) ∧
      ∀ f g, ⟪r' f, r' g⟫_ℝ = ⟪f, e' (r' g)⟫_ℝ := by
  intro F F'
  have hr : IsClosed (range h.map) := by
    have h1 : range h.map = Subtype.val ⁻¹' range j := Set.ext fun z => h.mem_range_map
    exact h1 ▸ hj.preimage continuous_subtype_val
  rcases isEmpty_or_nonempty (surface v') with h0 | h0
  · have h1 (f g : SquareField hY') : f = g := Lp.ext (.of_forall h0.elim)
    refine ⟨0, 0, 0, 0, fun K => h1 _ _, fun K => map_zero _, fun K => .of_forall h0.elim,
      fun f => .of_forall h0.elim, fun f => h1 _ _, fun f => ?_, fun f g => ?_⟩
    · rw [range_eq_empty, indicator_empty]
      exact Lp.coeFn_zero _ _ _
    · simp
  · have hI := h.isIdentification hY hY'
    set k := h.isOpenEmbedding_map.toOpenPartialHomeomorph h.map
    have hk : k.target = range h.map := by simp [k]
    have c := isSharedCutoff_indicator hI rfl (hk ▸ hr)
    have hF : F'.IsIdentification F _ := hI.trivial
    refine ⟨c.cutJets hF, c.symm.cutJets hF.symm, c.cutLp ℂ, c.symm.cutLp ℂ, c.jetValue_cutJets hF,
      c.symm.jetValue_cutJets hF.symm, fun K => ?_, fun f => ?_, fun f => Lp.ext ?_, fun f => ?_,
      fun f g => ?_⟩
    · filter_upwards [c.coeFn_cutLp (F.jetValue K), c.coeFn_jetGradient_cutJets hF K] with z h1 h2
      rw [← c.jetValue_cutJets hF, one_smul] at h1
      rw [one_smul, MetricFrame.tensorDeriv_eq_zero _ (c := 1) .rfl, zero_apply, add_zero] at h2
      exact Prod.ext h1 (congrArg (fun q : PiLp 2 fun _ : Fin 2 => ℂ => (q 0, q 1)) h2)
    · exact (c.coeFn_cutLp f).trans (.of_forall fun z => one_smul ℝ _)
    · filter_upwards [c.symm.coeFn_cutLp_cutLp c f] with z h1
      rw [h1, indicator_of_mem (k.map_source (mem_univ z)), mul_one, one_smul,
        k.left_inv (mem_univ z)]
    · filter_upwards [c.coeFn_cutLp_symm_cutLp f] with z h1
      rw [h1, hk]
      by_cases hz : z ∈ range h.map <;> simp [hz]
    · have h1 : ∫ z, ⟪c.cutLp ℂ f z, c.cutLp ℂ g z⟫_ℝ ∂(surfaceMetric hY').volume =
          ∫ z in k.source, ⟪f (k z), g (k z)⟫_ℝ ∂(surfaceMetric hY').volume := by
        rw [show k.source = univ from rfl, Measure.restrict_univ]
        refine integral_congr_ae ?_
        filter_upwards [c.coeFn_cutLp f, c.coeFn_cutLp g] with z h1 h2
        rw [h1, h2, one_smul, one_smul]
      rw [L2.inner_def, L2.inner_def, h1, hI.integral_comp (f := fun y => ⟪f y, g y⟫_ℝ)
        ((Lp.aestronglyMeasurable f).inner (Lp.aestronglyMeasurable g)),
        ← integral_indicator k.open_target.measurableSet]
      refine integral_congr_ae ?_
      filter_upwards [c.coeFn_cutLp_symm_cutLp g] with y h2
      rw [h2]
      by_cases hy : y ∈ k.target <;> simp [hy]

variable [CompactSpace v.Domain] [CompactSpace v'.Domain] [T2Space v.Domain] [T2Space v'.Domain]
  {hY hY'} {s : SquareField hY →L[ℝ] SquareField hY'}
  (hs : ∀ f, s f =ᵐ[(surfaceMetric hY').volume] fun z => f (h.map z))
include hs

/-- The restriction of a square integrable function. -/
theorem apply_squareVector {f : v.Domain → ℂ}
    (hf : MemLp (fun z : surface v => f z) 2 (surfaceMetric hY).volume) :
    s (squareVector hY f) = squareVector hY' fun z => f (j z) := by
  have h1 : s (squareVector hY f) =ᵐ[(surfaceMetric hY').volume] fun z => f (j z) := by
    rw [squareVector, dif_pos hf]
    exact (hs _).trans (h.ae_map hY hY' hf.coeFn_toLp)
  have h2 := (memLp_congr_ae h1).1 (Lp.memLp _)
  exact Lp.ext (h1.trans (by rw [squareVector, dif_pos h2]; exact h2.coeFn_toLp.symm))

/-- The restriction of the values of the operator. -/
theorem apply_termOperator {r : SobolevField hY →L[ℝ] SobolevField hY'}
    (hr : ∀ K, ∀ᵐ z ∂(surfaceMetric hY').volume, weakJet hY' (r K) z = weakJet hY K (h.map z))
    {B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ} (hB : IsBoundedTerm v B)
    (hB' : IsBoundedTerm v' fun z => B (j z)) (K : SobolevField hY) :
    s (termOperator hY hB K) = termOperator hY' hB' (r K) := by
  refine ((termOperator_eq_iff hB').2 ?_).symm
  filter_upwards [hr K, hs (termOperator hY hB K),
    h.ae_map hY hY' ((termOperator_eq_iff hB).1 (rfl : termOperator hY hB K = _))] with z h1 h2 h3
  rw [h1, h2, h3]
  rfl

end IsSubsurface

/-- Two maps with right inverses, and complementary projections. -/
private theorem exists_prodEquiv {V V₁ V₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    {r₁ : V →L[ℝ] V₁} {r₂ : V →L[ℝ] V₂} {e₁ : V₁ →L[ℝ] V} {e₂ : V₂ →L[ℝ] V}
    (h₁ : ∀ x, r₁ (e₁ x) = x) (h₂ : ∀ x, r₂ (e₂ x) = x) (h : ∀ x, e₁ (r₁ x) + e₂ (r₂ x) = x) :
    ∃ a : V ≃L[ℝ] V₁ × V₂, ∀ x, a x = (r₁ x, r₂ x) := by
  have h3 (y : V₂) : r₁ (e₂ y) = 0 := by
    have h4 := h (e₂ y)
    rw [h₂, add_eq_right] at h4
    rw [← h₁ (r₁ (e₂ y)), h4, map_zero]
  have h4 (x : V₁) : r₂ (e₁ x) = 0 := by
    have h5 := h (e₁ x)
    rw [h₁, add_eq_left] at h5
    rw [← h₂ (r₂ (e₁ x)), h5, map_zero]
  exact ⟨.equivOfInverse (r₁.prod r₂) (e₁.coprod e₂) h fun x => by
    simp [h₁, h₂, h3, h4], fun x => rfl⟩

variable {v₁ v₂ : Parametrisation M} [CompactSpace v.Domain] [T2Space v.Domain]
  [IsManifold 𝓘(ℂ) ω v.Domain] [CompactSpace v₁.Domain] [T2Space v₁.Domain]
  [IsManifold 𝓘(ℂ) ω v₁.Domain] [CompactSpace v₂.Domain] [T2Space v₂.Domain]
  [IsManifold 𝓘(ℂ) ω v₂.Domain] {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {Y : v.Domain → ℂ}
  {j₁ : v₁.Domain → v.Domain} {j₂ : v₂.Domain → v.Domain}

/-- **The operators on a union of two surfaces** are those on the parts. -/
theorem exists_unionEquiv (hY : IsSurfaceField v σ l Y)
    (hY₁ : IsSurfaceField v₁ (fun z => σ (j₁ z)) (fun z => l (j₁ z)) fun z => Y (j₁ z))
    (hY₂ : IsSurfaceField v₂ (fun z => σ (j₂ z)) (fun z => l (j₂ z)) fun z => Y (j₂ z))
    (h₁ : IsSubsurface v₁ v j₁) (h₂ : IsSubsurface v₂ v j₂) (hj : range j₂ = (range j₁)ᶜ) :
    ∃ (a : SobolevField hY ≃L[ℝ] SobolevField hY₁ × SobolevField hY₂)
      (b : SquareField hY ≃L[ℝ] SquareField hY₁ × SquareField hY₂),
      (∀ f, MemLp (fun z : surface v => f z) 2 (surfaceMetric hY).volume →
        b (squareVector hY f) = (squareVector hY₁ fun z => f (j₁ z),
          squareVector hY₂ fun z => f (j₂ z)) ∧
        ∀ K, squareForm hY f K = squareForm hY₁ (fun z => f (j₁ z)) (a K).1 +
          squareForm hY₂ (fun z => f (j₂ z)) (a K).2) ∧
      ∀ {B} (hB : IsBoundedTerm v B) (hB₁ : IsBoundedTerm v₁ fun z => B (j₁ z))
        (hB₂ : IsBoundedTerm v₂ fun z => B (j₂ z)) (K), b (termOperator hY hB K) =
          (termOperator hY₁ hB₁ (a K).1, termOperator hY₂ hB₂ (a K).2) := by
  have hc₁ : IsClosed (range j₁) := by
    rw [← compl_compl (range j₁), ← hj]
    exact h₂.isOpenEmbedding.isOpen_range.isClosed_compl
  have hc₂ : IsClosed (range j₂) := hj ▸ h₁.isOpenEmbedding.isOpen_range.isClosed_compl
  obtain ⟨r₁, e₁, s₁, t₁, h3, h4, h5, h6, h7, h8, h9⟩ := h₁.exists_restriction hY hY₁ hc₁
  obtain ⟨r₂, e₂, s₂, t₂, k3, k4, k5, k6, k7, k8, k9⟩ := h₂.exists_restriction hY hY₂ hc₂
  have h10 (f : SquareField hY) : t₁ (s₁ f) + t₂ (s₂ f) = f := Lp.ext <| by
    filter_upwards [h8 f, k8 f, Lp.coeFn_add (t₁ (s₁ f)) (t₂ (s₂ f))] with z k11 k12 k13
    have h10 : z ∈ range h₂.map ↔ z ∉ range h₁.map := by
      rw [h₁.mem_range_map, h₂.mem_range_map, hj, mem_compl_iff]
    rw [k13, Pi.add_apply, k11, k12]
    by_cases hz : z ∈ range h₁.map <;> simp only [indicator, h10, hz] <;> simp
  have h11 (K : SobolevField hY) : e₁ (r₁ K) + e₂ (r₂ K) = K :=
    MetricBundle.injective_jetValue _ (by rw [map_add, h4, k4, h3, k3, h10])
  obtain ⟨a, ha⟩ := exists_prodEquiv
    (fun K => MetricBundle.injective_jetValue _ (by rw [h3, h4, h7]))
    (fun K => MetricBundle.injective_jetValue _ (by rw [k3, k4, k7])) h11
  obtain ⟨b, hb⟩ := exists_prodEquiv h7 k7 h10
  refine ⟨a, b, fun f hf => ⟨?_, fun K => ?_⟩, fun hB hB₁ hB₂ K => ?_⟩
  · rw [hb, h₁.apply_squareVector h6 hf, h₂.apply_squareVector k6 hf]
  · rw [ha, squareForm, squareForm, squareForm, ← h₁.apply_squareVector h6 hf,
      ← h₂.apply_squareVector k6 hf]
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [h3, k3, h9, k9, ← inner_add_right, h10]
  · rw [hb, ha, h₁.apply_termOperator h6 h5 hB hB₁, h₂.apply_termOperator k6 k5 hB hB₂]

end FarFloer.Taubes
