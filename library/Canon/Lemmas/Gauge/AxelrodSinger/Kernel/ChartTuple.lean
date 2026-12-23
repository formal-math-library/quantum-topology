/-
Tuples of forms given in one chart and one parallel frame.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.ContinuousIntegral

/-!
# Tuples of forms given in one chart

A function on three-space with values in tuples of coefficients, zero off a compact set of
coordinates of points in the domain of one flat frame, is a smooth family of tuples of forms when
it is read in the frame of a chart and in that flat frame; with a parameter it is a smooth family
in every refined chart.

## Main definitions

* `Gauge.AxelrodSinger.chartTuple g o K c x₁ f`: the family with coefficients `f`.

## Main results

* `Gauge.AxelrodSinger.isSmoothTuple_chartTuple`;
* `Gauge.AxelrodSinger.contDiffOn_reading_chartTuple`.

This file contains lemmas and auxiliary definitions only.
-/

open Module Set Filter Manifold DiracSystem.SectionCharts
open scoped Manifold ContDiff Topology RealInnerProductSpace Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))
  (o : Manifold.Orientation (𝓡 3) M) (K : FlatFrames d M) (c x₁ : M)

open Classical in
/-- The family of tuples with coefficients `f` in the frame of the chart at `c` and the flat
frame at `x₁`, zero off the domain of the chart. -/
def chartTuple (f : EuclideanSpace ℝ (Fin 3) → Fin d → FormCoeff.Coeff 3) :
    ∀ x : M, Fin d → FormsAt 3 x :=
  fun x => if x ∈ (extChartAt (𝓡 3) c).source then
    K.unact x₁ x fun a => formVector g o c x (f (extChartAt (𝓡 3) c x) a)
  else 0

variable {g o K c x₁} {f : EuclideanSpace ℝ (Fin 3) → Fin d → FormCoeff.Coeff 3}

/-- The family vanishes where the coefficients do. -/
theorem chartTuple_eq_zero {x : M}
    (h : x ∈ (extChartAt (𝓡 3) c).source → f (extChartAt (𝓡 3) c x) = 0) :
    chartTuple g o K c x₁ f x = 0 := by
  rw [chartTuple]
  split_ifs with hx
  · simp only [h hx, Pi.zero_apply, map_zero]
    exact map_zero _
  · rfl

/-- The components of the family in any flat frame and in the frame of any chart. -/
theorem pointCoeff_act_chartTuple {e : M} {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ (extChartAt (𝓡 3) e).target)
    (hc : (extChartAt (𝓡 3) e).symm z ∈ (extChartAt (𝓡 3) c).source) (a : Fin d) :
    pointCoeff (positiveFrameMap g o e ((extChartAt (𝓡 3) e).symm z))
        (K.act e ((extChartAt (𝓡 3) e).symm z)
          (chartTuple g o K c x₁ f ((extChartAt (𝓡 3) e).symm z)) a) =
      ∑ b, (K.change e ((extChartAt (𝓡 3) e).symm z) *
          (K.change x₁ ((extChartAt (𝓡 3) e).symm z))ᵀ) a b •
        FormCoeff.pull (frameChange g o e c z)
          (f (extChartAt (𝓡 3) c ((extChartAt (𝓡 3) e).symm z)) b) := by
  rw [chartTuple, if_pos hc, K.act_unact_apply, map_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [map_smul, pointCoeff_formVector hz hc]

variable [T2Space M] {C : Set (EuclideanSpace ℝ (Fin 3))}

/-- **A smooth family of coefficients gives a smooth family of tuples in every refined chart.** -/
theorem contDiffOn_reading_chartTuple {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {V : Set Q} {F : Q → EuclideanSpace ℝ (Fin 3) → Fin d → FormCoeff.Coeff 3}
    (hF : ContDiffOn ℝ ∞ (fun p : Q × EuclideanSpace ℝ (Fin 3) => F p.1 p.2) (V ×ˢ univ))
    (hC : IsCompact C)
    (hCO : C ⊆ (extChartAt (𝓡 3) c).target ∩
      (extChartAt (𝓡 3) c).symm ⁻¹' (K.nhds x₁ : Set M))
    (h0 : ∀ q ∈ V, ∀ z ∉ C, F q z = 0)
    (e : Refined (EuclideanSpace ℝ (Fin 3)) M K.nhds) :
    ContDiffOn ℝ ∞ (fun p : Q × EuclideanSpace ℝ (Fin 3) => (flatCharts g o K).reading e
        (fun x => chartTuple g o K c x₁ (F p.1) (Refined.toBase x)) p.2)
      (V ×ˢ (extChartAt (𝓡 3) e).target) := by
  set φ := extChartAt (𝓡 3) c with hφ
  set e₀ : M := Refined.toBase e
  set ψ := extChartAt (𝓡 3) e₀ with hψ
  refine (contDiffOn_piLp 2).2 fun a p hp => ?_
  obtain ⟨q, z⟩ := p
  have hz : z ∈ ψ.target := Refined.extChartAt_target_subset e hp.2
  have hze : ψ.symm z ∈ K.nhds e₀ := Refined.toBase_symm_mem e hp.2
  have hcont : ContinuousAt ψ.symm z :=
    (continuousOn_extChartAt_symm (I := 𝓡 3) e₀).continuousAt
      ((isOpen_extChartAt_target e₀).mem_nhds hz)
  have hclosed : IsClosed (φ.symm '' C) := (hC.image_of_continuousOn
    ((continuousOn_extChartAt_symm (I := 𝓡 3) c).mono fun w hw => (hCO hw).1)).isClosed
  by_cases hzC : ψ.symm z ∈ φ.symm '' C
  · obtain ⟨w, hw, hwz⟩ := hzC
    have hzc : ψ.symm z ∈ φ.source := hwz ▸ φ.map_target (hCO hw).1
    have hz₁ : ψ.symm z ∈ K.nhds x₁ := hwz ▸ (hCO hw).2
    set A := K.change e₀ (ψ.symm z) * (K.change x₁ (ψ.symm z))ᵀ with hA
    set O := ψ.target ∩ ψ.symm ⁻¹' φ.source with hOdef
    have hO : IsOpen O := (continuousOn_extChartAt_symm (I := 𝓡 3) e₀).isOpen_inter_preimage
      (isOpen_extChartAt_target e₀) (isOpen_extChartAt_source c)
    have hzO : z ∈ O := ⟨hz, hzc⟩
    have hfc : ContDiffWithinAt ℝ ∞ (fun p : Q × EuclideanSpace ℝ (Fin 3) =>
        FormCoeff.pull (frameChange g o e₀ c p.2))
        (V ×ˢ (extChartAt (𝓡 3) e).target) (q, z) := by
      have h := (FormCoeff.contDiff_pull.comp_contDiffOn (contDiffOn_frameChange (g := g) (o := o)
        (c := e₀) (d := c) (O := O) inter_subset_left fun y hy => hy.2)).contDiffAt
          (hO.mem_nhds hzO)
      exact (h.comp (x := (q, z)) contDiffAt_snd).contDiffWithinAt
    have hco : ContDiffWithinAt ℝ ∞ (fun p : Q × EuclideanSpace ℝ (Fin 3) => φ (ψ.symm p.2))
        (V ×ˢ (extChartAt (𝓡 3) e).target) (q, z) := by
      have h : ContDiffOn ℝ ∞ (fun y => φ (ψ.symm y)) O :=
        (contDiffOn_ext_coord_change (I := 𝓡 3) (n := ∞) c e₀).mono fun y hy => ⟨hy.1, hy.2⟩
      exact ((h.contDiffAt (hO.mem_nhds hzO)).comp (x := (q, z)) contDiffAt_snd).contDiffWithinAt
    have hFb : ∀ b, ContDiffWithinAt ℝ ∞
        (fun p : Q × EuclideanSpace ℝ (Fin 3) => F p.1 (φ (ψ.symm p.2)) b)
        (V ×ˢ (extChartAt (𝓡 3) e).target) (q, z) := by
      have h := ContDiffWithinAt.comp (q, z)
        (f := fun p : Q × EuclideanSpace ℝ (Fin 3) => (p.1, φ (ψ.symm p.2)))
        (hF (q, φ (ψ.symm z)) ⟨hp.1, mem_univ _⟩) (contDiffWithinAt_fst.prodMk hco)
        fun p hp' => ⟨hp'.1, mem_univ _⟩
      exact contDiffWithinAt_pi.1 h
    have key : ∀ᶠ y in 𝓝 z, y ∈ O ∧
        K.change e₀ (ψ.symm y) * (K.change x₁ (ψ.symm y))ᵀ = A :=
      (hO.eventually_mem hzO).and (hcont.eventually (K.eventually_mul_transpose hze hz₁))
    have heq : ∀ (r : Q) (y : EuclideanSpace ℝ (Fin 3)), y ∈ O →
        K.change e₀ (ψ.symm y) * (K.change x₁ (ψ.symm y))ᵀ = A →
        (flatCharts g o K).reading e
            (fun x => chartTuple g o K c x₁ (F r) (Refined.toBase x)) y a =
          ∑ b, A a b • FormCoeff.pull (frameChange g o e₀ c y) (F r (φ (ψ.symm y)) b) := by
      intro r y hy hyA
      rw [← hyA]
      exact pointCoeff_act_chartTuple hy.1 hy.2 a
    refine (ContDiffWithinAt.sum (s := Finset.univ) fun b _ =>
      ((hfc.clm_apply (hFb b)).const_smul (A a b))).congr_of_eventuallyEq
        (((continuous_snd (X := Q)).continuousWithinAt.eventually key).mono fun p hp' =>
          heq p.1 p.2 hp'.1 hp'.2) (heq q z key.self_of_nhds.1 key.self_of_nhds.2)
  · have hzero : ∀ r ∈ V, ∀ y : EuclideanSpace ℝ (Fin 3), ψ.symm y ∉ φ.symm '' C →
        (flatCharts g o K).reading e
          (fun x => chartTuple g o K c x₁ (F r) (Refined.toBase x)) y a = 0 := by
      intro r hr y hy
      show pointCoeff (positiveFrameMap g o e₀ (ψ.symm y))
        (K.act e₀ (ψ.symm y) (chartTuple g o K c x₁ (F r) (ψ.symm y)) a) = 0
      rw [chartTuple_eq_zero fun hs => h0 r hr _ fun hC' => hy ⟨_, hC', φ.left_inv hs⟩]
      simp
    refine (contDiffWithinAt_const (c := (0 : FormCoeff.Coeff 3))).congr_of_eventuallyEq ?_
      (hzero q hp.1 z hzC)
    have key : ∀ᶠ y in 𝓝 z, ψ.symm y ∉ φ.symm '' C :=
      hcont.eventually (hclosed.isOpen_compl.mem_nhds hzC)
    filter_upwards [(continuous_snd (X := Q)).continuousWithinAt.eventually key,
      self_mem_nhdsWithin] with p hp' hm using hzero p.1 hm.1 p.2 hp'

variable (hC : IsCompact C)
  (hCO : C ⊆ (extChartAt (𝓡 3) c).target ∩ (extChartAt (𝓡 3) c).symm ⁻¹' (K.nhds x₁ : Set M))

include hC hCO in
/-- **Smooth coefficients give a smooth family of tuples.** -/
theorem isSmoothTuple_chartTuple (hf : ContDiff ℝ ∞ f) (h0 : ∀ z ∉ C, f z = 0) :
    IsSmoothTuple K (chartTuple g o K c x₁ f) := by
  refine (mem_sections_flatCharts_iff g o K _).1 ⟨fun x b _ => Submodule.mem_top, fun e => ?_⟩
  have hf' : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => f p.2)
      ((univ : Set ℝ) ×ˢ univ) := (hf.comp contDiff_snd).contDiffOn
  have h := contDiffOn_reading_chartTuple (g := g) (o := o) (Q := ℝ) (V := univ)
    (F := fun _ => f) hf' hC hCO (fun _ _ => h0) e
  have h' := h.comp (f := fun z => ((0 : ℝ), z))
    (contDiff_const.prodMk contDiff_id).contDiffOn (s := (extChartAt (𝓡 3) e).target)
    fun z hz => ⟨mem_univ _, hz⟩
  exact h'

end Gauge.AxelrodSinger

end
