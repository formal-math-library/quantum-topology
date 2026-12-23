/-
Spaces of orbits which correspond to each other have the same volume.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.OrbitChart

/-!
# The volume of spaces of orbits which correspond

Let two spaces of solutions correspond to each other, with distances which are comparable, such that
orbits go to orbits and coordinates to coordinates up to rotations.  Then the volumes of the spaces
of orbits correspond.

## Main definitions

* `FurtherProofs.InstantonKnot.IsOrbitEquiv`: spaces of solutions which correspond.
* `FurtherProofs.InstantonKnot.IsOrbitEquiv.orbits`: the orbits which correspond.

## Main results

* `FurtherProofs.InstantonKnot.IsOrbitEquiv.isOrbitChart_comp`: the parametrisations correspond.
* `FurtherProofs.InstantonKnot.IsOrbitEquiv.isDensityChart_map`: **the volumes correspond**.
* `FurtherProofs.InstantonKnot.eq_of_isOrbitChart`: the volume is unique.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Density

variable {E S S' : Type*} [MeasurableSpace E] [MeasurableSpace S] [MeasurableSpace S']
  {μ μ' : Measure S} {ν : Measure E}

/-- **Measures with the same densities** in countably many parametrised parts agree. -/
theorem eq_of_isDensityChart {ι : Type*} {V : ι → Set E} {φ : ι → E → S} {g : ι → E → ℝ}
    {C : Set ι} (hC : C.Countable) (hcov : ⋃ i ∈ C, φ i '' V i = univ)
    (h : ∀ i ∈ C, IsDensityChart μ ν (V i) (φ i) (g i))
    (h' : ∀ i ∈ C, IsDensityChart μ' ν (V i) (φ i) (g i)) : μ = μ' :=
  (Measure.ext_iff_of_biUnion_eq_univ hC hcov).2 fun i hi =>
    ((h i hi).restrict_image (h i hi).measurableSet subset_rfl).trans
      ((h' i hi).restrict_image (h i hi).measurableSet subset_rfl).symm

/-- The parametrised parts of the image of a measure. -/
theorem IsDensityChart.map {V : Set E} {φ : E → S} {g g' : E → ℝ} (h : IsDensityChart μ ν V φ g)
    (e : S ≃ᵐ S') (hg : EqOn g g' V) : IsDensityChart (μ.map e) ν V (fun s => e (φ s)) g' where
  measurableSet := h.measurableSet
  measurableEmbedding := e.measurableEmbedding.comp h.measurableEmbedding
  nonneg hs := hg hs ▸ h.nonneg hs
  aemeasurable := h.aemeasurable.congr (ae_restrict_of_forall_mem h.measurableSet fun _ hs => hg hs)
  measure_image {A} hA hAV := by
    have h1 : (fun s => e (φ s)) '' A = e '' (φ '' A) := (image_image _ _ _).symm
    rw [e.map_apply, h1, e.preimage_image, h.measure_image hA hAV]
    exact setLIntegral_congr_fun hA fun s hs => congrArg ENNReal.ofReal (hg (hAV hs))

end Density

section Unique

variable {E G S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Group G] [MulAction G S] [PseudoEMetricSpace S]
  [IsIsometricSMul G S]

/-- **The volume of a space of orbits is unique** if there are parametrisations near each point. -/
theorem eq_of_isOrbitChart [LindelofSpace (OrbitSpace G S)] {σ : S → S → ℝ≥0∞} {ω : S → S → E}
    {μ μ' : Measure (OrbitSpace G S)}
    (hc : ∀ z : S, ∃ (V : Set E) (γ : E → S), IsOrbitChart G σ ω V γ ∧ ∃ s ∈ V, γ s = z)
    (hμ : ∀ (V : Set E) (γ : E → S), IsOrbitChart G σ ω V γ →
      IsDensityChart μ volume V (fun s => OrbitSpace.mk (γ s)) (orbitDensity ω γ))
    (hμ' : ∀ (V : Set E) (γ : E → S), IsOrbitChart G σ ω V γ →
      IsDensityChart μ' volume V (fun s => OrbitSpace.mk (γ s)) (orbitDensity ω γ)) : μ = μ' := by
  choose V γ hγ s hs hz using hc
  choose r hr using fun q : OrbitSpace G S => q.exists_mk_eq
  obtain ⟨C, hC, hCu⟩ := LindelofSpace.elim_nhds_subcover
    (fun q => (fun t => OrbitSpace.mk (γ (r q) t)) '' V (r q)) fun q => by
      have h1 := (hγ (r q)).isOpenEmbedding.isOpen_range
      rw [domRestrict_eq, range_comp, Subtype.range_coe] at h1
      exact h1.mem_nhds ⟨_, hs _, (congrArg OrbitSpace.mk (hz _)).trans (hr q)⟩
  exact eq_of_isDensityChart hC hCu (fun q _ => hμ _ _ (hγ (r q))) fun q _ => hμ' _ _ (hγ (r q))

end Unique

variable {E G S G' S' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]
  [MulAction G S] [PseudoEMetricSpace S] [Group G'] [MulAction G' S'] [PseudoEMetricSpace S']

/-- **Spaces of solutions which correspond**, with their orbits, and with their coordinates up to
rotations. -/
structure IsOrbitEquiv (G G' : Type*) [Group G] [MulAction G S] [Group G'] [MulAction G' S']
    (ω : S → S → E) (ω' : S' → S' → E) (e : S ≃ S') : Prop where
  exists_smul_eq_iff (x y : S) : (∃ g : G', g • e x = e y) ↔ ∃ g : G, g • x = y
  exists_edist_le : ∃ C : ℝ≥0, ∀ x y, edist (e x) (e y) ≤ C * edist x y ∧
    edist x y ≤ C * edist (e x) (e y)
  exists_isometry (x : S) : ∃ R : E ≃ₗᵢ[ℝ] E, ∀ y, edist x y ≠ ⊤ → ω' (e x) (e y) = R (ω x y)

namespace IsOrbitEquiv

variable {ω : S → S → E} {ω' : S' → S' → E} {e : S ≃ S'} (h : IsOrbitEquiv G G' ω ω' e)
include h

theorem symm : IsOrbitEquiv G' G ω' ω e.symm where
  exists_smul_eq_iff x y := by
    simpa using (h.exists_smul_eq_iff (e.symm x) (e.symm y)).symm
  exists_edist_le := h.exists_edist_le.imp fun C hC x y => by
    simpa using (hC (e.symm x) (e.symm y)).symm
  exists_isometry x := by
    obtain ⟨R, hR⟩ := h.exists_isometry (e.symm x)
    obtain ⟨C, hC⟩ := h.exists_edist_le
    refine ⟨R.symm, fun y hy => ?_⟩
    have h1 := (hC (e.symm x) (e.symm y)).2
    rw [e.apply_symm_apply, e.apply_symm_apply] at h1
    rw [R.eq_symm_apply, ← hR _ (h1.trans_lt (ENNReal.mul_lt_top (by simp) hy.lt_top)).ne,
      e.apply_symm_apply, e.apply_symm_apply]

theorem continuous : Continuous e :=
  let ⟨_, hC⟩ := h.exists_edist_le
  LipschitzWith.continuous fun x y => (hC x y).1

section Orbits

variable [IsIsometricSMul G S] [IsIsometricSMul G' S']

omit h in
/-- Continuous functions of the orbits. -/
private theorem continuous_of_mk {X : Type*} [TopologicalSpace X] {f : OrbitSpace G S → X}
    (hf : Continuous fun x : S => f (OrbitSpace.mk x)) : Continuous f :=
  continuous_iff_continuousAt.2 fun q => by
    obtain ⟨x, rfl⟩ := q.exists_mk_eq
    rw [ContinuousAt, ← OrbitSpace.map_mk_nhds, tendsto_map'_iff]
    exact hf.tendsto x

/-- **The orbits which correspond.** -/
def orbits : OrbitSpace G S ≃ₜ OrbitSpace G' S' where
  toEquiv := Quotient.congr e fun x y => (h.exists_smul_eq_iff y x).symm
  continuous_toFun := continuous_of_mk (OrbitSpace.continuous_mk.comp h.continuous)
  continuous_invFun := continuous_of_mk (OrbitSpace.continuous_mk.comp h.symm.continuous)

theorem orbits_mk (x : S) : h.orbits (OrbitSpace.mk x) = OrbitSpace.mk (e x) := rfl

end Orbits

/-- The coordinates of nearby points differ by a rotation. -/
private theorem exists_eventuallyEq {V : Set E} {γ : E → S} (hγ : IsOrbitChart G edist ω V γ)
    {s : E} (hs : s ∈ V) : ∃ R : E ≃ₗᵢ[ℝ] E,
      (fun u => ω' (e (γ s)) (e (γ u))) =ᶠ[𝓝 s] R ∘ fun u => ω (γ s) (γ u) := by
  obtain ⟨R, hR⟩ := h.exists_isometry (γ s)
  refine ⟨R, ?_⟩
  filter_upwards [(hγ.continuousOn.continuousAt (hγ.isOpen.mem_nhds hs)).eventually
    (Metric.eball_mem_nhds (γ s) ENNReal.zero_lt_top)] with u hu
  exact hR _ (by rw [edist_comm]; exact hu.ne)

variable [FiniteDimensional ℝ E]

/-- The density is the same. -/
theorem orbitDensity_comp {V : Set E} {γ : E → S} (hγ : IsOrbitChart G edist ω V γ) {s : E}
    (hs : s ∈ V) : orbitDensity ω' (e ∘ γ) s = orbitDensity ω γ s := by
  obtain ⟨R, hR⟩ := h.exists_eventuallyEq hγ hs
  have h2 : (fderiv ℝ (R ∘ fun u => ω (γ s) (γ u)) s).det =
      (R : E →L[ℝ] E).det * (fderiv ℝ (fun u => ω (γ s) (γ u)) s).det := by
    rw [R.comp_fderiv]
    exact LinearMap.det_comp _ _
  have h3 : |(R : E →L[ℝ] E).det| = 1 :=
    (LinearMap.normDet_eq_abs_det _).symm.trans R.toLinearIsometry.normDet_eq_one
  have h4 : orbitDensity ω' (e ∘ γ) s = |(fderiv ℝ (R ∘ fun u => ω (γ s) (γ u)) s).det| :=
    congrArg (fun L : E →L[ℝ] E => |L.det|) hR.fderiv_eq
  rw [h4, h2, abs_mul, h3, one_mul, orbitDensity]

/-- **The parametrisations of orbits correspond.** -/
theorem isOrbitChart_comp {V : Set E} {γ : E → S} (hγ : IsOrbitChart G edist ω V γ) :
    IsOrbitChart G' edist ω' V (e ∘ γ) where
  isOpen := hγ.isOpen
  continuousOn := h.continuous.comp_continuousOn hγ.continuousOn
  injective s hs t ht hst := hγ.injective s hs t ht ((h.exists_smul_eq_iff _ _).1 hst)
  absorbing s hs N hN := by
    have h1 := (h.symm.continuous.tendsto (e (γ s))).eventually
      (by rw [e.symm_apply_apply]; exact hγ.absorbing s hs N hN)
    filter_upwards [h1] with y ⟨t, ht, hty⟩
    refine ⟨t, ht, ?_⟩
    simpa using (h.exists_smul_eq_iff (γ t) (e.symm y)).2 hty
  speed s hs := by
    obtain ⟨C, hC⟩ := h.exists_edist_le
    obtain ⟨C', hC'⟩ := hγ.speed s hs
    refine ⟨C * C', hC'.mono fun u hu => (hC _ _).1.trans ?_⟩
    rw [ENNReal.coe_mul, mul_assoc]
    gcongr
  velocity s hs := by
    obtain ⟨R, hR⟩ := h.exists_eventuallyEq hγ hs
    obtain ⟨L, hL⟩ := hγ.velocity s hs
    exact ⟨L.trans R.toContinuousLinearEquiv,
      ((R.toContinuousLinearEquiv : E →L[ℝ] E).hasFDerivAt.comp s hL).congr_of_eventuallyEq hR⟩
  continuousOn_density := hγ.continuousOn_density.congr fun _ hs => h.orbitDensity_comp hγ hs

/-- **The volumes correspond.** -/
theorem isDensityChart_map [IsIsometricSMul G S] [IsIsometricSMul G' S'] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure (OrbitSpace G S)}
    (hμ : ∀ (V : Set E) (γ : E → S), IsOrbitChart G edist ω V γ →
      IsDensityChart μ volume V (fun s => OrbitSpace.mk (γ s)) (orbitDensity ω γ))
    {V : Set E} {γ : E → S'} (hγ : IsOrbitChart G' edist ω' V γ) :
    IsDensityChart (μ.map h.orbits) volume V (fun s => OrbitSpace.mk (γ s))
      (orbitDensity ω' γ) := by
  have h1 := (hμ _ _ (h.symm.isOrbitChart_comp hγ)).map h.orbits.toMeasurableEquiv
    fun _ hs => h.symm.orbitDensity_comp hγ hs
  have h2 (s : E) : h.orbits (OrbitSpace.mk (e.symm (γ s))) = OrbitSpace.mk (γ s) := by
    rw [h.orbits_mk, e.apply_symm_apply]
  exact (congrArg (IsDensityChart (μ.map h.orbits) volume V · (orbitDensity ω' γ))
    (funext h2)).mp h1

end IsOrbitEquiv

end FurtherProofs.InstantonKnot
