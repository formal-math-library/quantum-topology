/-
Connections on the product of the line and a three-manifold with a hole.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Approximate
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.GapData

/-!
# Products with a hole

A four-manifold which is the product of the line and a three-manifold off an open set, the hole, may
be anything there.  A connection which is anti-self-dual in the hole has a charge there which is not
negative.  The rest of the charge is that of a connection on the product, off the hole.

## Main definitions

* `FurtherProofs.PropertyP.IsProductOffHole e' e j O a`: the product with the hole `O`.

## Main results

* `FurtherProofs.PropertyP.IsProductOffHole.tendsto_integral_chargeDensity`: the charge.
* `FurtherProofs.PropertyP.IsProductOffHole.energyDensity_eq_zero`: flat connections.
* `FurtherProofs.PropertyP.IsProductOffHole.curvature_add_eq_zero`: the equation.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter
open InstantonFloer (isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
  {N : Type} [TopologicalSpace N]

/-- The four-manifold `M'` with the frame `e'` is the product `M` of the line and `N` off the hole
`O`. -/
structure IsProductOffHole (e' : Fin 4 → (x : M') → TangentSpace I x)
    (e : Fin 4 → (x : M) → TangentSpace I x) (j : OpenPartialHomeomorph (ℝ × N) M)
    (O : Set (ℝ × N)) (a : OpenPartialHomeomorph M' M) : Prop where
  isFrameIdentification : IsFrameIdentification e' e a
  continuous : Continuous a
  isOpen : IsOpen O
  mem_source {x : M'} : j.symm (a x) ∉ O → x ∈ a.source
  mem_target {p : ℝ × N} : p ∉ O → j p ∈ a.target

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I ∞ M']
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {e' : Fin 4 → (x : M') → TangentSpace I x}
  {j : OpenPartialHomeomorph (ℝ × N) M} {O : Set (ℝ × N)} {a : OpenPartialHomeomorph M' M}
  {he' : IsLocalFrameOn I E ∞ e' univ} {X : Fin 4 → M → ℍ[ℝ]} {D : Fin 4 → M' → ℍ[ℝ]}

namespace IsProductOffHole

variable (h : IsProductOffHole e' e j O a) (he : IsLocalFrameOn I E ∞ e univ)
  (hX : IsConnection I q X) (hXD : ∀ x, j.symm (a x) ∉ O → ∀ᶠ y in 𝓝 x, ∀ k, X k (a y) = D k y)
include h hX hXD

/-- The curvatures agree off the hole. -/
theorem curvature_eq {x : M'} (hx : j.symm (a x) ∉ O) (i k : Fin 4) :
    curvature he' D i k x = curvature he X i k (a x) := by
  have := FiniteDimensional.complete ℝ E
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1
    ((hXD x hx).and (a.open_source.mem_nhds (h.mem_source hx)))
  exact curvature_eq_of_identification h.isFrameIdentification hUo (fun y hy => (hU y hy).2)
    (fun l => (hX l).1) (fun y hy => (hU y hy).1) hxU i k

variable [MeasurableSpace E] [BorelSpace E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [ChartedSpace H' N] [IsManifold J ∞ N] [MulAction G N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E' ∞ f univ} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} (hp : IsProductPart G f e univ τ R j)
include he hp

/-- **The charge off the hole.** -/
theorem tendsto_integral_chargeDensity [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M]
    [SigmaCompactSpace M] [MeasurableSpace M'] [BorelSpace M'] [MeasurableSpace E'] [BorelSpace E']
    [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N] [T2Space N]
    (hD : Integrable (chargeDensity he' D) (frameVolume e')) :
    Tendsto (fun b => ∫ t in -b..b, ∫ y, Oᶜ.indicator (chargeDensity
      (isLocalFrameOn_cylinderFrame hf) (productForm R j X)) (t, y) ∂frameVolume f) atTop
        (𝓝 (∫ x in {x | j.symm (a x) ∉ O}, chargeDensity he' D x ∂frameVolume e')) := by
  have hj : ∀ z, j (j.symm z) = z := fun z => j.right_inv (hp.target_eq.superset trivial)
  have hU : MeasurableSet {x | j.symm (a x) ∉ O} :=
    (h.isOpen.preimage (hp.continuous_symm_line.comp h.continuous)).measurableSet.compl
  set F : M → ℝ := {z | j.symm z ∉ O}.indicator (chargeDensity he X) with hF
  -- the charge density on the product
  have h1 : a.symm.source.indicator ({x | j.symm (a x) ∉ O}.indicator (chargeDensity he' D) ∘
      a.symm) = F := by
    funext z
    by_cases hz : j.symm z ∈ O
    · rw [hF, indicator_of_notMem (show z ∉ {z | j.symm z ∉ O} from not_not.2 hz)]
      by_cases hz' : z ∈ a.symm.source
      · rw [indicator_of_mem hz', Function.comp_apply, indicator_of_notMem]
        rw [mem_ofPred_eq, a.right_inv hz']
        exact not_not.2 hz
      · rw [indicator_of_notMem hz']
    · have hz' : z ∈ a.target := hj z ▸ h.mem_target hz
      have h2 : j.symm (a (a.symm z)) ∉ O := by rwa [a.right_inv hz']
      rw [hF, indicator_of_mem (show z ∈ a.symm.source from hz'), indicator_of_mem hz,
        Function.comp_apply, indicator_of_mem h2]
      simp only [chargeDensity, h.curvature_eq (he' := he') he hX hXD h2, a.right_inv hz']
  obtain ⟨h2, h3⟩ := h.isFrameIdentification.symm.integral_indicator_comp (hD.indicator hU)
  rw [h1] at h2 h3
  have h4 : ∫ x in {x | j.symm (a x) ∉ O}, chargeDensity he' D x ∂frameVolume e' =
      ∫ z, F z ∂frameVolume e := by
    rw [h3, ← integral_indicator hU]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => indicator_of_notMem
      (show x ∉ {x | j.symm (a x) ∉ O} from fun h' => hx (h.mem_source h')) _).symm
  have h5 := tendsto_setIntegral_of_monotone (f := F) (μ := frameVolume e)
    (s := fun b : ℝ => τ ⁻¹' Ioc (-b) b)
    (fun n => hp.contMDiff_time.continuous.measurable measurableSet_Ioc) (fun m n hmn =>
      preimage_mono (Ioc_subset_Ioc (neg_le_neg hmn) hmn)) h2.integrableOn
  have h6 : ⋃ b : ℝ, τ ⁻¹' Ioc (-b) b = univ := eq_univ_of_forall fun x =>
    mem_iUnion.2 ⟨|τ x| + 1, (by linarith [neg_abs_le (τ x)] : -(|τ x| + 1) < τ x),
      (by linarith [le_abs_self (τ x)] : τ x ≤ |τ x| + 1)⟩
  rw [h6, Measure.restrict_univ, ← h4] at h5
  refine h5.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with b hb
  rw [(hp.setIntegral_eq hf he measurableSet_Ioc (subset_univ _)
    hp.contMDiff_time.continuous.measurable h2.integrableOn).2,
    intervalIntegral.integral_of_le (by linarith)]
  refine integral_congr_ae (.of_forall fun t => integral_congr_ae (.of_forall fun y => ?_))
  have h7 := hp.chargeDensity_productForm (p := (t, y)) hf he (mem_univ _)
    fun k => (hX k).1.mdifferentiable (by simp) _
  beta_reduce
  rw [hF]
  by_cases hy : (t, y) ∈ O
  · rw [indicator_of_notMem (show (t, y) ∉ Oᶜ from not_not.2 hy), indicator_of_notMem]
    rw [mem_ofPred_eq, hp.symm_apply_line]
    exact not_not.2 hy
  · rw [indicator_of_mem (show (t, y) ∈ Oᶜ from hy), indicator_of_mem, h7]
    rwa [mem_ofPred_eq, hp.symm_apply_line]

/-- **Flat connections.**  A connection which is anti-self-dual in the hole, without charge there,
and flat outside is flat. -/
theorem energyDensity_eq_zero [MeasurableSpace M'] [BorelSpace M'] [BoundarylessManifold I M']
    [MulAction G M']
    (hD : IsConnection I q D)
    (hDi : Integrable (energyDensity he' D) (frameVolume e'))
    (h0 : ∀ x, j.symm (a x) ∈ O → ∀ i, selfDualCurvature he' D i x = 0)
    (hr : ∫ x in {x | j.symm (a x) ∈ O}, chargeDensity he' D x ∂frameVolume e' = 0)
    (hX0 : ∀ p ∉ closure O,
      energyDensity (isLocalFrameOn_cylinderFrame hf) (productForm R j X) p = 0) :
    energyDensity he' D = 0 := by
  have hj : ∀ z, j (j.symm z) = z := fun z => j.right_inv (hp.target_eq.superset trivial)
  have hU : IsOpen {x | j.symm (a x) ∈ O} :=
    h.isOpen.preimage (hp.continuous_symm_line.comp h.continuous)
  have hc := hD.continuous_energyDensity (he := he')
  -- in the hole
  have h1 : ∀ x ∈ {x | j.symm (a x) ∈ O}, energyDensity he' D x = 0 := by
    have := isOpenPosMeasure_frameVolume he'
    have h1 : ∫ x in {x | j.symm (a x) ∈ O}, energyDensity he' D x ∂frameVolume e' = 0 := by
      rw [← mul_zero 2, ← hr, ← integral_const_mul]
      refine setIntegral_congr_fun hU.measurableSet fun x hx => ?_
      rw [energyDensity_eq, Finset.sum_eq_zero fun i _ => by rw [h0 x hx i, norm_zero, zero_pow
        two_ne_zero], zero_add]
    exact Measure.eqOn_open_of_ae_eq (g := 0) ((integral_eq_zero_iff_of_nonneg
      (energyDensity_nonneg he' D) hDi.integrableOn).1 h1) hU hc.continuousOn continuousOn_const
  funext x
  by_cases hx : j.symm (a x) ∈ O
  · exact h1 x hx
  by_cases hx' : j.symm (a x) ∈ closure O
  · refine (isClosed_singleton.preimage hc).closure_subset_iff.2 h1
      (mem_closure_iff_frequently.2 ?_)
    have hxa := h.mem_source hx
    have h2 : Tendsto (fun p => a.symm (j p)) (𝓝 (j.symm (a x))) (𝓝 x) := by
      have h3 := (a.continuousAt_symm (a.map_source hxa)).tendsto
      rw [a.left_inv hxa] at h3
      refine h3.comp ?_
      conv_rhs => rw [← hj (a x)]
      exact (hp.contMDiffAt (p := j.symm (a x)) (mem_univ _)).continuousAt
    have h3 : ∀ᶠ p in 𝓝 (j.symm (a x)), j p ∈ a.target := by
      refine (hp.contMDiffAt (p := j.symm (a x)) (mem_univ _)).continuousAt.eventually_mem
        (a.open_target.mem_nhds ?_)
      rw [hj]
      exact a.map_source hxa
    refine h2.frequently (((mem_closure_iff_frequently.1 hx').and_eventually h3).mono
      fun p ⟨hpO, hpa⟩ => ?_)
    rwa [mem_ofPred_eq, a.right_inv hpa, hp.symm_apply_line]
  · have h2 := hX0 _ hx'
    rw [hp.energyDensity_productForm (p := j.symm (a x)) hf he (mem_univ _)
      fun k => (hX k).1.mdifferentiable (by simp) _, hj] at h2
    rw [Pi.zero_apply, ← h2]
    exact Finset.sum_congr rfl fun i _ => by
      rw [h.curvature_eq he hX hXD hx, h.curvature_eq he hX hXD hx]

/-- **The equation off the hole.** -/
theorem curvature_add_eq_zero [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E']
    [BorelSpace E'] [MeasurableSpace N] [BorelSpace N] {S : SliceTerm hf q}
    {Q : Perturbation (I := I) e q} {ρ : ℝ → ℝ} (hQ : Q.IsProductTerm S R j ρ)
    (hD : ∀ x, j.symm (a x) ∉ O → ∀ i, selfDualCurvature he' D i x + Q.toFun X i (a x) = 0)
    {p : ℝ × N} (hpO : p ∉ O) (i : Fin 3) :
    curvature (isLocalFrameOn_cylinderFrame hf) (productForm R j X) 0 i.succ p +
      curvature (isLocalFrameOn_cylinderFrame hf) (productForm R j X) (i + 1).succ (i + 2).succ p +
        ρ p.1 • S.toFun (timeSlice (productForm R j X) p.1) i p.2 = 0 := by
  have h1 := hp.selfDualCurvature_productForm (p := p) hf he (mem_univ _)
    (fun k => (hX k).1.mdifferentiable (by simp) _) i
  have h2 := hQ.toFun_eq p.1 i p.2 hX
  have h3 := a.right_inv (h.mem_target hpO)
  have h4 : j.symm (a (a.symm (j p))) ∉ O := by
    rwa [h3, hp.symm_apply_line]
  have h5 : ∀ k, selfDualCurvature he X k (j p) + Q.toFun X k (j p) = 0 := fun k => by
    have h5 := hD _ h4 k
    rw [selfDualCurvature, selfDual] at h5 ⊢
    rwa [h.curvature_eq he hX hXD h4, h.curvature_eq he hX hXD h4, h3] at h5
  refine (congrArg₂ (· + ·) h1 h2.symm).trans ?_
  simp only [← Finset.sum_add_distrib, ← smul_add, h5, smul_zero, Finset.sum_const_zero]

end IsProductOffHole

end FurtherProofs.PropertyP
