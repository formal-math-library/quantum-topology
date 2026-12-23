/-
Limits of the derivatives of the conditions of families of insertions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.FrameCoordinates
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.SolutionFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.TransportLimit
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Transverse
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.BorderLimit

/-!
# Limits of the derivatives of families of conditions

If parameters, connections, forms and points converge, then so do the derivatives of the conditions
of a family of insertions.

## Main results

* `FurtherProofs.PropertyP.Insertions.IsFamily.tendsto_familyDeriv`: in the parameters and the
  connection.
* `FurtherProofs.PropertyP.Insertions.tendsto_derivPoints_of_contDiffAt`: in the points.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

section Points

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {e : Fin 4 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)

include he

/-- The derivative of a function at nearby points in the coordinates. -/
private theorem eventually_hasFDerivAt_frameShift (x : M) (Y : Type*) [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] : ∀ᶠ ξ in 𝓝 (0 : ℍ[ℝ]), ∀ f : M → Y,
      MDifferentiable I 𝓘(ℝ, Y) f → ∃ T, HasFDerivAt (fun ξ => f (frameShift e x ξ)) T ξ ∧
        frameDifferential e f (frameShift e x ξ) =
          T ∘L frameDifferential e (frameCoordinates e x) (frameShift e x ξ) := by
  have h0 : Tendsto (frameShift e x) (𝓝 0) (𝓝 x) := by
    have h := (eventually_contMDiffAt_frameShift (e := e) (x := x)).self_of_nhds.continuousAt
    rwa [ContinuousAt, frameShift_zero] at h
  filter_upwards [h0.eventually (eventually_frameDifferential_eq_comp he x),
    eventually_frameCoordinates_frameShift he x,
    eventually_contMDiffAt_frameShift (e := e) (x := x)] with ξ h1 h2 h3 f hf
  refine ⟨_, (MDifferentiableAt.comp ξ (hf _) (h3.mdifferentiableAt
    (by simp))).differentiableAt.hasFDerivAt, ?_⟩
  have h4 := h1 Y f (hf _)
  rwa [h2] at h4

/-- **Limits of the derivatives of the conditions in the points**, if in coordinates the conditions
are values of a differentiable function. -/
theorem Insertions.tendsto_derivPoints_of_contDiffAt {G : Type*} [Group G] [MulAction G M]
    {q : G → ℍ[ℝ]} {ι κ Φ : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    {D : Type*} {𝓕 : Filter D} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {V : X × (ι → ℍ[ℝ]) → ι → ℍ[ℝ] × Φ} (hV : ContDiffAt ℝ 1 V 0) {C : D → Insertions e G ι κ Φ}
    {A : D → Fin 4 → M → ℍ[ℝ]} {u : D → X × (ι → ℍ[ℝ])} (hu : Tendsto u 𝓕 (𝓝 0)) {x : ι → M}
    (hVC : ∀ᶠ a in 𝓕, ∀ᶠ ξ in 𝓝 (u a).2,
      V ((u a).1, ξ) = (C a).value q (A a) fun i => frameShift e (x i) (ξ i))
    (hC : ∀ a i,
      MDifferentiable I 𝓘(ℝ, ℍ[ℝ]) (transportSum q ((C a).path i) ((C a).weight i) (A a)))
    (hΦ : ∀ a i, MDifferentiable I 𝓘(ℝ, Φ) ((C a).place i)) :
    Tendsto (fun a => (C a).derivPoints q (A a) fun i => frameShift e (x i) ((u a).2 i)) 𝓕
      (𝓝 (fderiv ℝ V 0 ∘L .inr ℝ X (ι → ℍ[ℝ]))) := by
  have hui : ∀ i, Tendsto (fun a => (u a).2 i) 𝓕 (𝓝 0) := tendsto_pi_nhds.1 hu.snd_nhds
  have hsh : ∀ i, Tendsto (fun a => frameShift e (x i) ((u a).2 i)) 𝓕 (𝓝 (x i)) := fun i => by
    have h1 := (eventually_contMDiffAt_frameShift (e := e) (x := x i)).self_of_nhds.continuousAt
    have h2 := h1.tendsto.comp (hui i)
    rwa [frameShift_zero] at h2
  set R : D → (ι → ℍ[ℝ]) →L[ℝ] ι → ℍ[ℝ] := fun a => .pi fun i =>
    frameDifferential e (frameCoordinates e (x i)) (frameShift e (x i) ((u a).2 i)) ∘L .proj i
  have hR : Tendsto R 𝓕 (𝓝 (.id ℝ (ι → ℍ[ℝ]))) := tendsto_of_forall_apply fun v =>
    tendsto_pi_nhds.2 fun i => ((ContinuousLinearMap.apply ℝ ℍ[ℝ] (v i)).continuous.tendsto _).comp
      ((tendsto_frameDifferential_frameCoordinates he (x i)).comp (hsh i))
  have h1 : Tendsto (fun a => fderiv ℝ V (u a)) 𝓕 (𝓝 (fderiv ℝ V 0)) :=
    ((hV.fderiv_right (m := 0) le_rfl).continuousAt.tendsto).comp hu
  have h2 : Continuous fun p : (X × (ι → ℍ[ℝ]) →L[ℝ] ι → ℍ[ℝ] × Φ) ×
      ((ι → ℍ[ℝ]) →L[ℝ] ι → ℍ[ℝ]) => p.1 ∘L .inr ℝ X (ι → ℍ[ℝ]) ∘L p.2 :=
    continuous_fst.clm_comp (continuous_const.clm_comp continuous_snd)
  refine ((h2.tendsto (_, .id ℝ _)).comp (h1.prodMk_nhds hR)).congr' ?_
  filter_upwards [hVC, hu.eventually (hV.eventually (by simp)),
    eventually_all.2 fun i => (hui i).eventually (eventually_hasFDerivAt_frameShift he (x i) ℍ[ℝ]),
    eventually_all.2 fun i => (hui i).eventually (eventually_hasFDerivAt_frameShift he (x i) Φ)]
    with a h3 h4 h5 h6
  refine ContinuousLinearMap.ext fun v => funext fun i => ?_
  have h7 : HasFDerivAt (fun ξ => V ((u a).1, ξ)) (fderiv ℝ V (u a) ∘L .inr ℝ X (ι → ℍ[ℝ]))
      (u a).2 := HasFDerivAt.comp (f := fun ξ : ι → ℍ[ℝ] => ((u a).1, ξ)) (u a).2
        (h4.differentiableAt one_ne_zero).hasFDerivAt (hasFDerivAt_prodMk_right (u a).1 (u a).2)
  obtain ⟨T, hT, hT'⟩ := h5 i _ (hC a i)
  obtain ⟨T', hT₁, hT₁'⟩ := h6 i _ (hΦ a i)
  have h8 := (hT.prodMk hT₁).comp (u a).2 (hasFDerivAt_apply (𝕜 := ℝ) i (u a).2)
  have h9 := (hasFDerivAt_pi'.1 (h7.congr_of_eventuallyEq (h3.mono fun ξ h => h.symm)) i).unique h8
  have h10 := DFunLike.congr_fun h9 (R a v)
  refine h10.trans (Prod.ext ?_ ?_)
  · exact (DFunLike.congr_fun hT' (v i)).symm
  · exact (DFunLike.congr_fun hT₁' (v i)).symm

end Points

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {n : ℕ}
  {D : Type*} {𝓕 : Filter D} {t v : D → Z} {t₀ v₀ : Z} (ht : Tendsto t 𝓕 (𝓝 t₀))
  (hv : Tendsto v 𝓕 (𝓝 v₀))

section Weights

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → (x : M) → TangentSpace I x} {x₀ x : M}
  {γ : κ → PathSystem e G x₀} {F : κ → Set M} {W : Z → κ → M → ℝ} (hW : IsWeightFamily n γ F W)
  {O : Set M} (hO : IsOpen O)
  (hγ : ∀ k, x ∈ F k → ∀ s ∈ Icc (0 : ℝ) 1, (γ k).point (s, x) ∈ O)
  {A a : D → ι → M → ℍ[ℝ]} {A₀ a₀ : ι → M → ℍ[ℝ]}
  (hA : ∀ᶠ n in 𝓕, ∀ i, Continuous (A n i) ∧ ∀ z, (A n i z).re = 0)
  (hA₀ : ∀ i, Continuous (A₀ i) ∧ ∀ z, (A₀ i z).re = 0)
  (hlim : IsVanishingFamily 𝓕 O fun n => A n - A₀) {y : D → M} (hy : Tendsto y 𝓕 (𝓝 x))

namespace IsWeightFamily

include ht hW hO hγ hA hA₀ hlim hy

omit [IsManifold I ∞ M] in
/-- **Limits of the first variations of sums of transports**, with weights which converge. -/
theorem tendsto_transportSumDeriv
    (ha : ∀ᶠ n in 𝓕, ∀ i, ContinuousOn (a n i) O ∧ ∀ z ∈ O, (a n i z).re = 0)
    (ha₀ : ∀ i, ContinuousOn (a₀ i) O ∧ ∀ z ∈ O, (a₀ i z).re = 0)
    (hlim' : IsVanishingFamily 𝓕 O fun n => a n - a₀) :
    Tendsto (fun n => transportSumDeriv q γ (W (t n)) (A n) (a n) (y n)) 𝓕
      (𝓝 (transportSumDeriv q γ (W t₀) A₀ a₀ x)) := by
  refine tendsto_finsetSum _ fun k _ => ?_
  by_cases hx : x ∈ F k
  · exact (((hW.contMDiff k).continuous.tendsto (t₀, x)).comp (ht.prodMk_nhds hy)).smul
      (PathSystem.tendsto_holonomyDeriv hO (hW.subset_source k hx) (hγ k hx) hA hA₀ hlim hy ha
        ha₀ hlim')
  · rw [hW.eq_zero _ _ hx, zero_smul]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hy.eventually ((hW.isClosed k).isOpen_compl.mem_nhds hx)] with n hn
    rw [hW.eq_zero _ _ hn, zero_smul]

include hv

/-- **Limits of sums of transports**, with the derivatives of the weights. -/
theorem tendsto_transportSum_fderiv (hn : n ≠ 0) :
    Tendsto (fun n => transportSum q γ (fun k y => fderiv ℝ (fun t => W t k y) (t n) (v n)) (A n)
      (y n)) 𝓕 (𝓝 (transportSum q γ (fun k y => fderiv ℝ (fun t => W t k y) t₀ v₀) A₀ x)) := by
  have hn' : (1 : WithTop ℕ∞) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  refine tendsto_finsetSum _ fun k _ => ?_
  by_cases hx : x ∈ F k
  · have h1 := continuousAt_fderiv_param (w := fun t y => W t k y)
      (((hW.contMDiff k).of_le hn').contMDiffAt (x := (t₀, x)))
    exact ((isBoundedBilinearMap_apply.continuous.tendsto (_, v₀)).comp
      ((h1.tendsto.comp (ht.prodMk_nhds hy)).prodMk_nhds hv)).smul
      (PathSystem.tendsto_holonomy hO (hW.subset_source k hx) (hγ k hx) hA hA₀ hlim hy)
  · have h1 : ∀ {z}, z ∉ F k → ∀ t v, fderiv ℝ (fun t => W t k z) t v = 0 := fun hz t v => by
      simp [hW.eq_zero _ _ hz]
    simp only [h1 hx, zero_smul]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hy.eventually ((hW.isClosed k).isOpen_compl.mem_nhds hx)] with n hn
    simp only [h1 hn, zero_smul]

end IsWeightFamily

end Weights

variable {e : Fin 4 → (x : M) → TangentSpace I x} {ι κ Φ : Type*} [Fintype κ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {C : Insertions e G ι κ Φ} {F : ι → κ → Set M}
  {W : Z → ι → κ → M → ℝ} {φ : Z → ι → M → Φ}

include ht hv

/-- **Limits of the derivatives of the conditions** in the parameter and the connection. -/
theorem Insertions.IsFamily.tendsto_familyDeriv [Fintype ι] (hC : C.IsFamily n F W φ) (hn : n ≠ 0)
    {x : ι → M} (hx : ∀ i, x i ∈ C.region i) {A a : D → Fin 4 → M → ℍ[ℝ]}
    {A₀ a₀ : Fin 4 → M → ℍ[ℝ]} (hA : ∀ᶠ n in 𝓕, ∀ j, Continuous (A n j) ∧ ∀ z, (A n j z).re = 0)
    (hA₀ : ∀ j, Continuous (A₀ j) ∧ ∀ z, (A₀ j z).re = 0)
    (hlim : ∀ i, IsVanishingFamily 𝓕 (C.region i) fun n => A n - A₀)
    (ha : ∀ᶠ n in 𝓕, ∀ i j, ContinuousOn (a n j) (C.region i) ∧ ∀ z ∈ C.region i, (a n j z).re = 0)
    (ha₀ : ∀ i j, ContinuousOn (a₀ j) (C.region i) ∧ ∀ z ∈ C.region i, (a₀ j z).re = 0)
    (hlim' : ∀ i, IsVanishingFamily 𝓕 (C.region i) fun n => a n - a₀) {y : D → ι → M}
    (hy : Tendsto y 𝓕 (𝓝 x)) :
    Tendsto (fun n => C.familyDeriv q W φ (t n) (v n) (A n) (a n) (y n) 0) 𝓕
      (𝓝 (C.familyDeriv q W φ t₀ v₀ A₀ a₀ x 0)) := by
  have hn' : (1 : WithTop ℕ∞) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  simp only [familyDeriv, map_zero, add_zero]
  refine Tendsto.add (tendsto_pi_nhds.2 fun i => ?_) (tendsto_pi_nhds.2 fun i => ?_)
  · exact ((hC.isWeightFamily i).tendsto_transportSumDeriv ht (hC.isOpen_region i)
      (fun k hk => hC.point_mem i k (hx i) hk) hA hA₀ (hlim i) (tendsto_pi_nhds.1 hy i)
        (ha.mono fun n h => h i) (ha₀ i) (hlim' i)).prodMk_nhds tendsto_const_nhds
  · have h1 := continuousAt_fderiv_param (w := fun t y => φ t i y)
      (((hC.contMDiff_place i).of_le hn').contMDiffAt (x := (t₀, x i)))
    exact ((hC.isWeightFamily i).tendsto_transportSum_fderiv ht hv (hC.isOpen_region i)
      (fun k hk => hC.point_mem i k (hx i) hk) hA hA₀ (hlim i) (tendsto_pi_nhds.1 hy i)
        hn).prodMk_nhds ((isBoundedBilinearMap_apply.continuous.tendsto (_, v₀)).comp
          ((h1.tendsto.comp (ht.prodMk_nhds (tendsto_pi_nhds.1 hy i))).prodMk_nhds hv))

end FurtherProofs.PropertyP
