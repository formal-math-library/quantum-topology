/-
The closed form joining two polar kernels.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Family.Difference
import Canon.Lemmas.Gauge.AxelrodSinger.Family.FamilyForms

/-!
# The form joining two polar kernels

From the first kernel, the closed difference `D`, a primitive `μ` of it and the variation `θ` of
the angular form: the first kernel, plus the derivative of the parameter times `μ`, less the inner
product times `θ`.  It is closed, has the two kernels as slices and on the face the value of the
interpolated diagonal part less the inner product times the angular form.

## Main definitions and results

* `Gauge.AxelrodSinger.familyKernel`, `Gauge.AxelrodSinger.familyDiagonal`: the form and its
  diagonal part.
* `Gauge.AxelrodSinger.Collar.familyKernel_smooth_closed`: it is smooth and closed.
* `Gauge.AxelrodSinger.Collar.hasFaceValue_familyKernel`: its value on the face.

This file contains lemmas and auxiliary definitions only.
-/

open MulOpposite Set Filter Manifold
open scoped Manifold ContDiff Topology
open Manifold3.KKT (familyModel)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of pairs of points. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

/-- The model of the parameter and the points. -/
private abbrev J₁ : ModelWithCorners ℝ (ℝ × E₃) (ModelProd ℝ E₃) := 𝓘(ℝ, ℝ).prod (𝓡 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- A pull-back by the projection from the parameter. -/
theorem pullback_snd_apply {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*}
    [TopologicalSpace HX] {J : ModelWithCorners ℝ EX HX} {N : Type*} [TopologicalSpace N]
    [ChartedSpace HX N] {k : ℕ} (η : (x : N) → TangentSpace J x [⋀^Fin k]→L[ℝ] ℝ) (z : ℝ × N)
    (v : Fin k → ℝ × EX) :
    Manifold.pullback (𝓘(ℝ, ℝ).prod J) J Prod.snd η z v = η z.2 fun i => (v i).2 :=
  (Manifold.pullback_apply (I := 𝓘(ℝ, ℝ).prod J) (Prod.snd : ℝ × N → N) η z v).trans
    (congrArg (η z.2) (funext fun i =>
      congrArg (fun L : ℝ × EX →L[ℝ] EX => L (v i)) mfderiv_snd))

/-- **Values on the face are pulled back by the projection from the parameter.** -/
theorem hasFaceValue_snd {k : ℕ} {x₀ : M} {U : Set M} (hU : IsOpen U)
    {η : (z : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) z [⋀^Fin k]→L[ℝ] ℝ}
    {v : PolarSpace → PolarSpace [⋀^Fin k]→L[ℝ] ℝ}
    (h : HasFaceValue ((𝓡 3).prod (𝓡 3)) (chartPair x₀) (chartPairDomain x₀ U) polarDepth
      polarFace η v) :
    HasFaceValue familyModel (familyChartPair x₀) (univ ×ˢ chartPairDomain x₀ U) familyDepth
      familyFace (Manifold.pullback familyModel ((𝓡 3).prod (𝓡 3)) Prod.snd η)
      fun q => (v q.2).compContinuousLinearMap (ContinuousLinearMap.snd ℝ ℝ PolarSpace) := by
  have hd : ∀ q : ℝ × PolarSpace, fderiv ℝ (fun q : ℝ × PolarSpace => q.2) q =
      ContinuousLinearMap.snd ℝ ℝ PolarSpace := fun q => hasFDerivAt_snd.fderiv
  obtain ⟨F, hF, hFp, hFf⟩ := h.comp (dom := chartPairDomain x₀ U)
    (R := fun q : ℝ × PolarSpace => q.2) (dom' := univ ×ˢ chartPairDomain x₀ U)
    (ℓ' := familyDepth) (π' := familyFace) (isOpen_univ.prod (isOpen_chartPairDomain x₀ hU))
    (fun q hq _ => (contMDiffAt_chartPair hq.1 hq.2.1).mdifferentiableAt (by simp))
    contDiff_snd.contDiffOn (fun q hq => hq.2) (fun q _ h => h) fun q _ h0 => ⟨h0, fun w => by
      rw [hd]
      exact polarFace_of_depth_eq_zero rfl⟩
  refine ⟨F, hF, fun q hq hpos => ?_, fun q hq h0 => ?_⟩
  · rw [hFp q hq hpos, pullback_pullback_at mdifferentiableAt_snd
      ((contMDiffAt_familyChartPair hq.2.1 hq.2.2.1).mdifferentiableAt (by simp)) η]
    rfl
  · rw [hFf q hq h0]
    simp only [hd]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The components of a wedge with the differential of the parameter. -/
theorem timeWedge_componentAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : X [⋀^Fin 1]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) (v : Fin 2 → ℝ × X) (ξ ζ : E) :
    timeWedge A v ξ ζ = timeWedge ((componentAt ξ ζ).compContinuousAlternatingMap A) v := by
  rw [timeWedge_apply, timeWedge_apply]
  rfl

/-- The component along `ξ ⊗ ζ` of a form on the parameter and `M`, read along a section. -/
def familyDiagComponent {k : ℕ}
    (ρ : ℝ × P.E → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin k]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))
    (s : M → P.E) (ξ ζ : E) :
    (y : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) y [⋀^Fin k]→L[ℝ] ℝ :=
  fun y => (componentAt ξ ζ).compContinuousAlternatingMap (ρ (y.1, s y.2))

/-- The form joining the kernels. -/
def familyKernel
    (L D : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ))
    (μ : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 1]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ))
    (T : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 0]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ))
    (θ : (z : ℝ × (M × M)) → TangentSpace familyModel z [⋀^Fin 2]→L[ℝ] ℝ)
    (t : ℝ) (p q : P.E) :
    (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ) :=
  (L p q).compContinuousLinearMap (ContinuousLinearMap.snd ℝ ℝ (E₃ × E₃)) +
    t • (D p q).compContinuousLinearMap (ContinuousLinearMap.snd ℝ ℝ (E₃ × E₃)) +
    timeWedge (μ p q) -
    (ContinuousLinearMap.toSpanSingleton ℝ (T p q ![])).compContinuousAlternatingMap
      (show (ℝ × (E₃ × E₃)) [⋀^Fin 2]→L[ℝ] ℝ from θ (t, (P.proj p, P.proj q)))

/-- The diagonal part of the form joining the kernels. -/
def familyDiagonal (ρ σ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))
    (β : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) (x : ℝ × P.E) :
    (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
  (ρ x.2).compContinuousLinearMap (ContinuousLinearMap.snd ℝ ℝ E₃) +
    x.1 • (σ x.2).compContinuousLinearMap (ContinuousLinearMap.snd ℝ ℝ E₃) + timeWedge (β x.2)

namespace Collar

variable [T2Space M] {τ : ℝ → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {α : ℝ × M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
  {hτ₀ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    (fun i p => τ 0 p (EuclideanSpace.single i 1)) univ}
  {C : Collar (τ 0)} {B : LinearMap.BilinForm ℝ E}
  {L D : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}
  {μ : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 1]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}
  {T : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 0]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}
  {θ : (z : ℝ × (M × M)) → TangentSpace familyModel z [⋀^Fin 2]→L[ℝ] ℝ}
  {ρ σ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
  {β : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}

/-- The components of the form joining the kernels. -/
theorem familyPairComponent_familyKernel (hμ : IsTwistedOn Θ (distinctPairs M) μ)
    (hμd : IsTwistedDerivOn Θ (distinctPairs M) μ D) {U W : Set M} {s t : M → P.E}
    (hs : IsParallelSection Θ U s) (ht : IsParallelSection Θ W t) (ξ ζ : E) {z : ℝ × (M × M)}
    (hz : z.2 ∈ (U ×ˢ W) ∩ distinctPairs M) :
    familyPairComponent (familyKernel L D μ T θ) s t ξ ζ z =
      Manifold.pullback familyModel ((𝓡 3).prod (𝓡 3)) Prod.snd (pairComponent L s t ξ ζ) z +
        Manifold.extDeriv familyModel (fun y : ℝ × (M × M) => y.1 •
          Manifold.pullback familyModel ((𝓡 3).prod (𝓡 3)) Prod.snd (pairComponent μ s t ξ ζ) y) z -
        T (s z.2.1) (t z.2.2) ![] ξ ζ • θ z := by
  have hV : IsOpen ((U ×ˢ W) ∩ distinctPairs M) :=
    (hs.1.prod ht.1).inter isOpen_distinctPairs
  refine ContinuousAlternatingMap.ext fun v => ?_
  revert v
  show ∀ v : Fin 2 → ℝ × (E₃ × E₃), _
  intro v
  rw [extDeriv_time_smul hV (hμ.smooth U W s t hs ht ξ ζ) hz]
  show L (s z.2.1) (t z.2.2) (fun i => (v i).2) ξ ζ +
      z.1 * D (s z.2.1) (t z.2.2) (fun i => (v i).2) ξ ζ + timeWedge (μ (s z.2.1) (t z.2.2)) v ξ ζ -
      θ (z.1, (P.proj (s z.2.1), P.proj (t z.2.2))) v * T (s z.2.1) (t z.2.2) ![] ξ ζ =
    Manifold.pullback familyModel I₂ Prod.snd (pairComponent L s t ξ ζ) z v +
      (timeWedge (pairComponent μ s t ξ ζ z.2) v +
        z.1 * Manifold.pullback familyModel I₂ Prod.snd
          (Manifold.extDeriv I₂ (pairComponent μ s t ξ ζ)) z v) -
      T (s z.2.1) (t z.2.2) ![] ξ ζ * θ z v
  rw [pullback_snd_apply, pullback_snd_apply, hμd U W s t hs ht ξ ζ z.2 hz,
    (hs.2.2 _ hz.1.1).1, (ht.2.2 _ hz.1.2).1, timeWedge_componentAt]
  show L (s z.2.1) (t z.2.2) (fun i => (v i).2) ξ ζ +
      z.1 * D (s z.2.1) (t z.2.2) (fun i => (v i).2) ξ ζ +
      timeWedge (pairComponent μ s t ξ ζ z.2) v - θ z v * T (s z.2.1) (t z.2.2) ![] ξ ζ =
    L (s z.2.1) (t z.2.2) (fun i => (v i).2) ξ ζ +
      (timeWedge (pairComponent μ s t ξ ζ z.2) v +
        z.1 * D (s z.2.1) (t z.2.2) (fun i => (v i).2) ξ ζ) -
      T (s z.2.1) (t z.2.2) ![] ξ ζ * θ z v
  ring

/-- **The form joining the kernels is smooth and closed.** -/
theorem familyKernel_smooth_closed (hT : IsEquivariantPair I T)
    (hTv : ∀ (U : Set M) (s : M → P.E), IsParallelSection Θ U s → ∀ z ∈ C.segmentSet U, ∀ ξ ζ,
      T (s z.1) (s z.2) ![] ξ ζ = B ξ ζ)
    {χ : M × M → ℝ} (hχs : tsupport χ ⊆ C.transportDomain Θ)
    (hθ : Manifold.IsSmoothFormOn familyModel (univ ×ˢ distinctPairs M) θ)
    (hθd : ∀ z ∈ (univ : Set ℝ) ×ˢ distinctPairs M, Manifold.extDeriv familyModel θ z = 0)
    (hθs : ∀ z ∈ (univ : Set ℝ) ×ˢ distinctPairs M, z.2 ∉ tsupport χ → θ z = 0)
    (hL : IsTwistedOn Θ (distinctPairs M) L) (hLd : IsTwistedDerivOn Θ (distinctPairs M) L 0)
    (hμ : IsTwistedOn Θ (distinctPairs M) μ) (hμd : IsTwistedDerivOn Θ (distinctPairs M) μ D)
    {U W : Set M} {s t : M → P.E} (hs : IsParallelSection Θ U s) (ht : IsParallelSection Θ W t)
    (ξ ζ : E) :
    Manifold.IsSmoothFormOn familyModel (univ ×ˢ ((U ×ˢ W) ∩ distinctPairs M))
        (familyPairComponent (familyKernel L D μ T θ) s t ξ ζ) ∧
      ∀ z ∈ (univ : Set ℝ) ×ˢ ((U ×ˢ W) ∩ distinctPairs M),
        Manifold.extDeriv familyModel (familyPairComponent (familyKernel L D μ T θ) s t ξ ζ) z =
          0 := by
  set V := (U ×ˢ W) ∩ distinctPairs M
  have hV : IsOpen V := (hs.1.prod ht.1).inter isOpen_distinctPairs
  set S : Set (ℝ × (M × M)) := univ ×ˢ V
  have hS : IsOpen S := isOpen_univ.prod hV
  set a := Manifold.pullback familyModel I₂ (Prod.snd : ℝ × (M × M) → M × M)
    (pairComponent L s t ξ ζ)
  set b : (y : ℝ × (M × M)) → TangentSpace familyModel y [⋀^Fin 1]→L[ℝ] ℝ := fun y =>
    y.1 • Manifold.pullback familyModel I₂ Prod.snd (pairComponent μ s t ξ ζ) y
  have ha : Manifold.IsSmoothFormOn familyModel S a :=
    (hL.smooth U W s t hs ht ξ ζ).pullback hS (fun y _ => contMDiffAt_snd) fun y hy => hy.2
  have had : ∀ z ∈ S, Manifold.extDeriv familyModel a z = 0 := fun z hz => by
    rw [(hL.smooth U W s t hs ht ξ ζ).extDeriv_pullback hS (fun y _ => contMDiffAt_snd)
        (fun y hy => hy.2) hz,
      pullback_apply_congr (η' := 0) ((hLd U W s t hs ht ξ ζ z.2 hz.2).trans rfl),
      Manifold.pullback_zero]
    rfl
  have hb : Manifold.IsSmoothFormOn familyModel S b :=
    ((hμ.smooth U W s t hs ht ξ ζ).pullback hS (fun y _ => contMDiffAt_snd)
      fun y hy => hy.2).smul_fun (f := fun y : ℝ × (M × M) => y.1) contMDiff_fst
  have hloc : ∀ z ∈ S, ∃ (O : Set (ℝ × (M × M))) (c : ℝ), IsOpen O ∧ z ∈ O ∧ O ⊆ S ∧
      ∀ w ∈ O, familyPairComponent (familyKernel L D μ T θ) s t ξ ζ w =
        (a + Manifold.extDeriv familyModel b - c • θ) w := by
    intro z hz
    have hc : ∃ c : ℝ, ∀ᶠ w in 𝓝 z, T (s w.2.1) (t w.2.2) ![] ξ ζ • θ w = c • θ w := by
      by_cases hN : z.2 ∈ C.transportDomain Θ
      · obtain ⟨⟨⟨U₀, s₀⟩, hs₀⟩, hzU⟩ := mem_iUnion.1 hN
        obtain ⟨a, ha⟩ := exists_eventually_smul_eq hs₀ hs (fst_mem_of_mem_segmentSet hzU) hz.2.1.1
        obtain ⟨b, hb⟩ := exists_eventually_smul_eq hs₀ ht (snd_mem_of_mem_segmentSet hzU) hz.2.1.2
        refine ⟨B (adjointMap I a ξ) (adjointMap I b ζ), ?_⟩
        filter_upwards [(continuous_snd.fst.tendsto z).eventually ha,
          (continuous_snd.snd.tendsto z).eventually hb,
          ((isOpen_segmentSet (C := C) hs₀.1).preimage continuous_snd).mem_nhds hzU]
          with w hw1 hw2 hwU
        rw [hw1, hw2, hT a b, hTv U₀ s₀ hs₀ w.2 hwU]
      · refine ⟨0, ?_⟩
        filter_upwards [((isClosed_tsupport χ).isOpen_compl.preimage continuous_snd).mem_nhds
          (fun h => hN (hχs h)), hS.mem_nhds hz] with w hw hwS
        rw [hθs w ⟨mem_univ _, hwS.2.2⟩ hw, smul_zero, smul_zero]
    obtain ⟨c, hc⟩ := hc
    obtain ⟨O, hOS, hO, hzO⟩ := eventually_nhds_iff.1 (hc.and (hS.eventually_mem hz))
    refine ⟨O, c, hO, hzO, fun w hw => (hOS w hw).2, fun w hw => ?_⟩
    rw [familyPairComponent_familyKernel hμ hμd hs ht ξ ζ (hOS w hw).2.2, (hOS w hw).1]
    rfl
  have hθS : Manifold.IsSmoothFormOn familyModel S θ := hθ.mono fun z hz => ⟨mem_univ _, hz.2.2⟩
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩ <;>
    obtain ⟨O, c, hO, hzO, hsub, he⟩ := hloc z hz
  · exact (((ha.add (hb.extDeriv hS)).sub (hθS.smul c)).mono hsub).congr hO he z hzO
  · rw [extDeriv_congr_of_eqOn hO he hzO, (ha.add (hb.extDeriv hS)).extDeriv_sub (hθS.smul c) hz,
      ha.extDeriv_add (hb.extDeriv hS) hz, had z hz, extDeriv_extDeriv_apply hS hb hz,
      Manifold.extDeriv_smul, Pi.smul_apply, hθd z ⟨mem_univ _, hz.2.2⟩]
    simp

/-- **The value on the face of the form joining the kernels.** -/
theorem hasFaceValue_familyKernel
    (hTv : ∀ (U : Set M) (s : M → P.E), IsParallelSection Θ U s → ∀ z ∈ C.segmentSet U, ∀ ξ ζ,
      T (s z.1) (s z.2) ![] ξ ζ = B ξ ζ)
    (hL : IsPolarKernel Θ B (τ 0) hτ₀ L ρ)
    (hμ : IsTwistedOn Θ (distinctPairs M) μ) (hμd : IsTwistedDerivOn Θ (distinctPairs M) μ D)
    (hμv : HasDiagonalValue Θ μ β) (hβ : IsDiagonalForm Θ β) (hβd : IsDiagonalDeriv Θ β σ)
    (hθv : ∀ (x₀ : M) (U : Set M), IsOpen U →
      HasFaceValue familyModel (familyChartPair x₀) (univ ×ˢ chartPairDomain x₀ U) familyDepth
        familyFace θ fun q =>
          angularForm (fun q => framedDirection x₀ (τ q.1) (q.2.1, q.2.2.2))
              (familyConnection α x₀) q -
            (angularForm (fun q => framedDirection x₀ (τ 0) (q.1, q.2.2))
              (polarConnection hτ₀ x₀) q.2).compContinuousLinearMap
                (ContinuousLinearMap.snd ℝ ℝ PolarSpace))
    {U : Set M} {s : M → P.E} (hs : IsParallelSection Θ U s) (ξ ζ : E) (x₀ : M)
    (hsm : Manifold.IsSmoothFormOn familyModel (univ ×ˢ ((U ×ˢ U) ∩ distinctPairs M))
      (familyPairComponent (familyKernel L D μ T θ) s s ξ ζ)) :
    HasFaceValue familyModel (familyChartPair x₀) (univ ×ˢ chartPairDomain x₀ U) familyDepth
      familyFace (familyPairComponent (familyKernel L D μ T θ) s s ξ ζ) fun q =>
        (show (ℝ × PolarSpace) [⋀^Fin 2]→L[ℝ] ℝ from
          Manifold.pullback 𝓘(ℝ, ℝ × PolarSpace) (𝓘(ℝ, ℝ).prod (𝓡 3)) (familyPlace x₀)
            (familyDiagComponent (familyDiagonal ρ σ β) s ξ ζ) q) -
          B ξ ζ • angularForm (fun q => framedDirection x₀ (τ q.1) (q.2.1, q.2.2.2))
            (familyConnection α x₀) q := by
  set dom : Set (ℝ × PolarSpace) := univ ×ˢ chartPairDomain x₀ U
  have hdom : IsOpen dom := isOpen_univ.prod (isOpen_chartPairDomain x₀ hs.1)
  set S : Set (ℝ × (M × M)) := univ ×ˢ ((U ×ˢ U) ∩ distinctPairs M)
  have hS : IsOpen S := isOpen_univ.prod ((hs.1.prod hs.1).inter isOpen_distinctPairs)
  have hQ : ∀ q ∈ dom, 0 < familyDepth q →
      ContMDiffAt 𝓘(ℝ, ℝ × PolarSpace) familyModel ∞ (familyChartPair x₀) q ∧
        familyChartPair x₀ q ∈ S := fun q hq h =>
    ⟨contMDiffAt_familyChartPair hq.2.1 hq.2.2.1, mem_univ _,
      ⟨hq.2.2.2.1, hq.2.2.2.2.1⟩, chartPair_ne hq.2 h.ne'⟩
  set b : (y : ℝ × (M × M)) → TangentSpace familyModel y [⋀^Fin 1]→L[ℝ] ℝ := fun y =>
    y.1 • Manifold.pullback familyModel I₂ Prod.snd (pairComponent μ s s ξ ζ) y
  have hb : Manifold.IsSmoothFormOn familyModel S b :=
    ((hμ.smooth U U s s hs hs ξ ζ).pullback hS (fun y _ => contMDiffAt_snd)
      fun y hy => hy.2).smul_fun (f := fun y : ℝ × (M × M) => y.1) contMDiff_fst
  -- the parameter times the primitive
  set β' : (y : ℝ × M) → TangentSpace J₁ y [⋀^Fin 1]→L[ℝ] ℝ := fun y =>
    y.1 • Manifold.pullback J₁ (𝓡 3) Prod.snd (diagComponent β s ξ ζ) y
  have hPs : ∀ q ∈ dom, ContMDiffAt 𝓘(ℝ, ℝ × PolarSpace) J₁ ∞ (familyPlace x₀) q := fun q hq =>
    contDiffAt_fst.contMDiffAt.prodMk (((contMDiffOn_extChartAt_symm x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hq.2.1)).comp q
        (f := fun q : ℝ × PolarSpace => q.2.1)
        (contDiffAt_fst.comp q contDiffAt_snd).contMDiffAt)
  have hPU : MapsTo (familyPlace x₀) dom (univ ×ˢ U) := fun q hq => ⟨mem_univ _, hq.2.2.2.1⟩
  have hUo : IsOpen ((univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hs.1
  have hβ' : Manifold.IsSmoothFormOn J₁ (univ ×ˢ U) β' :=
    ((hβ.smooth U s hs ξ ζ).pullback hUo (fun y _ => contMDiffAt_snd)
      fun y hy => hy.2).smul_fun (f := fun y : ℝ × M => y.1) contMDiff_fst
  set w : ℝ × PolarSpace → (ℝ × PolarSpace) [⋀^Fin 1]→L[ℝ] ℝ := fun q =>
    Manifold.pullback 𝓘(ℝ, ℝ × PolarSpace) J₁ (familyPlace x₀) β' q with hwdef
  have hw : ContDiffOn ℝ ∞ w dom := contDiffOn_of_isSmoothFormOn (hβ'.pullback hdom hPs hPU)
  have hbv : HasFaceValue familyModel (familyChartPair x₀) dom familyDepth familyFace b w := by
    refine ((hasFaceValue_snd hs.1 (hμv x₀ U s hs ξ ζ)).of_eq_fun_smul
      (f := fun q : ℝ × PolarSpace => q.1) contDiff_fst.contDiffOn
      (g := fun y : ℝ × (M × M) => y.1) fun _ _ _ => rfl).congr_value fun q hq _ => ?_
    refine congrArg (fun A : (ℝ × PolarSpace) [⋀^Fin 1]→L[ℝ] ℝ =>
      A.compContinuousLinearMap familyFace) ?_
    refine ContinuousAlternatingMap.ext fun v => ?_
    show q.1 * pointValue x₀ (diagComponent β s ξ ζ) q.2 (fun i => (v i).2) = β' (familyPlace x₀ q)
      fun i => mfderiv 𝓘(ℝ, ℝ × PolarSpace) J₁ (familyPlace x₀) q (v i)
    rw [(hasMFDerivAt_familyPlace hq.2.1).mfderiv]
    show _ = q.1 * Manifold.pullback J₁ (𝓡 3) Prod.snd (diagComponent β s ξ ζ) (familyPlace x₀ q)
      (fun i => placeDifferential x₀ q (v i))
    rw [pullback_snd_apply, pointValue_apply x₀ _ hq.2.1 fun i => (v i).2]
    rfl
  have hpart := ((hasFaceValue_snd hs.1 (hL.hasFaceValue x₀ hs ξ ζ)).add
    (hbv.extDeriv hdom hQ (fun q h => familyFace_of_depth_eq_zero h) (fun q => rfl) hb
      fun q hq _ => (hw.differentiableOn (by simp)).differentiableAt (hdom.mem_nhds hq))).sub
    ((hθv x₀ U hs.1).smul (B ξ ζ))
  refine hasFaceValue_of_local hdom (e := ((0 : ℝ), ((0 : E₃), (1 : ℝ), (0 : E₃)))) (by simp) hQ hsm
    fun q₀ hq₀ h0 => ?_
  have hd0 : chartPair x₀ q₀.2 = ((extChartAt (𝓡 3) x₀).symm q₀.2.1,
      (extChartAt (𝓡 3) x₀).symm q₀.2.1) :=
    Prod.ext rfl ((chartPair_of_depth_zero x₀ h0).trans rfl)
  obtain ⟨W, hWsub, hWo, hqW⟩ := eventually_nhds_iff.1 (((contMDiffAt_chartPair hq₀.2.1 hq₀.2.2.1
    ).continuousAt.comp continuous_snd.continuousAt).preimage_mem_nhds
      ((isOpen_segmentSet (C := C) hs.1).mem_nhds (show chartPair x₀ q₀.2 ∈ C.segmentSet U by
        rw [hd0]; exact mem_segmentSet_self hq₀.2.2.2.1)))
  obtain ⟨F, hF, hFp, hFf⟩ := hpart
  refine ⟨W, hWo, hqW, ((HasFaceValue.congr ⟨F, hF.mono inter_subset_left,
    fun y hy h => hFp y hy.1 h, fun y hy h => hFf y hy.1 h⟩ fun y hy hpos => ?_)).congr_value
      fun y hy _ => ?_⟩
  · show familyPairComponent _ s s ξ ζ (y.1, chartPair x₀ y.2) = _
    rw [familyPairComponent_familyKernel hμ hμd hs hs ξ ζ (z := (y.1, chartPair x₀ y.2))
      (hQ y hy.1 hpos).2.2,
      show T (s (y.1, chartPair x₀ y.2).2.1) (s (y.1, chartPair x₀ y.2).2.2) ![] ξ ζ = B ξ ζ from
        hTv U s hs (chartPair x₀ y.2) (hWsub y hy.2) ξ ζ]
    rfl
  · refine congrArg (fun A : (ℝ × PolarSpace) [⋀^Fin 2]→L[ℝ] ℝ =>
      A.compContinuousLinearMap familyFace) ?_
    have hdw : _root_.extDeriv w y = Manifold.pullback 𝓘(ℝ, ℝ × PolarSpace) J₁ (familyPlace x₀)
        (Manifold.extDeriv J₁ β') y :=
      (congrFun (extDeriv_self (E := ℝ × PolarSpace) w) y).symm.trans
        (hβ'.extDeriv_pullback hdom hPs hPU hy.1)
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    rw [hdw]
    refine ContinuousAlternatingMap.ext fun v => ?_
    have hp : ∀ η : (x : ℝ × M) → TangentSpace J₁ x [⋀^Fin 2]→L[ℝ] ℝ,
        Manifold.pullback 𝓘(ℝ, ℝ × PolarSpace) J₁ (familyPlace x₀) η y v =
          η (familyPlace x₀ y) fun i => placeDifferential x₀ y (v i) := fun η =>
      congrArg (η (familyPlace x₀ y)) (funext fun i =>
        congrArg (fun L : ℝ × PolarSpace →L[ℝ] ℝ × E₃ => L (v i))
          (hasMFDerivAt_familyPlace hy.1.2.1).mfderiv)
    have hdiag : ∀ u : Fin 2 → ℝ × E₃, familyDiagComponent (familyDiagonal ρ σ β) s ξ ζ
        (familyPlace x₀ y) u = diagComponent ρ s ξ ζ (familyPlace x₀ y).2 (fun i => (u i).2) +
          y.1 * diagComponent σ s ξ ζ (familyPlace x₀ y).2 (fun i => (u i).2) +
          timeWedge (diagComponent β s ξ ζ (familyPlace x₀ y).2) u := fun u => by
      show ρ (s (familyPlace x₀ y).2) (fun i => (u i).2) ξ ζ +
          y.1 * σ (s (familyPlace x₀ y).2) (fun i => (u i).2) ξ ζ +
          timeWedge (β (s (familyPlace x₀ y).2)) u ξ ζ = _
      rw [timeWedge_componentAt]
      rfl
    have hder : ∀ u : Fin 2 → ℝ × E₃, Manifold.extDeriv J₁ β' (familyPlace x₀ y) u =
        timeWedge (diagComponent β s ξ ζ (familyPlace x₀ y).2) u +
          y.1 * diagComponent σ s ξ ζ (familyPlace x₀ y).2 fun i => (u i).2 := fun u => by
      rw [extDeriv_time_smul hs.1 (hβ.smooth U s hs ξ ζ) (z := familyPlace x₀ y) (hPU hy.1).2]
      show timeWedge (diagComponent β s ξ ζ (familyPlace x₀ y).2) u + y.1 *
        Manifold.pullback J₁ (𝓡 3) Prod.snd (Manifold.extDeriv (𝓡 3) (diagComponent β s ξ ζ))
          (familyPlace x₀ y) u = _
      rw [pullback_snd_apply, hβd U s hs ξ ζ (familyPlace x₀ y).2 (hPU hy.1).2]
    generalize angularForm (fun q => framedDirection x₀ (τ 0) (q.1, q.2.2))
      (polarConnection hτ₀ x₀) y.2 = A₀
    generalize angularForm (fun q => framedDirection x₀ (τ q.1) (q.2.1, q.2.2.2))
      (familyConnection α x₀) y = A₁
    show pointValue x₀ (diagComponent ρ s ξ ζ) y.2 (fun i => (v i).2) -
        B ξ ζ * A₀ (fun i => (v i).2) +
        Manifold.pullback 𝓘(ℝ, ℝ × PolarSpace) J₁ (familyPlace x₀) (Manifold.extDeriv J₁ β') y v -
        B ξ ζ * (A₁ v - A₀ fun i => (v i).2) =
      Manifold.pullback 𝓘(ℝ, ℝ × PolarSpace) J₁ (familyPlace x₀)
        (familyDiagComponent (familyDiagonal ρ σ β) s ξ ζ) y v - B ξ ζ * A₁ v
    rw [pointValue_apply x₀ _ hy.1.2.1, hp, hp, hder, hdiag,
      show diagComponent ρ s ξ ζ ((extChartAt (𝓡 3) x₀).symm y.2.1) (fun i =>
          tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm y.2.1)
            ((extChartAt (𝓡 3) x₀).symm y.2.1) (v i).2.1) =
        diagComponent ρ s ξ ζ (familyPlace x₀ y).2 (fun i => (placeDifferential x₀ y (v i)).2)
        from rfl]
    ring

end Collar

end Gauge.AxelrodSinger

end
