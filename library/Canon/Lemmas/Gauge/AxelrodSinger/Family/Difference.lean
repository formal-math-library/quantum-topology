/-
The closed difference of two polar kernels.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Family.FamilyPrimitive
import Canon.Lemmas.Gauge.AxelrodSinger.Family.TwistedContraction

/-!
# The difference of two polar kernels

The invariant inner product transported along the segments, times a real form supported near the
diagonal, is a twisted form.  Two polar kernels for the framings at the ends of family data differ,
after the addition of the inner product times the variation of the angular form, by a closed
twisted form whose value on the diagonal is the difference of the diagonal parts.

## Main definitions and results

* `Gauge.AxelrodSinger.tensorPair`: the product of a twisted function and a real form.
* `Gauge.AxelrodSinger.Collar.exists_invariantTransport`: the transported inner product.
* `Gauge.AxelrodSinger.Collar.hasDiagonalValue_difference`: the difference and its value.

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

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP} {k : ℕ}

/-- The product of the twisted function `T` and the real form `θ`. -/
def tensorPair
    (T : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 0]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ))
    (θ : (z : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) z [⋀^Fin k]→L[ℝ] ℝ) (p q : P.E) :
    (E₃ × E₃) [⋀^Fin k]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
  (ContinuousLinearMap.toSpanSingleton ℝ (T p q ![])).compContinuousAlternatingMap
    (θ (P.proj p, P.proj q))

omit [IsManifold (𝓡 3) ∞ M] in
theorem pairComponent_tensorPair
    (T : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 0]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ))
    (θ : (z : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) z [⋀^Fin k]→L[ℝ] ℝ) {s t : M → P.E}
    {z : M × M} (hs : P.proj (s z.1) = z.1) (ht : P.proj (t z.2) = z.2) (ξ ζ : E) :
    pairComponent (tensorPair T θ) s t ξ ζ z = T (s z.1) (t z.2) ![] ξ ζ • θ z := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  show ((θ (P.proj (s z.1), P.proj (t z.2)) v) • T (s z.1) (t z.2) ![]) ξ ζ = _
  rw [hs, ht]
  exact mul_comm _ _

namespace Collar

variable {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} (C : Collar τ)
  {B : LinearMap.BilinForm ℝ E}

variable (B) in
/-- **The transported inner product.** -/
theorem exists_invariantTransport [FiniteDimensional ℝ E]
    (hB : IsInvariantUnderAdjointAction I G B) :
    ∃ T : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 0]→L[ℝ]
        (E →L[ℝ] E →L[ℝ] ℝ),
      IsEquivariantPair I T ∧
      ∀ (U : Set M) (s : M → P.E), IsParallelSection Θ U s → ∀ z ∈ C.segmentSet U, ∀ ξ ζ,
        T (s z.1) (s z.2) ![] ξ ζ = B ξ ζ := by
  let Bc : E →L[ℝ] E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).toLinearMap.comp B)
  obtain ⟨T, hT, hTv, -⟩ := C.exists_transported (Θ := Θ) (fun _ => Bc)
    (fun a p ξ ζ => (hB a ξ ζ).symm) (fun U s _ ξ ζ y _ => contMDiffAt_const)
  exact ⟨T, hT.equivariant, fun U s hs z hz ξ ζ => hTv U s hs z hz ξ ζ ![]⟩

variable {C}
  {T : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 0]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}
  {θ : (z : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) z [⋀^Fin k]→L[ℝ] ℝ} {O : Set (M × M)}

theorem pairComponent_tensorPair_segment
    (hTv : ∀ (U : Set M) (s : M → P.E), IsParallelSection Θ U s → ∀ z ∈ C.segmentSet U, ∀ ξ ζ,
      T (s z.1) (s z.2) ![] ξ ζ = B ξ ζ)
    (θ : (z : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) z [⋀^Fin k]→L[ℝ] ℝ) {U : Set M}
    {s : M → P.E} (hs : IsParallelSection Θ U s) {z : M × M} (hz : z ∈ C.segmentSet U) (ξ ζ : E) :
    pairComponent (tensorPair T θ) s s ξ ζ z = B ξ ζ • θ z := by
  rw [pairComponent_tensorPair T θ (hs.2.2 _ (fst_mem_of_mem_segmentSet hz)).1
    (hs.2.2 _ (snd_mem_of_mem_segmentSet hz)).1, hTv U s hs z hz]

/-- **Products with forms supported near the diagonal are twisted forms**, closed if the form
is. -/
theorem isTwistedOn_tensorPair
    (hsec : ∀ x : M, ∃ (U : Set M) (s : M → P.E), IsParallelSection Θ U s ∧ x ∈ U)
    (hT : IsEquivariantPair I T)
    (hTv : ∀ (U : Set M) (s : M → P.E), IsParallelSection Θ U s → ∀ z ∈ C.segmentSet U, ∀ ξ ζ,
      T (s z.1) (s z.2) ![] ξ ζ = B ξ ζ)
    (hO : IsOpen O) (hθ : Manifold.IsSmoothFormOn ((𝓡 3).prod (𝓡 3)) O θ)
    (hsupp : ∀ z ∈ O, z ∈ C.transportDomain Θ ∨ ∀ᶠ w in 𝓝 z, θ w = 0) :
    IsTwistedOn Θ O (tensorPair T θ) ∧
      ((∀ z ∈ O, Manifold.extDeriv ((𝓡 3).prod (𝓡 3)) θ z = 0) →
        IsTwistedDerivOn Θ O (tensorPair T θ) 0) := by
  have he : IsEquivariantPair I (tensorPair T θ) := fun a b p q v ξ ζ => by
    show (θ (P.proj (op a • p), P.proj (op b • q)) v • T (op a • p) (op b • q) ![]) ξ ζ =
      (θ (P.proj p, P.proj q) v • T p q ![]) (adjointMap I a ξ) (adjointMap I b ζ)
    rw [P.proj_smul, P.proj_smul]
    exact congrArg (θ (P.proj p, P.proj q) v * ·) (hT a b p q ![] ξ ζ)
  have key : ∀ z ∈ O, ∃ (U W : Set M) (s t : M → P.E), IsParallelSection Θ U s ∧
      IsParallelSection Θ W t ∧ z.1 ∈ U ∧ z.2 ∈ W ∧ ∃ O', IsOpen O' ∧ z ∈ O' ∧ O' ⊆ O ∧
        ∀ ξ ζ : E, ∃ c : ℝ, ∀ w ∈ O', pairComponent (tensorPair T θ) s t ξ ζ w = c • θ w := by
    intro z hz
    rcases hsupp z hz with hN | h0
    · obtain ⟨⟨⟨U, s⟩, hs⟩, hzU⟩ := mem_iUnion.1 hN
      exact ⟨U, U, s, s, hs, hs, fst_mem_of_mem_segmentSet hzU, snd_mem_of_mem_segmentSet hzU,
        C.segmentSet U ∩ O, (isOpen_segmentSet hs.1).inter hO, ⟨hzU, hz⟩, inter_subset_right,
        fun ξ ζ => ⟨B ξ ζ, fun w hw => pairComponent_tensorPair_segment hTv θ hs hw.1 ξ ζ⟩⟩
    · obtain ⟨U, s, hs, h1⟩ := hsec z.1
      obtain ⟨W, t, ht, h2⟩ := hsec z.2
      obtain ⟨N, hN, hNo, hzN⟩ := eventually_nhds_iff.1 h0
      refine ⟨U, W, s, t, hs, ht, h1, h2, (U ×ˢ W) ∩ (N ∩ O),
        (hs.1.prod ht.1).inter (hNo.inter hO), ⟨⟨h1, h2⟩, hzN, hz⟩, fun w hw => hw.2.2,
        fun ξ ζ => ⟨0, fun w hw => ?_⟩⟩
      rw [pairComponent_tensorPair T θ (hs.2.2 _ hw.1.1).1 (ht.2.2 _ hw.1.2).1, hN w hw.2.1,
        smul_zero, smul_zero]
  refine ⟨he.smooth_of_local fun z hz => ?_,
    fun hd => he.derivOn_of_local isEquivariantPair_zero fun z hz => ?_⟩
  · obtain ⟨U, W, s, t, hs, ht, h1, h2, O', hO', hzO', hsub, hc⟩ := key z hz
    refine ⟨U, W, s, t, hs, ht, h1, h2, O', hO'.mem_nhds hzO', hO', fun ξ ζ => ?_⟩
    obtain ⟨c, hc⟩ := hc ξ ζ
    exact ((hθ.mono hsub).smul c).congr hO' hc
  · obtain ⟨U, W, s, t, hs, ht, h1, h2, O', hO', hzO', -, hc⟩ := key z hz
    refine ⟨U, W, s, t, hs, ht, h1, h2, fun ξ ζ => ?_⟩
    obtain ⟨c, hc⟩ := hc ξ ζ
    rw [extDeriv_congr_of_eqOn (η' := c • θ) hO' hc hzO', Manifold.extDeriv_smul, Pi.smul_apply,
      hd z hz, smul_zero]
    rfl

/-- The values of the products on the face. -/
theorem hasFaceValue_tensorPair [T2Space M]
    (hTv : ∀ (U : Set M) (s : M → P.E), IsParallelSection Θ U s → ∀ z ∈ C.segmentSet U, ∀ ξ ζ,
      T (s z.1) (s z.2) ![] ξ ζ = B ξ ζ)
    (hT : IsTwistedOn Θ (distinctPairs M) (tensorPair T θ)) {x₀ : M} {U : Set M} {s : M → P.E}
    (hs : IsParallelSection Θ U s) (ξ ζ : E) {v : PolarSpace → PolarSpace [⋀^Fin k]→L[ℝ] ℝ}
    (hv : HasFaceValue ((𝓡 3).prod (𝓡 3)) (chartPair x₀) (chartPairDomain x₀ U) polarDepth
      polarFace θ v) :
    HasFaceValue ((𝓡 3).prod (𝓡 3)) (chartPair x₀) (chartPairDomain x₀ U) polarDepth polarFace
      (pairComponent (tensorPair T θ) s s ξ ζ) fun q => B ξ ζ • v q := by
  have hdom := isOpen_chartPairDomain x₀ hs.1
  refine hasFaceValue_of_local hdom (e := (0, 1, 0)) (by simp)
    (fun q hq h => ⟨contMDiffAt_chartPair hq.1 hq.2.1,
      show chartPair x₀ q ∈ (U ×ˢ U) ∩ distinctPairs M from
        ⟨⟨hq.2.2.1, hq.2.2.2.1⟩, chartPair_ne hq h.ne'⟩⟩)
    (hT.smooth U U s s hs hs ξ ζ) fun q hq h0 => ?_
  have hd : chartPair x₀ q = ((extChartAt (𝓡 3) x₀).symm q.1, (extChartAt (𝓡 3) x₀).symm q.1) :=
    Prod.ext rfl ((chartPair_of_depth_zero x₀ h0).trans rfl)
  obtain ⟨W, hWsub, hWo, hqW⟩ := eventually_nhds_iff.1 (((contMDiffAt_chartPair hq.1 hq.2.1
    ).continuousAt.preimage_mem_nhds ((isOpen_segmentSet (C := C) hs.1).mem_nhds (by
      rw [hd]; exact mem_segmentSet_self hq.2.2.1))))
  obtain ⟨F, hF, hFp, hFf⟩ := hv.smul (B ξ ζ)
  refine ⟨W, hWo, hqW, HasFaceValue.congr ⟨F, hF.mono inter_subset_left,
    fun y hy h => hFp y hy.1 h, fun y hy h => hFf y hy.1 h⟩ fun y hy _ => ?_⟩
  exact pairComponent_tensorPair_segment hTv θ hs (hWsub y hy.2) ξ ζ

end Collar

variable {B : LinearMap.BilinForm ℝ E}
  {τ : ℝ → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {α : ℝ × M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
  {o : Manifold.Orientation (𝓡 3) M} [T2Space M]
  {hτ₀ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    (fun i p => τ 0 p (EuclideanSpace.single i 1)) univ}
  {hτ₁ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    (fun i p => τ 1 p (EuclideanSpace.single i 1)) univ}
  {L₀ L₁ : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}
  {ρ₀ ρ₁ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
  {T : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 0]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}

/-- **The difference of the kernels.**  With the inner product times the variation of the angular
form added it is closed, with the difference of the diagonal parts as value on the diagonal. -/
theorem Collar.hasDiagonalValue_difference (C : Collar (τ 0)) (hd : IsFamilyData o τ α)
    (hsec : ∀ x : M, ∃ (U : Set M) (s : M → P.E), IsParallelSection Θ U s ∧ x ∈ U)
    (hα₁ : ∀ x v, α (1, x) (0, v) = frameConnectionVector hτ₁ x v)
    (hL₀ : IsPolarKernel Θ B (τ 0) hτ₀ L₀ ρ₀) (hL₁ : IsPolarKernel Θ B (τ 1) hτ₁ L₁ ρ₁)
    (hT : IsEquivariantPair I T)
    (hTv : ∀ (U : Set M) (s : M → P.E), IsParallelSection Θ U s → ∀ z ∈ C.segmentSet U, ∀ ξ ζ,
      T (s z.1) (s z.2) ![] ξ ζ = B ξ ζ)
    {χ : M × M → ℝ} (hχs : tsupport χ ⊆ C.transportDomain Θ)
    {θ : (z : ℝ × (M × M)) → TangentSpace familyModel z [⋀^Fin 2]→L[ℝ] ℝ}
    (hθ : Manifold.IsSmoothFormOn familyModel (univ ×ˢ distinctPairs M) θ)
    (hθd : ∀ z ∈ (univ : Set ℝ) ×ˢ distinctPairs M, Manifold.extDeriv familyModel θ z = 0)
    (hθs : ∀ z ∈ (univ : Set ℝ) ×ˢ distinctPairs M, z.2 ∉ tsupport χ → θ z = 0)
    (hθv : ∀ (x₀ : M) (U : Set M), IsOpen U →
      HasFaceValue familyModel (familyChartPair x₀) (univ ×ˢ chartPairDomain x₀ U) familyDepth
        familyFace θ fun q =>
          angularForm (fun q => framedDirection x₀ (τ q.1) (q.2.1, q.2.2.2))
              (familyConnection α x₀) q -
            (angularForm (fun q => framedDirection x₀ (τ 0) (q.1, q.2.2))
              (polarConnection hτ₀ x₀) q.2).compContinuousLinearMap
                (ContinuousLinearMap.snd ℝ ℝ PolarSpace)) :
    IsTwistedOn Θ (distinctPairs M)
        (L₁ - L₀ +
          tensorPair T (Manifold.pullback ((𝓡 3).prod (𝓡 3)) familyModel (timeSlice 1) θ)) ∧
      IsTwistedDerivOn Θ (distinctPairs M)
        (L₁ - L₀ + tensorPair T (Manifold.pullback ((𝓡 3).prod (𝓡 3)) familyModel (timeSlice 1) θ))
        0 ∧
      HasDiagonalValue Θ
        (L₁ - L₀ + tensorPair T (Manifold.pullback ((𝓡 3).prod (𝓡 3)) familyModel (timeSlice 1) θ))
        (ρ₁ - ρ₀) := by
  set θ₁ := Manifold.pullback I₂ familyModel (timeSlice 1) θ with hθ₁def
  have hs1 : ∀ z ∈ distinctPairs M, ContMDiffAt I₂ familyModel ∞ (timeSlice 1) z :=
    fun z _ => contMDiff_timeSlice 1 z
  have hmaps : MapsTo (timeSlice (1 : ℝ)) (distinctPairs M) (univ ×ˢ distinctPairs M) :=
    fun z hz => ⟨mem_univ _, hz⟩
  have hθ₁ : Manifold.IsSmoothFormOn I₂ (distinctPairs M) θ₁ :=
    hθ.pullback isOpen_distinctPairs hs1 hmaps
  obtain ⟨hTT, hTd⟩ := Collar.isTwistedOn_tensorPair (C := C) hsec hT hTv isOpen_distinctPairs hθ₁
    fun z hz => by
      by_cases hN : z ∈ C.transportDomain Θ
      · exact Or.inl hN
      refine Or.inr ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun h => hN (hχs h),
        isOpen_distinctPairs.mem_nhds hz] with w hw hw'
      refine (pullback_apply_congr (η' := 0) (hθs (timeSlice 1 w) ⟨mem_univ _, hw'⟩ hw)).trans ?_
      rw [Manifold.pullback_zero]
      rfl
  have hTd' := hTd fun z hz => by
    rw [hθ.extDeriv_pullback isOpen_distinctPairs hs1 hmaps hz,
      pullback_apply_congr (η' := 0) (hθd _ (hmaps hz)), Manifold.pullback_zero]
    rfl
  have hsub := hL₁.isTwistedOn.sub hL₀.isTwistedOn
  have hsubd := IsTwistedDerivOn.sub hL₁.isTwistedOn hL₀.isTwistedOn hL₁.isTwistedDerivOn
    hL₀.isTwistedDerivOn
  refine ⟨hsub.add hTT, ?_, fun x₀ U s hs ξ ζ => ?_⟩
  · have h := IsTwistedDerivOn.add hsub hTT hsubd hTd'
    rwa [sub_zero, add_zero] at h
  refine (((hL₁.hasFaceValue x₀ hs ξ ζ).sub (hL₀.hasFaceValue x₀ hs ξ ζ)).add
    (Collar.hasFaceValue_tensorPair hTv hTT hs ξ ζ
      (hasFaceValue_slice hs.1 (hθv x₀ U hs.1) 1))).congr_value fun q hq _ => ?_
  have hρ : pointValue x₀ (diagComponent (ρ₁ - ρ₀) s ξ ζ) =
      pointValue x₀ (diagComponent ρ₁ s ξ ζ) - pointValue x₀ (diagComponent ρ₀ s ξ ζ) :=
    (congrArg (pointValue x₀) (funext fun y => ContinuousAlternatingMap.ext fun v => rfl :
      diagComponent (ρ₁ - ρ₀) s ξ ζ = diagComponent ρ₁ s ξ ζ - diagComponent ρ₀ s ξ ζ)).trans
        (pointValue_sub x₀ _ _)
  rw [hρ]
  simp only [Pi.sub_apply, Pi.add_apply]
  rw [angularForm_slice hd hτ₀ hτ₁ hα₁ x₀ hq.1 hq.2.2.2.2]
  ext w
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
    ContinuousAlternatingMap.coe_sub, ContinuousAlternatingMap.coe_add,
    ContinuousAlternatingMap.coe_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [ContinuousLinearMap.inr_apply, ContinuousLinearMap.coe_snd']
  ring

end Gauge.AxelrodSinger

end
