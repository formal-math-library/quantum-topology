/-
The variation of the angular form near the diagonal.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Family.AngularPrimitive
import Canon.Lemmas.Gauge.AxelrodSinger.Family.DiagonalValue

/-!
# The variation of the angular form near the diagonal

Along a collar of the first framing the primitive of the variation of the angular form of family
data gives, cut off, a one-form on the parameter and the pairs of distinct points, zero at the
parameter zero, whose derivative extends to the face of the polar coordinates with the angular
form less that of the first framing.

## Main definitions and results

* `Gauge.AxelrodSinger.familyChartPair`: polar coordinates with the parameter.
* `Gauge.AxelrodSinger.exists_familyPrimitive`: the one-form.
* `Gauge.AxelrodSinger.hasFaceValue_slice`: the values of the slices.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Manifold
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

/-- The pair of points of polar coordinates, with the parameter. -/
def familyChartPair (x₀ : M) (q : ℝ × PolarSpace) : ℝ × (M × M) :=
  (q.1, chartPair x₀ q.2)

/-- The pairs at the parameter `t`. -/
def timeSlice (t : ℝ) (z : M × M) : ℝ × (M × M) :=
  (t, z)

omit [IsManifold (𝓡 3) ∞ M] in
theorem contMDiff_timeSlice (t : ℝ) :
    ContMDiff ((𝓡 3).prod (𝓡 3)) familyModel ∞ (timeSlice (M := M) t) :=
  contMDiff_const.prodMk contMDiff_id

theorem contMDiffAt_familyChartPair {x₀ : M} {q : ℝ × PolarSpace}
    (h1 : q.2.1 ∈ (extChartAt (𝓡 3) x₀).target)
    (h2 : (polarMap q.2).2 ∈ (extChartAt (𝓡 3) x₀).target) :
    ContMDiffAt 𝓘(ℝ, ℝ × PolarSpace) familyModel ∞ (familyChartPair x₀) q :=
  contDiffAt_fst.contMDiffAt.prodMk
    ((contMDiffAt_chartPair h1 h2).comp q (f := fun q : ℝ × PolarSpace => q.2)
      contDiffAt_snd.contMDiffAt)

/-- **The slices of a form with a value on the face** have the restricted values. -/
theorem hasFaceValue_slice {k : ℕ} {x₀ : M} {U : Set M} (hU : IsOpen U)
    {η : (z : ℝ × (M × M)) → TangentSpace familyModel z [⋀^Fin k]→L[ℝ] ℝ}
    {v : ℝ × PolarSpace → (ℝ × PolarSpace) [⋀^Fin k]→L[ℝ] ℝ}
    (h : HasFaceValue familyModel (familyChartPair x₀) (univ ×ˢ chartPairDomain x₀ U) familyDepth
      familyFace η v) (t : ℝ) :
    HasFaceValue ((𝓡 3).prod (𝓡 3)) (chartPair x₀) (chartPairDomain x₀ U) polarDepth polarFace
      (Manifold.pullback ((𝓡 3).prod (𝓡 3)) familyModel (timeSlice t) η)
      fun q => (v (t, q)).compContinuousLinearMap (ContinuousLinearMap.inr ℝ ℝ PolarSpace) := by
  have hd : ∀ q : PolarSpace, fderiv ℝ (fun q : PolarSpace => (t, q)) q =
      ContinuousLinearMap.inr ℝ ℝ PolarSpace :=
    fun q => ((hasFDerivAt_const t q).prodMk (hasFDerivAt_id q)).fderiv
  obtain ⟨F, hF, hFp, hFf⟩ := h.comp (dom := univ ×ˢ chartPairDomain x₀ U)
    (R := fun q : PolarSpace => (t, q))
    (dom' := chartPairDomain x₀ U) (ℓ' := polarDepth) (π' := polarFace)
    (isOpen_chartPairDomain x₀ hU)
    (fun q hq _ => (contMDiffAt_familyChartPair hq.2.1 hq.2.2.1).mdifferentiableAt (by simp))
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun q hq => ⟨mem_univ _, hq⟩)
    (fun q _ h => h) fun q _ h0 => ⟨h0, fun w => by
      rw [hd]
      exact familyFace_of_depth_eq_zero rfl⟩
  refine ⟨F, hF, fun q hq hpos => ?_, fun q hq h0 => ?_⟩
  · rw [hFp q hq hpos, pullback_pullback_at ((contMDiff_timeSlice t _).mdifferentiableAt (by simp))
      ((contMDiffAt_chartPair hq.1 hq.2.1).mdifferentiableAt (by simp)) η]
    rfl
  · rw [hFf q hq h0]
    simp only [hd]

variable {τ : ℝ → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {α : ℝ × M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
  {o : Manifold.Orientation (𝓡 3) M} [T2Space M]

/-- **The variation of the angular form.**  Cut off along the collar, it is a closed form on the
parameter and the pairs of distinct points, zero at the parameter zero, supported in the support
of the cut-off and with the variation as value on the face. -/
theorem exists_familyPrimitive (hd : IsFamilyData o τ α)
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i p => τ 0 p (EuclideanSpace.single i 1)) univ)
    (hα : ∀ x v, α (0, x) (0, v) = frameConnectionVector hτ x v)
    (C : Collar (τ 0)) {χ : M × M → ℝ} (hχ : ContMDiff ((𝓡 3).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ χ)
    (hχs : tsupport χ ⊆ C.near) (hχ1 : ∀ y, ∀ᶠ z in 𝓝 (y, y), χ z = 1) :
    ∃ θ : (z : ℝ × (M × M)) → TangentSpace familyModel z [⋀^Fin 2]→L[ℝ] ℝ,
      Manifold.IsSmoothFormOn familyModel (univ ×ˢ distinctPairs M) θ ∧
      (∀ z ∈ (univ : Set ℝ) ×ˢ distinctPairs M, Manifold.extDeriv familyModel θ z = 0) ∧
      (∀ z ∈ (univ : Set ℝ) ×ˢ distinctPairs M, z.2 ∉ tsupport χ → θ z = 0) ∧
      (∀ z ∈ distinctPairs M,
        Manifold.pullback ((𝓡 3).prod (𝓡 3)) familyModel (timeSlice 0) θ z = 0) ∧
      ∀ (x₀ : M) (U : Set M), IsOpen U →
        HasFaceValue familyModel (familyChartPair x₀) (univ ×ˢ chartPairDomain x₀ U) familyDepth
          familyFace θ fun q =>
            angularForm (fun q => framedDirection x₀ (τ q.1) (q.2.1, q.2.2.2))
                (familyConnection α x₀) q -
              (angularForm (fun q => framedDirection x₀ (τ 0) (q.1, q.2.2))
                (polarConnection hτ x₀) q.2).compContinuousLinearMap
                  (ContinuousLinearMap.snd ℝ ℝ PolarSpace) := by
  obtain ⟨ζ, hζ, hζd, hζu, hζ0⟩ := exists_angularPrimitive hd
  set Φ : ℝ × (M × M) → ℝ × (M × E₃) := fun z => (z.1, z.2.1, C.coord z.2) with hΦdef
  have hΦ : ContMDiff familyModel familyModel ∞ Φ :=
    contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk
      (C.contMDiff_coord.comp contMDiff_snd))
  set O : Set (ℝ × (M × M)) := univ ×ˢ distinctPairs M
  have hO : IsOpen O := isOpen_univ.prod isOpen_distinctPairs
  have hON : IsOpen (O ∩ Prod.snd ⁻¹' C.near) := hO.inter (C.isOpen_near.preimage continuous_snd)
  have hν : Manifold.IsSmoothFormOn familyModel (O ∩ Prod.snd ⁻¹' C.near)
      (Manifold.pullback familyModel familyModel Φ ζ) :=
    hζ.pullback hON (fun z _ => hΦ z) fun z hz => C.coord_ne_zero hz.2 hz.1.2
  have hχ' : ContMDiff familyModel 𝓘(ℝ, ℝ) ∞ fun z : ℝ × (M × M) => χ z.2 :=
    hχ.comp contMDiff_snd
  have hsupp : tsupport (fun z : ℝ × (M × M) => χ z.2) ⊆ Prod.snd ⁻¹' tsupport χ :=
    closure_minimal (fun z hz => subset_tsupport χ hz)
      ((isClosed_tsupport χ).preimage continuous_snd)
  set Ξ : (z : ℝ × (M × M)) → TangentSpace familyModel z [⋀^Fin 1]→L[ℝ] ℝ :=
    fun z => χ z.2 • Manifold.pullback familyModel familyModel Φ ζ z with hΞdef
  have hΞ : Manifold.IsSmoothFormOn familyModel O Ξ :=
    hν.fun_smul hχ' (hsupp.trans (preimage_mono hχs))
  refine ⟨Manifold.extDeriv familyModel Ξ, hΞ.extDeriv hO,
    fun z hz => extDeriv_extDeriv_apply hO hΞ hz, fun z hz hzs => ?_, fun z hz => ?_,
    fun x₀ U hU => ?_⟩
  · have hev : ∀ᶠ w in 𝓝 z, Ξ w = (0 : (w : ℝ × (M × M)) →
        TangentSpace familyModel w [⋀^Fin 1]→L[ℝ] ℝ) w := by
      filter_upwards [((isClosed_tsupport χ).isOpen_compl.preimage continuous_snd).mem_nhds
        hzs] with w hw
      show χ w.2 • _ = 0
      rw [image_eq_zero_of_notMem_tsupport hw, zero_smul]
    rw [extDeriv_congr_of_eventuallyEq hev, ← zero_smul ℝ (0 : (w : ℝ × (M × M)) →
      TangentSpace familyModel w [⋀^Fin 1]→L[ℝ] ℝ), Manifold.extDeriv_smul, zero_smul]
    rfl
  · have hs : ∀ w ∈ distinctPairs M, ContMDiffAt I₂ familyModel ∞ (timeSlice 0) w :=
      fun w _ => contMDiff_timeSlice 0 w
    rw [← hΞ.extDeriv_pullback isOpen_distinctPairs hs (fun w hw => ⟨mem_univ _, hw⟩) hz]
    have he : ∀ w ∈ distinctPairs M, Manifold.pullback I₂ familyModel (timeSlice 0) Ξ w =
        (0 : (w : M × M) → TangentSpace I₂ w [⋀^Fin 1]→L[ℝ] ℝ) w := by
      intro w hw
      by_cases hwN : w ∈ C.near
      · have h1 : Manifold.pullback I₂ familyModel (timeSlice 0)
            (Manifold.pullback familyModel familyModel Φ ζ) w = 0 := by
          have hm : MDifferentiableAt I₂ familyModel (timeSlice 0) w :=
            (hs w hw).mdifferentiableAt (by simp)
          have hz : ContMDiff familyModel familyModel ∞ (zeroTime (M := M)) :=
            contMDiff_const.prodMk contMDiff_snd
          refine (pullback_pullback_at ((hΦ _).mdifferentiableAt (by simp)) hm ζ).trans ?_
          refine ((pullback_eq_of_eventuallyEq ζ (g := fun y => zeroTime (Φ (timeSlice 0 y)))
            (Eventually.of_forall fun y => rfl)).trans (pullback_pullback_at (h := zeroTime)
              (g := fun y => Φ (timeSlice 0 y)) ((hz _).mdifferentiableAt (by simp))
              (((hΦ _).mdifferentiableAt (by simp)).comp w hm) ζ).symm).trans ?_
          rw [pullback_apply_congr (η' := 0) (hζ0 _ (C.coord_ne_zero hwN hw)),
            Manifold.pullback_zero]
          rfl
        refine ContinuousAlternatingMap.ext fun v => ?_
        have h2 := congrArg (fun A : (E₃ × E₃) [⋀^Fin 1]→L[ℝ] ℝ => A v) h1
        show χ w * _ = 0
        exact mul_eq_zero_of_right _ h2
      · refine ContinuousAlternatingMap.ext fun v => ?_
        show χ w * _ = 0
        rw [image_eq_zero_of_notMem_tsupport fun h => hwN (hχs h), zero_mul]
    rw [extDeriv_congr_of_eqOn isOpen_distinctPairs he hz, ← zero_smul ℝ (0 : (w : M × M) →
      TangentSpace I₂ w [⋀^Fin 1]→L[ℝ] ℝ), Manifold.extDeriv_smul, zero_smul]
    rfl
  set dom : Set (ℝ × PolarSpace) := univ ×ˢ chartPairDomain x₀ U
  have hdom : IsOpen dom := isOpen_univ.prod (isOpen_chartPairDomain x₀ hU)
  have hQ : ∀ q ∈ dom, 0 < familyDepth q →
      ContMDiffAt 𝓘(ℝ, ℝ × PolarSpace) familyModel ∞ (familyChartPair x₀) q ∧
        familyChartPair x₀ q ∈ O := fun q hq h =>
    ⟨contMDiffAt_familyChartPair hq.2.1 hq.2.2.1, mem_univ _, chartPair_ne hq.2 h.ne'⟩
  have hfm : ∀ q ∈ dom, ContMDiffAt 𝓘(ℝ, ℝ × PolarSpace) familyModel ∞ (faceMap τ x₀) q :=
    fun q hq => contMDiffAt_faceMap hτ x₀ hq.2.1
  have hfO : MapsTo (faceMap τ x₀) dom (vectorSet M) := fun q hq =>
    faceMap_mem x₀ hq.2.1 hq.2.2.2.2.2
  set v₁ : ℝ × PolarSpace → (ℝ × PolarSpace) [⋀^Fin 1]→L[ℝ] ℝ := fun q =>
    Manifold.pullback 𝓘(ℝ, ℝ × PolarSpace) familyModel (faceMap τ x₀) ζ q
  have hv₁ : ContDiffOn ℝ ∞ v₁ dom := contDiffOn_of_isSmoothFormOn (hζ.pullback hdom hfm hfO)
  have hface : HasFaceValue familyModel (familyChartPair x₀) dom familyDepth familyFace Ξ v₁ := by
    refine hasFaceValue_of_local hdom (e := ((0 : ℝ), ((0 : E₃), (1 : ℝ), (0 : E₃)))) (by simp)
      hQ hΞ fun q₀ hq₀ h0 => ?_
    obtain ⟨A, R, W, hA, -, hWo, hqW, hWd, -, hWR⟩ := C.exists_polarParameters x₀ hU hq₀.2 h0
    set W' : Set (ℝ × PolarSpace) := univ ×ˢ W
    have hW' : IsOpen (dom ∩ W') := hdom.inter (isOpen_univ.prod hWo)
    set ΦA : ℝ × PolarSpace → ℝ × (M × E₃) := fun q =>
      (q.1, (extChartAt (𝓡 3) x₀).symm q.2.1, A q.2) with hΦA
    have hΦAs : ∀ q ∈ dom, ContMDiffAt 𝓘(ℝ, ℝ × PolarSpace) familyModel ∞ ΦA q := fun q hq =>
      contDiffAt_fst.contMDiffAt.prodMk
        ((((contMDiffOn_extChartAt_symm x₀).contMDiffAt
          ((isOpen_extChartAt_target x₀).mem_nhds hq.2.1)).comp q
            (f := fun q : ℝ × PolarSpace => q.2.1)
            (contDiffAt_fst.comp q contDiffAt_snd).contMDiffAt).prodMk
          (hA.comp contDiff_snd).contMDiff.contMDiffAt)
    have hA0 : ∀ q ∈ dom ∩ W', A q.2 ≠ 0 := fun q hq => (hWR q.2 hq.2.2).2.2.1
    obtain ⟨F, hF, hFp, hFf⟩ := hasFaceValue_of_smooth (ℓ := familyDepth) (π := familyFace) hW'
      (fun q hq => hΦAs q hq.1) hζ fun q hq => hA0 q hq
    refine ⟨W', isOpen_univ.prod hWo, ⟨mem_univ _, hqW⟩,
      fun q => χ (chartPair x₀ q.2) • F q, ?_, fun q hq hpos => ?_, fun q hq hz => ?_⟩
    · have hf : ContDiffOn ℝ ∞ (fun q => χ (chartPair x₀ q.2)) (dom ∩ W') := fun q hq =>
        (contMDiffAt_iff_contDiffAt.1 ((hχ _).comp q
          ((contMDiffAt_chartPair hq.1.2.1 hq.1.2.2.1).comp q (f := fun q : ℝ × PolarSpace => q.2)
            contDiffAt_snd.contMDiffAt))).contDiffWithinAt
      exact hf.smul hF
    · show χ (chartPair x₀ q.2) • F q = _
      rw [hFp q hq hpos]
      have hΦq := (contMDiffAt_familyChartPair (q := q) hq.1.2.1 hq.1.2.2.1).mdifferentiableAt
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)
      have hev : (fun y => unitVector (Φ (familyChartPair x₀ y))) =ᶠ[𝓝 q]
          fun y => unitVector (ΦA y) := by
        filter_upwards [hW'.mem_nhds hq,
          (isOpen_lt continuous_const familyDepth.continuous).mem_nhds hpos]
          with y hy (hy0 : 0 < familyDepth y)
        have hr : 0 < y.2.2.1 := hy0
        show (y.1, _, ‖C.coord (chartPair x₀ y.2)‖⁻¹ • C.coord (chartPair x₀ y.2)) =
          (y.1, _, ‖A y.2‖⁻¹ • A y.2)
        rw [(hWR y.2 hy.2.2).2.1, norm_smul, Real.norm_of_nonneg hr.le, smul_smul, mul_inv,
          mul_comm y.2.2.1⁻¹, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]
        rfl
      have hne : Φ (familyChartPair x₀ q) ∈ vectorSet M := C.coord_ne_zero
        (hWR q.2 hq.2.2).1.1 (chartPair_ne hq.1.2 hpos.ne')
      have h1 : Manifold.pullback 𝓘(ℝ, ℝ × PolarSpace) familyModel
          (fun y => Φ (familyChartPair x₀ y)) ζ q =
            Manifold.pullback 𝓘(ℝ, ℝ × PolarSpace) familyModel ΦA ζ q := by
        have hu := fun {z : ℝ × (M × E₃)} (hz : z ∈ vectorSet M) =>
          (contMDiffAt_unitVector hz).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
        refine (pullback_apply_congr (f := fun y => Φ (familyChartPair x₀ y))
          (η' := Manifold.pullback familyModel familyModel unitVector ζ) (hζu _ hne).symm).trans ?_
        refine ((pullback_pullback_at (h := unitVector) (g := fun y => Φ (familyChartPair x₀ y))
          (hu hne) (((hΦ _).mdifferentiableAt (by simp)).comp q hΦq) ζ).trans
            (pullback_eq_of_eventuallyEq ζ hev)).trans ?_
        exact (pullback_pullback_at (h := unitVector) (g := ΦA) (hu (hA0 q hq))
          ((hΦAs q hq.1).mdifferentiableAt (by simp)) ζ).symm.trans
            (pullback_apply_congr (hζu _ (hA0 q hq)))
      refine ContinuousAlternatingMap.ext fun w => ?_
      rw [← h1, ← pullback_pullback_at ((hΦ _).mdifferentiableAt (by simp)) hΦq ζ]
      rfl
    · have hz' : q.2.2.1 = 0 := hz
      have hpair : chartPair x₀ q.2 = ((extChartAt (𝓡 3) x₀).symm q.2.1,
          (extChartAt (𝓡 3) x₀).symm q.2.1) := by
        exact Prod.ext rfl ((chartPair_of_depth_zero x₀ hz').trans rfl)
      have hχq : χ (chartPair x₀ q.2) = 1 := by
        rw [hpair]
        exact (hχ1 _).self_of_nhds
      refine ContinuousAlternatingMap.ext fun w => ?_
      show χ (chartPair x₀ q.2) * F q (fun i => familyFace (w i)) = v₁ q fun i => familyFace (w i)
      rw [hχq, one_mul]
      refine (congrArg (fun A : (ℝ × PolarSpace) [⋀^Fin 1]→L[ℝ] ℝ => A w) (hFf q hq hz)).trans ?_
      have hπq := familyFace_of_depth_eq_zero hz
      have hev : (fun y => ΦA (familyFace y)) =ᶠ[𝓝 q] fun y => faceMap τ x₀ (familyFace y) := by
        filter_upwards [familyFace.continuous.continuousAt.preimage_mem_nhds
          ((isOpen_univ.prod hWo).mem_nhds (show familyFace q ∈ W' by rw [hπq]; exact hq.2))]
          with y hy
        exact Prod.ext rfl (Prod.ext rfl ((hWR _ hy.2).2.2.2.1 rfl))
      have hπd : MDifferentiableAt 𝓘(ℝ, ℝ × PolarSpace) 𝓘(ℝ, ℝ × PolarSpace) familyFace q :=
        familyFace.differentiableAt.mdifferentiableAt
      have hcomp : ∀ Ψ : ℝ × PolarSpace → ℝ × (M × E₃),
          MDifferentiableAt 𝓘(ℝ, ℝ × PolarSpace) familyModel Ψ q →
          Manifold.pullback 𝓘(ℝ, ℝ × PolarSpace) familyModel Ψ ζ q (fun i => familyFace (w i)) =
            Manifold.pullback 𝓘(ℝ, ℝ × PolarSpace) familyModel (fun y => Ψ (familyFace y))
              ζ q w := by
        intro Ψ hΨ
        rw [← pullback_pullback_at (g := fun y => familyFace y) (by rwa [hπq]) hπd ζ]
        show _ = Manifold.pullback 𝓘(ℝ, ℝ × PolarSpace) familyModel Ψ ζ (familyFace q) fun i =>
          (mfderiv 𝓘(ℝ, ℝ × PolarSpace) 𝓘(ℝ, ℝ × PolarSpace) familyFace q :
            ℝ × PolarSpace →L[ℝ] ℝ × PolarSpace) (w i)
        rw [mfderiv_eq_fderiv, familyFace.fderiv, hπq]
        rfl
      show Manifold.pullback 𝓘(ℝ, ℝ × PolarSpace) familyModel ΦA ζ q (fun i => familyFace (w i)) = _
      rw [hcomp ΦA ((hΦAs q hq.1).mdifferentiableAt (by simp)),
        pullback_eq_of_eventuallyEq ζ hev,
        ← hcomp _ ((hfm q hq.1).mdifferentiableAt (by simp))]
      rfl
  refine (hface.extDeriv hdom hQ (fun q h => familyFace_of_depth_eq_zero h) (fun q => rfl) hΞ
    fun q hq _ => (hv₁.differentiableOn (by simp)).differentiableAt (hdom.mem_nhds hq)).congr_value
      fun q hq _ => ?_
  refine congrArg (fun A : (ℝ × PolarSpace) [⋀^Fin 2]→L[ℝ] ℝ =>
    A.compContinuousLinearMap familyFace) ?_
  refine ((congrFun (extDeriv_self (E := ℝ × PolarSpace) v₁) q).symm.trans
    (hζ.extDeriv_pullback hdom hfm hfO hq)).trans ?_
  rw [pullback_apply_congr (η' := angularData τ α -
      Manifold.pullback familyModel familyModel zeroTime (angularData τ α)) (hζd _ (hfO hq)),
    Manifold.pullback_sub, Pi.sub_apply, pullback_faceMap_angularData hd hτ x₀ hq.2.1 hq.2.2.2.2.2,
    pullback_faceMap_zeroTime hd hτ hα x₀ hq.2.1 hq.2.2.2.2.2]
  rfl

end Gauge.AxelrodSinger

end
