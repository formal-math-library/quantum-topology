/-
The contraction of a closed form near the diagonal along the segments.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Family.FaceValue
import Canon.Lemmas.Manifold.PullbackCongr
import Canon.Lemmas.Manifold3.KKT.Universality.Extension.TimeIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The contraction along segments

A closed two-form at the distinct pairs of points of `U` that extends to the face with the value
of a two-form `σ` of the first point differs, at the pairs whose segment lies in `U`, from the
pull-back of `σ` by the derivative of the integral along the segments, which extends to the face
with value zero.  The time along a segment is eased, so that the pull-back along the segments
continues smoothly to negative times by the pull-back of `σ`.

## Main definitions and results

* `Gauge.AxelrodSinger.Collar.segmentForm`: the pull-back along the segments.
* `Gauge.AxelrodSinger.Collar.extDeriv_timeIntegral_segmentForm`: the derivative of its integral.
* `Gauge.AxelrodSinger.Collar.hasFaceValue_timeIntegral_segmentForm`: the value on the face.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of pairs of points. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

/-- The easing of the time is flat at nonpositive times. -/
theorem fderiv_smoothTransition_eq_zero {t : ℝ} (ht : t ≤ 0) :
    fderiv ℝ Real.smoothTransition t = 0 :=
  IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun s => by
    rw [Real.smoothTransition.zero_of_nonpos ht]
    exact Real.smoothTransition.nonneg s)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The pull-back to polar coordinates of a form of the first point. -/
def pointValue {k : ℕ} (x₀ : M) (σ : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin k]→L[ℝ] ℝ)
    (q : PolarSpace) : PolarSpace [⋀^Fin k]→L[ℝ] ℝ :=
  Manifold.pullback 𝓘(ℝ, PolarSpace) (𝓡 3) (fun q => (extChartAt (𝓡 3) x₀).symm q.1) σ q

variable (M) in
/-- The pairs of distinct points of `U`. -/
def distinctPairsIn (U : Set M) : Set (M × M) :=
  {z | z.1 ∈ U ∧ z.2 ∈ U ∧ z.1 ≠ z.2}

variable [IsManifold (𝓡 3) ∞ M] {x₀ : M}
  {σ : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin 2]→L[ℝ] ℝ}
  {δ : (z : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) z [⋀^Fin 2]→L[ℝ] ℝ}
  {F : PolarSpace → PolarSpace [⋀^Fin 2]→L[ℝ] ℝ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The pairs of polar coordinates of positive depth. -/
theorem chartPair_mem_distinctPairsIn {U : Set M} {q : PolarSpace}
    (hq : q ∈ chartPairDomain x₀ U) (h : 0 < q.2.1) : chartPair x₀ q ∈ distinctPairsIn M U :=
  ⟨hq.2.2.1, hq.2.2.2.1, chartPair_ne hq h.ne'⟩

section Face

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN]
  {J : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

/-- A map into the face pulls an extension back to the pull-back of the value. -/
theorem pullback_eq_pullback_of_face {R : N → PolarSpace} {x : N}
    (hR : MDifferentiableAt J 𝓘(ℝ, PolarSpace) R x)
    (ht : (R x).1 ∈ (extChartAt (𝓡 3) x₀).target)
    (hR0 : mfderiv J 𝓘(ℝ, ℝ) (fun y => polarDepth (R y)) x = 0)
    (hF : (F (R x)).compContinuousLinearMap polarFace =
      (pointValue x₀ σ (R x)).compContinuousLinearMap polarFace) :
    Manifold.pullback J 𝓘(ℝ, PolarSpace) R F x =
      Manifold.pullback J (𝓡 3) (fun y => (extChartAt (𝓡 3) x₀).symm (R y).1) σ x := by
  set d : EN →L[ℝ] PolarSpace := mfderiv J 𝓘(ℝ, PolarSpace) R x with hd
  have hfix : ∀ w, polarFace (d w) = d w := fun w => polarFace_of_depth_eq_zero (by
    have hc : (mfderiv J 𝓘(ℝ, ℝ) (fun y => polarDepth (R y)) x : EN →L[ℝ] ℝ) = polarDepth.comp d :=
      (polarDepth.hasFDerivAt.hasMFDerivAt.comp x hR.hasMFDerivAt).mfderiv
    have h1 := congrArg (fun L : EN →L[ℝ] ℝ => L w) (hc.symm.trans hR0)
    exact h1)
  have hψ : MDifferentiableAt 𝓘(ℝ, PolarSpace) (𝓡 3)
      (fun q => (extChartAt (𝓡 3) x₀).symm q.1) (R x) :=
    (((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds ht)).mdifferentiableAt (by simp)).comp (R x)
        (f := fun q : PolarSpace => q.1) differentiableAt_fst.mdifferentiableAt
  rw [← pullback_pullback_at hψ hR σ]
  refine ContinuousAlternatingMap.ext fun w => ?_
  show F (R x) (fun i => d (w i)) = pointValue x₀ σ (R x) fun i => d (w i)
  have h1 := congrArg (fun A : PolarSpace [⋀^Fin 2]→L[ℝ] ℝ => A fun i => d (w i)) hF
  have e : (fun i => polarFace (d (w i))) = fun i => d (w i) := funext fun i => hfix (w i)
  exact (congrArg (F (R x)) e.symm).trans (h1.trans (congrArg (pointValue x₀ σ (R x)) e))

end Face

/-- A closed form that extends to a face is closed up to it. -/
theorem extDeriv_eq_zero_of_closed [T2Space M] {U : Set M} (hU : IsOpen U)
    (hδ : Manifold.IsSmoothFormOn ((𝓡 3).prod (𝓡 3)) (distinctPairsIn M U) δ)
    (hδd : ∀ z ∈ distinctPairsIn M U, Manifold.extDeriv ((𝓡 3).prod (𝓡 3)) δ z = 0)
    (hF : ContDiffOn ℝ ∞ F (chartPairDomain x₀ U))
    (hFp : ∀ q ∈ chartPairDomain x₀ U, 0 < polarDepth q →
      F q = Manifold.pullback 𝓘(ℝ, PolarSpace) ((𝓡 3).prod (𝓡 3)) (chartPair x₀) δ q)
    {q : PolarSpace} (hq : q ∈ chartPairDomain x₀ U) (h0 : 0 ≤ q.2.1) :
    _root_.extDeriv F q = 0 := by
  set dom := chartPairDomain x₀ U
  have hdom : IsOpen dom := isOpen_chartPairDomain x₀ hU
  set S := dom ∩ {y | 0 < polarDepth y}
  have hS : IsOpen S := hdom.inter (isOpen_lt continuous_const polarDepth.continuous)
  have hpos : ∀ y ∈ dom, 0 < polarDepth y → _root_.extDeriv F y = 0 := fun y hy h => by
    have h1 := hδ.extDeriv_pullback (I := 𝓘(ℝ, PolarSpace)) hS
      (fun y hy => contMDiffAt_chartPair hy.1.1 hy.1.2.1)
      (fun y hy => chartPair_mem_distinctPairsIn hy.1 hy.2)
      (show y ∈ S from ⟨hy, h⟩)
    have h2 : Manifold.pullback 𝓘(ℝ, PolarSpace) ((𝓡 3).prod (𝓡 3)) (chartPair x₀)
        (Manifold.extDeriv ((𝓡 3).prod (𝓡 3)) δ) y = 0 := by
      refine (pullback_apply_congr (η' := 0) (hδd _ (chartPair_mem_distinctPairsIn hy h))).trans ?_
      rw [Manifold.pullback_zero]
      rfl
    refine Eq.trans ?_ (h1.trans h2)
    refine Eq.trans ?_ (congrFun (extDeriv_self (E := PolarSpace) (fun y =>
      (show PolarSpace [⋀^Fin 2]→L[ℝ] ℝ from
        Manifold.pullback 𝓘(ℝ, PolarSpace) ((𝓡 3).prod (𝓡 3)) (chartPair x₀) δ y))) y).symm
    exact Filter.EventuallyEq.extDeriv_eq
      (eventually_of_mem (hS.mem_nhds ⟨hy, h⟩) fun z hz => hFp z hz.1 hz.2)
  rcases h0.eq_or_lt with h0 | h0
  · have hc : ContDiffOn ℝ ∞ (_root_.extDeriv F) dom :=
      (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 2) ℝ PolarSpace ℝ).contDiff
        |>.comp_contDiffOn (hF.fderiv_of_isOpen hdom (by simp))
    exact eq_of_eventually_pos hdom (ℓ := polarDepth) (e := (0, 1, 0)) one_pos hq h0.symm
      (hc.continuousOn.continuousAt (hdom.mem_nhds hq)) continuousAt_const hpos
  · exact hpos q hq h0

/-- The value of a closed form on the face is smooth and closed. -/
theorem isSmoothFormOn_faceValue [T2Space M] {U : Set M} (hU : IsOpen U)
    (hδ : Manifold.IsSmoothFormOn ((𝓡 3).prod (𝓡 3)) (distinctPairsIn M U) δ)
    (hδd : ∀ z ∈ distinctPairsIn M U, Manifold.extDeriv ((𝓡 3).prod (𝓡 3)) δ z = 0)
    (hface : ∀ x₀, HasFaceValue ((𝓡 3).prod (𝓡 3)) (chartPair x₀) (chartPairDomain x₀ U)
      polarDepth polarFace δ (pointValue x₀ σ)) :
    Manifold.IsSmoothFormOn (𝓡 3) U σ ∧ ∀ y ∈ U, Manifold.extDeriv (𝓡 3) σ y = 0 := by
  have key : ∀ y₀ ∈ U, ∃ O, IsOpen O ∧ y₀ ∈ O ∧ Manifold.IsSmoothFormOn (𝓡 3) O σ ∧
      ∀ y ∈ O, Manifold.extDeriv (𝓡 3) σ y = 0 := by
    intro y₀ hy₀
    obtain ⟨F, hF, hFp, hFf⟩ := hface y₀
    set φ := extChartAt (𝓡 3) y₀
    set u₀ : E₃ := EuclideanSpace.single 0 1
    set j : M → PolarSpace := fun y => (φ y, 0, u₀)
    set O := φ.source ∩ U
    have hO : IsOpen O := (isOpen_extChartAt_source y₀).inter hU
    have hj : ∀ y ∈ O, ContMDiffAt (𝓡 3) 𝓘(ℝ, PolarSpace) ∞ j y := fun y hy =>
      ((contDiff_id.prodMk contDiff_const).contDiffAt.comp_contMDiffAt
        (g := fun z : E₃ => ((z, 0, u₀) : PolarSpace))
        (contMDiffAt_extChartAt' (by rw [← extChartAt_source (𝓡 3)]; exact hy.1)))
    have hjd : ∀ y ∈ O, j y ∈ chartPairDomain y₀ U := fun y hy => by
      have hz : φ y + (0 : ℝ) • u₀ = φ y := by rw [zero_smul, add_zero]
      refine ⟨φ.map_source hy.1, ?_, ?_, ?_, ?_⟩
      · show φ y + (0 : ℝ) • u₀ ∈ φ.target
        rw [hz]
        exact φ.map_source hy.1
      · show φ.symm (φ y) ∈ U
        rw [φ.left_inv hy.1]
        exact hy.2
      · show φ.symm (φ y + (0 : ℝ) • u₀) ∈ U
        rw [hz, φ.left_inv hy.1]
        exact hy.2
      · show u₀ ≠ 0
        simp [u₀]
    have hdom := isOpen_chartPairDomain y₀ hU
    have hFs := isSmoothFormOn_of_contDiffOn hdom hF
    have heq : ∀ y ∈ O, σ y = Manifold.pullback (𝓡 3) 𝓘(ℝ, PolarSpace) j F y := fun y hy => by
      rw [pullback_eq_pullback_of_face ((hj y hy).mdifferentiableAt (by simp))
        (φ.map_source hy.1) (mfderiv_const) (hFf _ (hjd y hy) rfl),
        pullback_eq_of_eventuallyEq σ (g := fun z => z) (eventually_of_mem (hO.mem_nhds hy)
          fun z hz => φ.left_inv hz.1), pullback_id_at]
    refine ⟨O, hO, ⟨mem_extChartAt_source y₀, hy₀⟩, (hFs.pullback hO hj hjd).congr hO heq,
      fun y hy => ?_⟩
    rw [extDeriv_congr_of_eqOn hO heq hy, hFs.extDeriv_pullback hO hj hjd hy]
    refine (pullback_apply_congr (η' := 0) ?_).trans ?_
    · exact (congrFun (extDeriv_self F) (j y)).trans
        (extDeriv_eq_zero_of_closed hU hδ hδd hF hFp (hjd y hy) le_rfl)
    · rw [Manifold.pullback_zero]
      rfl
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩ <;> obtain ⟨O, -, hyO, hs, hd⟩ := key y hy
  · exact hs y hyO
  · exact hd y hyO

namespace Collar

variable {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} (C : Collar τ)

/-- The point of the segment at the eased time. -/
def segmentPoint (p : (M × M) × ℝ) : M × M :=
  (p.1.1, C.tip (p.1.1, Real.smoothTransition p.2 • C.coord p.1))

/-- The pull-back along the segments, continued to nonpositive times by the value on the face. -/
def segmentForm (δ : (z : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) z [⋀^Fin 2]→L[ℝ] ℝ)
    (σ : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin 2]→L[ℝ] ℝ) :
    (p : (M × M) × ℝ) → TangentSpace (((𝓡 3).prod (𝓡 3)).prod 𝓘(ℝ)) p [⋀^Fin 2]→L[ℝ] ℝ :=
  fun p => if p.2 ≤ 0 then Manifold.pullback _ (𝓡 3) (fun p : (M × M) × ℝ => p.1.1) σ p
    else Manifold.pullback _ ((𝓡 3).prod (𝓡 3)) C.segmentPoint δ p

variable {C}

omit [IsManifold (𝓡 3) ∞ M] in
theorem contMDiffAt_segmentPoint {p : (M × M) × ℝ} (hp : p.1 ∈ C.near) :
    ContMDiffAt (((𝓡 3).prod (𝓡 3)).prod 𝓘(ℝ)) ((𝓡 3).prod (𝓡 3)) ∞ C.segmentPoint p := by
  have h1 : ContMDiff (((𝓡 3).prod (𝓡 3)).prod 𝓘(ℝ)) (𝓡 3) ∞
      fun p : (M × M) × ℝ => p.1.1 := contMDiff_fst.comp contMDiff_fst
  have h2 : ContMDiff (((𝓡 3).prod (𝓡 3)).prod 𝓘(ℝ)) 𝓘(ℝ, E₃) ∞
      fun p : (M × M) × ℝ => Real.smoothTransition p.2 • C.coord p.1 :=
    (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_snd).smul
      (C.contMDiff_coord.comp contMDiff_fst)
  exact (h1 p).prodMk (ContMDiffAt.comp (g := C.tip) p (C.contMDiffAt_tip _ _
    (norm_smul_coord_lt hp ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩))
    ((h1 p).prodMk (h2 p)))

omit [IsManifold (𝓡 3) ∞ M] in
/-- The segments from the points of a segment are parts of it. -/
theorem segmentPoint_mem_segmentSet {U : Set M} {z : M × M} (hz : z ∈ C.segmentSet U) (t : ℝ) :
    C.segmentPoint (z, t) ∈ C.segmentSet U := by
  have hg : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hc := C.coord_tip z.1 _ (norm_smul_coord_lt hz.1 hg)
  refine ⟨C.mem_near_tip _ _ (norm_smul_coord_lt hz.1 hg), fun r hr => ?_⟩
  show C.tip (z.1, r • C.coord (z.1, C.tip (z.1, Real.smoothTransition t • C.coord z))) ∈ U
  rw [hc, smul_smul]
  exact hz.2 _ ⟨mul_nonneg hr.1 hg.1, mul_le_one₀ hr.2 hg.1 hg.2⟩

omit [IsManifold (𝓡 3) ∞ M] in
theorem segmentPoint_mem_distinctPairsIn {U : Set M} {z : M × M} (hz : z ∈ C.segmentSet U)
    (hne : z.1 ≠ z.2) {t : ℝ} (ht : 0 < t) :
    C.segmentPoint (z, t) ∈ distinctPairsIn M U := by
  have h := segmentSet_subset_prod (segmentPoint_mem_segmentSet hz t)
  exact ⟨h.1, h.2, fun he => C.tip_ne_self z.1
    (norm_smul_coord_lt hz.1 ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
    (smul_ne_zero (Real.smoothTransition.pos_of_pos ht).ne' (C.coord_ne_zero hz.1 hne)) he.symm⟩

section Pullback

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN]
  {J : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

/-- The segment form pulled back by a map that in polar coordinates is `R` is the pull-back of the
extension by `R`. -/
theorem pullback_segmentForm {dom : Set PolarSpace}
    (hFp : ∀ q ∈ dom, 0 < polarDepth q →
      F q = Manifold.pullback 𝓘(ℝ, PolarSpace) ((𝓡 3).prod (𝓡 3)) (chartPair x₀) δ q)
    (hFf : ∀ q ∈ dom, polarDepth q = 0 → (F q).compContinuousLinearMap polarFace =
      (pointValue x₀ σ q).compContinuousLinearMap polarFace)
    (hdom : ∀ q ∈ dom, q.1 ∈ (extChartAt (𝓡 3) x₀).target ∧
      (polarMap q).2 ∈ (extChartAt (𝓡 3) x₀).target)
    {Φ : N → (M × M) × ℝ} {R : N → PolarSpace} {x : N}
    (hΦ : MDifferentiableAt J (((𝓡 3).prod (𝓡 3)).prod 𝓘(ℝ)) Φ x)
    (hR : MDifferentiableAt J 𝓘(ℝ, PolarSpace) R x) (hnear : (Φ x).1 ∈ C.near)
    (hx : R x ∈ dom) (hev : ∀ᶠ y in 𝓝 x, chartPair x₀ (R y) = C.segmentPoint (Φ y))
    (hneg : (Φ x).2 ≤ 0 → (R x).2.1 = 0 ∧
      mfderiv J 𝓘(ℝ, ℝ) (fun y => polarDepth (R y)) x = 0)
    (hpos : 0 < (Φ x).2 → 0 < (R x).2.1) :
    Manifold.pullback J (((𝓡 3).prod (𝓡 3)).prod 𝓘(ℝ)) Φ (C.segmentForm δ σ) x =
      Manifold.pullback J 𝓘(ℝ, PolarSpace) R F x := by
  have hH : MDifferentiableAt (((𝓡 3).prod (𝓡 3)).prod 𝓘(ℝ)) ((𝓡 3).prod (𝓡 3))
      C.segmentPoint (Φ x) := (contMDiffAt_segmentPoint hnear).mdifferentiableAt (by simp)
  by_cases ht : (Φ x).2 ≤ 0
  · have hfst : MDifferentiableAt (((𝓡 3).prod (𝓡 3)).prod 𝓘(ℝ)) (𝓡 3)
        (fun p : (M × M) × ℝ => p.1.1) (Φ x) :=
      mdifferentiableAt_fst.comp _ mdifferentiableAt_fst
    obtain ⟨h0, hd⟩ := hneg ht
    rw [pullback_apply_congr (η' := Manifold.pullback _ (𝓡 3) (fun p : (M × M) × ℝ => p.1.1) σ)
        (if_pos ht), pullback_pullback_at hfst hΦ σ,
      pullback_eq_pullback_of_face hR (hdom _ hx).1 hd (hFf _ hx h0)]
    exact pullback_eq_of_eventuallyEq σ (hev.mono fun y hy => (congrArg Prod.fst hy).symm)
  · rw [pullback_apply_congr
        (η' := Manifold.pullback _ ((𝓡 3).prod (𝓡 3)) C.segmentPoint δ) (if_neg ht),
      pullback_pullback_at hH hΦ δ,
      pullback_apply_congr (η' := fun q => Manifold.pullback 𝓘(ℝ, PolarSpace)
        ((𝓡 3).prod (𝓡 3)) (chartPair x₀) δ q) (hFp _ hx (hpos (not_le.1 ht))),
      pullback_pullback_at ((contMDiffAt_chartPair (hdom _ hx).1 (hdom _ hx).2).mdifferentiableAt
        (by simp)) hR δ]
    exact pullback_eq_of_eventuallyEq δ (hev.mono fun y hy => hy.symm)

end Pullback

variable [T2Space M] {U : Set M}

/-- **The pull-back along the segments is smooth and closed.** -/
theorem isSmoothFormOn_segmentForm (hU : IsOpen U)
    (hδ : Manifold.IsSmoothFormOn ((𝓡 3).prod (𝓡 3)) (distinctPairsIn M U) δ)
    (hδd : ∀ z ∈ distinctPairsIn M U, Manifold.extDeriv ((𝓡 3).prod (𝓡 3)) δ z = 0)
    (hface : ∀ x₀, HasFaceValue ((𝓡 3).prod (𝓡 3)) (chartPair x₀) (chartPairDomain x₀ U)
      polarDepth polarFace δ (pointValue x₀ σ)) :
    Manifold.IsSmoothFormOn (((𝓡 3).prod (𝓡 3)).prod 𝓘(ℝ))
        ((C.segmentSet U ∩ {z | z.1 ≠ z.2}) ×ˢ univ) (C.segmentForm δ σ) ∧
      ∀ p ∈ (C.segmentSet U ∩ {z | z.1 ≠ z.2}) ×ˢ (univ : Set ℝ),
        Manifold.extDeriv (((𝓡 3).prod (𝓡 3)).prod 𝓘(ℝ)) (C.segmentForm δ σ) p = 0 := by
  set S := (C.segmentSet U ∩ {z | z.1 ≠ z.2}) ×ˢ (univ : Set ℝ) with hSdef
  have hS : IsOpen S :=
    ((isOpen_segmentSet hU).inter (isOpen_ne_fun continuous_fst continuous_snd)).prod isOpen_univ
  have key : ∀ p₀ ∈ S, ∃ O, IsOpen O ∧ p₀ ∈ O ∧
      Manifold.IsSmoothFormOn (((𝓡 3).prod (𝓡 3)).prod 𝓘(ℝ)) O (C.segmentForm δ σ) ∧
      ∀ p ∈ O, Manifold.extDeriv (((𝓡 3).prod (𝓡 3)).prod 𝓘(ℝ)) (C.segmentForm δ σ) p = 0 := by
    rintro ⟨z₀, t₀⟩ ⟨⟨hz₀, hne : z₀.1 ≠ z₀.2⟩, -⟩
    by_cases ht : 0 < t₀
    · set O := S ∩ {p | 0 < p.2}
      have hO : IsOpen O := hS.inter (isOpen_lt continuous_const continuous_snd)
      have hHs : ∀ p ∈ O, ContMDiffAt (((𝓡 3).prod (𝓡 3)).prod 𝓘(ℝ)) ((𝓡 3).prod (𝓡 3)) ∞
          C.segmentPoint p := fun p hp => contMDiffAt_segmentPoint hp.1.1.1.1
      have hHm : MapsTo C.segmentPoint O (distinctPairsIn M U) := fun p hp =>
        segmentPoint_mem_distinctPairsIn hp.1.1.1 hp.1.1.2 hp.2
      have he : ∀ p ∈ O, C.segmentForm δ σ p =
          Manifold.pullback _ ((𝓡 3).prod (𝓡 3)) C.segmentPoint δ p :=
        fun p hp => if_neg (not_le.2 hp.2)
      refine ⟨O, hO, ⟨⟨⟨hz₀, hne⟩, mem_univ _⟩, ht⟩, (hδ.pullback hO hHs hHm).congr hO he,
        fun p hp => ?_⟩
      rw [extDeriv_congr_of_eqOn hO he hp, hδ.extDeriv_pullback hO hHs hHm hp,
        pullback_apply_congr (η' := 0) (hδd _ (hHm hp)), Manifold.pullback_zero]
      rfl
    · -- near a nonpositive time
      set φ := extChartAt (𝓡 3) z₀.1
      obtain ⟨A, Q, W, ε, hA, hQ, hWo, haW, hε, hεr, hWt, -, hA0, hQ1, hQ0⟩ :=
        C.exists_quotients z₀.1 (φ.map_source (mem_extChartAt_source (I := 𝓡 3) z₀.1))
      obtain ⟨F, hF, hFp, hFf⟩ := hface z₀.1
      set R : (M × M) × ℝ → PolarSpace := fun p => (φ p.1.1, Real.smoothTransition p.2,
        Q (φ p.1.1, Real.smoothTransition p.2, C.coord p.1)) with hR
      have hRs : ∀ p : (M × M) × ℝ, p.1.1 ∈ φ.source →
          ContMDiffAt (((𝓡 3).prod (𝓡 3)).prod 𝓘(ℝ)) 𝓘(ℝ, PolarSpace) ∞ R p := fun p hp => by
        have h1 : ContMDiffAt (((𝓡 3).prod (𝓡 3)).prod 𝓘(ℝ)) 𝓘(ℝ, E₃) ∞
            (fun p : (M × M) × ℝ => φ p.1.1) p :=
          (contMDiffAt_extChartAt' (by rw [← extChartAt_source (𝓡 3)]; exact hp)).comp p
            (contMDiff_fst.comp contMDiff_fst p)
        have h2 : ContMDiffAt (((𝓡 3).prod (𝓡 3)).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ) ∞
            (fun p : (M × M) × ℝ => Real.smoothTransition p.2) p :=
          (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_snd) p
        exact h1.prodMk_space (h2.prodMk_space (hQ.contDiffAt.comp_contMDiffAt
          (h1.prodMk_space (h2.prodMk_space ((C.contMDiff_coord.comp contMDiff_fst) p)))))
      have hsrc : z₀.1 ∈ φ.source := mem_extChartAt_source z₀.1
      have hg0 : Real.smoothTransition t₀ = 0 :=
        Real.smoothTransition.zero_of_nonpos (not_lt.1 ht)
      have hR0 : R (z₀, t₀) ∈ chartPairDomain z₀.1 U := by
        have hc := C.coord_ne_zero hz₀.1 hne
        have e : φ z₀.1 + (0 : ℝ) • Q (φ z₀.1, 0, C.coord z₀) = φ z₀.1 := by
          rw [zero_smul, add_zero]
        simp only [hR, hg0]
        refine ⟨φ.map_source hsrc, ?_, ?_, ?_, fun hv => hc ?_⟩
        · show φ z₀.1 + (0 : ℝ) • _ ∈ φ.target
          rw [e]
          exact φ.map_source hsrc
        · show φ.symm (φ z₀.1) ∈ U
          rw [φ.left_inv hsrc]
          exact fst_mem_of_mem_segmentSet hz₀
        · show φ.symm (φ z₀.1 + (0 : ℝ) • _) ∈ U
          rw [e, φ.left_inv hsrc]
          exact fst_mem_of_mem_segmentSet hz₀
        · have h1 := hQ0 _ haW (C.coord z₀)
          rw [show Q (φ z₀.1, 0, C.coord z₀) = 0 from hv, hA0 _ haW 0] at h1
          rw [← h1]
          simp only [framedDirection, map_zero]
          exact map_zero _
      have hev : ∀ᶠ p in 𝓝 (z₀, t₀), p ∈ S ∧ p.1.1 ∈ φ.source ∧
          R p ∈ chartPairDomain z₀.1 U ∧ φ p.1.1 ∈ W ∧
          ‖Real.smoothTransition p.2 • C.coord p.1‖ < ε := by
        have hφc : ContinuousAt (fun p : (M × M) × ℝ => φ p.1.1) (z₀, t₀) :=
          ContinuousAt.comp (g := φ) (f := fun p : (M × M) × ℝ => p.1.1) (x := (z₀, t₀))
            ((continuousOn_extChartAt z₀.1).continuousAt
              ((isOpen_extChartAt_source z₀.1).mem_nhds hsrc)) continuous_fst.fst.continuousAt
        have hn : Continuous fun p : (M × M) × ℝ =>
            ‖Real.smoothTransition p.2 • C.coord p.1‖ :=
          ((Real.smoothTransition.continuous.comp continuous_snd).smul
            (C.contMDiff_coord.continuous.comp continuous_fst)).norm
        filter_upwards [hS.mem_nhds (show (z₀, t₀) ∈ S from ⟨⟨hz₀, hne⟩, mem_univ _⟩),
          continuous_fst.fst.continuousAt.preimage_mem_nhds
            ((isOpen_extChartAt_source (I := 𝓡 3) z₀.1).mem_nhds hsrc),
          (hRs (z₀, t₀) hsrc).continuousAt.preimage_mem_nhds
            ((isOpen_chartPairDomain z₀.1 hU).mem_nhds hR0),
          hφc.preimage_mem_nhds (hWo.mem_nhds haW),
          (hn.tendsto (z₀, t₀)).eventually (gt_mem_nhds (by simpa [hg0] using hε))]
          with p h1 h2 h3 h4 h5
        exact ⟨h1, h2, h3, h4, h5⟩
      obtain ⟨O, hO, hOo, hpO⟩ := eventually_nhds_iff.1 hev
      have hcp : ∀ p ∈ O, chartPair z₀.1 (R p) = C.segmentPoint p := fun p hp => by
        obtain ⟨-, h2, -, h4, h5⟩ := hO p hp
        obtain ⟨hs1, hs2⟩ := hQ1 _ h4 _ _ h5
        rw [φ.left_inv h2] at hs1 hs2
        refine Prod.ext (φ.left_inv h2) ?_
        show φ.symm (φ p.1.1 + _ • _) = C.tip (p.1.1, _)
        rw [← hs2, φ.left_inv hs1]
      have hR' : ∀ p ∈ O, ContMDiffAt (((𝓡 3).prod (𝓡 3)).prod 𝓘(ℝ)) 𝓘(ℝ, PolarSpace) ∞ R p :=
        fun p hp => hRs p (hO p hp).2.1
      have he : ∀ p ∈ O, C.segmentForm δ σ p =
          Manifold.pullback _ 𝓘(ℝ, PolarSpace) R F p := fun p hp => by
        rw [← pullback_id_at (C.segmentForm δ σ) p]
        refine pullback_segmentForm hFp hFf (fun q hq => ⟨hq.1, hq.2.1⟩) mdifferentiableAt_id
          ((hR' p hp).mdifferentiableAt (by simp)) (hO p hp).1.1.1.1 (hO p hp).2.2.1
          (eventually_of_mem (hOo.mem_nhds hp) hcp) (fun h => ⟨?_, ?_⟩)
          fun h => Real.smoothTransition.pos_of_pos h
        · exact Real.smoothTransition.zero_of_nonpos h
        · have hgd := ((Real.smoothTransition.contDiff (n := 1)).differentiable
            (by simp) p.2).hasFDerivAt
          rw [fderiv_smoothTransition_eq_zero h] at hgd
          exact ((hgd.hasMFDerivAt).comp p (hasMFDerivAt_snd p)).mfderiv.trans
            (ContinuousLinearMap.zero_comp _)
      have hFs := isSmoothFormOn_of_contDiffOn (isOpen_chartPairDomain z₀.1 hU) hF
      have hRO : MapsTo R O (chartPairDomain z₀.1 U) := fun p hp => (hO p hp).2.2.1
      refine ⟨O, hOo, hpO, (hFs.pullback hOo hR' hRO).congr hOo he, fun p hp => ?_⟩
      rw [extDeriv_congr_of_eqOn hOo he hp, hFs.extDeriv_pullback hOo hR' hRO hp]
      refine (pullback_apply_congr (η' := 0) ?_).trans ?_
      · exact (congrFun (extDeriv_self F) (R p)).trans
          (extDeriv_eq_zero_of_closed hU hδ hδd hF hFp (hRO hp) (Real.smoothTransition.nonneg _))
      · rw [Manifold.pullback_zero]
        rfl
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩ <;> obtain ⟨O, -, hpO, hs, hd⟩ := key p hp
  · exact hs p hpO
  · exact hd p hpO

/-- **The integral along the segments is a primitive** of the difference from the value. -/
theorem extDeriv_timeIntegral_segmentForm (hU : IsOpen U)
    (hδ : Manifold.IsSmoothFormOn ((𝓡 3).prod (𝓡 3)) (distinctPairsIn M U) δ)
    (hδd : ∀ z ∈ distinctPairsIn M U, Manifold.extDeriv ((𝓡 3).prod (𝓡 3)) δ z = 0)
    (hface : ∀ x₀, HasFaceValue ((𝓡 3).prod (𝓡 3)) (chartPair x₀) (chartPairDomain x₀ U)
      polarDepth polarFace δ (pointValue x₀ σ))
    {z : M × M} (hz : z ∈ C.segmentSet U) (hne : z.1 ≠ z.2) :
    Manifold.extDeriv ((𝓡 3).prod (𝓡 3)) (timeIntegral (C.segmentForm δ σ) 0 1) z =
      δ z - Manifold.pullback ((𝓡 3).prod (𝓡 3)) (𝓡 3) Prod.fst σ z := by
  have hV : IsOpen (C.segmentSet U ∩ {z | z.1 ≠ z.2}) :=
    (isOpen_segmentSet hU).inter (isOpen_ne_fun continuous_fst continuous_snd)
  obtain ⟨hs, hd⟩ := isSmoothFormOn_segmentForm hU hδ hδd hface (C := C)
  rw [extDeriv_timeIntegral hV hs hd ⟨hz, hne⟩]
  have hi : ∀ t : ℝ, MDifferentiableAt ((𝓡 3).prod (𝓡 3)) (((𝓡 3).prod (𝓡 3)).prod 𝓘(ℝ))
      (fun y : M × M => (y, t)) z := fun t =>
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  refine congrArg₂ (· - ·) ?_ ?_
  · rw [pullback_apply_congr (η' := Manifold.pullback _ ((𝓡 3).prod (𝓡 3)) C.segmentPoint δ)
        (if_neg (not_le.2 one_pos)), pullback_pullback_at
        ((contMDiffAt_segmentPoint hz.1).mdifferentiableAt (by simp)) (hi 1) δ,
      pullback_eq_of_eventuallyEq δ (g := fun y => y) (eventually_of_mem
        (C.isOpen_near.mem_nhds hz.1) fun y hy => ?_), pullback_id_at]
    refine Prod.ext rfl ?_
    show C.tip (y.1, Real.smoothTransition 1 • C.coord y) = y.2
    rw [Real.smoothTransition.one, one_smul, C.tip_coord y hy]
  · rw [pullback_apply_congr (η' := Manifold.pullback _ (𝓡 3) (fun p : (M × M) × ℝ => p.1.1) σ)
        (if_pos le_rfl)]
    exact pullback_pullback_at (mdifferentiableAt_fst.comp _ mdifferentiableAt_fst) (hi 0) σ

/-- **The integral along the segments extends to the face with value zero.** -/
theorem hasFaceValue_timeIntegral_segmentForm (hU : IsOpen U)
    (hδ : Manifold.IsSmoothFormOn ((𝓡 3).prod (𝓡 3)) (distinctPairsIn M U) δ)
    (hδd : ∀ z ∈ distinctPairsIn M U, Manifold.extDeriv ((𝓡 3).prod (𝓡 3)) δ z = 0)
    (hface : ∀ x₀, HasFaceValue ((𝓡 3).prod (𝓡 3)) (chartPair x₀) (chartPairDomain x₀ U)
      polarDepth polarFace δ (pointValue x₀ σ))
    (x₀ : M) {q₀ : PolarSpace} (hq₀ : q₀ ∈ chartPairDomain x₀ U) (h0 : q₀.2.1 = 0) :
    ∃ W, IsOpen W ∧ q₀ ∈ W ∧ (∀ q ∈ W, chartPair x₀ q ∈ C.segmentSet U) ∧
      HasFaceValue ((𝓡 3).prod (𝓡 3)) (chartPair x₀) (chartPairDomain x₀ U ∩ W)
        polarDepth polarFace (timeIntegral (C.segmentForm δ σ) 0 1) 0 := by
  obtain ⟨F, hF, hFp, hFf⟩ := hface x₀
  obtain ⟨A, R, W, hA, hR, hWo, hqW, hWd, hR1, hWR⟩ := C.exists_polarParameters x₀ hU hq₀ h0
  set Ĥ : PolarSpace × ℝ → PolarSpace := fun p => R (p.1, Real.smoothTransition p.2)
  have hĤ : ContDiff ℝ ∞ Ĥ :=
    hR.comp (contDiff_fst.prodMk (Real.smoothTransition.contDiff.comp contDiff_snd))
  have hI : ∀ t, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hdom := isOpen_chartPairDomain x₀ hU
  have hFs := isSmoothFormOn_of_contDiffOn hdom hF
  have hHm : ∀ p ∈ W ×ˢ (univ : Set ℝ),
      ContMDiffAt (𝓘(ℝ, PolarSpace).prod 𝓘(ℝ)) 𝓘(ℝ, PolarSpace) ∞ Ĥ p := fun p _ =>
    (hR.contMDiff.comp (contMDiff_fst.prodMk_space
      (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_snd))) p
  set G := Manifold.pullback (𝓘(ℝ, PolarSpace).prod 𝓘(ℝ)) 𝓘(ℝ, PolarSpace) Ĥ F
  have hGs : Manifold.IsSmoothFormOn (𝓘(ℝ, PolarSpace).prod 𝓘(ℝ)) (W ×ˢ (univ : Set ℝ)) G :=
    hFs.pullback (hWo.prod isOpen_univ) hHm fun p hp => ((hWR p.1 hp.1).2.2.2.2 _ (hI p.2)).1
  refine ⟨W, hWo, hqW, fun q hq => (hWR q hq).1,
    fun q => (show PolarSpace [⋀^Fin 1]→L[ℝ] ℝ from timeIntegral G 0 1 q),
    (contDiffOn_of_isSmoothFormOn (hGs.timeIntegral hWo 0 1)).mono inter_subset_right,
    fun q hq hpos => ?_, fun q hq h0 => ?_⟩
  · have hne : (chartPair x₀ q).1 ≠ (chartPair x₀ q).2 := chartPair_ne hq.1 hpos.ne'
    set V := C.segmentSet U ∩ {z | z.1 ≠ z.2}
    set W' := W ∩ {y | 0 < polarDepth y}
    have hW' : IsOpen W' := hWo.inter (isOpen_lt continuous_const polarDepth.continuous)
    have hcs : ∀ y ∈ W', ContMDiffAt 𝓘(ℝ, PolarSpace) ((𝓡 3).prod (𝓡 3)) ∞ (chartPair x₀) y :=
      fun y hy => contMDiffAt_chartPair (hWd hy.1).1 (hWd hy.1).2.1
    rw [pullback_timeIntegral hW' (isSmoothFormOn_segmentForm hU hδ hδd hface).1 hcs
      (fun y hy => ⟨(hWR y hy.1).1, chartPair_ne (hWd hy.1) (ne_of_gt hy.2)⟩) ⟨hq.2, hpos⟩]
    refine (timeIntegral_congr fun t _ => ?_).symm
    refine pullback_segmentForm hFp hFf (fun y hy => ⟨hy.1, hy.2.1⟩)
      (((hcs q ⟨hq.2, hpos⟩).mdifferentiableAt (by simp)).comp (q, t) mdifferentiableAt_fst
        |>.prodMk mdifferentiableAt_snd)
      ((hHm (q, t) ⟨hq.2, mem_univ _⟩).mdifferentiableAt (by simp))
      (hWR q hq.2).1.1 ((hWR q hq.2).2.2.2.2 _ (hI t)).1 ?_ (fun h => ⟨?_, ?_⟩) fun h => ?_
    · refine eventually_of_mem ((hWo.prod isOpen_univ).mem_nhds ⟨hq.2, mem_univ t⟩) fun y hy => ?_
      exact ((hWR y.1 hy.1).2.2.2.2 _ (hI y.2)).2
    · rw [(hR1 q _).2, show Real.smoothTransition t = 0 from
        Real.smoothTransition.zero_of_nonpos h, zero_mul]
    · have hgd := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) t).hasFDerivAt
      rw [fderiv_smoothTransition_eq_zero h] at hgd
      have hg2 : HasFDerivAt (fun p : PolarSpace × ℝ => Real.smoothTransition p.2)
          (0 : PolarSpace × ℝ →L[ℝ] ℝ) (q, t) := by
        have h1 := hgd.comp (q, t) (hasFDerivAt_snd (𝕜 := ℝ) (p := (q, t)))
        rwa [ContinuousLinearMap.zero_comp] at h1
      have hm : HasFDerivAt (fun p : PolarSpace × ℝ => polarDepth (Ĥ p))
          (0 : PolarSpace × ℝ →L[ℝ] ℝ) (q, t) := by
        have h2 := hg2.fun_mul (polarDepth.hasFDerivAt.comp (q, t)
          (hasFDerivAt_fst (𝕜 := ℝ) (p := (q, t))))
        have e : (fun p : PolarSpace × ℝ => polarDepth (Ĥ p)) =
            fun p => Real.smoothTransition p.2 * polarDepth p.1 := funext fun p => (hR1 _ _).2
        rw [e]
        simpa [Real.smoothTransition.zero_of_nonpos h] using h2
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact hm.hasMFDerivAt.mfderiv
    · rw [(hR1 q _).2]
      exact mul_pos (Real.smoothTransition.pos_of_pos h) hpos
  · refine ContinuousAlternatingMap.ext fun v => ?_
    show timeIntegral G 0 1 q (fun i => polarFace (v i)) = 0
    rw [timeIntegral_apply hGs hq.2]
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t _ => ?_).trans (by simp)
    simp only
    set D : PolarSpace × ℝ →L[ℝ] PolarSpace := fderiv ℝ Ĥ (q, t) with hDdef
    have hD : HasFDerivAt Ĥ D (q, t) := (hĤ.differentiable (by simp) _).hasFDerivAt
    have hm : (mfderiv (𝓘(ℝ, PolarSpace).prod 𝓘(ℝ)) 𝓘(ℝ, PolarSpace) Ĥ (q, t) :
        PolarSpace × ℝ →L[ℝ] PolarSpace) = D := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact hD.hasMFDerivAt.mfderiv
    have h1 : ∀ w, (D w).1 = w.1.1 := fun w => by
      have e : (fun p => (Ĥ p).1) = fun p : PolarSpace × ℝ => p.1.1 :=
        funext fun p => (hR1 _ _).1
      have h := hD.fst
      rw [e] at h
      exact congrArg (fun L : PolarSpace × ℝ →L[ℝ] E₃ => L w)
        (h.unique hasFDerivAt_fst.fst)
    have h2 : ∀ w, w.1.2.1 = 0 → (D w).2.1 = 0 := fun w hw => by
      have e : (fun p => (Ĥ p).2.1) =
          fun p : PolarSpace × ℝ => Real.smoothTransition p.2 * p.1.2.1 :=
        funext fun p => (hR1 _ _).2
      have h := hD.snd.fst
      rw [e] at h
      have hg := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) t).hasFDerivAt
        |>.comp (q, t) (hasFDerivAt_snd (𝕜 := ℝ) (p := (q, t)))
      have h' := hg.fun_mul (hasFDerivAt_fst (𝕜 := ℝ) (p := (q, t))).snd.fst
      have h'' := congrArg (fun L : PolarSpace × ℝ →L[ℝ] ℝ => L w) (h.unique h')
      have hq0 : q.2.1 = 0 := h0
      simpa [hw, hq0] using h''
    set w : Fin 2 → PolarSpace × ℝ :=
      Fin.cons ((0 : PolarSpace), (1 : ℝ)) fun i => (polarFace (v i), 0) with hwdef
    have hfix : (fun i => polarFace (D (w i))) = fun i => D (w i) := funext fun i =>
      polarFace_of_depth_eq_zero (h2 _ (by refine Fin.cases ?_ (fun j => ?_) i <;> simp [w]))
    have hx : Ĥ (q, t) ∈ chartPairDomain x₀ U := ((hWR q hq.2).2.2.2.2 _ (hI t)).1
    show F (Ĥ (q, t)) (fun i => (mfderiv (𝓘(ℝ, PolarSpace).prod 𝓘(ℝ)) 𝓘(ℝ, PolarSpace) Ĥ (q, t) :
      PolarSpace × ℝ →L[ℝ] PolarSpace) (w i)) = 0
    rw [hm]
    refine (congrArg (F (Ĥ (q, t))) hfix.symm).trans ?_
    refine (congrArg (fun A : PolarSpace [⋀^Fin 2]→L[ℝ] ℝ => A fun i => D (w i))
      (hFf _ hx ((hR1 q _).2.trans (by rw [show q.2.1 = 0 from h0, mul_zero])))).trans ?_
    refine (congrArg (pointValue x₀ σ (Ĥ (q, t))) hfix).trans ?_
    show σ _ (fun i => mfderiv 𝓘(ℝ, PolarSpace) (𝓡 3)
      (fun q => (extChartAt (𝓡 3) x₀).symm q.1) (Ĥ (q, t)) (D (w i))) = 0
    refine ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 2) ?_
    have hψ : HasMFDerivAt 𝓘(ℝ, PolarSpace) (𝓡 3)
        (fun q => (extChartAt (𝓡 3) x₀).symm q.1) (Ĥ (q, t))
        ((mfderiv 𝓘(ℝ, E₃) (𝓡 3) (extChartAt (𝓡 3) x₀).symm (Ĥ (q, t)).1).comp
          (ContinuousLinearMap.fst ℝ E₃ (ℝ × E₃))) :=
      ((((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hx.1)).mdifferentiableAt
          (by simp)).hasMFDerivAt).comp
        (Ĥ (q, t)) (f := fun q : PolarSpace => q.1) hasFDerivAt_fst.hasMFDerivAt
    rw [hψ.mfderiv]
    show (mfderiv 𝓘(ℝ, E₃) (𝓡 3) (extChartAt (𝓡 3) x₀).symm (Ĥ (q, t)).1) ((D (w 0)).1) = 0
    rw [h1]
    exact map_zero _

end Collar

end Gauge.AxelrodSinger

end
