/-
The horizontal part of a boundary value on the face of the polar coordinates.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.ChartPairDomain
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.BoundaryValueAngular
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.SelfLoop
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Boundary values on the face

A closed form in polar coordinates whose value on the face, as soon as one of the vectors is
vertical, is a multiple of the angular form is on the face that multiple plus a form on the
horizontal vectors which does not depend on the direction.  That form does not depend on the
chart, and changes sign under the exchange of the points.

## Main results

* `Gauge.AxelrodSinger.face_apply`: the value on the face.
* `Gauge.AxelrodSinger.horizontalPart_eq`: independence of the direction.
* `Gauge.AxelrodSinger.horizontalPart_eq_comp`: independence of the chart.
* `Gauge.AxelrodSinger.horizontalPart_eq_neg`: the exchange of the points.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The points of the face in the domain. -/
theorem mem_chartPairDomain_face {x₀ : M} {U : Set M} {y u : E₃}
    (hy : y ∈ (extChartAt (𝓡 3) x₀).target) (hyU : (extChartAt (𝓡 3) x₀).symm y ∈ U)
    (hu : u ≠ 0) : ((y, 0, u) : PolarSpace) ∈ chartPairDomain x₀ U := by
  refine ⟨hy, ?_, hyU, ?_, hu⟩
  · simpa [Manifold.polarMap] using hy
  · simpa [chartPair, Manifold.polarMap] using hyU

omit [IsManifold (𝓡 3) ∞ M] in
/-- The ray over a point of the face stays in the domain for a short time. -/
theorem tendsto_ray {x₀ : M} {U : Set M} (hU : IsOpen U) {q : PolarSpace}
    (hq : q ∈ chartPairDomain x₀ U) (h0 : q.2.1 = 0) :
    Tendsto (fun r : ℝ => ((q.1, r, q.2.2) : PolarSpace)) (𝓝[>] 0) (𝓝 q) ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ((q.1, r, q.2.2) : PolarSpace) ∈ chartPairDomain x₀ U ∧ 0 < r := by
  have hc : Tendsto (fun r : ℝ => ((q.1, r, q.2.2) : PolarSpace)) (𝓝 0) (𝓝 q) := by
    have h : Continuous fun r : ℝ => ((q.1, r, q.2.2) : PolarSpace) := by fun_prop
    simpa [← h0] using h.tendsto q.2.1
  exact ⟨hc.mono_left nhdsWithin_le_nhds,
    ((hc.eventually ((isOpen_chartPairDomain x₀ hU).mem_nhds hq)).filter_mono
      nhdsWithin_le_nhds).and self_mem_nhdsWithin⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- Two functions continuous at a point of the face that agree at positive depth agree there. -/
theorem eq_of_eq_pos {X : Type*} [TopologicalSpace X] [T2Space X] {x₀ : M} {U : Set M}
    (hU : IsOpen U) {f g : PolarSpace → X} {q : PolarSpace} (hq : q ∈ chartPairDomain x₀ U)
    (h0 : q.2.1 = 0) (hf : ContinuousAt f q) (hg : ContinuousAt g q)
    (h : ∀ x ∈ chartPairDomain x₀ U, 0 < x.2.1 → f x = g x) : f q = g q :=
  tendsto_nhds_unique (hf.tendsto.comp (tendsto_ray hU hq h0).1)
    ((hg.tendsto.comp (tendsto_ray hU hq h0).1).congr'
      ((tendsto_ray hU hq h0).2.mono fun _ hr => (h _ hr.1 hr.2).symm))

/-- The inclusion of the horizontal vectors. -/
private abbrev inlPolar : E₃ →L[ℝ] PolarSpace := ContinuousLinearMap.inl ℝ E₃ (ℝ × E₃)

variable {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  (hτ : IsLocalFrameOn (𝓡 3) E₃ ∞ (fun i p => τ p (EuclideanSpace.single i 1)) univ)

/-- The form `F` plus `c` times the angular form at the point `(y, 0, u)` of the face, on
horizontal vectors. -/
def horizontalPart (x₀ : M) (c : ℝ) (F : PolarSpace → PolarSpace [⋀^Fin 2]→L[ℝ] ℝ)
    (y u : E₃) : E₃ [⋀^Fin 2]→L[ℝ] ℝ :=
  (F (y, 0, u) + c • angularForm (fun q => Manifold.framedDirection x₀ τ (q.1, q.2.2))
    (polarConnection hτ x₀) (y, 0, u)).compContinuousLinearMap inlPolar

private theorem cases_two {V : Type*} (v : Fin 2 → V) : ∃ a b, v = ![a, b] :=
  ⟨v 0, v 1, funext fun i => by fin_cases i <;> rfl⟩

theorem horizontalPart_apply (x₀ : M) (c : ℝ) (F : PolarSpace → PolarSpace [⋀^Fin 2]→L[ℝ] ℝ)
    (y u a b : E₃) :
    horizontalPart hτ x₀ c F y u ![a, b] = F (y, 0, u) ![((a, 0, 0) : PolarSpace), (b, 0, 0)] +
      c * angularForm (fun q => Manifold.framedDirection x₀ τ (q.1, q.2.2))
        (polarConnection hτ x₀) (y, 0, u) ![((a, 0, 0) : PolarSpace), (b, 0, 0)] := by
  have h : (⇑inlPolar ∘ ![a, b]) = ![((a, 0, 0) : PolarSpace), (b, 0, 0)] :=
    funext fun i => by fin_cases i <;> rfl
  rw [horizontalPart, ContinuousAlternatingMap.compContinuousLinearMap_apply, h]
  rfl

variable {x₀ : M} {U : Set M} {c : ℝ} {F : PolarSpace → PolarSpace [⋀^Fin 2]→L[ℝ] ℝ}
  (hface : ∀ q ∈ chartPairDomain x₀ U, q.2.1 = 0 → ∀ a b : PolarSpace,
    a.2.1 = 0 → b.2.1 = 0 → b.1 = 0 →
      F q ![a, b] = -(c * angularForm (fun q => Manifold.framedDirection x₀ τ (q.1, q.2.2))
        (polarConnection hτ x₀) q ![a, b]))

private theorem map_pair_swap {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (η : P [⋀^Fin 2]→L[ℝ] ℝ) (a b : P) : η ![a, b] = -η ![b, a] := by
  have h := η.toAlternatingMap.map_swap ![b, a] (show (0 : Fin 2) ≠ 1 by decide)
  have e : ![b, a] ∘ Equiv.swap (0 : Fin 2) 1 = ![a, b] := funext fun i => by fin_cases i <;> rfl
  rw [e] at h
  exact h

private theorem map_pair_add {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (η : P [⋀^Fin 2]→L[ℝ] ℝ) (a a' b b' : P) :
    η ![a + a', b + b'] = η ![a, b] + η ![a, b'] + η ![a', b] + η ![a', b'] := by
  have h1 : ∀ x y z : P, η ![x + y, z] = η ![x, z] + η ![y, z] := fun x y z => η.vecCons_add _ x y
  rw [h1, map_pair_swap η a (b + b'), map_pair_swap η a' (b + b'), h1, h1, map_pair_swap η a b,
    map_pair_swap η a b', map_pair_swap η a' b, map_pair_swap η a' b']
  ring

include hface in
/-- **The value on the face**: the horizontal part less the multiple of the angular form. -/
theorem face_apply {q : PolarSpace} (hq : q ∈ chartPairDomain x₀ U) (h0 : q.2.1 = 0)
    {a b : PolarSpace} (ha : a.2.1 = 0) (hb : b.2.1 = 0) :
    F q ![a, b] = horizontalPart hτ x₀ c F q.1 q.2.2 ![a.1, b.1] -
      c * angularForm (fun q => Manifold.framedDirection x₀ τ (q.1, q.2.2))
        (polarConnection hτ x₀) q ![a, b] := by
  obtain ⟨y, t, u⟩ := q
  obtain rfl : t = 0 := h0
  obtain ⟨a1, at', aw⟩ := a
  obtain ⟨b1, bt, bw⟩ := b
  obtain rfl : at' = 0 := ha
  obtain rfl : bt = 0 := hb
  rw [horizontalPart_apply]
  have hsplit : ∀ x w : E₃, ((x, 0, w) : PolarSpace) = (x, 0, 0) + (0, 0, w) := fun x w => by
    simp
  rw [hsplit a1 aw, hsplit b1 bw, map_pair_add, map_pair_add]
  have h1 := hface _ hq rfl (a1, 0, 0) (0, 0, bw) rfl rfl rfl
  have h2 := hface _ hq rfl (b1, 0, 0) (0, 0, aw) rfl rfl rfl
  have h3 := hface _ hq rfl (0, 0, aw) (0, 0, bw) rfl rfl rfl
  rw [h1, h3, map_pair_swap (F _) (0, 0, aw) (b1, 0, 0), h2,
    map_pair_swap (angularForm _ _ _) (0, 0, aw) (b1, 0, 0)]
  simp only [Prod.mk_add_mk, add_zero, zero_add]
  ring

variable (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F (chartPairDomain x₀ U))
  (hclosed : ∀ q ∈ chartPairDomain x₀ U, 0 < q.2.1 → _root_.extDeriv F q = 0)

include hface hU hF hclosed in
/-- **The horizontal part does not depend on the direction.** -/
theorem horizontalPart_eq {y u u' : E₃} (hy : y ∈ (extChartAt (𝓡 3) x₀).target)
    (hyU : (extChartAt (𝓡 3) x₀).symm y ∈ U) (hu : u ≠ 0) (hu' : u' ≠ 0) :
    horizontalPart hτ x₀ c F y u = horizontalPart hτ x₀ c F y u' := by
  set ang := angularForm (fun q : PolarSpace => Manifold.framedDirection x₀ τ (q.1, q.2.2))
    (polarConnection hτ x₀) with hang
  set Φ : PolarSpace → PolarSpace [⋀^Fin 2]→L[ℝ] ℝ := F + c • ang with hΦ
  have hopen := isOpen_chartPairDomain x₀ hU
  have hmem : ∀ w : E₃, w ≠ 0 → ((y, 0, w) : PolarSpace) ∈ chartPairDomain x₀ U := fun w hw =>
    mem_chartPairDomain_face hy hyU hw
  have hFat : ∀ q ∈ chartPairDomain x₀ U, ContDiffAt ℝ ∞ F q := fun q hq =>
    hF.contDiffAt (hopen.mem_nhds hq)
  have hangAt : ∀ q ∈ chartPairDomain x₀ U, ContDiffAt ℝ ∞ ang q := fun q hq =>
    contDiffAt_angularForm (contDiffAt_polarDirection hτ x₀ hq.1)
      (contDiffAt_polarConnection hτ x₀ hq.1) (polarDirection_ne_zero x₀ hq.1 hq.2.2.2.2)
  have hΦd : ∀ q ∈ chartPairDomain x₀ U, DifferentiableAt ℝ Φ q := fun q hq =>
    ((hFat q hq).add ((hangAt q hq).const_smul c)).differentiableAt (by simp)
  have hdΦ : ∀ q ∈ chartPairDomain x₀ U, q.2.1 = 0 → _root_.extDeriv Φ q = 0 := by
    intro q hq h0
    have e1 : _root_.extDeriv F q = 0 :=
      eq_of_eq_pos hU (g := fun _ => (0 : PolarSpace [⋀^Fin 3]→L[ℝ] ℝ)) hq h0
        (contDiffAt_extDeriv (hFat q hq)).continuousAt continuousAt_const hclosed
    have e2 : _root_.extDeriv ang q = 0 :=
      extDeriv_angularForm (contDiffAt_polarDirection hτ x₀ hq.1)
        (contDiffAt_polarConnection hτ x₀ hq.1) (polarDirection_ne_zero x₀ hq.1 hq.2.2.2.2)
    rw [hΦ, extDeriv_add ((hFat q hq).differentiableAt (by simp))
      (((hangAt q hq).differentiableAt (by simp)).const_smul c), extDeriv_smul, e1, e2]
    simp
  have hvert : ∀ q ∈ chartPairDomain x₀ U, q.2.1 = 0 → ∀ w b : E₃,
      Φ q ![((0, 0, w) : PolarSpace), (b, 0, 0)] = 0 := by
    intro q hq h0 w b
    rw [map_pair_swap, neg_eq_zero]
    show F q _ + c * ang q _ = 0
    rw [hface q hq h0 _ _ rfl rfl rfl]
    ring
  ext v
  obtain ⟨a, b, rfl⟩ := cases_two v
  set ha : PolarSpace := (a, 0, 0) with hha
  set hb : PolarSpace := (b, 0, 0) with hhb
  set f : E₃ → ℝ := fun w => Φ (y, 0, w) ![ha, hb] with hf
  have hconst : f u = f u' := by
    have hd : ∀ w ∈ ({0}ᶜ : Set E₃), HasFDerivAt f
        ((fderiv ℝ (fun q => Φ q ![ha, hb]) (y, 0, w)).comp
          ((ContinuousLinearMap.inr ℝ E₃ (ℝ × E₃)).comp (ContinuousLinearMap.inr ℝ ℝ E₃))) w := by
      intro w hw
      have hι : HasFDerivAt (fun w : E₃ => ((y, 0, w) : PolarSpace))
          ((ContinuousLinearMap.inr ℝ E₃ (ℝ × E₃)).comp (ContinuousLinearMap.inr ℝ ℝ E₃)) w :=
        ((hasFDerivAt_const y w).prodMk ((hasFDerivAt_const (0 : ℝ) w).prodMk
          (hasFDerivAt_id w))).congr_fderiv (ContinuousLinearMap.ext fun z => by simp)
      exact HasFDerivAt.comp (g := fun q => Φ q ![ha, hb])
        (f := fun w : E₃ => ((y, 0, w) : PolarSpace)) w
        ((ContinuousAlternatingMap.apply ℝ PolarSpace ℝ ![ha, hb]).differentiableAt.comp _
          (hΦd _ (hmem w hw))).hasFDerivAt hι
    have hrank : 1 < Module.rank ℝ E₃ := by
      rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
    refine isOpen_compl_singleton.is_const_of_fderiv_eq_zero
      (isConnected_compl_singleton_of_one_lt_rank hrank 0).isPreconnected
      (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt) (fun w hw => ?_) hu hu'
    show fderiv ℝ f w = 0
    rw [(hd w hw).fderiv]
    refine ContinuousLinearMap.ext fun z => ?_
    show fderiv ℝ (fun q => Φ q ![ha, hb]) (y, 0, w) ((0, 0, z) : PolarSpace) = 0
    set q₀ : PolarSpace := (y, 0, w) with hq₀
    have hq : q₀ ∈ chartPairDomain x₀ U := hmem w hw
    have hzero : ∀ d e : E₃, fderiv ℝ (fun q => Φ q ![((0, 0, z) : PolarSpace), (e, 0, 0)]) q₀
        ((d, 0, 0) : PolarSpace) = 0 := by
      intro d e
      have hg : DifferentiableAt ℝ (fun q => Φ q ![((0, 0, z) : PolarSpace), (e, 0, 0)]) q₀ :=
        (ContinuousAlternatingMap.apply ℝ PolarSpace ℝ
          ![((0, 0, z) : PolarSpace), (e, 0, 0)]).differentiableAt.comp _ (hΦd _ hq)
      have hline : ∀ᶠ s in 𝓝 (0 : ℝ), Φ (q₀ + s • ((d, 0, 0) : PolarSpace))
          ![((0, 0, z) : PolarSpace), (e, 0, 0)] = 0 := by
        have hc : Tendsto (fun s : ℝ => q₀ + s • ((d, 0, 0) : PolarSpace)) (𝓝 0) (𝓝 q₀) := by
          have h : Continuous fun s : ℝ => q₀ + s • ((d, 0, 0) : PolarSpace) := by fun_prop
          simpa using h.tendsto 0
        filter_upwards [hc.eventually (hopen.mem_nhds hq)] with s hs
        exact hvert _ hs (by simp [hq₀]) z e
      exact (hg.hasFDerivAt.hasLineDerivAt _).unique
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hline)
    have h := _root_.extDeriv_apply (hΦd _ hq) ![((0, 0, z) : PolarSpace), ha, hb]
    rw [hdΦ _ hq rfl] at h
    have r0 : (0 : Fin 3).removeNth ![((0, 0, z) : PolarSpace), ha, hb] = ![ha, hb] :=
      funext fun i => by fin_cases i <;> rfl
    have r1 : (1 : Fin 3).removeNth ![((0, 0, z) : PolarSpace), ha, hb] =
        ![((0, 0, z) : PolarSpace), hb] := funext fun i => by fin_cases i <;> rfl
    have r2 : (2 : Fin 3).removeNth ![((0, 0, z) : PolarSpace), ha, hb] =
        ![((0, 0, z) : PolarSpace), ha] := funext fun i => by fin_cases i <;> rfl
    rw [Fin.sum_univ_three, r0, r1, r2] at h
    simp at h
    linarith [h, hzero a b, hzero b a]
  have hv : ∀ w, horizontalPart hτ x₀ c F y w ![a, b] = f w := fun w =>
    horizontalPart_apply hτ x₀ c F y w a b
  rw [hv, hv, hconst]

/-- The coordinates at `x` of a point in terms of those at `x₀`. -/
private def coordChange (x₀ x : M) : E₃ → E₃ :=
  extChartAt (𝓡 3) x ∘ (extChartAt (𝓡 3) x₀).symm

omit [IsManifold (𝓡 3) ∞ M] in
private theorem isOpen_coordChange_domain (x₀ x : M) :
    IsOpen ((extChartAt (𝓡 3) x₀).target ∩
      (extChartAt (𝓡 3) x₀).symm ⁻¹' (extChartAt (𝓡 3) x).source) :=
  (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀)
    (isOpen_extChartAt_source x)

private theorem contDiffOn_coordChange (x₀ x : M) :
    ContDiffOn ℝ ∞ (coordChange x₀ x) ((extChartAt (𝓡 3) x₀).target ∩
      (extChartAt (𝓡 3) x₀).symm ⁻¹' (extChartAt (𝓡 3) x).source) :=
  contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (x := x)).comp
    ((contMDiffOn_extChartAt_symm x₀).mono inter_subset_left)
    fun z hz => by simpa [extChartAt_source] using hz.2)

omit [IsManifold (𝓡 3) ∞ M] in
private theorem symm_coordChange {x₀ x : M} {z : E₃}
    (hz : (extChartAt (𝓡 3) x₀).symm z ∈ (extChartAt (𝓡 3) x).source) :
    (extChartAt (𝓡 3) x).symm (coordChange x₀ x z) = (extChartAt (𝓡 3) x₀).symm z :=
  (extChartAt (𝓡 3) x).left_inv hz

private theorem fderiv_coordChange {x₀ : M} (x : M) {z : E₃}
    (hz : z ∈ (extChartAt (𝓡 3) x₀).target) :
    fderiv ℝ (coordChange x₀ x) z =
      tangentCoordChange (𝓡 3) x₀ x ((extChartAt (𝓡 3) x₀).symm z) := by
  rw [tangentCoordChange_def, (extChartAt (𝓡 3) x₀).right_inv hz,
    ModelWithCorners.range_eq_univ, fderivWithin_univ]
  rfl

private theorem tangentCoordChange_coordChange {x₀ x : M} {p : M} {v : E₃}
    (hp : p ∈ (extChartAt (𝓡 3) x₀).source) (hp' : p ∈ (extChartAt (𝓡 3) x).source) :
    tangentCoordChange (𝓡 3) x p p (tangentCoordChange (𝓡 3) x₀ x p v) =
      tangentCoordChange (𝓡 3) x₀ p p v :=
  tangentCoordChange_comp ⟨⟨hp, hp'⟩, mem_extChartAt_source p⟩

/-- The change of chart on the face. -/
private def faceChange (x₀ x : M) (q : PolarSpace) : PolarSpace :=
  (coordChange x₀ x q.1, q.2.1, fderiv ℝ (coordChange x₀ x) q.1 q.2.2)

omit [IsManifold (𝓡 3) ∞ M] in
private theorem hasFDerivAt_faceChange {x₀ x : M} {q : PolarSpace}
    (h : ContDiffAt ℝ ∞ (coordChange x₀ x) q.1) (a : PolarSpace) :
    DifferentiableAt ℝ (faceChange x₀ x) q ∧ fderiv ℝ (faceChange x₀ x) q a =
      (fderiv ℝ (coordChange x₀ x) q.1 a.1, a.2.1,
        fderiv ℝ (coordChange x₀ x) q.1 a.2.2 +
          fderiv ℝ (fderiv ℝ (coordChange x₀ x)) q.1 a.1 q.2.2) := by
  have h1 : HasFDerivAt (coordChange x₀ x) (fderiv ℝ (coordChange x₀ x) q.1) q.1 :=
    (h.differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ (coordChange x₀ x))
      (fderiv ℝ (fderiv ℝ (coordChange x₀ x)) q.1) q.1 :=
    ((h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have ht : HasFDerivAt (fun q : PolarSpace => q.2.1) ((ContinuousLinearMap.fst ℝ ℝ E₃).comp
      (ContinuousLinearMap.snd ℝ E₃ (ℝ × E₃))) q :=
    HasFDerivAt.comp (g := Prod.fst) q hasFDerivAt_fst hasFDerivAt_snd
  have hu : HasFDerivAt (fun q : PolarSpace => q.2.2) ((ContinuousLinearMap.snd ℝ ℝ E₃).comp
      (ContinuousLinearMap.snd ℝ E₃ (ℝ × E₃))) q :=
    HasFDerivAt.comp (g := Prod.snd) q hasFDerivAt_snd hasFDerivAt_snd
  have hψ := (h1.comp q hasFDerivAt_fst).prodMk
    (ht.prodMk ((h2.comp q hasFDerivAt_fst).clm_apply hu))
  have hψ' : HasFDerivAt (faceChange x₀ x) _ q := hψ
  exact ⟨hψ'.differentiableAt, by rw [hψ'.fderiv]; rfl⟩

private theorem fderiv_coordChange_ne_zero {x₀ x : M} {z v : E₃}
    (hz : z ∈ (extChartAt (𝓡 3) x₀).target)
    (hz' : (extChartAt (𝓡 3) x₀).symm z ∈ (extChartAt (𝓡 3) x).source) (hv : v ≠ 0) :
    fderiv ℝ (coordChange x₀ x) z v ≠ 0 := by
  have hp₀ := (extChartAt (𝓡 3) x₀).map_target hz
  intro h
  rw [fderiv_coordChange x hz] at h
  have h2 := tangentCoordChange_comp (I := 𝓡 3) (v := v) ⟨⟨hp₀, hz'⟩, hp₀⟩
  rw [h, map_zero, tangentCoordChange_self hp₀] at h2
  exact hv h2.symm

include hτ in
/-- The angular form is natural under the change of chart on the face. -/
private theorem angularForm_faceChange {x₀ x : M} {q₀ : PolarSpace}
    (hy : q₀.1 ∈ (extChartAt (𝓡 3) x₀).target)
    (hys : (extChartAt (𝓡 3) x₀).symm q₀.1 ∈ (extChartAt (𝓡 3) x).source) (hu : q₀.2.2 ≠ 0) :
    angularForm (fun q => Manifold.framedDirection x₀ τ (q.1, q.2.2)) (polarConnection hτ x₀) q₀ =
      (angularForm (fun q => Manifold.framedDirection x τ (q.1, q.2.2)) (polarConnection hτ x)
        (faceChange x₀ x q₀)).compContinuousLinearMap (fderiv ℝ (faceChange x₀ x) q₀) := by
  set D := (extChartAt (𝓡 3) x₀).target ∩
    (extChartAt (𝓡 3) x₀).symm ⁻¹' (extChartAt (𝓡 3) x).source
  have hD : IsOpen D := isOpen_coordChange_domain x₀ x
  have hφ : ∀ z ∈ D, ContDiffAt ℝ ∞ (coordChange x₀ x) z := fun z hz =>
    (contDiffOn_coordChange x₀ x).contDiffAt (hD.mem_nhds hz)
  have hψs : ContDiffAt ℝ ∞ (faceChange x₀ x) q₀ := by
    refine (ContDiffAt.comp (f := fun q : PolarSpace => q.1) q₀ (hφ _ ⟨hy, hys⟩)
      contDiffAt_fst).prodMk ((contDiff_fst.comp contDiff_snd).contDiffAt.prodMk ?_)
    exact (ContDiffAt.comp (f := fun q : PolarSpace => q.1) q₀
      ((hφ _ ⟨hy, hys⟩).fderiv_right (m := ∞) (by simp)) contDiffAt_fst).clm_apply
        (contDiff_snd.comp contDiff_snd).contDiffAt
  have hy' : (faceChange x₀ x q₀).1 ∈ (extChartAt (𝓡 3) x).target :=
    (extChartAt (𝓡 3) x).map_source hys
  have hev : ∀ᶠ q in 𝓝 q₀, q.1 ∈ D :=
    continuous_fst.continuousAt.preimage_mem_nhds (hD.mem_nhds ⟨hy, hys⟩)
  rw [← angularForm_comp hψs (contDiffAt_polarDirection hτ x hy')
    (contDiffAt_polarConnection hτ x hy')
    (polarDirection_ne_zero x hy' (fderiv_coordChange_ne_zero hy hys hu))]
  refine angularForm_congr ?_ ?_
  · filter_upwards [hev] with q hq
    show Manifold.framedDirection x₀ τ (q.1, q.2.2) = Manifold.framedDirection x τ
      (coordChange x₀ x q.1, fderiv ℝ (coordChange x₀ x) q.1 q.2.2)
    refine Eq.trans ?_ (congrArg (fun m : M => ((τ m).symm
      (tangentCoordChange (𝓡 3) x m m (fderiv ℝ (coordChange x₀ x) q.1 q.2.2)) : E₃))
      (symm_coordChange hq.2)).symm
    simp only [fderiv_coordChange x hq.1]
    rw [tangentCoordChange_coordChange ((extChartAt (𝓡 3) x₀).map_target hq.1) hq.2]
    rfl
  · filter_upwards [hev] with q hq
    refine ContinuousLinearMap.ext fun v => ?_
    show _ = frameConnectionVector hτ ((extChartAt (𝓡 3) x).symm (coordChange x₀ x q.1))
      (tangentCoordChange (𝓡 3) x ((extChartAt (𝓡 3) x).symm (coordChange x₀ x q.1))
        ((extChartAt (𝓡 3) x).symm (coordChange x₀ x q.1)) (fderiv ℝ (faceChange x₀ x) q v).1)
    refine Eq.trans ?_ (congrArg (fun m : M => frameConnectionVector hτ m
      (tangentCoordChange (𝓡 3) x m m (fderiv ℝ (faceChange x₀ x) q v).1))
      (symm_coordChange hq.2)).symm
    rw [(hasFDerivAt_faceChange (hφ q.1 hq) v).2]
    simp only [fderiv_coordChange x hq.1]
    rw [tangentCoordChange_coordChange ((extChartAt (𝓡 3) x₀).map_target hq.1) hq.2]
    rfl

/-- The vector of the chart at `x` with the same image as the horizontal vector `v` at depth
`r`. -/
private def rayVector (x₀ x : M) (y u v : E₃) (r : ℝ) : PolarSpace :=
  (fderiv ℝ (coordChange x₀ x) y v, 0, r⁻¹ • (fderiv ℝ (coordChange x₀ x) (y + r • u) v -
    fderiv ℝ (coordChange x₀ x) y v))

/-- The point of the chart at `x` with the same image as `(y, r, u)`. -/
private def rayPoint (x₀ x : M) (y u : E₃) (r : ℝ) : PolarSpace :=
  (coordChange x₀ x y, r, r⁻¹ • (coordChange x₀ x (y + r • u) - coordChange x₀ x y))

omit [IsManifold (𝓡 3) ∞ M] in
private theorem tendsto_rayPoint {x₀ x : M} {y u : E₃}
    (h : ContDiffAt ℝ ∞ (coordChange x₀ x) y) :
    Tendsto (rayPoint x₀ x y u) (𝓝[>] 0) (𝓝 (faceChange x₀ x (y, 0, u))) ∧
      ∀ v, Tendsto (rayVector x₀ x y u v) (𝓝[>] 0)
        (𝓝 (fderiv ℝ (faceChange x₀ x) (y, 0, u) (v, 0, 0))) := by
  have hslope : ∀ {g : E₃ → E₃} {L : E₃ →L[ℝ] E₃}, HasFDerivAt g L y →
      Tendsto (fun r : ℝ => r⁻¹ • (g (y + r • u) - g y)) (𝓝[>] 0) (𝓝 (L u)) := by
    intro g L hg
    simpa using HasDerivAt.tendsto_slope_zero_right (hg.hasLineDerivAt u)
  refine ⟨?_, fun v => ?_⟩
  · have hA := hslope (g := coordChange x₀ x) (h.differentiableAt (by simp)).hasFDerivAt
    unfold rayPoint faceChange
    exact (tendsto_const_nhds (x := coordChange x₀ x y)).prodMk_nhds
      (((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).prodMk_nhds hA)
  rw [(hasFDerivAt_faceChange (q := (y, 0, u)) h _).2]
  simp only [map_zero, zero_add]
  rw [(h.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)) v u]
  have hd : HasFDerivAt (fun z => fderiv ℝ (coordChange x₀ x) z v)
      ((ContinuousLinearMap.apply ℝ E₃ v).comp (fderiv ℝ (fderiv ℝ (coordChange x₀ x)) y)) y :=
    (ContinuousLinearMap.apply ℝ E₃ v).hasFDerivAt.comp y
      ((h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hA := hslope hd
  unfold rayVector
  exact (tendsto_const_nhds (x := fderiv ℝ (coordChange x₀ x) y v)).prodMk_nhds
    ((tendsto_const_nhds (x := (0 : ℝ))).prodMk_nhds hA)

/-- At small positive depth the vectors of the two charts have the same image. -/
private theorem eventually_chartPair_eq {x₀ x : M} {U W : Set M} (hU : IsOpen U) (hW : IsOpen W)
    {y u : E₃} (hy : y ∈ (extChartAt (𝓡 3) x₀).target)
    (hyU : (extChartAt (𝓡 3) x₀).symm y ∈ U) (hyW : (extChartAt (𝓡 3) x₀).symm y ∈ W)
    (hys : (extChartAt (𝓡 3) x₀).symm y ∈ (extChartAt (𝓡 3) x).source) (hu : u ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ ((y, r, u) : PolarSpace) ∈ chartPairDomain x₀ U ∧
      rayPoint x₀ x y u r ∈ chartPairDomain x W ∧
      chartPair x (rayPoint x₀ x y u r) = chartPair x₀ (y, r, u) ∧
      (chartPair x₀ (y, r, u)).1 ≠ (chartPair x₀ (y, r, u)).2 ∧
      ∀ v : E₃, (mfderiv 𝓘(ℝ, PolarSpace) ((𝓡 3).prod (𝓡 3)) (chartPair x) (rayPoint x₀ x y u r)
          (rayVector x₀ x y u v r) : E₃ × E₃) =
        mfderiv 𝓘(ℝ, PolarSpace) ((𝓡 3).prod (𝓡 3)) (chartPair x₀) (y, r, u)
          ((v, 0, 0) : PolarSpace) := by
  have hyD : y ∈ (extChartAt (𝓡 3) x₀).target ∩
      (extChartAt (𝓡 3) x₀).symm ⁻¹' (extChartAt (𝓡 3) x).source := ⟨hy, hys⟩
  have hline : Tendsto (fun r : ℝ => y + r • u) (𝓝[>] 0) (𝓝 y) := by
    have h : Continuous fun r : ℝ => y + r • u := by fun_prop
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hsymmc : ContinuousAt (extChartAt (𝓡 3) x₀).symm y :=
    (continuousOn_extChartAt_symm x₀).continuousAt ((isOpen_extChartAt_target x₀).mem_nhds hy)
  filter_upwards [(tendsto_ray hU (mem_chartPairDomain_face hy hyU hu) rfl).2,
    hline.eventually ((isOpen_coordChange_domain x₀ x).mem_nhds hyD),
    (hsymmc.tendsto.comp hline).eventually (hW.mem_nhds hyW)] with r hr hrD hrW
  obtain ⟨hq, hr0⟩ : ((y, r, u) : PolarSpace) ∈ chartPairDomain x₀ U ∧ 0 < r := hr
  set φ := coordChange x₀ x with hφ
  set p := (extChartAt (𝓡 3) x₀).symm y with hp
  set z := y + r • u with hz
  set m := (extChartAt (𝓡 3) x₀).symm z with hm
  have hΨ2 : (Manifold.polarMap (rayPoint x₀ x y u r)).2 = φ z := by
    show φ y + r • r⁻¹ • (φ z - φ y) = φ z
    rw [smul_inv_smul₀ hr0.ne', add_sub_cancel]
  have hcp : chartPair x (rayPoint x₀ x y u r) = chartPair x₀ (y, r, u) :=
    Prod.ext (symm_coordChange hys)
      ((congrArg (extChartAt (𝓡 3) x).symm hΨ2).trans (symm_coordChange hrD.2))
  have hne : (chartPair x₀ (y, r, u)).1 ≠ (chartPair x₀ (y, r, u)).2 := fun h => by
    have h' : z = y := ((extChartAt (𝓡 3) x₀).symm.injOn hrD.1 hy h.symm)
    exact hu (by simpa [hz, hr0.ne'] using h')
  refine ⟨hr0, hq, ⟨(extChartAt (𝓡 3) x).map_source hys, ?_, by rw [hcp]; exact hyW,
    by rw [hcp]; exact hrW, ?_⟩, hcp, hne, fun v => ?_⟩
  · rw [hΨ2]; exact (extChartAt (𝓡 3) x).map_source hrD.2
  · show r⁻¹ • (φ z - φ y) ≠ 0
    refine smul_ne_zero (inv_ne_zero hr0.ne') (sub_ne_zero.2 fun h => hne ?_)
    exact ((symm_coordChange hys).symm.trans
      ((congrArg (extChartAt (𝓡 3) x).symm h.symm).trans (symm_coordChange hrD.2)))
  · refine (mfderiv_chartPair x ((extChartAt (𝓡 3) x).map_source hys)
      (hΨ2 ▸ (extChartAt (𝓡 3) x).map_source hrD.2) _).trans
      (Eq.trans ?_ (mfderiv_chartPair x₀ hq.1 hq.2.1 _).symm)
    rw [hcp]
    refine Prod.ext ?_ ?_
    · show tangentCoordChange (𝓡 3) x p p (fderiv ℝ φ y v) = tangentCoordChange (𝓡 3) x₀ p p v
      rw [hφ, fderiv_coordChange x hy,
        tangentCoordChange_coordChange ((extChartAt (𝓡 3) x₀).map_target hy) hys]
    · show tangentCoordChange (𝓡 3) x m m (fderiv ℝ φ y v +
            (r • r⁻¹ • (fderiv ℝ φ z v - fderiv ℝ φ y v) +
              (0 : ℝ) • (r⁻¹ • (φ z - φ y)))) =
        tangentCoordChange (𝓡 3) x₀ m m (v + (r • (0 : E₃) + (0 : ℝ) • u))
      rw [zero_smul, zero_smul, smul_zero, smul_inv_smul₀ hr0.ne', add_zero, add_zero, add_zero,
        add_sub_cancel, hφ, fderiv_coordChange x hrD.1,
        tangentCoordChange_coordChange ((extChartAt (𝓡 3) x₀).map_target hrD.1) hrD.2]

/-- The values at depth zero of forms that agree at positive depth through the change of
chart. -/
private theorem apply_faceChange {x₀ x : M} {U W : Set M} (hU : IsOpen U) (hW : IsOpen W)
    {F F' : PolarSpace → PolarSpace [⋀^Fin 2]→L[ℝ] ℝ}
    {η η' : (z : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) z [⋀^Fin 2]→L[ℝ] ℝ}
    (hF : ContinuousOn F (chartPairDomain x₀ U))
    (hFη : ∀ q ∈ chartPairDomain x₀ U, 0 < q.2.1 →
      F q = Manifold.pullback 𝓘(ℝ, PolarSpace) ((𝓡 3).prod (𝓡 3)) (chartPair x₀) η q)
    (hF' : ContinuousOn F' (chartPairDomain x W))
    (hFη' : ∀ q ∈ chartPairDomain x W, 0 < q.2.1 →
      F' q = Manifold.pullback 𝓘(ℝ, PolarSpace) ((𝓡 3).prod (𝓡 3)) (chartPair x) η' q)
    {y u : E₃} (hy : y ∈ (extChartAt (𝓡 3) x₀).target)
    (hyU : (extChartAt (𝓡 3) x₀).symm y ∈ U) (hyW : (extChartAt (𝓡 3) x₀).symm y ∈ W)
    (hys : (extChartAt (𝓡 3) x₀).symm y ∈ (extChartAt (𝓡 3) x).source)
    (hη : ∀ᶠ z in 𝓝 ((extChartAt (𝓡 3) x₀).symm y, (extChartAt (𝓡 3) x₀).symm y),
      z.1 ≠ z.2 → η z = η' z)
    (hu : u ≠ 0) (a b : E₃) :
    F (y, 0, u) ![((a, 0, 0) : PolarSpace), (b, 0, 0)] =
      F' (faceChange x₀ x (y, 0, u)) ![fderiv ℝ (faceChange x₀ x) (y, 0, u) (a, 0, 0),
        fderiv ℝ (faceChange x₀ x) (y, 0, u) (b, 0, 0)] := by
  have hq₀U : ((y, 0, u) : PolarSpace) ∈ chartPairDomain x₀ U := mem_chartPairDomain_face hy hyU hu
  have hψW : faceChange x₀ x (y, 0, u) ∈ chartPairDomain x W :=
    mem_chartPairDomain_face ((extChartAt (𝓡 3) x).map_source hys)
      (by rw [symm_coordChange hys]; exact hyW) (fderiv_coordChange_ne_zero hy hys hu)
  obtain ⟨hP, hV⟩ := tendsto_rayPoint (u := u) ((contDiffOn_coordChange x₀ x).contDiffAt
    ((isOpen_coordChange_domain x₀ x).mem_nhds ⟨hy, hys⟩))
  have hpair : Tendsto (fun r : ℝ => chartPair x₀ (y, r, u)) (𝓝[>] 0)
      (𝓝 ((extChartAt (𝓡 3) x₀).symm y, (extChartAt (𝓡 3) x₀).symm y)) := by
    have h : Continuous fun r : ℝ => y + r • u := by fun_prop
    have hl : Tendsto (fun r : ℝ => y + r • u) (𝓝[>] 0) (𝓝 y) := by
      simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    exact tendsto_const_nhds.prodMk_nhds (((continuousOn_extChartAt_symm x₀).continuousAt
      ((isOpen_extChartAt_target x₀).mem_nhds hy)).tendsto.comp hl)
  have hlim : Tendsto (fun r => F' (rayPoint x₀ x y u r)
      ![rayVector x₀ x y u a r, rayVector x₀ x y u b r]) (𝓝[>] 0)
      (𝓝 (F' (faceChange x₀ x (y, 0, u)) ![fderiv ℝ (faceChange x₀ x) (y, 0, u) (a, 0, 0),
        fderiv ℝ (faceChange x₀ x) (y, 0, u) (b, 0, 0)])) := by
    refine (continuous_eval.tendsto (_, _)).comp
      (((hF'.continuousAt ((isOpen_chartPairDomain x hW).mem_nhds hψW)).tendsto.comp
        hP).prodMk_nhds (tendsto_pi_nhds.2 fun i => ?_))
    fin_cases i
    · exact hV a
    · exact hV b
  refine tendsto_nhds_unique
    ((((ContinuousAlternatingMap.apply ℝ PolarSpace ℝ _).continuous.tendsto _).comp
      (hF.continuousAt ((isOpen_chartPairDomain x₀ hU).mem_nhds hq₀U)).tendsto).comp
        (tendsto_ray hU hq₀U rfl).1) (hlim.congr' ?_)
  filter_upwards [eventually_chartPair_eq hU hW hy hyU hyW hys hu, hpair.eventually hη] with r hr hrη
  obtain ⟨hr0, hq, hΨW, hcp, hne, hm⟩ := hr
  show F' (rayPoint x₀ x y u r) _ = F (y, r, u) _
  rw [hFη _ hq hr0, hFη' _ hΨW hr0]
  show η' (chartPair x (rayPoint x₀ x y u r)) _ = η (chartPair x₀ (y, r, u)) _
  rw [hcp, hrη hne]
  congr 1
  funext i
  fin_cases i
  · exact hm a
  · exact hm b

include hτ in
/-- **The horizontal part does not depend on the chart**: for forms that agree near a point of
the diagonal it changes by the differential of the change of chart. -/
theorem horizontalPart_eq_comp {x : M} {W : Set M} (hW : IsOpen W)
    {F' : PolarSpace → PolarSpace [⋀^Fin 2]→L[ℝ] ℝ}
    {η η' : (z : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) z [⋀^Fin 2]→L[ℝ] ℝ}
    (hU : IsOpen U) (hF : ContinuousOn F (chartPairDomain x₀ U))
    (hFη : ∀ q ∈ chartPairDomain x₀ U, 0 < q.2.1 →
      F q = Manifold.pullback 𝓘(ℝ, PolarSpace) ((𝓡 3).prod (𝓡 3)) (chartPair x₀) η q)
    (hF' : ContDiffOn ℝ ∞ F' (chartPairDomain x W))
    (hFη' : ∀ q ∈ chartPairDomain x W, 0 < q.2.1 →
      F' q = Manifold.pullback 𝓘(ℝ, PolarSpace) ((𝓡 3).prod (𝓡 3)) (chartPair x) η' q)
    (hclosed' : ∀ q ∈ chartPairDomain x W, 0 < q.2.1 → _root_.extDeriv F' q = 0)
    (hface' : ∀ q ∈ chartPairDomain x W, q.2.1 = 0 → ∀ a b : PolarSpace,
      a.2.1 = 0 → b.2.1 = 0 → b.1 = 0 →
        F' q ![a, b] = -(c * angularForm (fun q => Manifold.framedDirection x τ (q.1, q.2.2))
          (polarConnection hτ x) q ![a, b]))
    {y u u' : E₃} (hy : y ∈ (extChartAt (𝓡 3) x₀).target)
    (hyU : (extChartAt (𝓡 3) x₀).symm y ∈ U) (hyW : (extChartAt (𝓡 3) x₀).symm y ∈ W)
    (hys : (extChartAt (𝓡 3) x₀).symm y ∈ (extChartAt (𝓡 3) x).source)
    (hη : ∀ᶠ z in 𝓝 ((extChartAt (𝓡 3) x₀).symm y, (extChartAt (𝓡 3) x₀).symm y),
      z.1 ≠ z.2 → η z = η' z)
    (hu : u ≠ 0) (hu' : u' ≠ 0) (a b : E₃) :
    horizontalPart hτ x₀ c F y u ![a, b] =
      horizontalPart hτ x c F' (extChartAt (𝓡 3) x ((extChartAt (𝓡 3) x₀).symm y)) u'
        ![tangentCoordChange (𝓡 3) x₀ x ((extChartAt (𝓡 3) x₀).symm y) a,
          tangentCoordChange (𝓡 3) x₀ x ((extChartAt (𝓡 3) x₀).symm y) b] := by
  have hy' : coordChange x₀ x y ∈ (extChartAt (𝓡 3) x).target :=
    (extChartAt (𝓡 3) x).map_source hys
  have hyW' : (extChartAt (𝓡 3) x).symm (coordChange x₀ x y) ∈ W := by
    rw [symm_coordChange hys]; exact hyW
  have hu₁ := fderiv_coordChange_ne_zero hy hys hu
  have hφ : ContDiffAt ℝ ∞ (coordChange x₀ x) y := (contDiffOn_coordChange x₀ x).contDiffAt
    ((isOpen_coordChange_domain x₀ x).mem_nhds ⟨hy, hys⟩)
  have h1 : ∀ v : E₃, (fderiv ℝ (faceChange x₀ x) (y, 0, u) ((v, 0, 0) : PolarSpace)).1 =
      tangentCoordChange (𝓡 3) x₀ x ((extChartAt (𝓡 3) x₀).symm y) v := fun v => by
    rw [(hasFDerivAt_faceChange (q := (y, 0, u)) hφ _).2, fderiv_coordChange x hy]
  have h2 : ∀ v : E₃, (fderiv ℝ (faceChange x₀ x) (y, 0, u) ((v, 0, 0) : PolarSpace)).2.1 = 0 :=
    fun v => by rw [(hasFDerivAt_faceChange (q := (y, 0, u)) hφ _).2]
  have e : (⇑(fderiv ℝ (faceChange x₀ x) (y, 0, u)) ∘
      ![((a, 0, 0) : PolarSpace), (b, 0, 0)]) =
      ![fderiv ℝ (faceChange x₀ x) (y, 0, u) (a, 0, 0),
        fderiv ℝ (faceChange x₀ x) (y, 0, u) (b, 0, 0)] :=
    funext fun i => by fin_cases i <;> rfl
  have key := face_apply hτ hface' (q := faceChange x₀ x (y, 0, u))
    (mem_chartPairDomain_face hy' hyW' hu₁) rfl (h2 a) (h2 b)
  rw [h1, h1] at key
  rw [horizontalPart_apply, apply_faceChange hU hW hF hFη hF'.continuousOn hFη' hy hyU hyW hys hη
      hu a b, angularForm_faceChange hτ (q₀ := (y, 0, u)) hy hys hu,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, e, key]
  show horizontalPart hτ x c F' (coordChange x₀ x y) (fderiv ℝ (coordChange x₀ x) y u) _ - _ + _ =
    horizontalPart hτ x c F' (coordChange x₀ x y) u' _
  rw [horizontalPart_eq hτ hface' hW hF' hclosed' hy' hyW' hu₁ hu']
  exact sub_add_cancel _ _

include hτ hface hU hF hclosed in
/-- **The exchange of the points reverses the horizontal part.** -/
theorem horizontalPart_eq_neg {F' : PolarSpace → PolarSpace [⋀^Fin 2]→L[ℝ] ℝ}
    {η η' : (z : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) z [⋀^Fin 2]→L[ℝ] ℝ}
    (hF' : ContinuousOn F' (chartPairDomain x₀ U))
    (hFη : ∀ q ∈ chartPairDomain x₀ U, 0 < q.2.1 →
      F q = Manifold.pullback 𝓘(ℝ, PolarSpace) ((𝓡 3).prod (𝓡 3)) (chartPair x₀) η q)
    (hFη' : ∀ q ∈ chartPairDomain x₀ U, 0 < q.2.1 →
      F' q = Manifold.pullback 𝓘(ℝ, PolarSpace) ((𝓡 3).prod (𝓡 3)) (chartPair x₀) η' q)
    {y u : E₃} (hy : y ∈ (extChartAt (𝓡 3) x₀).target)
    (hyU : (extChartAt (𝓡 3) x₀).symm y ∈ U)
    (hη : ∀ z : M × M, z.1 ∈ U → z.2 ∈ U → z.1 ≠ z.2 → ∀ v : Fin 2 → E₃ × E₃,
      η' (z.2, z.1) (fun i => (v i).swap) = -η z v)
    (hu : u ≠ 0) (a b : E₃) :
    horizontalPart hτ x₀ c F' y u ![a, b] = -horizontalPart hτ x₀ c F y u ![a, b] := by
  have hnu : -u ≠ 0 := neg_ne_zero.2 hu
  rw [horizontalPart_eq hτ hface hU hF hclosed hy hyU hu hnu, horizontalPart_apply,
    horizontalPart_apply]
  set q₁ : PolarSpace := (y, 0, -u) with hq₁
  set q₀ : PolarSpace := (y, 0, u) with hq₀
  have hq₁U : q₁ ∈ chartPairDomain x₀ U := mem_chartPairDomain_face hy hyU hnu
  have hq₀U : q₀ ∈ chartPairDomain x₀ U := mem_chartPairDomain_face hy hyU hu
  have hσ : Tendsto (fun r : ℝ => ((y + r • -u, r, u) : PolarSpace)) (𝓝[>] 0) (𝓝 q₀) := by
    have h : Continuous fun r : ℝ => ((y + r • -u, r, u) : PolarSpace) := by fun_prop
    simpa [hq₀] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hswap : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      F' (y + r • -u, r, u) ![((a, 0, 0) : PolarSpace), (b, 0, 0)] =
        -F (y, r, -u) ![((a, 0, 0) : PolarSpace), (b, 0, 0)] := by
    filter_upwards [(tendsto_ray hU hq₁U rfl).2] with r hr
    obtain ⟨hq, hr0⟩ : ((y, r, -u) : PolarSpace) ∈ chartPairDomain x₀ U ∧ 0 < r := hr
    have h2 : y + r • -u + r • u = y := by rw [smul_neg, neg_add_cancel_right]
    have hq' : ((y + r • -u, r, u) : PolarSpace) ∈ chartPairDomain x₀ U := by
      refine ⟨hq.2.1, ?_, hq.2.2.2.1, ?_, hu⟩
      · show y + r • -u + r • u ∈ _
        rw [h2]; exact hy
      · show (extChartAt (𝓡 3) x₀).symm (y + r • -u + r • u) ∈ U
        rw [h2]; exact hyU
    have hcp : chartPair x₀ (y + r • -u, r, u) =
        ((chartPair x₀ (y, r, -u)).2, (chartPair x₀ (y, r, -u)).1) :=
      Prod.ext rfl (congrArg (extChartAt (𝓡 3) x₀).symm h2)
    have hne : (chartPair x₀ (y, r, -u)).1 ≠ (chartPair x₀ (y, r, -u)).2 := fun h => by
      have h' : y + r • -u = y := (extChartAt (𝓡 3) x₀).symm.injOn hq.2.1 hq.1 h.symm
      exact hu (by simpa [hr0.ne'] using h')
    have hm : ∀ v : E₃, (mfderiv 𝓘(ℝ, PolarSpace) ((𝓡 3).prod (𝓡 3)) (chartPair x₀)
        (y + r • -u, r, u) ((v, 0, 0) : PolarSpace) : E₃ × E₃) =
        Prod.swap (mfderiv 𝓘(ℝ, PolarSpace) ((𝓡 3).prod (𝓡 3)) (chartPair x₀) (y, r, -u)
          ((v, 0, 0) : PolarSpace) : E₃ × E₃) := by
      intro v
      refine (mfderiv_chartPair x₀ hq'.1 hq'.2.1 _).trans
        (Eq.trans ?_ (congrArg Prod.swap (mfderiv_chartPair x₀ hq.1 hq.2.1 _)).symm)
      rw [hcp]
      simp only [smul_zero, zero_smul, add_zero, Prod.swap_prod_mk]
      rfl
    rw [hFη _ hq hr0, hFη' _ hq' hr0]
    show η' (chartPair x₀ _) _ = -η (chartPair x₀ (y, r, -u)) _
    rw [hcp]
    refine Eq.trans (congrArg (η' _) (funext fun i => ?_)) (hη _ hq.2.2.1 hq.2.2.2.1 hne _)
    fin_cases i
    · exact hm a
    · exact hm b
  have hfun : ∀ {F : PolarSpace → PolarSpace [⋀^Fin 2]→L[ℝ] ℝ},
      ContinuousOn F (chartPairDomain x₀ U) → ∀ {q : PolarSpace}, q ∈ chartPairDomain x₀ U →
        ContinuousAt (fun q => F q ![((a, 0, 0) : PolarSpace), (b, 0, 0)]) q :=
    fun hG _ hq => ((ContinuousAlternatingMap.apply ℝ PolarSpace ℝ _).continuous.comp_continuousOn
      hG).continuousAt ((isOpen_chartPairDomain x₀ hU).mem_nhds hq)
  have heq : F' q₀ ![((a, 0, 0) : PolarSpace), (b, 0, 0)] =
      -F q₁ ![((a, 0, 0) : PolarSpace), (b, 0, 0)] :=
    tendsto_nhds_unique ((hfun hF' hq₀U).tendsto.comp hσ)
      ((((hfun hF.continuousOn hq₁U).tendsto.comp (tendsto_ray hU hq₁U rfl).1).neg).congr'
        (hswap.mono fun r h => h.symm))
  have hang := angularForm_polar_reflect hτ x₀ (q := q₀) hy hu
    ((a, 0, 0) : PolarSpace) (b, 0, 0)
  simp only [hq₀, neg_zero] at hang
  rw [heq, hang]
  ring

end Gauge.AxelrodSinger

end
