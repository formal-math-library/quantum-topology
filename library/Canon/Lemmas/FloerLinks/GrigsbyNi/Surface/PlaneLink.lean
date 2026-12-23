/-
Lemmas only: the zeros of the map of a square complex to the plane are a link in its class.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Surface.CircleMap
import Canon.Lemmas.FloerLinks.GrigsbyNi.Surface.RimClass
import Canon.Lemmas.FloerLinks.GrigsbyNi.Surface.RimCurve

/-!
# The link of a square complex

The map of a square complex to the plane vanishes on the rounded rim, a link in the class of the
curve.  On every component its level and its height turn positively about the link.

## Main results

* `FloerLinks.GrigsbyNi.SquareComplex.exists_planeMap_link`
-/

noncomputable section

open Set Filter Grid.Cubical
open scoped Manifold RealInnerProductSpace Topology

namespace FloerLinks.GrigsbyNi

open FloerLinks.Detection

/-- Neighbouring lattice points are at distance one. -/
theorem inner_latticePoint_sub_self {v w : Vertex} (h : Adjacent v w) :
    ⟪latticePoint w - latticePoint v, latticePoint w - latticePoint v⟫ = 1 := by
  obtain ⟨v₀, v₁, v₂⟩ := latticePoint_apply v
  obtain ⟨w₀, w₁, w₂⟩ := latticePoint_apply w
  simp only [inner_three, PiLp.sub_apply, v₀, v₁, v₂, w₀, w₁, w₂]
  rcases h.along_axis with ⟨e, e₁, e₂⟩ | ⟨e, e₁, e₂⟩ | ⟨e, e₁, e₂⟩ <;>
    rcases e with e | e <;> rw [e, e₁, e₂] <;> push_cast <;> ring

namespace SquareComplex

variable {κ : Type*} (C : SquareComplex κ) {δ : ℝ}

/-- Where level and height are two coordinates, so is the map to the plane. -/
theorem fderiv_planeMap_apply (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) {t : κ} {x w n : PolyLink.R3}
    (hx : x ∈ C.box t)
    (h : ∀ᶠ y in 𝓝 x, C.height δ t y = ⟪y - x, n⟫ ∧ C.level δ t y = ⟪y - x, w⟫) (v : PolyLink.R3) :
    fderiv ℝ (C.planeMap δ) x v = (⟨⟪v, w⟫, ⟪v, n⟫⟩ : ℂ) := by
  obtain ⟨hu, hg⟩ := h.self_of_nhds
  rw [sub_self, inner_zero_left] at hu hg
  set A : PolyLink.R3 →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((innerSL ℝ w).prod (innerSL ℝ n))
  have hev : C.planeMap δ =ᶠ[𝓝 x] fun y => A (y - x) := by
    filter_upwards [C.planeMap_eventuallyEq hδ hδ' hx, h,
      (C.contDiff_height δ t).continuous.continuousAt.preimage_mem_nhds
        (Icc_mem_nhds (show -(1 / 8 : ℝ) < C.height δ t x by rw [hu]; norm_num)
          (show C.height δ t x < 1 / 8 by rw [hu]; norm_num)),
      (C.contDiff_level δ t).continuous.continuousAt.preimage_mem_nhds
        (Ici_mem_nhds (show -(1 / 16 : ℝ) < C.level δ t x by rw [hg]; norm_num))]
      with y hy hyx h₁ h₂
    rw [hy, localMap, planePoint_eq (abs_le.2 h₁) h₂, hyx.1, hyx.2]
    apply Complex.ext <;> simp [A, real_inner_comm]
  have hA : HasFDerivAt (fun y => A (y - x)) A x := by
    simpa [Function.comp_def] using A.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)
  rw [hev.fderiv_eq, hA.fderiv]
  apply Complex.ext <;> simp [A, real_inner_comm]

/-- **The zeros of the map to the plane are a link in the class of the curve**, about which the
map turns positively. -/
theorem exists_planeMap_link [Fintype κ] {l : ℕ}
    {L : Knot.Link 𝓘(ℝ, PolyLink.R3) PolyLink.R3 l} (h : HasCurveClass C.S C.next L) :
    ∃ δ, 0 < δ ∧ δ ≤ 1 / 32 ∧ ∃ L₀ : Knot.Link 𝓘(ℝ, PolyLink.R3) PolyLink.R3 l,
      L₀.IsotopicB L ∧ (∀ x, C.planeMap δ x = 0 ↔ ∃ i, x ∈ range (L₀ i)) ∧
      ∀ i, ∃ θ v₁ v₂, fderiv ℝ (C.planeMap δ) (L₀ i θ) v₁ = 1 ∧
        fderiv ℝ (C.planeMap δ) (L₀ i θ) v₂ = Complex.I ∧
        0 < Matrix.det (Matrix.of ![(⇑(deriv (L₀ i) θ) : Fin 3 → ℝ), ⇑v₁, ⇑v₂]) := by
  obtain ⟨δ₀, hδ₀, hround⟩ := exists_rounded_link (C.hasCurveClass_rim h)
  set δ := min δ₀ (1 / 32)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδ' : δ ≤ 1 / 32 := min_le_right _ _
  obtain ⟨L₀, hiso, hrange, hmid⟩ := hround δ hδ (min_le_left _ _)
  refine ⟨δ, hδ, hδ', L₀, hiso, fun x => ?_, fun i => ?_⟩
  · rw [C.planeMap_eq_zero_iff hδ hδ', ← C.mem_roundedCurve_iff hδ hδ', ← hrange, mem_iUnion]
  obtain ⟨v, hv, θ, c, hc, hpt, hd⟩ := hmid i
  obtain ⟨t, w, n, hbox, ⟨n₀, n₁, n₂⟩, hww, hbw, hev⟩ := C.exists_normal_frame hδ hδ' hv
  have hbb := inner_latticePoint_sub_self (C.isCurve_rim.adjacent v hv)
  set b := latticePoint (C.rimNext v) - latticePoint v
  have hww' := hww
  rw [inner_three] at hww hbw hbb
  have hnw : ⟪n, w⟫ = 0 := by rw [inner_three, n₀, n₁, n₂]; ring
  have hnn : ⟪n, n⟫ = 1 := by
    rw [inner_three, n₀, n₁, n₂]
    linear_combination (w 0 * w 0 + w 1 * w 1 + w 2 * w 2) * hbb + hww -
      (b 0 * w 0 + b 1 * w 1 + b 2 * w 2) * hbw
  refine ⟨θ, w, n, ?_, ?_, ?_⟩
  · rw [hpt, C.fderiv_planeMap_apply hδ hδ' hbox hev]
    rw [hww', real_inner_comm n w, hnw]
    rfl
  · rw [hpt, C.fderiv_planeMap_apply hδ hδ' hbox hev]
    rw [hnw, hnn]
    rfl
  · rw [hd.deriv, Matrix.det_fin_three]
    simp [n₀, n₁, n₂]
    rw [inner_three, n₀, n₁, n₂] at hnn
    nlinarith [hnn]

end SquareComplex

end FloerLinks.GrigsbyNi

end
