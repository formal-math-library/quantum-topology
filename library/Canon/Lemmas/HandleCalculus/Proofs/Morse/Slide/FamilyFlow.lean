/-
Flows of segments of fields and their crossings with one cut.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.GeneralPosition.FamilyFlow
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.PseudoGradient
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Families of fields and the crossings of one cut

A smooth family of fields on a compact manifold has flows depending smoothly on parameter, time
and point together.  Where a function rises along all members at its zero level, the point at
which an orbit crosses the level depends smoothly on the parameter and the point.

## Main definitions

* `HandleCalculus.Cerf.segmentField X Y`: from `X` to `Y`, constant outside the unit interval.

## Main results

* `HandleCalculus.Cerf.exists_joint_flow`: the flows of a family;
* `HandleCalculus.Cerf.contMDiffAt_familyCrossTime`, `contMDiffAt_familyCrossing`: the crossings
  of a family.
-/

noncomputable section

open Set Filter Metric Function Canon HandleCalculus.GeneralPosition
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The fields from `X` at the times `≤ 0` to `Y` at the times `≥ 1`. -/
def segmentField (X Y : M → EuclideanSpace ℝ (Fin n)) (u : ℝ) (x : M) :
    EuclideanSpace ℝ (Fin n) :=
  (1 - Real.smoothTransition u) • X x + Real.smoothTransition u • Y x

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] in
/-- The segment starts at the first field. -/
theorem segmentField_zero (X Y : M → EuclideanSpace ℝ (Fin n)) : segmentField X Y 0 = X := by
  funext x
  simp [segmentField]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] in
/-- The segment ends at the second field. -/
theorem segmentField_one (X Y : M → EuclideanSpace ℝ (Fin n)) : segmentField X Y 1 = Y := by
  funext x
  simp [segmentField]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] in
/-- Where the two fields agree so do all members of the segment. -/
theorem segmentField_of_eq {X Y : M → EuclideanSpace ℝ (Fin n)} {x : M} (h : X x = Y x) (u : ℝ) :
    segmentField X Y u x = X x := by
  rw [segmentField, ← h, ← add_smul, sub_add_cancel, one_smul]

variable {f : M → ℝ} {X Y : M → EuclideanSpace ℝ (Fin n)}

/-- The segment between two pseudo-gradients consists of pseudo-gradients. -/
theorem isPseudoGradient_segmentField (hX : IsPseudoGradient f X) (hY : IsPseudoGradient f Y)
    (u : ℝ) : IsPseudoGradient f (segmentField X Y u) :=
  hX.convexComb hY (Real.smoothTransition.nonneg u) (Real.smoothTransition.le_one u)

/-- The segment between two smooth fields is a smooth family. -/
theorem isSmoothFieldFamily_segmentField
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    (hY : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) M)) :
    IsSmoothFieldFamily (segmentField X Y) := by
  have h := (((contDiff_const (c := (1 : ℝ))).sub Real.smoothTransition.contDiff).contMDiff.comp
      contMDiff_fst).smul_section (isSmoothFieldFamily_const (P := ℝ) hX) |>.add_section
    ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).smul_section
      (isSmoothFieldFamily_const (P := ℝ) hY))
  refine h.congr fun q => ?_
  congr 1
  show ((0 : ℝ), segmentField X Y q.1 q.2) = (1 - Real.smoothTransition q.1) • ((0 : ℝ), X q.2) +
    Real.smoothTransition q.1 • ((0 : ℝ), Y q.2)
  simp [segmentField]

section Crossing

variable {W : ℝ → M → EuclideanSpace ℝ (Fin n)} {Φ : ℝ → ℝ → M → M} {h : M → ℝ}
  (hh : ∀ u, IsFlowCut (W u) h) (hΦ : ∀ u, IsFlowOf (Φ u) (W u))
  (hΦs : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 n))) (𝓡 n) ∞
    fun q : ℝ × ℝ × M => Φ q.1 q.2.1 q.2.2)

include hh hΦ hΦs in
/-- Where a member is crossed so are nearby points under nearby members, at times depending
smoothly on the parameter and the point. -/
theorem contMDiffAt_familyCrossTime {u₀ : ℝ} {x₀ : M}
    (hx : x₀ ∈ IsFlowCut.crossed (Φ u₀) h) :
    (∀ᶠ z : ℝ × M in 𝓝 (u₀, x₀), z.2 ∈ IsFlowCut.crossed (Φ z.1) h) ∧
      ContMDiffAt (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun z : ℝ × M => IsFlowCut.crossTime (Φ z.1) h z.2) (u₀, x₀) := by
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x₀
  set t₀ := IsFlowCut.crossTime (Φ u₀) h x₀
  have hxe : x₀ ∈ e.source := mem_chart_source _ x₀
  let G : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ → ℝ := fun z =>
    h (Φ z.1.1 (-z.2) (e.symm z.1.2))
  set z₀ : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ := ((u₀, e x₀), t₀)
  have hG : ContDiffAt ℝ ∞ G z₀ := by
    refine ContMDiffAt.contDiffAt ?_
    have h1 : ContMDiffAt 𝓘(ℝ, (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ) (𝓡 n) ∞
        (fun z : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ => e.symm z.1.2) z₀ :=
      ((contMDiffOn_chart_symm (x := x₀)).contMDiffAt
        (e.open_target.mem_nhds (show z₀.1.2 ∈ e.target from e.map_source hxe))).comp z₀
          (contDiff_fst.snd).contMDiff.contMDiffAt
    exact (hh u₀).contMDiff.contMDiffAt.comp _ (hΦs.contMDiffAt.comp _
      ((contDiff_fst.fst).contMDiff.contMDiffAt.prodMk
        ((contDiff_snd.neg).contMDiff.contMDiffAt.prodMk h1)))
  have hrate : HasDerivAt (fun t => G (z₀.1, t))
      (-differential (𝓡 n) 𝓘(ℝ, ℝ) h (Φ u₀ (-t₀) x₀) (W u₀ (Φ u₀ (-t₀) x₀))) t₀ := by
    have h1 := ((hΦ u₀).hasDerivAt_comp ((hh u₀).contMDiff.mdifferentiable (by simp)) x₀
      (-t₀)).scomp t₀ (hasDerivAt_neg t₀)
    simpa [G, z₀, e.left_inv hxe, comp_def] using h1
  have hpart : fderiv ℝ G z₀ ((0 : ℝ × EuclideanSpace ℝ (Fin n)), (1 : ℝ)) =
      -differential (𝓡 n) 𝓘(ℝ, ℝ) h (Φ u₀ (-t₀) x₀) (W u₀ (Φ u₀ (-t₀) x₀)) :=
    ((hG.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t₀
      ((hasDerivAt_const t₀ z₀.1).prodMk (hasDerivAt_id t₀))).unique hrate
  have hinv : (fderiv ℝ G z₀ ∘L .inr ℝ (ℝ × EuclideanSpace ℝ (Fin n)) ℝ).IsInvertible := by
    set L := fderiv ℝ G z₀ ∘L .inr ℝ (ℝ × EuclideanSpace ℝ (Fin n)) ℝ
    have hne : L 1 ≠ 0 := by
      simpa [L, hpart] using ((hh u₀).pos _ (IsFlowCut.apply_crossTime hx)).ne'
    exact ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hne), by ext; simp⟩
  have hchart : ContMDiffAt (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ∞
      (fun z : ℝ × M => (z.1, e z.2)) (u₀, x₀) :=
    contMDiffAt_fst.prodMk_space (((contMDiffOn_chart (x := x₀)).contMDiffAt
      (e.open_source.mem_nhds hxe)).comp (u₀, x₀) contMDiffAt_snd)
  set τ := hG.implicitFunction (by simp) hinv
  have hzero : ∀ᶠ z : ℝ × M in 𝓝 (u₀, x₀), h (Φ z.1 (-τ (z.1, e z.2)) z.2) = 0 := by
    filter_upwards [hchart.continuousAt.eventually
        (hG.eventually_apply_implicitFunction (by simp) hinv),
      (e.open_source.preimage continuous_snd).mem_nhds hxe] with z hz hzs
    have h0 : G z₀ = 0 := by
      simpa [G, z₀, e.left_inv hxe] using IsFlowCut.apply_crossTime hx
    simpa [G, h0, e.left_inv (show z.2 ∈ e.source from hzs)] using hz
  refine ⟨hzero.mono fun z hz => ⟨_, hz⟩, ?_⟩
  refine ContMDiffAt.congr_of_eventuallyEq ?_
    (hzero.mono fun z hz => (hh z.1).crossTime_eq (hΦ z.1) hz)
  exact (hG.contDiffAt_implicitFunction (by simp) hinv).contMDiffAt.comp (u₀, x₀) hchart

include hh hΦ hΦs in
/-- The crossings of one cut with the orbits of a family depend smoothly on the parameter and
the point. -/
theorem contMDiffAt_familyCrossing {u₀ : ℝ} {x : M} (hx : x ∈ IsFlowCut.crossed (Φ u₀) h) :
    ContMDiffAt (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞
      (fun q : ℝ × M => Φ q.1 (-IsFlowCut.crossTime (Φ q.1) h q.2) q.2) (u₀, x) :=
  hΦs.contMDiffAt.comp (u₀, x) (contMDiffAt_fst.prodMk
    ((contDiff_neg.contMDiff.contMDiffAt.comp (u₀, x)
      (contMDiffAt_familyCrossTime hh hΦ hΦs hx).2).prodMk contMDiffAt_snd))

end Crossing

variable [T2Space M] [CompactSpace M]

/-- A smooth family of fields has flows which are smooth in parameter, time and point. -/
theorem exists_joint_flow {W : ℝ → M → EuclideanSpace ℝ (Fin n)} (hW : IsSmoothFieldFamily W) :
    ∃ Φ : ℝ → ℝ → M → M, (∀ u, IsFlowOf (Φ u) (W u)) ∧
      ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 n))) (𝓡 n) ∞
        fun q : ℝ × ℝ × M => Φ q.1 q.2.1 q.2.2 := by
  choose φ hφ using fun u => exists_isFlowOf (hW.contMDiff_field u)
  exact ⟨φ, hφ, hW.contMDiff_flow hφ⟩

end HandleCalculus.Cerf

end
