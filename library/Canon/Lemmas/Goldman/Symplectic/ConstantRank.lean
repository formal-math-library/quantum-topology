import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.RCLike.Basic

/-!
# Level sets of a map whose differential has locally maximal rank

If near a point `p` the rank of the differential of a smooth map `f` does not exceed its rank at
`p`, then there is a chart at `p` in which the level set through `p` is a coordinate subspace.

## Main results

* `Goldman.exists_levelSet_chart`: the chart, with tangent space the kernel of the differential.
-/

open Set Filter Function
open scoped ContDiff Topology

namespace Goldman

variable {𝕜 : Type*} [RCLike 𝕜] {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    [FiniteDimensional 𝕜 P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- A chart in which the level set through a point is a coordinate subspace, for a smooth map whose
differential near the point has rank at most its rank at the point. -/
theorem exists_levelSet_chart (f : P → E) (p : P) (hf : ∀ᶠ q in 𝓝 p, ContDiffAt 𝕜 ∞ f q)
    (hr : ∀ᶠ q in 𝓝 p, Module.finrank 𝕜 (LinearMap.range (fderiv 𝕜 f q).toLinearMap) ≤
      Module.finrank 𝕜 (LinearMap.range (fderiv 𝕜 f p).toLinearMap)) :
    ∃ e : OpenPartialHomeomorph P (LinearMap.range (fderiv 𝕜 f p).toLinearMap ×
        LinearMap.ker (fderiv 𝕜 f p).toLinearMap),
      p ∈ e.source ∧ e p = 0 ∧ ContDiffOn 𝕜 ∞ e e.source ∧ ContDiffOn 𝕜 ∞ e.symm e.target ∧
      (∀ q ∈ e.source, f q = f p ↔ (e q).1 = 0) ∧
      HasFDerivAt (fun w : LinearMap.ker (fderiv 𝕜 f p).toLinearMap => e.symm (0, w))
        (LinearMap.ker (fderiv 𝕜 f p).toLinearMap).subtypeL 0 := by
  have : CompleteSpace P := FiniteDimensional.complete 𝕜 P
  set A : P →ₗ[𝕜] E := (fderiv 𝕜 f p).toLinearMap with hA
  obtain ⟨pr₀, hpr₀⟩ :=
    LinearMap.exists_leftInverse_of_injective (LinearMap.range A).subtype (Submodule.ker_subtype _)
  obtain ⟨π₀, hπ₀⟩ :=
    LinearMap.exists_leftInverse_of_injective (LinearMap.ker A).subtype (Submodule.ker_subtype _)
  let pr : E →L[𝕜] LinearMap.range A := pr₀.toContinuousLinearMap
  let π : P →L[𝕜] LinearMap.ker A := π₀.toContinuousLinearMap
  have hpr : ∀ y : LinearMap.range A, pr y = y := fun y => LinearMap.congr_fun hpr₀ y
  have hπ : ∀ y : LinearMap.ker A, π y = y := fun y => LinearMap.congr_fun hπ₀ y
  let h : P → LinearMap.range A × LinearMap.ker A := fun q => (pr (f q - f p), π (q - p))
  let h' : P →L[𝕜] LinearMap.range A × LinearMap.ker A := (pr ∘L fderiv 𝕜 f p).prod π
  have hinj : Injective h' := by
    refine (injective_iff_map_eq_zero h').2 fun v hv => ?_
    have h1 : pr (A v) = 0 := congrArg Prod.fst hv
    have h2 : A v = 0 := by
      have := (hpr ⟨A v, v, rfl⟩).symm.trans h1
      exact congrArg Subtype.val this
    have h3 : π v = 0 := congrArg Prod.snd hv
    exact congrArg Subtype.val ((hπ ⟨v, h2⟩).symm.trans h3)
  have hdim : Module.finrank 𝕜 P = Module.finrank 𝕜 (LinearMap.range A × LinearMap.ker A) := by
    rw [Module.finrank_prod, LinearMap.finrank_range_add_finrank_ker]
  let hequiv : P ≃L[𝕜] LinearMap.range A × LinearMap.ker A :=
    (LinearEquiv.ofInjectiveOfFinrankEq h'.toLinearMap hinj hdim).toContinuousLinearEquiv
  have hh' : ∀ q, ContDiffAt 𝕜 ∞ f q → HasFDerivAt h ((pr ∘L fderiv 𝕜 f q).prod π) q :=
    fun q hq => (pr.hasFDerivAt.comp q ((hq.differentiableAt (by simp)).hasFDerivAt.sub_const _)
      ).prodMk (π.hasFDerivAt.comp q ((hasFDerivAt_id q).sub_const _))
  have hh : ∀ q, ContDiffAt 𝕜 ∞ f q → ContDiffAt 𝕜 ∞ h q := fun q hq =>
    (pr.contDiff.contDiffAt.comp q (hq.sub contDiffAt_const)).prodMk
      (π.contDiff.contDiffAt.comp q (contDiffAt_id.sub contDiffAt_const))
  have hhp : HasFDerivAt h (hequiv : P →L[𝕜] LinearMap.range A × LinearMap.ker A) p :=
    hh' p hf.self_of_nhds
  let e₀ := (hh p hf.self_of_nhds).toOpenPartialHomeomorph h hhp (by simp)
  let S : Set P := {q | ContDiffAt 𝕜 ∞ f q ∧
    (pr ∘L fderiv 𝕜 f q).prod π ∈
      range ((↑) : (P ≃L[𝕜] LinearMap.range A × LinearMap.ker A) → _) ∧
    Module.finrank 𝕜 (LinearMap.range (fderiv 𝕜 f q).toLinearMap) ≤
      Module.finrank 𝕜 (LinearMap.range A)}
  have hS : S ∈ 𝓝 p := by
    have hc : ContinuousAt (fderiv 𝕜 h) p :=
      ((hh p hf.self_of_nhds).fderiv_right (m := ∞) le_rfl).continuousAt
    have hev : ∀ᶠ q in 𝓝 p, fderiv 𝕜 h q ∈
        range ((↑) : (P ≃L[𝕜] LinearMap.range A × LinearMap.ker A) → _) :=
      hc.preimage_mem_nhds (ContinuousLinearEquiv.isOpen.mem_nhds ⟨hequiv, hhp.fderiv.symm⟩)
    filter_upwards [hf, hr, hev] with q hq hq' hq''
    exact ⟨hq, (hh' q hq).fderiv ▸ hq'', hq'⟩
  obtain ⟨O, hOS, hO, hpO⟩ := mem_nhds_iff.1 hS
  let e₁ := e₀.restrOpen O hO
  have hp₁ : p ∈ e₁.source :=
    ⟨(hh p hf.self_of_nhds).mem_toOpenPartialHomeomorph_source hhp (by simp), hpO⟩
  have hp0 : h p = 0 := by simp [h]
  have he₁p : e₁ p = 0 := hp0
  have h0 : (0 : LinearMap.range A × LinearMap.ker A) ∈ e₁.target :=
    he₁p ▸ e₁.map_source hp₁
  obtain ⟨r, hr0, hball⟩ := Metric.mem_nhds_iff.1 (e₁.open_target.mem_nhds h0)
  let e := (e₁.symm.restrOpen (Metric.ball 0 r) Metric.isOpen_ball).symm
  have hsrc : ∀ q ∈ e.source, q ∈ S ∧ q ∈ e₁.source ∧ h q ∈ Metric.ball 0 r := fun q hq =>
    ⟨hOS hq.1.2, hq.1, hq.2⟩
  have htgt : ∀ y ∈ e.target, y ∈ e₁.target ∧ y ∈ Metric.ball 0 r := fun y hy =>
    ⟨hy.1, hy.2⟩
  have hsymm : ∀ y ∈ e₁.target, ContDiffAt 𝕜 ∞ e₁.symm y ∧ e₁.symm y ∈ S ∧
      HasFDerivAt h ((pr ∘L fderiv 𝕜 f (e₁.symm y)).prod π) (e₁.symm y) := fun y hy => by
    have hz : e₁.symm y ∈ S := hOS (e₁.map_target hy).2
    obtain ⟨l, hl⟩ := hz.2.1
    exact ⟨e₁.contDiffAt_symm hy (f₀' := l) (hl ▸ hh' _ hz.1) (hh _ hz.1), hz, hh' _ hz.1⟩
  have hconst : ∀ w ∈ Metric.ball (0 : LinearMap.ker A) r, f (e₁.symm (0, w)) = f p := by
    have hmem : ∀ w ∈ Metric.ball (0 : LinearMap.ker A) r,
        ((0 : LinearMap.range A), w) ∈ e₁.target := fun w hw => hball (by
      simpa [Metric.mem_ball, dist_eq_norm, Prod.norm_def, hr0] using hw)
    have hd : ∀ w ∈ Metric.ball (0 : LinearMap.ker A) r,
        HasFDerivAt (fun w => f (e₁.symm (0, w))) (0 : LinearMap.ker A →L[𝕜] E) w := fun w hw => by
      obtain ⟨hs, ⟨hfq, ⟨l, hl⟩, hrank⟩, hhq⟩ := hsymm _ (hmem w hw)
      have hs' := ((hs.differentiableAt (by simp)).hasFDerivAt.comp w
        (f := fun w : LinearMap.ker A => ((0 : LinearMap.range A), w))
        ((hasFDerivAt_const (0 : LinearMap.range A) w).prodMk (hasFDerivAt_id w)))
      set T := fderiv 𝕜 e₁.symm (0, w) ∘L
        (0 : LinearMap.ker A →L[𝕜] LinearMap.range A).prod (ContinuousLinearMap.id 𝕜 _)
      have hfs : HasFDerivAt (fun w => f (e₁.symm (0, w)))
          (fderiv 𝕜 f (e₁.symm (0, w)) ∘L T) w :=
        (hfq.differentiableAt (by simp)).hasFDerivAt.comp w hs'
      have hid : (fun w : LinearMap.ker A => h (e₁.symm (0, w))) =ᶠ[𝓝 w]
          fun w => ((0 : LinearMap.range A), w) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hw] with z hz
        exact e₁.right_inv (hmem z hz)
      have hcomp : HasFDerivAt (fun w : LinearMap.ker A => h (e₁.symm (0, w))) _ w :=
        hhq.comp w hs'
      have hprod := hcomp.unique
        (((hasFDerivAt_const (0 : LinearMap.range A) w).prodMk
          (hasFDerivAt_id w)).congr_of_eventuallyEq hid)
      let F := (fderiv 𝕜 f (e₁.symm (0, w))).toLinearMap
      have hsurj : Surjective (pr.toLinearMap.domRestrict (LinearMap.range F)) := fun d => by
        refine ⟨⟨F (l.symm (d, 0)), _, rfl⟩, ?_⟩
        have h1 := DFunLike.congr_fun hl (l.symm (d, 0))
        have h2 := congrArg Prod.fst h1
        simpa [F] using h2.symm
      have hinjr : Injective (pr.toLinearMap.domRestrict (LinearMap.range F)) := by
        refine ((pr.toLinearMap.domRestrict
          (LinearMap.range F)).injective_iff_surjective_of_finrank_eq_finrank
          (le_antisymm hrank ?_)).2 hsurj
        have := LinearMap.finrank_le_finrank_of_surjective hsurj
        exact this
      have hz : fderiv 𝕜 f (e₁.symm (0, w)) ∘L T = 0 := by
        ext v
        have h1 : pr (F (T v)) = 0 := congrArg Prod.fst (DFunLike.congr_fun hprod v)
        have h2 := @hinjr ⟨F (T v), _, rfl⟩ 0 (h1.trans (map_zero _).symm)
        exact congrArg Subtype.val h2
      exact hz ▸ hfs
    intro w hw
    let _ : NormedSpace ℝ (LinearMap.ker A) := .restrictScalars ℝ 𝕜 _
    have h0w := Metric.mem_ball_self (x := (0 : LinearMap.ker A)) hr0
    have := Metric.isOpen_ball.is_const_of_fderiv_eq_zero
      (convex_ball (0 : LinearMap.ker A) r).isPreconnected
      (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hd z hz).fderiv) hw h0w
    refine this.trans ?_
    show f (e₁.symm 0) = f p
    rw [← he₁p, e₁.left_inv hp₁]
  refine ⟨e, ⟨hp₁, by simpa [e₁, e₀, hp0] using hr0⟩, he₁p,
    fun q hq => (hh q (hsrc q hq).1.1).contDiffWithinAt,
    fun y hy => (hsymm y (htgt y hy).1).1.contDiffWithinAt, fun q hq => ⟨fun hfq => ?_,
      fun hq0 => ?_⟩, ?_⟩
  · show pr (f q - f p) = 0
    rw [hfq, sub_self, map_zero]
  · obtain ⟨-, hq₁, hqb⟩ := hsrc q hq
    have hw : (e₁ q).2 ∈ Metric.ball (0 : LinearMap.ker A) r :=
      mem_ball_zero_iff.2 (lt_of_le_of_lt (norm_snd_le _) (mem_ball_zero_iff.1 hqb))
    have := hconst _ hw
    rwa [show ((0 : LinearMap.range A), (e₁ q).2) = e₁ q from Prod.ext hq0.symm rfl,
      e₁.left_inv hq₁] at this
  · have hz0 : e₁.symm 0 = p := by rw [← he₁p, e₁.left_inv hp₁]
    have hd0 := (hsymm 0 h0).1.differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hinv : HasFDerivAt e₁.symm
        (hequiv.symm : LinearMap.range A × LinearMap.ker A →L[𝕜] P) 0 :=
      e₁.hasFDerivAt_symm h0 (hz0.symm ▸ hhp)
    have hcomp := hinv.comp (0 : LinearMap.ker A) (f := fun w => ((0 : LinearMap.range A), w))
      ((hasFDerivAt_const (0 : LinearMap.range A) (0 : LinearMap.ker A)).prodMk
        (hasFDerivAt_id _))
    refine hcomp.congr_fderiv ?_
    ext v : 1
    show hequiv.symm (0, v) = (v : P)
    rw [hequiv.symm_apply_eq]
    show ((0 : LinearMap.range A), v) = (pr (fderiv 𝕜 f p (v : P)), π (v : P))
    rw [hπ, show fderiv 𝕜 f p (v : P) = 0 from v.2, map_zero]

end Goldman
