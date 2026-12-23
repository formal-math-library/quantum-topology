/-
A bridge of a web that is no embedded bridge.
-/
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Homotopy.Lifting
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.GaugeAnalysis.WebGraph.LinkedBridge.Rings
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.SphereSimpleZero

/-!
# A bridge that is no embedded bridge

In the linked handcuffs the segment is a bridge of the graph. A sphere meeting the web in one
interior point of the segment misses both circles, so the two angles about the circles have
smooth branches on it, and these vanish together only at that point. A sphere has no map to the
plane with a lone regular zero, so it is tangent to the segment there.

## Main results

* `GaugeAnalysis.WebGraph.LinkedBridge.not_isEmbeddedBridge_strutEdge`: the segment is no embedded
  bridge.
* `GaugeAnalysis.WebGraph.exists_bridge_not_isEmbeddedBridge`: some bridge is no embedded bridge.
-/

open scoped Manifold ContDiff Topology
open Set Filter Complex Metric InstantonWeb InstantonWeb.FoamSphere InstantonWeb.CircleWeb

noncomputable section

namespace GaugeAnalysis.WebGraph

/-- A smooth nowhere zero complex function on a simply connected manifold has a smooth branch of
its logarithm with a given principal value at one point. -/
theorem exists_contMDiff_log_branch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [SimplyConnectedSpace M] [LocallyPathConnectedSpace M] {g : M → ℂ}
    (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) (h0 : ∀ x, g x ≠ 0) (x₀ : M) :
    ∃ F : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ F ∧ (∀ x, exp (F x) = g x) ∧ F x₀ = log (g x₀) := by
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨g, hg.continuous⟩ (a₀ := x₀) (e₀ := log (g x₀)) (exp_log (h0 x₀)) h0
  have hexp : ∀ x, exp (F x) = g x := congrFun hF
  refine ⟨F, fun x₁ => ?_, hexp, hF0⟩
  have hd : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun x => F x₁ + log (g x / g x₁)) x₁ := by
    refine ((contDiffAt_const.add (((contDiffAt_log (n := ∞) ?_).restrict_scalars ℝ).comp _
      (contDiffAt_id.div_const (g x₁)))).comp_contMDiffAt (x := x₁) (hg x₁))
    simp [h0 x₁]
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [F.continuous.continuousAt.eventually
    (ball_mem_nhds (F x₁) Real.pi_pos)] with x hx
  have him : |(F x - F x₁).im| < Real.pi :=
    (abs_im_le_norm _).trans_lt (mem_ball_iff_norm.1 hx)
  rw [← hexp x, ← hexp x₁, ← exp_sub, log_exp (abs_lt.1 him).1 (abs_lt.1 him).2.le]
  ring

namespace LinkedBridge

/-- A complex function whose argument is the angle about the second circle. -/
def turnB (y : Space) : ℂ := ((3 / 4 - ‖y‖ ^ 2 - y 1 : ℝ) : ℂ) + (y 0 : ℝ) * I

/-- A complex function whose argument is the angle about the first circle. -/
def turnA (y : Space) : ℂ := ((3 / 4 - ‖y‖ ^ 2 + y 1 : ℝ) : ℂ) + (y 2 : ℝ) * I

/-- The function turning about the second circle is smooth. -/
theorem contDiff_turnB : ContDiff ℝ ∞ turnB :=
  (ofRealCLM.contDiff.comp ((contDiff_const.sub (contDiff_id.norm_sq ℝ)).sub
    (contDiff_coord 1))).add ((ofRealCLM.contDiff.comp (contDiff_coord 0)).mul contDiff_const)

/-- The function turning about the first circle is smooth. -/
theorem contDiff_turnA : ContDiff ℝ ∞ turnA :=
  (ofRealCLM.contDiff.comp ((contDiff_const.sub (contDiff_id.norm_sq ℝ)).add
    (contDiff_coord 1))).add ((ofRealCLM.contDiff.comp (contDiff_coord 2)).mul contDiff_const)

/-- The parts of the function turning about the second circle. -/
theorem turnB_re_im (y : Space) :
    (turnB y).re = 3 / 4 - ‖y‖ ^ 2 - y 1 ∧ (turnB y).im = y 0 := by
  constructor <;> simp [turnB, -ofReal_pow]

/-- The parts of the function turning about the first circle. -/
theorem turnA_re_im (y : Space) :
    (turnA y).re = 3 / 4 - ‖y‖ ^ 2 + y 1 ∧ (turnA y).im = y 2 := by
  constructor <;> simp [turnA, -ofReal_pow]

/-- The function turning about the second circle vanishes on it alone. -/
theorem turnB_eq_zero_iff (y : Space) : turnB y = 0 ↔ y ∈ ringB := by
  rw [Complex.ext_iff, (turnB_re_im y).1, (turnB_re_im y).2, norm_sq_eq, zero_re, zero_im]
  constructor
  · rintro ⟨h, h0 : y 0 = 0⟩
    rw [h0] at h
    exact ⟨h0, by linear_combination -h⟩
  · rintro ⟨h0, h⟩
    exact ⟨by rw [h0]; linear_combination -h, h0⟩

/-- The function turning about the first circle vanishes on it alone. -/
theorem turnA_eq_zero_iff (y : Space) : turnA y = 0 ↔ y ∈ ringA := by
  rw [Complex.ext_iff, (turnA_re_im y).1, (turnA_re_im y).2, norm_sq_eq, zero_re, zero_im]
  constructor
  · rintro ⟨h, h2 : y 2 = 0⟩
    rw [h2] at h
    exact ⟨h2, by linear_combination -h⟩
  · rintro ⟨h2, h⟩
    exact ⟨by rw [h2]; linear_combination -h, h2⟩

/-- Both functions are positive reals exactly on the open segment. -/
theorem mem_openStrut_iff (y : Space) : y ∈ openStrut ↔
    ((turnB y).im = 0 ∧ 0 < (turnB y).re) ∧ ((turnA y).im = 0 ∧ 0 < (turnA y).re) := by
  rw [(turnB_re_im y).1, (turnB_re_im y).2, (turnA_re_im y).1, (turnA_re_im y).2, norm_sq_eq]
  constructor
  · rintro ⟨h0, h2, h⟩
    obtain ⟨hl, hr⟩ := abs_lt.1 h
    rw [h0, h2]
    refine ⟨⟨rfl, ?_⟩, rfl, ?_⟩ <;> nlinarith
  · rintro ⟨⟨h0, hb⟩, h2, ha⟩
    rw [h0, h2] at hb ha
    exact ⟨h0, h2, abs_lt.2 ⟨by nlinarith, by nlinarith⟩⟩

/-- Where the function is a positive real, the differential of the imaginary part of its
logarithm is that of its own imaginary part divided by it. -/
theorem hasFDerivAt_im_log {T : Space → ℂ} (hT : ContDiff ℝ ∞ T) {p : Space} {k : Fin 3}
    (him : ∀ y, (T y).im = y k) (hre : 0 < (T p).re) (hp : (T p).im = 0) :
    HasFDerivAt (fun y => (log (T y)).im)
      ((T p).re⁻¹ • (EuclideanSpace.proj k : Space →L[ℝ] ℝ)) p := by
  have hd := ((hT.differentiable (by simp)) p).hasFDerivAt
  have hlog := (hasStrictFDerivAt_log_real (x := T p) (Or.inl hre)).hasFDerivAt.comp p hd
  have himd : imCLM.comp (fderiv ℝ T p) = EuclideanSpace.proj k :=
    (imCLM.hasFDerivAt.comp p hd).unique
      ((EuclideanSpace.proj k : Space →L[ℝ] ℝ).hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall him))
  refine (imCLM.hasFDerivAt.comp p hlog).congr_fderiv ?_
  rw [show T p = ((T p).re : ℂ) from Complex.ext rfl (by simpa using hp), ← ofReal_inv,
    Complex.ofReal_re, ← himd]
  ext v
  simp

/-- The tangent cone of the handcuffs at an interior point of the segment lies along the second
axis. -/
theorem eq_zero_of_mem_tangentConeAt {p v : Space} (hp : p ∈ openStrut)
    (hv : v ∈ tangentConeAt ℝ handcuff.carrier p) : v 0 = 0 ∧ v 2 = 0 := by
  have hv' : v ∈ tangentConeAt ℝ strut p := by
    refine tangentConeAt_mono_nhds (le_inf nhdsWithin_le_nhds ?_) hv
    refine le_principal_iff.2 (mem_nhdsWithin_iff_eventually.2 ?_)
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (norm_lt_of_mem_openStrut hp))]
      with y hy hyK using mem_strut_of_norm_lt hyK (mem_ball_zero_iff.1 hy)
  have key : ∀ k : Fin 3, (∀ y ∈ strut, y k = 0) → p k = 0 → v k = 0 := fun k hk hpk => by
    have := tangentConeAt_mono (by rintro _ ⟨y, hy, rfl⟩; exact hk y hy :
        (EuclideanSpace.proj k : Space →L[ℝ] ℝ) '' strut ⊆ {0})
      ((EuclideanSpace.proj k).hasFDerivWithinAt.mapsTo_tangent_cone hv')
    refine tangentConeAt_subset_zero (fun hacc => ?_) this
    obtain ⟨y, ⟨-, rfl⟩, hy⟩ := accPt_iff_nhds.1 hacc univ Filter.univ_mem
    exact hy hpk.symm
  exact ⟨key 0 (fun y hy => hy.1) hp.1, key 2 (fun y hy => hy.2.1) hp.2.1⟩

/-- No embedded sphere crosses the linked handcuffs once, on the segment: the segment is no
embedded bridge. -/
theorem not_isEmbeddedBridge_strutEdge : ¬ handcuff.IsEmbeddedBridge strutEdge := by
  rintro ⟨f, x₀, hf, hfK, hxe, v, hv, hnot⟩
  rw [strutEdge_points] at hxe
  have honly : ∀ x, f x ∈ handcuff.carrier → x = x₀ := fun x hx =>
    hf.isEmbedding.injective (hfK.le ⟨mem_range_self x, hx⟩)
  obtain ⟨⟨hB0, hBpos⟩, hA0, hApos⟩ := (mem_openStrut_iff _).1 hxe
  have hne : ∀ x, turnB (f x) ≠ 0 ∧ turnA (f x) ≠ 0 := fun x => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain rfl := honly x (Or.inl (Or.inr ((turnB_eq_zero_iff _).1 h)))
      exact hBpos.ne' (by rw [h, zero_re])
    · obtain rfl := honly x (Or.inl (Or.inl ((turnA_eq_zero_iff _).1 h)))
      exact hApos.ne' (by rw [h, zero_re])
  have : SimplyConnectedSpace (sphere (0 : Space) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : LocallyPathConnectedSpace (sphere (0 : Space) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  obtain ⟨F, hF, hFexp, hF0⟩ := exists_contMDiff_log_branch
    (contDiff_turnB.contMDiff.comp hf.contMDiff) (fun x => (hne x).1) x₀
  obtain ⟨G, hG, hGexp, hG0⟩ := exists_contMDiff_log_branch
    (contDiff_turnA.contMDiff.comp hf.contMDiff) (fun x => (hne x).2) x₀
  simp only [Function.comp_apply] at hFexp hGexp hF0 hG0
  have hFim : (F x₀).im = 0 := by rw [hF0, log_im, arg_eq_zero_iff.2 ⟨hBpos.le, hB0⟩]
  have hGim : (G x₀).im = 0 := by rw [hG0, log_im, arg_eq_zero_iff.2 ⟨hApos.le, hA0⟩]
  let J : ℂ × ℂ → EuclideanSpace ℝ (Fin 2) := fun q => WithLp.toLp 2 ![q.1.im, q.2.im]
  have hJ : ContDiff ℝ ∞ J := contDiff_euclidean.2 fun i => by
    fin_cases i
    exacts [imCLM.contDiff.comp contDiff_fst, imCLM.contDiff.comp contDiff_snd]
  let h : sphere (0 : Space) 1 → EuclideanSpace ℝ (Fin 2) := fun x => J (F x, G x)
  have hh : ContMDiff (𝓡 2) (𝓡 2) ∞ h := hJ.contMDiff.comp (hF.prodMk_space hG)
  have hh0 : h x₀ = 0 := by
    ext i
    fin_cases i <;> simp [h, J, hFim, hGim]
  have honly' : ∀ x, h x = 0 → x = x₀ := fun x hx => by
    have hF' : (F x).im = 0 := by
      simpa [h, J] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hx
    have hG' : (G x).im = 0 := by
      simpa [h, J] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hx
    refine honly x (Or.inr ?_)
    obtain ⟨h0, h2, h1⟩ := (mem_openStrut_iff (f x)).2 (by
      rw [← hFexp, ← hGexp]
      simp [exp_re, exp_im, hF', hG', Real.exp_pos])
    exact ⟨h0, h2, (abs_lt.1 h1).1.le, (abs_lt.1 h1).2.le⟩
  refine SphereZero.not_injective_mfderiv_at_only_zero hh hh0 honly' ?_
  let Φ : Space → EuclideanSpace ℝ (Fin 2) := fun y => J (log (turnB y), log (turnA y))
  have hev : ∀ {T : Space → ℂ} {S : sphere (0 : Space) 1 → ℂ}, Continuous S → (S x₀).im = 0 →
      (∀ x, exp (S x) = T (f x)) → S =ᶠ[𝓝 x₀] fun x => log (T (f x)) := fun {T S} hS h0 he => by
    filter_upwards [(isOpen_lt (continuous_im.comp hS).abs continuous_const).mem_nhds
      (show |(S x₀).im| < Real.pi by rw [h0, abs_zero]; exact Real.pi_pos)] with x hx
    rw [← he x, log_exp (abs_lt.1 hx).1 (abs_lt.1 hx).2.le]
  have hloc : h =ᶠ[𝓝 x₀] Φ ∘ f := by
    filter_upwards [hev hF.continuous hFim hFexp, hev hG.continuous hGim hGexp] with x e e'
    simp only [h, Φ, Function.comp_apply, e, e']
  have hdB := hasFDerivAt_im_log contDiff_turnB (fun y => (turnB_re_im y).2) hBpos hB0
  have hdA := hasFDerivAt_im_log contDiff_turnA (fun y => (turnA_re_im y).2) hApos hA0
  have hΦd : DifferentiableAt ℝ Φ (f x₀) := differentiableAt_euclidean.2 fun i => by
    fin_cases i
    exacts [hdB.differentiableAt, hdA.differentiableAt]
  have hker : ∀ u, fderiv ℝ Φ (f x₀) u = 0 → u 0 = 0 ∧ u 2 = 0 := fun u hu => by
    have key : ∀ i : Fin 2, HasFDerivAt (fun y => Φ y i)
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp (fderiv ℝ Φ (f x₀)))
        (f x₀) := fun i => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
          |>.comp (f x₀) hΦd.hasFDerivAt
    have e0 := DFunLike.congr_fun ((key 0).unique hdB) u
    have e1 := DFunLike.congr_fun ((key 1).unique hdA) u
    simp [hu, hBpos.ne'] at e0
    simp [hu, hApos.ne'] at e1
    exact ⟨e0, e1⟩
  have hinj := Manifold.IsImmersion.injective_mfderiv (by decide) hf.isImmersion x₀
  rw [hloc.mfderiv_eq, (hΦd.hasFDerivAt.hasMFDerivAt.comp x₀
    (hf.contMDiff.mdifferentiableAt (by decide)).hasMFDerivAt).mfderiv]
  obtain ⟨hv0, hv2⟩ := eq_zero_of_mem_tangentConeAt hxe hv
  let P : EuclideanSpace ℝ (Fin 2) →L[ℝ] Space := mfderiv (𝓡 2) (𝓡 3) f x₀
  change Function.Injective ((fderiv ℝ Φ (f x₀)).comp P)
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  obtain ⟨hw0, hw2⟩ := hker (P w) hw
  by_cases h1 : P w 1 = 0
  · exact hinj (a₁ := w) (a₂ := 0) ((space_ext (x := P w) (y := 0) (by simpa using hw0)
      (by simpa using h1) (by simpa using hw2)).trans (map_zero P).symm)
  · refine (hnot ⟨(v 1 / P w 1) • w, (map_smul P _ _).trans ?_⟩).elim
    exact space_ext (by simp [hw0, hv0]) (by simp [h1]) (by simp [hw2, hv2])

end LinkedBridge

/-- There are a web and an edge of it that separates the web, and is no embedded bridge. -/
theorem exists_bridge_not_isEmbeddedBridge : ∃ (K : Web) (e : K.Edge),
    IsPreconnected K.carrier ∧ ¬ IsPreconnected (K.carrier \ e.points) ∧
      ¬ K.IsEmbeddedBridge e :=
  ⟨LinkedBridge.handcuff, LinkedBridge.strutEdge, LinkedBridge.isPreconnected_handcuff,
    LinkedBridge.not_isPreconnected_sdiff_strutEdge, LinkedBridge.not_isEmbeddedBridge_strutEdge⟩

end GaugeAnalysis.WebGraph

end
