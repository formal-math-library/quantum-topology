/-
The two circles of a surface that runs over a one-handle.
-/
import Canon.Lemmas.FloerAnalysis.MOV.IsotopyTrans
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.HeegaardFloer.SmoothCircle
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Handles.ChartPlane
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Handles.Proofs.NeckSide

/-!
# The equator and the core of a one-handle

A surface that runs over a one-handle between two balls next to each other in a chart carries two
circles: the equator of the middle sphere of the neck, and the core, which runs once along the neck
and back through the chart. They cross once.

## Main definitions

* `FurtherProofs.InvolutiveCobordism.equator`: the equator of the unit sphere.

## Main results

* `FurtherProofs.InvolutiveCobordism.exists_equator`,
  `FurtherProofs.InvolutiveCobordism.exists_coreCircle`: the two circles.
* `FurtherProofs.InvolutiveCobordism.im_conj_velocity_equator_mul_ne_zero`: they cross.
-/

open Set Function Metric Filter
open scoped Manifold ContDiff Topology ComplexConjugate

namespace FurtherProofs.InvolutiveCobordism

open HeegaardFloer (velocity)
open RibbonDiagrams

section Circles

variable {E X S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]

attribute [local instance] finrank_real_complex_fact'

/-- A smooth circle in the image of an embedded surface, on which near each point a function
recovers the parameter, is that of an embedded circle of the surface. -/
theorem exists_isSmoothEmbedding_of_comp {j : S → X}
    (hj : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ j) {γ : Circle → X}
    (hγ : ContMDiff (𝓡 1) 𝓘(ℝ, E) ∞ γ) (hr : ∀ u, γ u ∈ range j) (hinj : Injective γ)
    (hg : ∀ u, ∃ g : X → ℂ, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) g (γ u) ∧
      ∀ᶠ v : Circle in 𝓝 u, g (γ v) = v) :
    ∃ c : Circle → S, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c ∧ ∀ u, j (c u) = γ u := by
  choose c hc using hr
  have hsm : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c :=
    FloerAnalysis.MOV.contMDiff_of_smoothEmbedding_comp hj (by rwa [show j ∘ c = γ from funext hc])
  refine ⟨c, Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) hsm
    (fun u v huv => hinj (by rw [← hc, huv, hc])) fun u => ?_, hc⟩
  obtain ⟨g, hg, hgu⟩ := hg u
  have hgj : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g ∘ j) (c u) :=
    MDifferentiableAt.comp _ ((hc u).symm ▸ hg) (hj.contMDiff.mdifferentiableAt (by simp))
  have h1 : mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun v : Circle => (v : ℂ)) u =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g ∘ j) (c u)).comp (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) c u) := by
    rw [← mfderiv_comp u hgj (hsm.mdifferentiable (by simp) u)]
    refine Filter.EventuallyEq.mfderiv_eq ?_
    filter_upwards [hgu] with v hv
    rw [comp_apply, comp_apply, hc, hv]
  have h2 : Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun v : Circle => (v : ℂ)) u) :=
    injective_mvfderiv_subtypeVal_sphere u
  rw [h1] at h2
  exact fun v w hvw => h2 (congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g ∘ j) (c u)) hvw)

omit [T2Space S] in
/-- Two smooth circles of a surface cross where a function is constant along the first and has a
derivative other than zero along the second. -/
theorem im_conj_velocity_mul_ne_zero {a b : Circle → S}
    (ha : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a) (hb : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ b)
    {s t : Circle} (hst : a s = b t) {f : S → ℝ} (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) f (a s))
    (hfa : HasDerivAt (fun θ => f (a (s * Circle.exp θ))) 0 0) {m : ℝ} (hm : m ≠ 0)
    (hfb : HasDerivAt (fun θ => f (b (t * Circle.exp θ))) m 0) :
    (conj (velocity a s) * velocity b t).im ≠ 0 := by
  have hd {c : Circle → S} (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) {u : Circle}
      (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) f (c u)) {m : ℝ}
      (hm : HasDerivAt (fun θ => f (c (u * Circle.exp θ))) m 0) :
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) f (c u) (velocity c u) = m := by
    have h0 := FloerAnalysis.MOV.mdifferentiableAt_angle hc u 0
    rw [FloerAnalysis.MOV.velocity_eq_mfderiv h0]
    have h1 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (g := f) (f := fun θ : ℝ => c (u * Circle.exp θ)) 0
      (by rwa [Circle.exp_zero, mul_one]) h0
    rw [Circle.exp_zero, mul_one, mfderiv_eq_fderiv,
      show f ∘ (fun θ : ℝ => c (u * Circle.exp θ)) = fun θ => f (c (u * Circle.exp θ)) from rfl,
      hm.hasFDerivAt.fderiv] at h1
    exact (DFunLike.congr_fun h1 (1 : ℝ)).symm.trans (one_smul ℝ m)
  have hB := hd hb (hst ▸ hf) hfb
  rw [← hst] at hB
  obtain ⟨L, hA, hB⟩ : ∃ L : ℂ →L[ℝ] ℝ, L (velocity a s) = 0 ∧ L (velocity b t) = m :=
    ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) f (a s), hd ha.contMDiff hf hfa, hB⟩
  have hA0 : velocity a s ≠ 0 :=
    (HeegaardFloer.SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp
      (ι := (id : S → S)) Topology.IsEmbedding.id contMDiff_id
      (fun x => by rw [mfderiv_id]; exact injective_id) (fun _ => rfl) ha).2 s
  intro him
  obtain ⟨r, hr⟩ : ∃ r : ℝ, conj (velocity a s) * velocity b t = r :=
    ⟨_, Complex.ext rfl (him.trans (Complex.ofReal_im _).symm)⟩
  have h1 : Complex.normSq (velocity a s) • velocity b t = r • velocity a s := by
    rw [Complex.real_smul, Complex.real_smul, ← hr, ← Complex.mul_conj]
    ring
  have h2 := congrArg L h1
  rw [map_smul, map_smul, hA, hB] at h2
  simp [hA0, hm] at h2

end Circles

/-- The equator of the unit sphere, about the first axis. -/
noncomputable def equator (u : Circle) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨planePoint u, by rw [mem_sphere_zero_iff_norm, norm_planePoint, Circle.norm_coe]⟩

/-- The equator consists of the points whose first coordinate is zero. -/
theorem exists_equator_eq {v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (h : v.1 0 = 0) :
    ∃ u, equator u = v := by
  have h1 := planePoint_planeCoord h
  refine ⟨⟨planeCoord v, mem_sphere_zero_iff_norm.2 ?_⟩, Subtype.ext h1⟩
  rw [← norm_planePoint, h1, norm_eq_of_mem_sphere]

/-- The equator is a smooth circle. -/
theorem contMDiff_equator : ContMDiff (𝓡 1) (𝓡 2) ∞ equator := by
  have h : ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      fun u => (equator u : EuclideanSpace ℝ (Fin 3)) :=
    contDiff_planePoint.contMDiff.comp Manifold.contMDiff_circle_coe
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  exact h.codRestrict_sphere fun u => (equator u).2

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {i : N → M} {G : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → N}
  {b : Bool → EuclideanSpace ℝ (Fin 3) → M}
  {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  {j : S → N}

/-- The equator of the middle sphere of a neck is an embedded circle of each embedded surface that
contains it. -/
theorem exists_equator (h : IsNeck i G b) (hj : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ j)
    (hr : ∀ u, G (0, equator u) ∈ range j) :
    ∃ a : Circle → S, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a ∧
      ∀ u, j (a u) = G (0, equator u) := by
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by simp
  refine exists_isSmoothEmbedding_of_comp hj (fun u => ?_) hr (fun u v huv => ?_) fun u => ?_
  · exact (h.contMDiffAt h0 (equator u)).comp u
      (contMDiffAt_const.prodMk (contMDiff_equator u))
  · have e : equator u = equator v := congrArg Prod.snd
      (h.injOn_neck ⟨h0, mem_univ _⟩ ⟨h0, mem_univ _⟩ huv)
    exact Subtype.ext (congrArg
      (fun v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => planeCoord v) e)
  · obtain ⟨p, hp, hpG⟩ := h.exists_coordinates h0 (equator u)
    have hsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
        fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => planeCoord q.2 := by
      have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
      exact contDiff_planeCoord.contMDiff.comp (contMDiff_coe_sphere.comp contMDiff_snd)
    refine ⟨_, (hsm.contMDiffAt.comp _ hp).mdifferentiableAt (by simp), ?_⟩
    have hc : ContinuousAt (fun u => ((0 : ℝ), equator u)) u :=
      continuousAt_const.prodMk contMDiff_equator.continuous.continuousAt
    filter_upwards [hc.eventually hpG] with v hv
    rw [comp_apply, hv]
    exact planeCoord_planePoint v

omit [T2Space S] in
/-- The equator of the middle sphere of a neck crosses a circle that runs along the neck. -/
theorem im_conj_velocity_equator_mul_ne_zero (h : IsNeck i G b) (hj : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ j)
    {a c : Circle → S} (ha : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a)
    (haG : ∀ u, j (a u) = G (0, equator u)) (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) {m : ℝ} (hm : m ≠ 0)
    (hcG : ∀ᶠ u : Circle in 𝓝 (-1), j (c u) = G (m * Complex.arg (-u), equator (-1)))
    (hac : a (-1) = c (-1)) : (conj (velocity a (-1)) * velocity c (-1)).im ≠ 0 := by
  obtain ⟨p, hp, hpG⟩ := h.exists_coordinates (show (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 by simp) (equator (-1))
  have hexp : ContinuousAt (fun θ => -1 * Circle.exp θ) 0 := by fun_prop
  have hexp' : Tendsto (fun θ => -1 * Circle.exp θ) (𝓝 0) (𝓝 (-1)) := by
    simpa using hexp.tendsto
  refine im_conj_velocity_mul_ne_zero ha hc hac (f := fun y => (p (j y)).1) ?_ ?_ hm ?_
  · have h1 : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ (p ∘ j) (a (-1)) :=
      ((haG (-1)).symm ▸ hp).comp _ (hj _)
    exact (contMDiffAt_fst.comp _ h1).mdifferentiableAt (by simp)
  · refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
    have h1 : Tendsto (fun u => ((0 : ℝ), equator u)) (𝓝 (-1)) (𝓝 (0, equator (-1))) :=
      (continuous_const.prodMk contMDiff_equator.continuous).tendsto (-1)
    filter_upwards [(h1.comp hexp').eventually hpG] with θ hθ
    rw [haG]
    exact congrArg Prod.fst hθ
  · have h1 : HasDerivAt (fun θ => m * θ) m 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul m
    refine h1.congr_of_eventuallyEq ?_
    have h2 : Tendsto (fun θ : ℝ => (m * θ, equator (-1))) (𝓝 0) (𝓝 (0, equator (-1))) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [hexp'.eventually hcG, h2.eventually hpG,
      Ioo_mem_nhds (neg_lt_zero.2 Real.pi_pos) Real.pi_pos] with θ h3 h4 h5
    have h6 : Complex.arg (-((-1 * Circle.exp θ : Circle) : ℂ)) = θ := by
      rw [neg_one_mul, Circle.coe_neg, neg_neg, Circle.arg_exp h5.1 h5.2.le]
    rw [h3, h6, h4]

section Core

variable {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))} {d ρ : ℝ}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The centres of the two balls of a neck, in the chart. -/
theorem symm_planePoint_mem_range_iff (hd : 0 < d) (ht : closedBall 0 (4 * d) ⊆ e.target) {w : ℂ}
    (hw : planePoint w ∈ e.target) :
    e.symm (planePoint w) ∈ (range fun c => mirrorBalls e d ρ c 0) ↔ w = d ∨ w = -d := by
  have h0 {c : Bool} :
      mirrorBalls e d ρ c 0 = e.symm (planePoint (bif c then (d : ℂ) else -d)) := by
    cases c <;> simp [mirrorBalls, planePoint]
  have h1 {c : Bool} : planePoint (bif c then (d : ℂ) else -d) ∈ e.target := by
    refine ht (mem_closedBall_zero_iff.2 ?_)
    rw [norm_planePoint]
    cases c <;> simp [abs_of_pos hd] <;> linarith
  have h2 {c : Bool} : mirrorBalls e d ρ c 0 = e.symm (planePoint w) ↔
      w = bif c then (d : ℂ) else -d := by
    rw [h0]
    exact ⟨fun h => (congrArg planeCoord (e.symm.injOn h1 hw h)).symm, fun h => by rw [h]⟩
  simp only [mem_range, h2, Bool.exists_bool, cond_true, cond_false, or_comm]

/-- The argument of a point of the circle from that of the opposite point. -/
theorem arg_eq_arg_neg {u : Circle} (hu : u ≠ -1) :
    Complex.arg u = Complex.arg (-u) + if Complex.arg (-u : ℂ) < 0 then Real.pi else -Real.pi := by
  have h0 : Complex.arg (-u : ℂ) ≠ 0 := fun h => hu (neg_eq_iff_eq_neg.1
    (Circle.arg_eq_zero.1 (by rwa [Circle.coe_neg])))
  conv_lhs => rw [← neg_neg (u : ℂ)]
  split_ifs with h
  · exact Complex.arg_neg_eq_arg_add_pi_of_im_neg (Complex.arg_neg_iff.1 h)
  · refine Complex.arg_neg_eq_arg_sub_pi_iff.2 ?_
    rcases (Complex.arg_nonneg_iff.1 (not_lt.1 h)).lt_or_eq with him | him
    · exact .inl him
    · exact .inr ⟨him.symm, not_le.1 fun hre => h0 (Complex.arg_eq_zero_iff.2 ⟨hre, him.symm⟩)⟩

/-- Off the point `-1` of the circle the argument is less than half a turn. -/
theorem abs_mul_arg_div_pi_lt (hd : 0 < d) {u : Circle} (hu : u ≠ -1) :
    |d * Complex.arg u / Real.pi| < d := by
  have h : |Complex.arg u| < Real.pi := by
    refine abs_lt.2 ⟨Complex.neg_pi_lt_arg u, (Complex.arg_le_pi u).lt_of_ne fun h => hu ?_⟩
    exact Circle.arg_eq_arg.1 (by rw [h, Circle.coe_neg, Circle.coe_one, Complex.arg_neg_one])
  rw [abs_div, abs_mul, abs_of_pos hd, abs_of_pos Real.pi_pos, div_lt_iff₀ Real.pi_pos]
  exact mul_lt_mul_of_pos_left h hd

/-- Every point of an open interval about zero is the scaled argument of a point of the circle. -/
theorem exists_mul_arg_div_pi_eq (hd : 0 < d) {t : ℝ} (ht : |t| < d) :
    ∃ u : Circle, u ≠ -1 ∧ d * Complex.arg u / Real.pi = t := by
  have h1 : |Real.pi * t / d| < Real.pi := by
    rw [abs_div, abs_mul, abs_of_pos hd, abs_of_pos Real.pi_pos, div_lt_iff₀ hd]
    exact mul_lt_mul_of_pos_left ht Real.pi_pos
  have h2 := Circle.arg_exp (abs_lt.1 h1).1 (abs_lt.1 h1).2.le
  refine ⟨Circle.exp (Real.pi * t / d), fun h => ?_, by rw [h2]; field_simp⟩
  rw [h, Circle.coe_neg, Circle.coe_one, Complex.arg_neg_one] at h2
  rw [← h2, abs_of_pos Real.pi_pos] at h1
  exact h1.false

omit [IsManifold (𝓡 3) ∞ N] in
/-- Near the centres of the two balls the segment between them runs along the neck. -/
theorem symm_planePoint_eq_neck (h : IsNeck i G (mirrorBalls e d ρ)) (hd : 0 < d)
    (hρ : ρ ∈ Ioo 0 (d / 2)) (ht : closedBall 0 (4 * d) ⊆ e.target) {u : Circle} (hu : u ≠ -1)
    (hs : -(d / (Real.pi * ρ)) * Complex.arg (-u) ∈ Ioo (-1 : ℝ) 1) :
    G (-(d / (Real.pi * ρ)) * Complex.arg (-u), equator (-1)) ∉ G '' ({0} ×ˢ univ) ∧
      i (G (-(d / (Real.pi * ρ)) * Complex.arg (-u), equator (-1))) =
        e.symm (planePoint ((d * Complex.arg u / Real.pi : ℝ) : ℂ)) := by
  have hc : 0 < d / (Real.pi * ρ) := div_pos hd (mul_pos Real.pi_pos hρ.1)
  have h0 : Complex.arg (-u : ℂ) ≠ 0 := fun h => hu (neg_eq_iff_eq_neg.1
    (Circle.arg_eq_zero.1 (by rwa [Circle.coe_neg])))
  have h1 := arg_eq_arg_neg hu
  have hρs : ρ * (-(d / (Real.pi * ρ)) * Complex.arg (-u)) = -(d * Complex.arg (-u) / Real.pi) := by
    have := hρ.1.ne'
    field_simp
  have hiff : 0 < -(d / (Real.pi * ρ)) * Complex.arg (-u) ↔ Complex.arg (-u : ℂ) < 0 := by
    rw [neg_mul, neg_pos]
    exact ⟨fun h => neg_of_mul_neg_right h hc.le, mul_neg_of_pos_of_neg hc⟩
  have hs0 : -(d / (Real.pi * ρ)) * Complex.arg (-u) ≠ 0 := mul_ne_zero (neg_ne_zero.2 hc.ne') h0
  obtain ⟨h2, h3⟩ := chart_neck h hd hρ ht hs hs0 (equator (-1))
  refine ⟨h.notMem_middle hs hs0 _, ?_⟩
  rw [← e.left_inv h2, h3]
  congr 1
  ext l
  fin_cases l
  · simp [equator, planePoint]
  · have h4 : (equator (-1) : EuclideanSpace ℝ (Fin 3)) 1 = -1 := by simp [equator, planePoint]
    have h5 (t : ℝ) : planePoint t 1 = t := Complex.ofReal_re t
    have := Real.pi_pos.ne'
    show (if 0 < _ then d else -d) + ρ * _ * (equator (-1) : EuclideanSpace ℝ (Fin 3)) 1 = _
    rw [hρs, h4, if_congr hiff rfl rfl]
    refine Eq.trans ?_ (h5 _).symm
    rw [h1]
    split_ifs <;> field_simp <;> ring
  · simp [equator, planePoint]

/-- **The core of a handle.**  On an embedded surface which contains the segment between the centres
of the two balls of a neck and the line of the neck between them there is an embedded circle which
runs once through both. -/
theorem exists_coreCircle [IsManifold (𝓡 3) ∞ M] [T2Space N]
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (h : IsNeck i G (mirrorBalls e d ρ)) (hd : 0 < d)
    (hρ : ρ ∈ Ioo 0 (d / 2)) (ht : closedBall 0 (4 * d) ⊆ e.target)
    (hj : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ j) (hr₀ : G (0, equator (-1)) ∈ range j)
    (hr : ∀ x ∉ G '' ({0} ×ˢ univ), ∀ t : ℝ, |t| < d → i x = e.symm (planePoint t) → x ∈ range j) :
    ∃ b : Circle → S, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b ∧
      (∀ u ≠ -1, j (b u) ∉ G '' ({0} ×ˢ univ) ∧
        i (j (b u)) = e.symm (planePoint ((d * Complex.arg u / Real.pi : ℝ) : ℂ))) ∧
      ∀ᶠ u : Circle in 𝓝 (-1),
        j (b u) = G (-(d / (Real.pi * ρ)) * Complex.arg (-u), equator (-1)) := by
  classical
  obtain ⟨k, hk, hik⟩ := h.exists_smoothInverse
  have htgt {t : ℝ} (h' : |t| < d) : planePoint t ∈ e.target :=
    ht (mem_closedBall_zero_iff.2 (by
      rw [norm_planePoint, Complex.norm_real, Real.norm_eq_abs]
      linarith))
  have hc {u : Circle} (hu : u ≠ -1) : e.symm (planePoint ((d * Complex.arg u / Real.pi : ℝ) : ℂ)) ∉
      range fun c => mirrorBalls e d ρ c 0 := fun hm => by
    have h1 := abs_mul_arg_div_pi_lt hd hu
    rcases (symm_planePoint_mem_range_iff hd ht (htgt h1)).1 hm with h2 | h2
    · rw [Complex.ofReal_inj.1 h2, abs_of_pos hd] at h1
      exact h1.false
    · rw [← Complex.ofReal_neg, Complex.ofReal_inj] at h2
      rw [h2, abs_neg, abs_of_pos hd] at h1
      exact h1.false
  let γ : Circle → N := fun u => if u = -1 then G (0, equator (-1)) else
    k (e.symm (planePoint ((d * Complex.arg u / Real.pi : ℝ) : ℂ)))
  have hγ {u : Circle} (hu : u ≠ -1) :
      γ u = k (e.symm (planePoint ((d * Complex.arg u / Real.pi : ℝ) : ℂ))) := if_neg hu
  have hγ₀ : γ (-1) = G (0, equator (-1)) := if_pos rfl
  have hslit {u : Circle} (hu : u ≠ -1) : (u : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff_arg.2 ⟨fun h => hu (Circle.arg_eq_arg.1
      (by rw [h, Circle.coe_neg, Circle.coe_one, Complex.arg_neg_one])), Circle.coe_ne_zero u⟩
  have hT : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞
      (fun u : Circle => -(d / (Real.pi * ρ)) * Complex.arg (-u)) (-1) :=
    (contDiffAt_const.mul ((Manifold.contDiffAt_arg (by simp)).comp _
      contDiff_neg.contDiffAt)).contMDiffAt.comp _ (Manifold.contMDiff_circle_coe _)
  have hnear : ∀ᶠ u : Circle in 𝓝 (-1),
      γ u = G (-(d / (Real.pi * ρ)) * Complex.arg (-u), equator (-1)) := by
    filter_upwards [hT.continuousAt.eventually (isOpen_Ioo.eventually_mem
      (show _ ∈ Ioo (-1 : ℝ) 1 by simp))] with u hu
    by_cases hu1 : u = -1
    · rw [hu1, hγ₀]
      simp
    · obtain ⟨h1, h2⟩ := symm_planePoint_eq_neck h hd hρ ht hu1 hu
      rw [hγ hu1, ← h2, (hik _ h1).2]
  have hsm : ContMDiff (𝓡 1) (𝓡 3) ∞ γ := fun u => by
    by_cases hu : u = -1
    · subst hu
      refine ContMDiffAt.congr_of_eventuallyEq (f := fun u : Circle => G
        (-(d / (Real.pi * ρ)) * Complex.arg (-u), equator (-1))) ?_ hnear
      have hT' := hT.prodMk
        (contMDiffAt_const : ContMDiffAt (𝓡 1) (𝓡 2) ∞ (fun _ : Circle => equator (-1)) (-1))
      exact ContMDiffAt.comp (g := G) (-1) (h.contMDiffAt (by simp) _) hT'
    · have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => ((d * Complex.arg z / Real.pi : ℝ) : ℂ)) u :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp _
          ((contDiffAt_const.mul (Manifold.contDiffAt_arg (hslit hu))).div_const _)
      have h2 : ContMDiffAt (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
          (fun u : Circle => planePoint ((d * Complex.arg u / Real.pi : ℝ) : ℂ)) u :=
        (contDiff_planePoint.contDiffAt.comp _ h1).contMDiffAt.comp _
          (Manifold.contMDiff_circle_coe _)
      refine ContMDiffAt.congr_of_eventuallyEq (f := fun u : Circle =>
        k (e.symm (planePoint ((d * Complex.arg u / Real.pi : ℝ) : ℂ)))) ?_ ?_
      · exact (hk _ (hc hu)).1.comp u (((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
          (e.open_target.mem_nhds (htgt (abs_mul_arg_div_pi_lt hd hu)))).comp u h2)
      · filter_upwards [isOpen_compl_singleton.mem_nhds hu] with v hv using hγ hv
  have hoff {u : Circle} (hu : u ≠ -1) : γ u ∉ G '' ({0} ×ˢ univ) ∧
      i (γ u) = e.symm (planePoint ((d * Complex.arg u / Real.pi : ℝ) : ℂ)) := by
    rw [hγ hu]
    exact (hk _ (hc hu)).2
  have hmid : γ (-1) ∈ G '' ({0} ×ˢ univ) := ⟨(0, equator (-1)), ⟨rfl, mem_univ _⟩, hγ₀.symm⟩
  have hinj : Injective γ := fun u v huv => by
    by_cases hu : u = -1 <;> by_cases hv : v = -1
    · rw [hu, hv]
    · exact absurd (huv ▸ hu ▸ hmid) (hoff hv).1
    · exact absurd (huv ▸ hv ▸ hmid) (hoff hu).1
    · have h1 := congrArg i huv
      rw [(hoff hu).2, (hoff hv).2] at h1
      have h2 := Complex.ofReal_inj.1 (congrArg planeCoord (e.symm.injOn
        (htgt (abs_mul_arg_div_pi_lt hd hu)) (htgt (abs_mul_arg_div_pi_lt hd hv)) h1))
      exact Circle.arg_eq_arg.1
        (mul_left_cancel₀ hd.ne' ((div_left_inj' Real.pi_pos.ne').1 h2))
  obtain ⟨b, hb, hbγ⟩ := exists_isSmoothEmbedding_of_comp hj hsm
    (fun u => by
      by_cases hu : u = -1
      · rwa [hu, hγ₀]
      · exact hr _ (hoff hu).1 _ (abs_mul_arg_div_pi_lt hd hu) (hoff hu).2) hinj fun u => by
    by_cases hu : u = -1
    · subst hu
      obtain ⟨p, hp, hpG⟩ := h.exists_coordinates (show (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 by simp)
        (equator (-1))
      have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞
          fun t : ℝ => ((-1 * Circle.exp (-(Real.pi * ρ / d) * t) : Circle) : ℂ) :=
        Manifold.contMDiff_circle_coe.comp (contMDiff_const.mul
          (contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff))
      refine ⟨_, ((h1.comp contMDiff_fst).contMDiffAt.comp _
        (hγ₀.symm ▸ hp)).mdifferentiableAt (by simp), ?_⟩
      have h2 : ContinuousAt
          (fun u : Circle => (-(d / (Real.pi * ρ)) * Complex.arg (-u), equator (-1))) (-1) :=
        hT.continuousAt.prodMk continuousAt_const
      filter_upwards [hnear, h2.eventually (by simpa using hpG)] with u hu hpu
      have h3 : -(Real.pi * ρ / d) * (-(d / (Real.pi * ρ)) * Complex.arg (-u)) =
          Complex.arg ((-u : Circle) : ℂ) := by
        have := hρ.1.ne'
        rw [Circle.coe_neg]
        field_simp
      rw [comp_apply, hu, hpu, comp_apply, h3, Circle.exp_arg, neg_one_mul, neg_neg]
    · have h1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
          fun z : ℂ => (Circle.exp (Real.pi / d * z.re) : ℂ) :=
        Manifold.contMDiff_circle_coe.comp
          (contMDiff_circleExp.comp (contDiff_const.mul Complex.reCLM.contDiff).contMDiff)
      have h2 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ i (γ u) :=
        (h.isLocalDiffeomorphOn ⟨γ u, (hoff hu).1⟩).contMDiffAt
      have h3 : i (γ u) ∈ e.source :=
        (hoff hu).2 ▸ e.map_target (htgt (abs_mul_arg_div_pi_lt hd hu))
      refine ⟨_, ((h1.comp contDiff_planeCoord.contMDiff).contMDiffAt.comp _
        ((contMDiffAt_of_mem_maximalAtlas he h3).comp _ h2)).mdifferentiableAt (by simp), ?_⟩
      filter_upwards [isOpen_compl_singleton.mem_nhds hu] with v hv
      simp only [comp_apply]
      rw [(hoff hv).2, e.right_inv (htgt (abs_mul_arg_div_pi_lt hd hv)), planeCoord_planePoint,
        Complex.ofReal_re, show Real.pi / d * (d * Complex.arg v / Real.pi) = Complex.arg v by
          field_simp, Circle.exp_arg]
  refine ⟨b, hb, fun u hu => hbγ u ▸ hoff hu, ?_⟩
  filter_upwards [hnear] with u hu
  rw [hbγ, hu]

end Core

end FurtherProofs.InvolutiveCobordism
