/-
The change of the solid angle of a moving closed curve.
-/
import Canon.Lemmas.GordonLitherland.Increments
import Canon.Lemmas.Knot.GaussFormula

/-!
# The solid angle of a moving curve

The solid angle of a closed curve that moves continuously, together with its velocity, depends
continuously on the time and on the point from which it is seen, as long as the curve misses the
point.  So the increase of the solid angle while the curve moves is a continuous real function of
the point.  A translation of the curve is a translation of the point.

## Main results

* `Knot.continuousOn_solidAngleAt_family`.
* `AddCircle.continuousOn_liftIncrease`: continuous dependence of the increase on a parameter.
* `Knot.solidAngleAt_add_const`.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace AddCircle

variable {p : ℝ} [hp : Fact (0 < p)]

/-- The increase over an interval depends continuously on a parameter. -/
theorem continuousOn_liftIncrease {E : Type*} [TopologicalSpace E] {H : ℝ → E → AddCircle p}
    {a b : ℝ} {X : Set E}
    (hH : ContinuousOn (fun q : ℝ × E => H q.1 q.2) (uIcc a b ×ˢ X)) :
    ContinuousOn (fun x => liftIncrease (fun s => H s x) a b) X := by
  intro x₀ hx₀
  set σ : AddCircle p → ℝ := fun y => (equivIco p (-(p / 2)) y : ℝ) with hσdef
  have hcoe : ∀ y, (σ y : AddCircle p) = y := fun y =>
    (equivIco p (-(p / 2))).symm_apply_apply y
  have hpos : (0 : ℝ) ∈ Ico (-(p / 2)) (-(p / 2) + p) :=
    ⟨by linarith [hp.out], by linarith [hp.out]⟩
  have hσ0 : σ 0 = 0 := by
    have := congrArg Subtype.val (equivIco_coe_eq (p := p) hpos)
    simpa [hσdef] using this
  have hmem : Metric.ball (0 : AddCircle p) (p / 2) ∈ 𝓝 (0 : AddCircle p) :=
    Metric.ball_mem_nhds _ (half_pos hp.out)
  have hσc : ∀ y ∈ Metric.ball (0 : AddCircle p) (p / 2), ContinuousAt σ y := fun y hy => by
    refine continuous_subtype_val.continuousAt.comp (continuousAt_equivIco p _ fun h => ?_)
    rw [Metric.mem_ball, dist_zero_right, h,
      (AddCircle.norm_coe_eq_abs_iff p hp.out.ne').2 (by
        rw [abs_neg, abs_of_pos (half_pos hp.out), abs_of_pos hp.out]),
      abs_neg, abs_of_pos (half_pos hp.out)] at hy
    exact lt_irrefl _ hy
  -- near the point the difference of the functions is small, uniformly in the parameter
  have hev : ∀ᶠ x in 𝓝[X] x₀, ∀ s ∈ uIcc a b,
      H s x - H s x₀ ∈ Metric.ball (0 : AddCircle p) (p / 2) := by
    refine isCompact_uIcc.induction_on (p := fun T => ∀ᶠ x in 𝓝[X] x₀, ∀ s ∈ T,
        H s x - H s x₀ ∈ Metric.ball (0 : AddCircle p) (p / 2)) (by simp)
      (fun T T' hTT h => h.mono fun x hx s hs => hx s (hTT hs))
      (fun T T' h h' => (h.and h').mono fun x hx s hs => hs.elim (hx.1 s) (hx.2 s))
      fun s hs => ?_
    have h1 : Tendsto (fun z : E × ℝ => H z.2 z.1) ((𝓝[X] x₀) ×ˢ 𝓝[uIcc a b] s)
        (𝓝 (H s x₀)) := by
      rw [← nhdsWithin_prod_eq]
      exact ContinuousWithinAt.comp (g := fun q : ℝ × E => H q.1 q.2)
        (f := fun z : E × ℝ => (z.2, z.1)) (x := (x₀, s)) (s := X ×ˢ uIcc a b)
        (t := uIcc a b ×ˢ X) (hH (s, x₀) ⟨hs, hx₀⟩)
        (continuous_snd.prodMk continuous_fst).continuousWithinAt fun z hz => ⟨hz.2, hz.1⟩
    have h2 : Tendsto (fun z : E × ℝ => H z.2 x₀) ((𝓝[X] x₀) ×ˢ 𝓝[uIcc a b] s)
        (𝓝 (H s x₀)) := by
      have hs0 : ContinuousWithinAt (fun s => H s x₀) (uIcc a b) s :=
        (hH (s, x₀) ⟨hs, hx₀⟩).comp (f := fun s => (s, x₀))
          (continuous_id.prodMk continuous_const).continuousWithinAt fun z hz => ⟨hz, hx₀⟩
      exact hs0.tendsto.comp tendsto_snd
    have h3 := (h1.sub h2).eventually (show Metric.ball (0 : AddCircle p) (p / 2) ∈
      𝓝 (H s x₀ - H s x₀) by rwa [sub_self])
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 h3
    exact ⟨{s | pb s}, hpb, hpa.mono fun x hx s hs => hab hx hs⟩
  have hDc : ∀ x ∈ X, ContinuousOn (fun s => H s x) (uIcc a b) := fun x hx =>
    hH.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs => ⟨hs, hx⟩
  have key : ∀ᶠ x in 𝓝[X] x₀, liftIncrease (fun s => H s x) a b =
      liftIncrease (fun s => H s x₀) a b + (σ (H b x - H b x₀) - σ (H a x - H a x₀)) := by
    filter_upwards [hev, self_mem_nhdsWithin] with x hx hxX
    have hd : ContinuousOn (fun s => H s x - H s x₀) (uIcc a b) := (hDc x hxX).sub (hDc x₀ hx₀)
    rw [← liftIncrease_eq (Φ := fun s => H s x - H s x₀) (c := 0)
      (θ := fun s => σ (H s x - H s x₀))
      (fun s hs => (hσc _ (hx s hs)).comp_continuousWithinAt
        (f := fun s => H s x - H s x₀) (hd s hs)) (fun s _ => by rw [hcoe, add_zero]),
      ← liftIncrease_add (hDc x₀ hx₀) hd]
    simp only [add_sub_cancel]
  refine ContinuousWithinAt.congr_of_eventuallyEq ?_ key (key.self_of_nhdsWithin hx₀)
  have hat : ∀ s ∈ uIcc a b, ContinuousWithinAt (fun x => σ (H s x - H s x₀)) X x₀ := fun s hs =>
    ContinuousAt.comp_continuousWithinAt (g := σ) (f := fun x => H s x - H s x₀)
      (by rw [sub_self]; exact hσc 0 (Metric.mem_ball_self (half_pos hp.out)))
      (((hH.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx =>
        ⟨hs, hx⟩ : ContinuousOn (fun x => H s x) X) x₀ hx₀).sub continuousWithinAt_const)
  exact continuousWithinAt_const.add ((hat b right_mem_uIcc).sub (hat a left_mem_uIcc))

end AddCircle

namespace Knot

open GaussLinking

/-- The solid angle of a closed curve that moves continuously with its velocity is continuous in
the time and the point, as long as the curve misses the point. -/
theorem continuousOn_solidAngleAt_family {Z : Type*} [TopologicalSpace Z]
    {Γ : Z → ℝ → EuclideanSpace ℝ (Fin 3)} (hd : ∀ z, ContDiff ℝ 1 (Γ z))
    (hp : ∀ z, Function.Periodic (Γ z) (2 * Real.pi))
    (hc : Continuous fun q : Z × ℝ => Γ q.1 q.2)
    (hc' : Continuous fun q : Z × ℝ => deriv (Γ q.1) q.2) :
    ContinuousOn (fun q : Z × EuclideanSpace ℝ (Fin 3) => solidAngleAt (Γ q.1) q.2)
      {q | ∀ u, Γ q.1 u ≠ q.2} := by
  rintro ⟨z₀, x₀⟩ hq₀
  set K : Z → ℝ → ℝ × ℝ × ℝ := fun z u => coords3 (Γ z u) with hK
  have hKd : ∀ z, ContDiff ℝ 1 (K z) := fun z => coords3.contDiff.comp (hd z)
  have hK' : ∀ z u, deriv (K z) u = coords3 (deriv (Γ z) u) := fun z u =>
    (coords3.hasFDerivAt.comp_hasDerivAt u
      ((hd z).differentiable one_ne_zero u).hasDerivAt).deriv
  obtain ⟨n, hn, hg, -, -⟩ := exists_good_direction (x := fun u => K z₀ u - coords3 x₀)
    ((hKd z₀).sub contDiff_const)
    (fun u => sub_ne_zero.2 fun h => hq₀ u (coords3_injective h)) dot3_e₁ dot3_e₁
  set U : Set (Z × EuclideanSpace ℝ (Fin 3)) := {q | ∀ u,
    0 < Real.sqrt (dot3 (K q.1 u - coords3 q.2) (K q.1 u - coords3 q.2)) +
      dot3 n (K q.1 u - coords3 q.2)} with hU
  have hr : Continuous fun w : (Z × EuclideanSpace ℝ (Fin 3)) × ℝ =>
      K w.1.1 w.2 - coords3 w.1.2 :=
    (coords3.continuous.comp (hc.comp ((continuous_fst.comp continuous_fst).prodMk
      continuous_snd))).sub (coords3.continuous.comp (continuous_snd.comp continuous_fst))
  have hUn : U ∈ 𝓝 (z₀, x₀) := by
    have hF : Continuous fun w : (Z × EuclideanSpace ℝ (Fin 3)) × ℝ =>
        Real.sqrt (dot3 (K w.1.1 w.2 - coords3 w.1.2) (K w.1.1 w.2 - coords3 w.1.2)) +
          dot3 n (K w.1.1 w.2 - coords3 w.1.2) :=
      (Real.continuous_sqrt.comp (continuous_dot3 hr hr)).add
        (continuous_dot3 continuous_const hr)
    have hev : ∀ᶠ q in 𝓝 (z₀, x₀), ∀ u ∈ Icc (0 : ℝ) (2 * Real.pi),
        0 < Real.sqrt (dot3 (K q.1 u - coords3 q.2) (K q.1 u - coords3 q.2)) +
          dot3 n (K q.1 u - coords3 q.2) :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun u _ =>
        hF.continuousAt.eventually (lt_mem_nhds (hg u))
    filter_upwards [hev] with q hq u
    obtain ⟨u', hu', he⟩ := (hp q.1).exists_mem_Ico₀ Real.two_pi_pos u
    have : K q.1 u = K q.1 u' := congrArg coords3 he
    rw [this]
    exact hq u' (Ico_subset_Icc_self hu')
  have hcont : ContinuousOn (fun q : Z × EuclideanSpace ℝ (Fin 3) =>
      ∫ u in (0 : ℝ)..2 * Real.pi, monopole n (K q.1 u - coords3 q.2) (deriv (K q.1) u)) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : U) u => monopole n (K q.1.1 u - coords3 q.1.2) (deriv (K q.1.1) u)) ?_ 0 _
    refine continuous_monopole (α := U × ℝ)
      (r := fun w => K w.1.1.1 w.2 - coords3 w.1.1.2)
      (hr.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
      ?_ fun w => w.1.2 w.2
    simp only [hK']
    exact coords3.continuous.comp (hc'.comp ((continuous_fst.comp (continuous_subtype_val.comp
      continuous_fst)).prodMk continuous_snd))
  refine (((AddCircle.continuous_mk' (4 * Real.pi)).comp_continuousOn hcont).continuousAt
    hUn).congr ?_ |>.continuousWithinAt
  filter_upwards [hUn] with q hq
  exact (solidAngle_eq_coe (hKd q.1) (congrArg coords3 (hp q.1).eq) hn hq).symm

/-- A translation of the curve is a translation of the point it is seen from. -/
theorem solidAngleAt_add_const (C : ℝ → EuclideanSpace ℝ (Fin 3))
    (a x : EuclideanSpace ℝ (Fin 3)) :
    solidAngleAt (fun u => C u + a) x = solidAngleAt C (x - a) := by
  have he : ∀ u, coords3 (C u + a) - coords3 x = coords3 (C u) - coords3 (x - a) := fun u => by
    simp only [map_add, map_sub]
    abel
  have hd : deriv (fun u => coords3 (C u + a)) = deriv fun u => coords3 (C u) := by
    funext u
    simp only [map_add, deriv_add_const]
  classical
  let G : (ℝ → ℝ × ℝ × ℝ) → (ℝ → ℝ × ℝ × ℝ) → AddCircle (4 * Real.pi) := fun r ξ =>
    if h : ∃ n : ℝ × ℝ × ℝ, dot3 n n = 1 ∧
        ∀ u, 0 < Real.sqrt (dot3 (r u) (r u)) + dot3 n (r u) then
      ((∫ u in (0 : ℝ)..2 * Real.pi, monopole h.choose (r u) (ξ u) : ℝ) :
        AddCircle (4 * Real.pi))
    else 0
  calc solidAngleAt (fun u => C u + a) x
      = G (fun u => coords3 (C u + a) - coords3 x) (deriv fun u => coords3 (C u + a)) := rfl
    _ = G (fun u => coords3 (C u) - coords3 (x - a)) (deriv fun u => coords3 (C u)) := by
      rw [funext he, hd]
    _ = solidAngleAt C (x - a) := rfl

end Knot
