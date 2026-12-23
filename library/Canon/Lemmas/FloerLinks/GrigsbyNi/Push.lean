/-
Horizontal pushes of the cylinder over the disc.
-/
import Canon.Lemmas.Knot.TangleClosure.Existence
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Horizontal pushes of the cylinder

A displacement `g` of the horizontal coordinate which is a contraction in it and vanishes outside
the open disc and at the heights `0` and `1` gives the isotopy `(z, t) ↦ (z + u g (z, t), t)` of
`D × I` fixing the boundary, and so moves every tangle to a tangle isotopic to it relative to the
boundary.

## Main results

* `FloerLinks.GrigsbyNi.IsPush.bijective`: the maps of the isotopy are bijections.
* `FloerLinks.GrigsbyNi.IsPush.exists_pushed`: the pushed tangle.
-/

open Set Metric Topology Filter
open scoped ContDiff

noncomputable section

namespace FloerLinks

namespace GrigsbyNi

open Knot

/-- A horizontal displacement: smooth, a contraction in the horizontal coordinate, zero outside
the open disc and at the two end heights. -/
structure IsPush (g : ℂ × ℝ → ℂ) (K : NNReal) : Prop where
  contDiff : ContDiff ℝ ∞ g
  lt_one : K < 1
  lipschitz : ∀ t, LipschitzWith K fun z => g (z, t)
  zero_outside : ∀ z t, 1 ≤ ‖z‖ → g (z, t) = 0
  zero_bottom : ∀ z, g (z, 0) = 0
  zero_top : ∀ z, g (z, 1) = 0

/-- The map that pushes a point by `u` times the displacement. -/
def pushMap (g : ℂ × ℝ → ℂ) (u : ℝ) (p : ℂ × ℝ) : ℂ × ℝ := (p.1 + u • g p, p.2)

namespace IsPush

variable {g : ℂ × ℝ → ℂ} {K : NNReal} (hg : IsPush g K) {u : ℝ} (hu : |u| ≤ 1)

include hg in
/-- The pushes are smooth in the parameter and the point. -/
theorem contDiff_pushMap_prod :
    ContDiff ℝ ∞ fun q : (ℂ × ℝ) × ℝ => pushMap g q.2 q.1 :=
  ((contDiff_fst.comp contDiff_fst).add (contDiff_snd.smul (hg.contDiff.comp contDiff_fst))).prodMk
    (contDiff_snd.comp contDiff_fst)

include hg in
/-- A push is smooth. -/
theorem contDiff_pushMap (u : ℝ) : ContDiff ℝ ∞ (pushMap g u) :=
  hg.contDiff_pushMap_prod.comp (contDiff_id.prodMk contDiff_const)

include hg hu in
/-- The displacement of one push at one height is a contraction. -/
theorem contracting (t : ℝ) (w : ℂ) : ContractingWith K fun z => w - u • g (z, t) := by
  refine ⟨hg.lt_one, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  calc ‖w - u • g (a, t) - (w - u • g (b, t))‖ = |u| * ‖g (b, t) - g (a, t)‖ := by
        rw [sub_sub_sub_cancel_left, ← smul_sub, norm_smul, Real.norm_eq_abs]
    _ ≤ 1 * ‖g (b, t) - g (a, t)‖ := by gcongr
    _ ≤ K * ‖a - b‖ := by
        rw [one_mul, norm_sub_rev a b]
        exact (hg.lipschitz t).norm_sub_le b a

include hg hu in
/-- A push is a bijection of space. -/
theorem bijective : Function.Bijective (pushMap g u) := by
  refine ⟨fun p q h => ?_, fun p => ?_⟩
  · obtain ⟨a, t⟩ := p
    obtain ⟨b, t'⟩ := q
    obtain rfl : t = t' := congrArg Prod.snd h
    have h1 : a + u • g (a, t) = b + u • g (b, t) := congrArg Prod.fst h
    have hc := hg.contracting hu t (a + u • g (a, t))
    have ha : Function.IsFixedPt (fun z => a + u • g (a, t) - u • g (z, t)) a :=
      add_sub_cancel_right a _
    have hb : Function.IsFixedPt (fun z => a + u • g (a, t) - u • g (z, t)) b := by
      show a + u • g (a, t) - u • g (b, t) = b
      rw [h1, add_sub_cancel_right]
    exact Prod.ext (hc.fixedPoint_unique' ha hb) rfl
  · obtain ⟨w, t⟩ := p
    have hc := hg.contracting hu t w
    refine ⟨(hc.fixedPoint, t), Prod.ext ?_ rfl⟩
    have h := hc.fixedPoint_isFixedPt
    exact eq_sub_iff_add_eq.1 h.symm

include hg hu in
/-- The differential of a push has trivial kernel. -/
theorem fderiv_eq_zero {p v : ℂ × ℝ} (h : fderiv ℝ (pushMap g u) p v = 0) : v = 0 := by
  have hgd : DifferentiableAt ℝ g p := hg.contDiff.differentiable (by simp) p
  have hd : HasFDerivAt (pushMap g u)
      ((ContinuousLinearMap.fst ℝ ℂ ℝ + u • fderiv ℝ g p).prod
        (ContinuousLinearMap.snd ℝ ℂ ℝ)) p :=
    (hasFDerivAt_fst.add (hgd.hasFDerivAt.const_smul u)).prodMk hasFDerivAt_snd
  rw [hd.fderiv] at h
  obtain ⟨w, s⟩ := v
  have hs : s = 0 := congrArg Prod.snd h
  subst hs
  have hw : w + u • fderiv ℝ g p (w, 0) = 0 := congrArg Prod.fst h
  have hsl : HasFDerivAt (fun z => g (z, p.2))
      ((fderiv ℝ g p).comp (ContinuousLinearMap.inl ℝ ℂ ℝ)) p.1 :=
    hgd.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)
  have hb := hsl.le_of_lipschitz (hg.lipschitz p.2)
  have hK : ‖fderiv ℝ g p (w, 0)‖ ≤ K * ‖w‖ :=
    (((fderiv ℝ g p).comp (ContinuousLinearMap.inl ℝ ℂ ℝ)).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg w))
  have hn : ‖w‖ ≤ K * ‖w‖ :=
    calc ‖w‖ = |u| * ‖fderiv ℝ g p (w, 0)‖ := by
          rw [eq_neg_of_add_eq_zero_left hw, norm_neg, norm_smul, Real.norm_eq_abs,
            ← eq_neg_of_add_eq_zero_left hw]
      _ ≤ 1 * ‖fderiv ℝ g p (w, 0)‖ := by gcongr
      _ ≤ K * ‖w‖ := by rwa [one_mul]
  have hK1 : (K : ℝ) < 1 := hg.lt_one
  have : ‖w‖ = 0 := by nlinarith [norm_nonneg w]
  exact Prod.ext (norm_eq_zero.1 this) rfl

include hg hu in
/-- The differential of a push is an isomorphism. -/
theorem exists_hasStrictFDerivAt (p : ℂ × ℝ) :
    ∃ e : (ℂ × ℝ) ≃L[ℝ] ℂ × ℝ, HasStrictFDerivAt (pushMap g u) (e : (ℂ × ℝ) →L[ℝ] ℂ × ℝ) p := by
  have hinj : Function.Injective (fderiv ℝ (pushMap g u) p : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun v hv => hg.fderiv_eq_zero hu hv
  refine ⟨(LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv, ?_⟩
  exact ((hg.contDiff_pushMap u).contDiffAt.hasStrictFDerivAt (by simp)).congr_fderiv
    (DFunLike.ext _ _ fun _ => rfl)

include hg hu in
/-- A push carries the cylinder to itself. -/
theorem mapsTo_cylinder : MapsTo (pushMap g u) cylinder cylinder := by
  rintro ⟨z, t⟩ ⟨hz, ht⟩
  refine ⟨mem_closedBall_zero_iff.2 ?_, ht⟩
  rcases le_or_gt 1 ‖z‖ with h | h
  · simpa [pushMap, hg.zero_outside z t h] using mem_closedBall_zero_iff.1 hz
  by_contra hc
  have hc' : 1 < ‖z + u • g (z, t)‖ := not_le.1 hc
  have he : pushMap g u (z + u • g (z, t), t) = pushMap g u (z, t) := by
    show (z + u • g (z, t) + u • g (z + u • g (z, t), t), t) = (z + u • g (z, t), t)
    rw [hg.zero_outside _ t hc'.le, smul_zero, add_zero]
  have hzz : z + u • g (z, t) = z := congrArg Prod.fst ((hg.bijective hu).1 he)
  rw [hzz] at hc'
  linarith

include hg in
/-- The inverse of a push carries the cylinder to itself. -/
theorem mem_cylinder_of_pushMap_mem {p : ℂ × ℝ} (hp : pushMap g u p ∈ cylinder) :
    p ∈ cylinder := by
  obtain ⟨z, t⟩ := p
  refine ⟨mem_closedBall_zero_iff.2 ?_, hp.2⟩
  by_contra hc
  have h := mem_closedBall_zero_iff.1 hp.1
  simp [pushMap, hg.zero_outside z t (not_le.1 hc).le] at h
  exact hc h

include hg hu in
/-- A push carries the open disc times the line to itself. -/
theorem norm_lt_one {p : ℂ × ℝ} (hp : ‖p.1‖ < 1) : ‖(pushMap g u p).1‖ < 1 := by
  by_contra hc
  have hc' : 1 ≤ ‖(pushMap g u p).1‖ := not_lt.1 hc
  have he : pushMap g u (pushMap g u p) = pushMap g u p := by
    show ((pushMap g u p).1 + u • g ((pushMap g u p).1, p.2), p.2) = _
    rw [hg.zero_outside _ p.2 hc', smul_zero, add_zero]
    rfl
  rw [(hg.bijective hu).1 he] at hc'
  linarith

include hg hu in
/-- **A push is a diffeomorphism of the cylinder.** -/
theorem isCylinderDiffeomorphism :
    BalancedTangle.IsCylinderDiffeomorphism (pushMap g u) := by
  choose e he using hg.exists_hasStrictFDerivAt hu
  let Φ : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) := (Equiv.ofBijective _ (hg.bijective hu)).toHomeomorphOfContinuousOpen
    (hg.contDiff_pushMap u).continuous (isOpenMap_of_hasStrictFDerivAt_equiv he)
  have hΦ : ContDiff ℝ ∞ (Φ.symm : ℂ × ℝ → ℂ × ℝ) :=
    Φ.contDiff_symm (fun a => (he a).hasFDerivAt) (hg.contDiff_pushMap u)
  refine ⟨(hg.contDiff_pushMap u).contDiffOn, hg.mapsTo_cylinder hu, Φ.symm, hΦ.contDiffOn,
    fun p hp => hg.mem_cylinder_of_pushMap_mem (u := u) ?_,
    fun p _ => Φ.symm_apply_apply p, fun p _ => Φ.apply_symm_apply p⟩
  rw [show pushMap g u (Φ.symm p) = p from Φ.apply_symm_apply p]
  exact hp

include hg in
/-- The pushes fix the boundary of the cylinder. -/
theorem pushMap_eq_self {p : ℂ × ℝ} (hp : p ∈ cylinder \ openCylinder) (u : ℝ) :
    pushMap g u p = p := by
  obtain ⟨z, t⟩ := p
  obtain ⟨⟨-, ht⟩, hno⟩ := hp
  have h0 : g (z, t) = 0 := by
    rcases le_or_gt 1 ‖z‖ with h | h
    · exact hg.zero_outside z t h
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · obtain rfl : 0 = t := h0
      exact hg.zero_bottom z
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · obtain rfl : t = 1 := h1
      exact hg.zero_top z
    exact absurd ⟨mem_ball_zero_iff.2 h, h0, h1⟩ hno
  simp [pushMap, h0]

include hg hu in
/-- The velocity of a pushed curve does not vanish where that of the curve does not. -/
theorem deriv_comp_ne_zero {γ : ℝ → ℂ × ℝ} {t : ℝ} (hγ : DifferentiableAt ℝ γ t)
    (h : deriv γ t ≠ 0) : deriv (fun s => pushMap g u (γ s)) t ≠ 0 := by
  have hc : deriv (fun s => pushMap g u (γ s)) t =
      fderiv ℝ (pushMap g u) (γ t) (deriv γ t) :=
    fderiv_comp_deriv t ((hg.contDiff_pushMap u).differentiable (by simp) _) hγ
  exact fun h0 => h (hg.fderiv_eq_zero hu (hc ▸ h0))

include hg in
/-- **The pushed tangle** is isotopic to the tangle relative to the boundary. -/
theorem exists_pushed {n c : ℕ} (T : BalancedTangle n c) :
    ∃ T' : BalancedTangle n c, T.IsotopicRelBoundary T' ∧
      (∀ i t, T'.arc i t = pushMap g 1 (T.arc i t)) ∧
      ∀ j t, T'.circle j t = pushMap g 1 (T.circle j t) := by
  have h1 : |(1 : ℝ)| ≤ 1 := (abs_one).le
  have hf := hg.contDiff_pushMap 1
  have hend : ∀ p ∈ endDiscs, pushMap g 1 p = p := fun p hp =>
    hg.pushMap_eq_self ⟨endDiscs_subset_cylinder hp,
      fun ho => notMem_endDiscs_of_mem_openCylinder ho hp⟩ 1
  have hopen : ∀ p ∈ openCylinder, pushMap g 1 p ∈ openCylinder := fun p hp =>
    ⟨mem_ball_zero_iff.2 (hg.norm_lt_one h1 (mem_ball_zero_iff.1 hp.1)), hp.2⟩
  have hsnd : ∀ (γ : ℝ → ℂ × ℝ) (t : ℝ), Differentiable ℝ γ →
      (deriv (fun s => pushMap g 1 (γ s)) t).2 = (deriv γ t).2 := fun γ t hγ => by
    have a : HasDerivAt (fun s => (γ s).2) (deriv γ t).2 t :=
      (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ t).hasDerivAt
    have hc : HasDerivAt (fun s => pushMap g 1 (γ s)) (deriv (fun s => pushMap g 1 (γ s)) t) t :=
      (((hf.differentiable (by simp)).comp hγ) t).hasDerivAt
    have b : HasDerivAt (fun s => (γ s).2) (deriv (fun s => pushMap g 1 (γ s)) t).2 t :=
      HasFDerivAt.comp_hasDerivAt (f := fun s => pushMap g 1 (γ s)) t
        (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt hc
    exact b.unique a
  let T' : BalancedTangle n c :=
    { arc := fun i t => pushMap g 1 (T.arc i t)
      circle := fun j t => pushMap g 1 (T.circle j t)
      arc_contDiff := fun i => hf.comp (T.arc_contDiff i)
      circle_contDiff := fun j => hf.comp (T.circle_contDiff j)
      circle_periodic := fun j t => congrArg (pushMap g 1) (T.circle_periodic j t)
      arc_deriv_ne_zero := fun i t ht => hg.deriv_comp_ne_zero h1
        ((T.arc_contDiff i).differentiable (by simp) t) (T.arc_deriv_ne_zero i t ht)
      circle_deriv_ne_zero := fun j t => hg.deriv_comp_ne_zero h1
        ((T.circle_contDiff j).differentiable (by simp) t) (T.circle_deriv_ne_zero j t)
      arc_injective := fun i i' t ht t' ht' h =>
        T.arc_injective i i' t ht t' ht' ((hg.bijective h1).1 h)
      circle_injective := fun j j' t ht t' ht' h =>
        T.circle_injective j j' t ht t' ht' ((hg.bijective h1).1 h)
      arc_ne_circle := fun i j t ht t' h => T.arc_ne_circle i j t ht t' ((hg.bijective h1).1 h)
      arc_mem_openCylinder := fun i t ht => hopen _ (T.arc_mem_openCylinder i t ht)
      circle_mem_openCylinder := fun j t => hopen _ (T.circle_mem_openCylinder j t)
      arc_zero_mem := fun i => (hend _ (T.arc_zero_mem i)).symm ▸ T.arc_zero_mem i
      arc_one_mem := fun i => (hend _ (T.arc_one_mem i)).symm ▸ T.arc_one_mem i
      arc_zero_transverse := fun i => by
        show (deriv (fun t => pushMap g 1 (T.arc i t)) 0).2 ≠ 0
        rw [hsnd _ 0 ((T.arc_contDiff i).differentiable (by simp))]
        exact T.arc_zero_transverse i
      arc_one_transverse := fun i => by
        show (deriv (fun t => pushMap g 1 (T.arc i t)) 1).2 ≠ 0
        rw [hsnd _ 1 ((T.arc_contDiff i).differentiable (by simp))]
        exact T.arc_one_transverse i
      balanced := T.balanced }
  refine ⟨T', ⟨fun q => pushMap g q.2 q.1, hg.contDiff_pushMap_prod.contDiffOn, fun u hu => ?_,
    fun x _ => by simp [pushMap], fun u _ x hx => hg.pushMap_eq_self hx u, ?_⟩,
    fun i t => rfl, fun j t => rfl⟩
  · exact hg.isCylinderDiffeomorphism (abs_le.2 ⟨by linarith [hu.1], hu.2⟩)
  · simp only [BalancedTangle.carrier, image_union, image_iUnion, image_image, T']
    congr 1
    refine iUnion_congr fun j => ?_
    rw [← range_comp]
    rfl

end IsPush

end GrigsbyNi

end FloerLinks
