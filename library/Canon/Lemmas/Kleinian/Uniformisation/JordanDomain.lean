/-
Carathéodory extension for Jordan domains of the Riemann sphere.
-/
import Canon.Lemmas.Kleinian.Uniformisation.JordanSphere
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv
import Canon.Lemmas.Port.Topology.Plane.Caratheodory

/-!
# Boundary extension of Riemann maps onto Jordan domains of the sphere

A biholomorphic bijection of the upper half-plane onto a complementary domain of a Jordan curve
of the sphere, the domain lying in the plane, extends to a homeomorphism of the completed closed
half-plane onto the closed domain, the completed real line going onto the curve.  An inversion centred in the
other domain makes the domain bounded; there Carathéodory's theorem extends the map, read on the
disc through the Cayley transformation, to the closed disc.

## Main statements

* `Kleinian.Uniformisation.differentiableOn_invFunOn`: the inverse of an injective holomorphic
  function is holomorphic.
* `Kleinian.Uniformisation.exists_riemann_extension`: the extension.
-/

open Set Metric Topology Complex
open scoped MatrixGroups OnePoint

noncomputable section

namespace Kleinian.Uniformisation

/-- The inverse of an injective holomorphic function on an open set is holomorphic. -/
theorem differentiableOn_invFunOn {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) :
    DifferentiableOn ℂ (Function.invFunOn f U) (f '' U) := by
  rintro _ ⟨z, hz, rfl⟩
  have hs : HasStrictDerivAt f (deriv f z) z := by
    have h := (hf.analyticAt (hU.mem_nhds hz)).hasStrictFDerivAt.hasStrictDerivAt
    simpa using h
  have hne := StableMappingClass.Moduli.deriv_ne_zero_of_injOn hU hf hinj hz
  set g := HasStrictFDerivAt.localInverse f _ _ (hs.hasStrictFDerivAt_equiv hne) with hg
  have hgd : HasStrictDerivAt g (deriv f z)⁻¹ (f z) := hs.to_localInverse hne
  have hgz : g (f z) = z := HasStrictFDerivAt.localInverse_apply_image _
  have h1 : ∀ᶠ y in 𝓝 (f z), g y ∈ U :=
    hgd.hasDerivAt.continuousAt.preimage_mem_nhds (by rw [hgz]; exact hU.mem_nhds hz)
  have h2 : ∀ᶠ y in 𝓝 (f z), f (g y) = y :=
    HasStrictFDerivAt.eventually_right_inverse _
  refine (hgd.hasDerivAt.differentiableAt.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [h1, h2] with y hy1 hy2
  conv_lhs => rw [← hy2]
  exact hinj.leftInvOn_invFunOn hy1

/-- **Carathéodory extension on the sphere**: a biholomorphic bijection of the upper half-plane
onto an open set of the plane off a Jordan curve of the sphere, whose frontier
lies in the curve, extends to a continuous injection of the completed closed half-plane that
carries the completed real line onto the curve and has the closed domain as image. -/
theorem exists_riemann_extension {J : Set (OnePoint ℂ)} (hJ : Surface.IsSimpleClosedCurve J)
    {W : Set ℂ} (hWo : IsOpen W) (hd : ∀ z ∈ W, (z : OnePoint ℂ) ∉ J)
    (hfr : frontier ((↑) '' W) ⊆ J) {R : ℂ → ℂ} (hR : DifferentiableOn ℂ R {z | 0 < z.im})
    (hbij : BijOn R {z | 0 < z.im} W) :
    ∃ F : OnePoint ℂ → OnePoint ℂ, ContinuousOn F closedUpper ∧ InjOn F closedUpper ∧
      (∀ z : ℂ, 0 < z.im → F z = R z) ∧ F '' realCircle = J ∧
      F '' closedUpper = closure ((↑) '' W) := by
  have hcW : IsConnected W := by
    rw [← hbij.image_eq]
    exact ((convex_halfSpace_im_gt 0).isConnected ⟨I, by simp⟩).image R hR.continuousOn
  have hWo' : IsOpen ((↑) '' W : Set (OnePoint ℂ)) := OnePoint.isOpen_image_coe.2 hWo
  have hdisj : Disjoint ((↑) '' W : Set (OnePoint ℂ)) J := disjoint_left.2 fun x hx => by
    obtain ⟨z, hz, rfl⟩ := hx
    exact hd z hz
  obtain ⟨hfrJ, -, e, heJ, heW⟩ := frontier_eq_of_frontier_subset hJ hWo'
    (hcW.image _ OnePoint.continuous_coe.continuousOn) hdisj hfr
  obtain ⟨γ, hγ, hγJ⟩ := hJ
  set T := inversionAt e
  set κ : ℂ → ℂ := fun z => (z - e)⁻¹
  have hne : ∀ z ∈ W, z ≠ e := fun z hz h => heW (subset_closure ⟨z, hz, by rw [h]⟩)
  have hTκ : ∀ z ∈ W, T z = κ z := fun z hz => inversionAt_coe (hne z hz)
  have hTW : T '' ((↑) '' W) = ((↑) '' (κ '' W) : Set (OnePoint ℂ)) := by
    rw [image_image, image_image]
    exact image_congr hTκ
  -- the curve in the inverted chart
  have hfin : ∀ u, ∃ z : ℂ, (z : OnePoint ℂ) = T (γ u) := fun u =>
    OnePoint.ne_infty_iff_exists.1 fun h =>
      heJ (hγJ ▸ ⟨u, T.injective (h.trans (inversionAt_self e).symm)⟩)
  choose c hc using hfin
  have hcc : Continuous c := by
    rw [OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff]
    exact (T.continuous.comp hγ.continuous).congr fun u => (hc u).symm
  have hci : Function.Injective c := fun u v h =>
    hγ.injective (T.injective (by rw [← hc u, ← hc v, h]))
  have hrange : T '' J = ((↑) '' range c : Set (OnePoint ℂ)) := by
    rw [← hγJ, ← range_comp, ← range_comp]
    exact congrArg range (funext fun u => (hc u).symm)
  have hκc : ∀ z ∈ W, κ z ∉ range c := fun z hz h => by
    have : T z ∈ T '' J := hrange ▸ hTκ z hz ▸ mem_image_of_mem _ h
    exact hd z hz (T.injective.mem_set_image.1 this)
  -- the domain in the inverted chart
  have hKo : IsOpen (κ '' W) :=
    OnePoint.isOpen_image_coe.1 (hTW ▸ T.isOpenMap _ hWo')
  have hKc : IsConnected (κ '' W) :=
    hcW.image κ (ContinuousOn.inv₀ (by fun_prop) fun z hz => sub_ne_zero.2 (hne z hz))
  have hKfr : frontier (κ '' W) = range c := by
    have h : frontier ((↑) '' (κ '' W) : Set (OnePoint ℂ)) = (↑) '' range c := by
      rw [← hTW, ← T.image_frontier, hfrJ, hrange]
    rw [← OnePoint.coe_injective.preimage_image (range c), ← h,
      OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_frontier_eq_frontier_preimage
        OnePoint.continuous_coe, OnePoint.coe_injective.preimage_image]
  have hKd : Disjoint (κ '' W) (range c) := disjoint_left.2 fun x hx => by
    obtain ⟨z, hz, rfl⟩ := hx
    exact hκc z hz
  have hbd : Bornology.IsBounded (κ '' W) := by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1
      (isClosed_closure.isOpen_compl.preimage OnePoint.continuous_coe) e heW
    refine (isBounded_closedBall (x := (0 : ℂ)) (r := r⁻¹)).subset ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff, norm_inv]
    refine inv_anti₀ hr (le_of_not_gt fun h => hsub ?_ (subset_closure ⟨z, hz, rfl⟩))
    rwa [mem_ball, dist_eq_norm]
  -- the map of the disc read through both
  set C : ℂ → ℂ := fun ζ => I * (1 + ζ) / (1 - ζ)
  have hC : ∀ ζ ∈ ball (0 : ℂ) 1, sphereMoebius cayley (C ζ) = ζ := fun ζ hζ => by
    have h1 : (1 : ℂ) - ζ ≠ 0 := fun h => by
      rw [sub_eq_zero] at h
      simp [← h] at hζ
    have h2 : C ζ + I ≠ 0 := by
      have : C ζ + I = 2 * I / (1 - ζ) := by simp only [C]; field_simp; ring
      rw [this]
      exact div_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) h1
    rw [sphereMoebius_apply, cayley_smul_coe, if_neg h2, OnePoint.coe_eq_coe, div_eq_iff h2]
    simp only [C]
    field_simp
    ring
  have hCim : ∀ ζ ∈ ball (0 : ℂ) 1, 0 < (C ζ).im := fun ζ hζ => by
    have h : sphereMoebius cayley (C ζ) ∈
        sphereMoebius cayley '' ((↑) '' {z : ℂ | 0 < z.im}) := by
      rw [image_cayley_upper, hC ζ hζ]
      exact mem_image_of_mem _ hζ
    have h' := (sphereMoebius cayley).injective.mem_set_image.1 h
    obtain ⟨z, hz, hzC⟩ := h'
    obtain rfl := OnePoint.coe_injective hzC
    exact hz
  have hCd : DifferentiableOn ℂ C (ball 0 1) := by
    refine DifferentiableOn.div (by fun_prop) (by fun_prop) fun ζ hζ h => ?_
    rw [sub_eq_zero] at h
    simp [← h] at hζ
  have hCs : SurjOn C (ball 0 1) {z | 0 < z.im} := fun z hz => by
    obtain ⟨ζ, hζ, hζz⟩ : sphereMoebius cayley z ∈ ((↑) '' ball (0 : ℂ) 1 : Set (OnePoint ℂ)) :=
      image_cayley_upper ▸ mem_image_of_mem _ (mem_image_of_mem _ hz)
    exact ⟨ζ, hζ, OnePoint.coe_injective
      ((sphereMoebius cayley).injective ((hC ζ hζ).trans hζz))⟩
  have hCi : InjOn C (ball 0 1) := fun x hx y hy h => by
    have := hC y hy
    rw [← h, hC x hx] at this
    exact OnePoint.coe_injective this
  have hκi : InjOn κ W := fun x _ y _ h => sub_left_inj.1 (inv_injective h)
  have hq : BijOn (κ ∘ R ∘ C) (ball 0 1) (κ '' W) :=
    hκi.bijOn_image.comp (hbij.comp ⟨hCim, hCi, hCs⟩)
  have hκd : DifferentiableOn ℂ κ W :=
    DifferentiableOn.inv (by fun_prop) fun z hz => sub_ne_zero.2 (hne z hz)
  have hfd : DifferentiableOn ℂ (κ ∘ R ∘ C) (ball 0 1) :=
    hκd.comp (hR.comp hCd hCim) fun ζ hζ => hbij.mapsTo (hCim ζ hζ)
  obtain ⟨Φ, hΦc, hΦi, hΦe, hΦS⟩ := Port.exists_continuousOn_closedBall_extension hKo
    hKc.isPreconnected hKfr.subset hKd hcc hci hbd hfd hq.mapsTo
    (g := Function.invFunOn (κ ∘ R ∘ C) (ball 0 1))
    (hq.image_eq ▸ (differentiableOn_invFunOn isOpen_ball hfd hq.injOn).continuousOn)
    hq.surjOn.mapsTo_invFunOn hq.invOn_invFunOn
  have hΦb : Φ '' ball 0 1 = κ '' W := by rw [hΦe.image_eq, hq.image_eq]
  have hΦcl : Φ '' closedBall 0 1 = closure (κ '' W) := by
    refine Subset.antisymm ?_ ?_
    · rw [← hΦb, ← closure_ball (0 : ℂ) one_ne_zero]
      exact (hΦc.mono (closure_ball (0 : ℂ) one_ne_zero).le).image_closure
    · rw [← hΦb]
      exact closure_minimal (image_mono ball_subset_closedBall)
        ((isCompact_closedBall _ _).image_of_continuousOn hΦc).isClosed
  have hΦs : Φ '' sphere 0 1 = range c := by
    refine hΦS.image_subset.antisymm fun y hy => ?_
    obtain ⟨z, hz, rfl⟩ : y ∈ Φ '' closedBall 0 1 :=
      hΦcl ▸ frontier_subset_closure (hKfr ▸ hy)
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · exact absurd hy (disjoint_left.1 hKd (hΦb ▸ mem_image_of_mem Φ (mem_ball_zero_iff.2 h)))
    · exact ⟨z, mem_sphere_zero_iff_norm.2 h, rfl⟩
  -- the extension
  set u : OnePoint ℂ → ℂ := fun x => OnePoint.elim x 0 id
  set G : ℂ → OnePoint ℂ := fun ζ => T.symm (Φ ζ)
  have hu : ContinuousOn u ((↑) '' closedBall (0 : ℂ) 1) := by
    rintro _ ⟨ζ, -, rfl⟩
    refine (OnePoint.continuousAt_coe.2 ?_).continuousWithinAt
    exact continuousAt_id
  have hGc : ContinuousOn G (closedBall 0 1) :=
    (T.symm.continuous.comp OnePoint.continuous_coe).comp_continuousOn hΦc
  have hGi : InjOn G (closedBall 0 1) := fun x hx y hy h =>
    hΦi hx hy (OnePoint.coe_injective (T.symm.injective h))
  have himage : ∀ S : Set ℂ, G '' S = T.symm '' ((↑) '' (Φ '' S)) := fun S => by
    rw [image_image, image_image]
  have hsymm : ∀ S : Set (OnePoint ℂ), T.symm '' (T '' S) = S := fun S => by
    rw [image_image]; simp
  have hGS : G '' sphere 0 1 = J := by
    rw [himage, hΦs, ← hrange, hsymm]
  set N := sphereMoebius cayley
  have hcu : ∀ ζ : ℂ, u ζ = ζ := fun _ => rfl
  have hNu : ∀ S : Set ℂ, (G ∘ u) '' ((↑) '' S : Set (OnePoint ℂ)) = G '' S := fun S => by
    rw [image_image]
    rfl
  refine ⟨G ∘ u ∘ N, ?_, ?_, fun z hz => ?_, ?_, ?_⟩
  · refine hGc.comp (hu.comp N.continuous.continuousOn ?_) fun x hx => ?_
    · intro x hx
      exact image_cayley_closedUpper ▸ mem_image_of_mem _ hx
    · obtain ⟨ζ, hζ, hx'⟩ : N x ∈ ((↑) '' closedBall (0 : ℂ) 1 : Set (OnePoint ℂ)) :=
        image_cayley_closedUpper ▸ mem_image_of_mem _ hx
      simp [← hx', hcu, hζ]
  · intro x hx y hy h
    obtain ⟨p, hp, hxp⟩ : N x ∈ ((↑) '' closedBall (0 : ℂ) 1 : Set (OnePoint ℂ)) :=
      image_cayley_closedUpper ▸ mem_image_of_mem _ hx
    obtain ⟨q, hq', hyq⟩ : N y ∈ ((↑) '' closedBall (0 : ℂ) 1 : Set (OnePoint ℂ)) :=
      image_cayley_closedUpper ▸ mem_image_of_mem _ hy
    simp only [Function.comp_apply, ← hxp, ← hyq, hcu] at h
    refine N.injective ?_
    rw [← hxp, ← hyq, hGi hp hq' h]
  · obtain ⟨ζ, hζ, rfl⟩ := hCs hz
    show G (u (N (C ζ))) = _
    rw [hC ζ hζ, hcu]
    show T.symm (Φ ζ : ℂ) = _
    rw [hΦe hζ, Function.comp_apply, Function.comp_apply, ← hTκ _ (hbij.mapsTo hz),
      T.symm_apply_apply]
  · rw [← Function.comp_assoc, image_comp, image_cayley_realCircle, hNu, hGS]
  · rw [← Function.comp_assoc, image_comp, image_cayley_closedUpper, hNu, himage, hΦcl,
      closure_eq_self_union_frontier (s := ((↑) '' W : Set (OnePoint ℂ))), hfrJ,
      closure_eq_self_union_frontier, hKfr, image_union, image_union,
      ← hrange, ← hTW, hsymm, hsymm]

end Kleinian.Uniformisation
