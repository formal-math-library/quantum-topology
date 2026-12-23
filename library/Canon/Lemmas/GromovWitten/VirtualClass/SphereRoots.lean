/-
Limits of the roots of polar functions on the spheres that split off.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.MarkRoots
import Canon.Lemmas.GromovWitten.VirtualClass.PolarJoinIso

/-!
# Roots on the spheres that split off

Let functions on converging stable curves have converging polar parts at the marks.  At a mark where
the limit has no pole a sphere splits off, on which the limit is the polynomial of the polar part.
The roots of the polar maps given by the functions, with converging derivatives, converge to the
root on this sphere.

## Main results

* `GromovWitten.IsPolarJoin.exists_sphereRoot`: the root on a sphere.
* `GromovWitten.exists_tendsto_root_sphere`: the roots converge.
-/

open Function Set OnePoint Metric Manifold Filter Topology StableMappingClass.Moduli
open StableMappingClass.Recon Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

variable {g n : ℕ} {μ : Fin n → ℕ}

/-- The derivative of a map composed with a function. -/
theorem curveDeriv_comp_deriv {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {J : ℂ → X}
    {σ : ℂ → ℂ} {u : ℂ} (hJ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) J (σ u)) (hσ : DifferentiableAt ℂ σ u) :
    curveDeriv (fun u => J (σ u)) u 1 = deriv σ u * curveDeriv J (σ u) 1 := by
  refine (curveDeriv_comp_at hJ hσ.mdifferentiableAt 1).trans ?_
  rw [← smul_eq_mul, ← _root_.map_smul, smul_eq_mul, mul_one, curveDeriv, curveDeriv,
    mfderiv_eq_fderiv, fderiv_apply_one_eq_deriv]

/-- At a mark with the number zero the regular part is the value of the function. -/
theorem regularPart_zero {C : StableNodalCurve g n} {F : CoverDiscs C}
    {hN : ∃ f P r, F.Normalises f P r} {N : ℕ}
    {z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ} {a : Fin F.paramDim → ℂ} {k : Fin n}
    (hμ : 0 < μ k) (x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)) (f : (F.curveFamily hN a).carrier → ℂ) :
    regularPart F hN N z a k x f 0 = f ((F.curveFamily hN a).mark k) := by
  rw [regularPart, familyPatch_zero, zero_mul, div_zero, eval_zero_polarPolynomial hμ, sub_zero]

section Join

variable {C : StableNodalCurve g n} {x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)} {f : C.carrier → ℂ}
  {P : PolarMap μ} {t : Fin n → ℂ} {i : C.carrier → P.curve.carrier}
  {j : Fin n → OnePoint ℂ → P.curve.carrier} (h : IsPolarJoin C x f P t i j) {k : Fin n}
  (hk : (x k).1 = 0)
include h hk

/-- The polar map on a sphere, in the coordinate that is zero at the pole. -/
theorem IsPolarJoin.toFun_sphereInv (hμ : 0 < μ k) {v : ℂ}
    (hv : poleFactor (μ k) (x k).2 v (f (C.mark k)) ≠ 0) :
    P.toFun (j k (sphereInv (v : OnePoint ℂ))) = sphereInv
      ((v ^ μ k / poleFactor (μ k) (x k).2 v (f (C.mark k)) : ℂ) : OnePoint ℂ) := by
  obtain rfl | hv0 := eq_or_ne v 0
  · rw [sphereInv_zero, ← h.mark_sphere k hk, (P.toFun_eq_infty_iff _).2 (mem_range_self k),
      zero_pow hμ.ne', zero_div, sphereInv_zero]
  · rw [sphereInv_coe_of_ne hv0, h.apply_sphere k hk, eval_inv_add_eq _ hv0,
      sphereInv_coe_of_ne (div_ne_zero (pow_ne_zero _ hv0) hv), inv_div]

/-- The root at a pole on a sphere, read in the coordinate that is zero at the pole. -/
theorem IsPolarJoin.exists_sphereRoot {R : ℝ} (hR : 0 < R) {D : Fin n → ℂ → P.curve.carrier}
    (hD : P.IsRoots R D) (ht : curveDeriv (D k) 0 1 = t k) :
    ∃ σ : ℂ → ℂ, DifferentiableOn ℂ σ (rootDisc (μ k) R) ∧ σ 0 = 0 ∧ deriv σ 0 = 1 ∧
      ∀ u ∈ rootDisc (μ k) R, j k (sphereInv (σ u : OnePoint ℂ)) = D k u := by
  have h0 : (0 : ℂ) ∈ rootDisc (μ k) R := by
    rwa [mem_rootDisc, norm_zero, zero_pow (P.order_pos k).ne']
  have hDd : ∀ u ∈ rootDisc (μ k) R, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (D k) u := fun u hu =>
    (hD.isLocalDiffeomorphAt k u hu).contMDiffAt.mdifferentiableAt (by simp)
  have hJ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun w : ℂ => j k (sphereInv (w : OnePoint ℂ)) :=
    (h.sphere k hk).1.comp mdifferentiable_sphereInv_coe
  have hJi : Injective fun w : ℂ => j k (sphereInv (w : OnePoint ℂ)) :=
    (h.sphere k hk).2.injective.comp (sphereInvHomeomorph.injective.comp OnePoint.coe_injective)
  have hD0 : D k 0 = j k (sphereInv ((0 : ℂ) : OnePoint ℂ)) := by
    rw [hD.apply_zero, h.mark_sphere k hk, sphereInv_zero]
  have key : ∀ u ∈ rootDisc (μ k) R, ∃ w : ℂ, j k (sphereInv (w : OnePoint ℂ)) = D k u := by
    intro u hu
    have hc : IsPreconnected (D k '' rootDisc (μ k) R) := by
      rw [rootDisc_eq_ball (P.order_pos k).ne' hR.le] at hDd ⊢
      exact (convex_ball _ _).isPreconnected.image _ fun u hu =>
        (hDd u hu).continuousAt.continuousWithinAt
    have h1 := hc.subset_connectedComponent ⟨0, h0, rfl⟩ ⟨u, hu, rfl⟩
    rw [hD0, h.connectedComponent_sphere hk] at h1
    obtain ⟨y, hy⟩ := h1
    have hy0 : sphereInv y ≠ (∞ : OnePoint ℂ) := fun hy0 => by
      have h2 : y = (0 : ℂ) := by rw [← sphereInv_sphereInv y, hy0, sphereInv_infty]
      obtain ⟨q, hq⟩ : D k u ∈ P.curve.branchSet := P.curve.mem_branchSet_iff_exists_pair.2
        ⟨_, (h.mem_nodePairs _).2 (.inr ⟨k, hk, rfl⟩), by
          rw [← hy, h2]
          exact Sym2.mem_mk_right _ _⟩
      refine hD.toFun_branch q ?_
      rw [hq, hD.toFun_apply k u hu, sphereInv_sphereInv, coe_pow_mem_sphereDisc]
      exact hu
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hy0
    exact ⟨w, by rw [hw, sphereInv_sphereInv, hy]⟩
  obtain ⟨e, hes, -, hesymm, heJ, hed, -⟩ :=
    RiemannSurfaceInjective.exists_chart isOpen_univ hJ.mdifferentiableOn hJi.injOn
  have hmem : ∀ u ∈ rootDisc (μ k) R, D k u ∈ e.source := fun u hu => by
    obtain ⟨w, hw⟩ := key u hu
    exact hes ▸ ⟨w, mem_univ w, hw⟩
  have hσ : ∀ u ∈ rootDisc (μ k) R, j k (sphereInv (e (D k u) : OnePoint ℂ)) = D k u :=
    fun u hu => (congrFun hesymm (e (D k u))).symm.trans (e.left_inv (hmem u hu))
  have hσd : DifferentiableOn ℂ (fun u => e (D k u)) (rootDisc (μ k) R) :=
    mdifferentiableOn_iff_differentiableOn.1 (hed.comp (fun u hu =>
      (hDd u hu).mdifferentiableWithinAt) hmem)
  have hσ0 : e (D k 0) = 0 := by rw [hD0, heJ 0 (mem_univ 0)]
  refine ⟨fun u => e (D k u), hσd, hσ0, ?_, hσ⟩
  have hnhds : rootDisc (μ k) R ∈ 𝓝 (0 : ℂ) := (isOpen_rootDisc _ _).mem_nhds h0
  have h1 := curveDeriv_comp_deriv (hJ (e (D k 0))) (hσd.differentiableAt hnhds)
  have h2 : (fun u => j k (sphereInv (e (D k u) : OnePoint ℂ))) =ᶠ[𝓝 0] D k := by
    filter_upwards [hnhds] with u hu using hσ u hu
  have h3 : t k ≠ 0 := fun h3 => one_ne_zero (α := ℂ)
    (((hD.isLocalDiffeomorphAt k 0 h0).mfderivToContinuousLinearEquiv (by simp)).injective
      ((ht.trans h3).trans (map_zero _).symm))
  rw [curveDeriv, h2.mfderiv_eq, hσ0, ← h.vector_sphere k hk] at h1
  exact mul_right_cancel₀ h3 ((h1.symm.trans ht).trans (one_mul _).symm)

end Join

variable {α : Type*} {l : Filter α} {C : StableNodalCurve g n} {F : CoverDiscs C}
  {hN : ∃ f P r, F.Normalises f P r} {N : ℕ}
  {z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ} {p : α → Fin F.paramDim → ℂ}
  {x : α → ∀ i, ℂ × (Fin (μ i - 1) → ℂ)} {x₀ : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)}
  (hg : 2 < 2 * g + n) (hμ : ∀ i, 0 < μ i) (hμN : ∀ i, μ i ≤ N) (hz : IsMarkCoordinates (N + 1) z)
  (hp : Tendsto p l (𝓝 0)) (hx : Tendsto x l (𝓝 x₀))
  {Φ : ∀ a, (F.curveFamily hN (p a)).carrier → ℂ}
  (hΦ : ∀ a, IsPolarFunction (F.curveFamily hN (p a))
    (polarParts (x a) (frameCoordinate F hN z (p a))) (Φ a))
  {Φ₀ : (F.curveFamily hN 0).carrier → ℂ} (hΦ₀ : IsPolarFunction (F.curveFamily hN 0)
    (polarParts x₀ (frameCoordinate F hN z 0)) Φ₀)
  (hsum : Tendsto (fun a => (polarBranch (F.curveFamily hN (p a)) (x a) (Φ a)).sum) l
    (𝓝 (polarBranch (F.curveFamily hN 0) x₀ Φ₀).sum))
  {P₀ : PolarMap μ} {t₀ : Fin n → ℂ} {i₀ : (F.curveFamily hN 0).carrier → P₀.curve.carrier}
  {j₀ : Fin n → OnePoint ℂ → P₀.curve.carrier}
  (h₀ : IsPolarJoin (F.curveFamily hN 0) (fun i => ((markFrame F hN i 0).symm (x₀ i).1, (x₀ i).2))
    Φ₀ P₀ t₀ i₀ j₀)
  {P : α → PolarMap μ} {t : α → Fin n → ℂ}
  {i : ∀ a, (F.curveFamily hN (p a)).carrier → (P a).curve.carrier}
  {j : ∀ a, Fin n → OnePoint ℂ → (P a).curve.carrier}
  (h : ∀ a, IsPolarJoin (F.curveFamily hN (p a))
    (fun i => ((markFrame F hN i (p a)).symm (x a i).1, (x a i).2)) (Φ a) (P a) (t a) (i a) (j a))
  {R : ℝ} (hR : 0 < R) {D₀ : Fin n → ℂ → P₀.curve.carrier} (hD₀ : P₀.IsRoots R D₀)
  (ht₀ : ∀ k, curveDeriv (D₀ k) 0 1 = t₀ k) {D : ∀ a, Fin n → ℂ → (P a).curve.carrier}
  (hD : ∀ a, (P a).IsRoots R (D a)) (ht : ∀ a k, curveDeriv (D a k) 0 1 = t a k) {k : Fin n}
include hg hμ hμN hz hp hx hΦ hΦ₀ hsum h₀ h hR hD₀ ht₀ hD ht

/-- **The roots on the spheres that split off.**  At a mark `k` where the limit has no pole, the
point `w` of the sphere with the parameter `u` of the root of the limit corresponds to the point
`x / w` of the disc round the mark of a curve near the limit, with the number `x` of its polar part.
This point has a parameter near `u` of the root there. -/
theorem exists_tendsto_root_sphere (hk : (x₀ k).1 = 0) {R' : ℝ} (hR' : R' < R) :
    ∃ g : α → ℂ → ℂ, TendstoUniformlyOn g id l (rootDisc (μ k) R') ∧ ∀ᶠ a in l,
      DifferentiableOn ℂ (g a) (rootDisc (μ k) R') ∧ ∀ u ∈ rootDisc (μ k) R', ∀ y,
        j₀ k y = D₀ k u → (if (x a k).1 = 0 then j a k y else
          i a (familyPatch F hN k (p a) ((x a k).1 * chartInfty y))) = D a k (g a u) := by
  obtain ⟨ρ, hρ, hreg⟩ := exists_tendstoUniformlyOn_regularPart hμN hz (by simp) hp hx hμ
    (.of_forall hΦ) hΦ₀ hg hsum
  obtain ⟨⟨-, hr₀, hr⟩, hκ, hκ₀, hκl⟩ := hreg k
  obtain ⟨σ, hσd, hσ0, hσ', hσ⟩ := h₀.exists_sphereRoot (k := k) (by simp [hk]) hR hD₀ (ht₀ k)
  -- the radii
  obtain ⟨t', s, hts, hs, hsR, hR't⟩ : ∃ t' s : ℝ, t' < s ∧ 0 < s ∧
      closedBall (0 : ℂ) s ⊆ rootDisc (μ k) R ∧ rootDisc (μ k) R' ⊆ ball 0 t' := by
    have hμ' := (hμ k).ne'
    have h1 : (max R' 0) ^ ((μ k : ℝ)⁻¹) < R ^ ((μ k : ℝ)⁻¹) :=
      Real.rpow_lt_rpow (le_max_right _ _) (max_lt hR' hR) (by have := hμ k; positivity)
    obtain ⟨t', h2, h3⟩ := exists_between h1
    obtain ⟨s, h4, h5⟩ := exists_between h3
    refine ⟨t', s, h4, (Real.rpow_nonneg (le_max_right _ _) _).trans_lt (h2.trans h4), ?_, ?_⟩
    · rw [rootDisc_eq_ball hμ' hR.le]
      exact closedBall_subset_ball h5
    · refine Subset.trans (fun u hu => ?_) (ball_subset_ball h2.le)
      rw [← rootDisc_eq_ball hμ' (le_max_right _ _)]
      exact (mem_rootDisc.1 hu).trans_le (le_max_left _ _)
  have hxk : Tendsto (fun a => x a k) l (𝓝 (x₀ k)) := tendsto_pi_nhds.1 hx k
  have hxk1 := (continuous_fst.tendsto _).comp hxk
  have hxk2 := (continuous_snd.tendsto _).comp hxk
  have hσl : ∀ u ∈ closedBall (0 : ℂ) s, Tendsto (fun b : α × ℂ => σ b.2) (l ×ˢ 𝓝 u) (𝓝 (σ u)) :=
    fun u hu => (hσd.differentiableAt
      ((isOpen_rootDisc _ _).mem_nhds (hsR hu))).continuousAt.tendsto.comp tendsto_snd
  -- the points of the discs tend to the mark
  have hζ : ∀ u ∈ closedBall (0 : ℂ) s,
      Tendsto (fun b : α × ℂ => (x b.1 k).1 * σ b.2) (l ×ˢ 𝓝 u) (𝓝 0) := fun u hu => by
    have h1 := (hxk1.comp tendsto_fst).mul (hσl u hu)
    rwa [hk, zero_mul] at h1
  have hζρ : ∀ᶠ a in l, ∀ u ∈ closedBall (0 : ℂ) s, (x a k).1 * σ u ∈ ball (0 : ℂ) (min ρ 1) :=
    (Filter.Eventually.curry ((isCompact_closedBall (0 : ℂ) s).mem_prod_nhdsSet_of_forall
      fun u hu => (hζ u hu).eventually (ball_mem_nhds 0 (lt_min hρ one_pos)))).mono
        fun a ha u hu => ha.self_of_nhdsSet u hu
  have hζ1 : ∀ᶠ a in l, ∀ u ∈ closedBall (0 : ℂ) s, ‖(x a k).1 * σ u‖ < 1 :=
    hζρ.mono fun a ha u hu => (mem_ball_zero_iff.1 (ha u hu)).trans_le (min_le_right _ _)
  -- the functions converge in both variables
  have hpair : ∀ {f : α → ℂ → ℂ} {f₀ : ℂ → ℂ}, TendstoUniformlyOn f f₀ l (ball 0 ρ) →
      ContinuousOn f₀ (ball 0 ρ) → ∀ u ∈ closedBall (0 : ℂ) s,
        Tendsto (fun b : α × ℂ => f b.1 ((x b.1 k).1 * σ b.2)) (l ×ˢ 𝓝 u) (𝓝 (f₀ 0)) :=
    fun hf hf₀ u hu => tendsto_apply_of_tendstoLocallyUniformlyOn hf.tendstoLocallyUniformlyOn
      isOpen_ball hf₀ tendsto_fst (mem_ball_self hρ) (hζ u hu)
  have hv : ∀ u ∈ closedBall (0 : ℂ) s, Tendsto (fun b : α × ℂ =>
      σ b.2 * frameFactor F hN N z (p b.1) k ((x b.1 k).1 * σ b.2)) (l ×ˢ 𝓝 u) (𝓝 (σ u)) :=
    fun u hu => by
      have h1 := (hσl u hu).mul (hpair hκl
        (differentiable_frameFactor F hN N z 0 k).continuous.continuousOn u hu)
      rwa [frameFactor_zero hz, mul_one] at h1
  have hV : ∀ u ∈ closedBall (0 : ℂ) s, Tendsto (fun b : α × ℂ => poleFactor (μ k) (x b.1 k).2
      (σ b.2 * frameFactor F hN N z (p b.1) k ((x b.1 k).1 * σ b.2))
      (regularPart F hN N z (p b.1) k (x b.1) (Φ b.1) ((x b.1 k).1 * σ b.2))) (l ×ˢ 𝓝 u)
        (𝓝 (poleFactor (μ k) (x₀ k).2 (σ u) (Φ₀ ((F.curveFamily hN 0).mark k)))) := fun u hu =>
    tendsto_poleFactor (hxk2.comp tendsto_fst) (hv u hu)
      (regularPart_zero (N := N) (z := z) (hμ k) x₀ Φ₀ ▸ hpair hr hr₀.continuousOn u hu)
  have hlim : ∀ u ∈ closedBall (0 : ℂ) s,
      poleFactor (μ k) (x₀ k).2 (σ u) (Φ₀ ((F.curveFamily hN 0).mark k)) ≠ 0 ∧
      σ u ^ μ k / poleFactor (μ k) (x₀ k).2 (σ u) (Φ₀ ((F.curveFamily hN 0).mark k)) =
        u ^ μ k := by
    intro u hu
    obtain rfl | hu0 := eq_or_ne u 0
    · simp [hσ0, poleFactor_zero (hμ k), (hμ k).ne']
    have h1 : σ u ≠ 0 := fun h1 => hu0 <| hD₀.injOn k (hsR hu) (hsR (mem_closedBall_self hs.le)) <|
      by rw [← hσ u (hsR hu), ← hσ 0 (hsR (mem_closedBall_self hs.le)), h1, hσ0]
    have h4 := hD₀.toFun_apply k u (hsR hu)
    rw [← hσ u (hsR hu), sphereInv_coe_of_ne h1, h₀.apply_sphere k (by simp [hk]),
      eval_inv_add_eq _ h1, sphereInv_coe_of_ne (pow_ne_zero _ hu0), OnePoint.coe_eq_coe] at h4
    have h5 : poleFactor (μ k) (x₀ k).2 (σ u) (Φ₀ ((F.curveFamily hN 0).mark k)) ≠ 0 := fun h5 => by
      rw [h5, zero_div] at h4
      exact inv_ne_zero (pow_ne_zero _ hu0) h4.symm
    exact ⟨h5, by rw [← inv_inj, inv_div, h4]⟩
  have hne : ∀ᶠ a in l, ∀ u ∈ closedBall (0 : ℂ) s, poleFactor (μ k) (x a k).2
      (σ u * frameFactor F hN N z (p a) k ((x a k).1 * σ u))
      (regularPart F hN N z (p a) k (x a) (Φ a) ((x a k).1 * σ u)) ≠ 0 :=
    (Filter.Eventually.curry ((isCompact_closedBall (0 : ℂ) s).mem_prod_nhdsSet_of_forall
      fun u hu => (hV u hu).eventually_ne (hlim u hu).1)).mono
        fun a ha u hu => ha.self_of_nhdsSet u hu
  have hunif : TendstoUniformlyOn (fun a u =>
      (σ u * frameFactor F hN N z (p a) k ((x a k).1 * σ u)) ^ μ k / poleFactor (μ k) (x a k).2
        (σ u * frameFactor F hN N z (p a) k ((x a k).1 * σ u))
        (regularPart F hN N z (p a) k (x a) (Φ a) ((x a k).1 * σ u))) (fun u => u ^ μ k) l
          (ball 0 s) := by
    refine ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedBall 0 s)).1 (tendstoLocallyUniformlyOn_of_tendsto (by fun_prop)
        fun u hu => ?_)).mono ball_subset_closedBall
    rw [← (hlim u hu).2]
    exact ((hv u hu).pow _).div (hV u hu) (hlim u hu).1
  have hsR' : s ^ μ k < R := by
    have h1 := mem_rootDisc.1 (hsR (show (s : ℂ) ∈ closedBall (0 : ℂ) s by simp [abs_of_pos hs]))
    rwa [Complex.norm_real, Real.norm_of_nonneg hs.le] at h1
  have h0R : rootDisc (μ k) R ∈ 𝓝 (0 : ℂ) :=
    (isOpen_rootDisc _ _).mem_nhds (hsR (mem_closedBall_self hs.le))
  have hσ0d := hσd.differentiableAt h0R
  -- the points of the curves that correspond to those of the sphere
  have hk1 : ∀ᶠ a in l, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun u => if (x a k).1 = 0 then
      j a k (sphereInv (σ u : OnePoint ℂ)) else
        i a (familyPatch F hN k (p a) ((x a k).1 * σ u))) (ball 0 s) ∧
      (if (x a k).1 = 0 then j a k (sphereInv (σ 0 : OnePoint ℂ)) else
        i a (familyPatch F hN k (p a) ((x a k).1 * σ 0))) = (P a).curve.mark k := by
    filter_upwards [hζ1] with a ha
    by_cases hxa : (x a k).1 = 0
    · simp only [if_pos hxa, hσ0, sphereInv_zero]
      refine ⟨fun u hu => ?_, ((h a).mark_sphere k (by simp [hxa])).symm⟩
      exact (((h a).sphere k (by simp [hxa])).1 _ |>.comp u ((mdifferentiable_sphereInv_coe _).comp
        u (hσd.differentiableAt ((isOpen_rootDisc _ _).mem_nhds
          (hsR (ball_subset_closedBall hu)))).mdifferentiableAt)).mdifferentiableWithinAt
    · simp only [if_neg hxa, hσ0, mul_zero, familyPatch_zero]
      refine ⟨fun u hu => ?_, ((h a).mark_curve k (by simp [hxa])).symm⟩
      exact (((h a).curve.1 _).comp u ((mdifferentiableAt_familyPatch
        (ha u (ball_subset_closedBall hu))).comp u ((hσd.differentiableAt
          ((isOpen_rootDisc _ _).mem_nhds (hsR (ball_subset_closedBall hu)))).const_mul
            _).mdifferentiableAt)).mdifferentiableWithinAt
  have hkc : ∀ a, curveDeriv (fun u => if (x a k).1 = 0 then j a k (sphereInv (σ u : OnePoint ℂ))
      else i a (familyPatch F hN k (p a) ((x a k).1 * σ u))) 0 1 =
        1 * curveDeriv (D a k) 0 1 := fun a => by
    rw [one_mul, ht a k]
    by_cases hxa : (x a k).1 = 0
    · simp only [if_pos hxa]
      have h1 := curveDeriv_comp_deriv (J := fun w : ℂ => j a k (sphereInv (w : OnePoint ℂ)))
        ((((h a).sphere k (by simp [hxa])).1.comp mdifferentiable_sphereInv_coe) _) hσ0d
      rw [h1, hσ', one_mul, hσ0, (h a).vector_sphere k (by simp [hxa])]
    · simp only [if_neg hxa]
      rw [(h a).curveDeriv_familyPatch hxa (hσ0d.const_mul _) (by rw [hσ0, mul_zero]),
        deriv_const_mul_field, hσ', mul_one, div_self hxa, one_mul]
  have hG : ∀ᶠ a in l, ∀ u ∈ ball (0 : ℂ) s, (P a).toFun (if (x a k).1 = 0 then
      j a k (sphereInv (σ u : OnePoint ℂ)) else
        i a (familyPatch F hN k (p a) ((x a k).1 * σ u))) = sphereInv
          (((σ u * frameFactor F hN N z (p a) k ((x a k).1 * σ u)) ^ μ k /
            poleFactor (μ k) (x a k).2 (σ u * frameFactor F hN N z (p a) k ((x a k).1 * σ u))
              (regularPart F hN N z (p a) k (x a) (Φ a) ((x a k).1 * σ u)) : ℂ) : OnePoint ℂ) := by
    filter_upwards [hne, hζ1, hζρ, hκ] with a hna ha1 haρ hκa u hu
    have hu' := ball_subset_closedBall hu
    have hna := hna u hu'
    by_cases hxa : (x a k).1 = 0
    · simp only [if_pos hxa]
      rw [hxa, zero_mul, frameFactor_zero hz, mul_one, regularPart_zero (hμ k)] at hna ⊢
      exact (h a).toFun_sphereInv (by simp [hxa]) (hμ k) hna
    · have h1 : poleCoordinate F hN N z (p a) (x a) k ((x a k).1 * σ u) =
          σ u * frameFactor F hN N z (p a) k ((x a k).1 * σ u) := by
        rw [poleCoordinate, mul_assoc, mul_div_cancel_left₀ _ hxa]
      rw [← h1] at hna ⊢
      rw [if_neg hxa]
      refine (h a).toFun_familyPatch hxa (hμ k) (ha1 u hu') (fun h2 => ?_) hna
      have := hκa _ (ball_subset_ball (min_le_left _ _) (haρ u hu'))
      norm_num [h2] at this
  obtain ⟨g, hg, hga⟩ := PolarMap.exists_tendsto_root hR hD hs hsR' hts hk1 tendsto_const_nhds
    (.of_forall hkc) hG hunif
  have hR's : rootDisc (μ k) R' ⊆ ball 0 s := hR't.trans (ball_subset_ball hts.le)
  refine ⟨g, hg.mono hR't, hga.mono fun a ha => ⟨ha.1.mono hR's, fun u hu y hy => ?_⟩⟩
  have h1 : y = sphereInv (σ u : OnePoint ℂ) := (h₀.sphere k (by simp [hk])).2.injective
    (hy.trans (hσ u (hsR (ball_subset_closedBall (hR's hu)))).symm)
  rw [(ha.2 u (hR's hu)).2, h1, chartInfty_apply, sphereInv_sphereInv, chartZero_coe]

end GromovWitten
