/-
The roots of converging polar maps on the core of the curves.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.MarkRoots
import Canon.Lemmas.GromovWitten.VirtualClass.RootContinuation

/-!
# Roots on the core

Over a model family let functions with polar parts at the marks converge.  They are polar maps, on
curves joined with spheres, and these have roots at the poles.  On a connected compact set of the
core that begins near a mark the roots of the limit are then near those of the maps.

## Main results

* `GromovWitten.exists_tendsto_root_core`: the roots converge on the core.
-/

open Function Set OnePoint Metric Filter Topology StableMappingClass.Moduli StableMappingClass.Recon
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

/-- A holomorphic map that factors through an injective holomorphic disc has a holomorphic
factor. -/
theorem differentiableOn_of_disc {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] {D κ : ℂ → X} {U V : Set ℂ} (hU : IsOpen U)
    (hD : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) D U) (hDi : InjOn D U)
    (hκ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) κ V) {g : ℂ → ℂ} (hg : ∀ u ∈ V, g u ∈ U ∧ κ u = D (g u)) :
    DifferentiableOn ℂ g V := by
  obtain ⟨e, hes, -, -, heD, he, -⟩ := RiemannSurfaceInjective.exists_chart hU hD hDi
  refine mdifferentiableOn_iff_differentiableOn.1 ((he.comp hκ fun u hu => ?_).congr fun u hu => ?_)
  · rw [mem_preimage, hes, (hg u hu).2]
    exact ⟨_, (hg u hu).1, rfl⟩
  · rw [comp_apply, (hg u hu).2, heD _ (hg u hu).1]

variable {g n : ℕ} {μ : Fin n → ℕ}

/-- The discs of the roots contain no marks but the poles. -/
theorem IsPolarJoin.apply_mark_ne_root {C : StableNodalCurve g n} {x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)}
    {f : C.carrier → ℂ} {P : PolarMap μ} {t : Fin n → ℂ} {i : C.carrier → P.curve.carrier}
    {j : Fin n → OnePoint ℂ → P.curve.carrier} (h : IsPolarJoin C x f P t i j) (hμ : ∀ i, 0 < μ i)
    {R : ℝ} (hR : 0 < R) {D : Fin n → ℂ → P.curve.carrier} (hD : P.IsRoots R D) {k : Fin n} {u : ℂ}
    (hu : u ∈ rootDisc (μ k) R) (hu0 : u ≠ 0) (m : Fin n) : i (C.mark m) ≠ D k u := by
  intro he
  by_cases hm : (x m).1 = 0
  · obtain ⟨b, hb⟩ : i (C.mark m) ∈ P.curve.branchSet :=
      P.curve.mem_branchSet_iff_exists_pair.2 ⟨_, (h.mem_nodePairs _).2 (Or.inr ⟨m, hm, rfl⟩),
        Sym2.mem_mk_left _ _⟩
    have h1 := hD.toFun_branch b
    rw [hb, he, hD.toFun_apply k u hu, sphereInv_sphereInv] at h1
    exact h1 ⟨_, mem_ball_zero_iff.2 (by rw [norm_pow]; exact hu), rfl⟩
  · have h2 : (0 : ℂ) ∈ rootDisc (μ m) R := by simpa [rootDisc, (hμ m).ne'] using hR
    rw [← h.mark_curve m hm, ← hD.apply_zero] at he
    by_cases hkm : k = m
    · subst hkm
      exact hu0 (hD.injOn k h2 hu he).symm
    · exact disjoint_left.1 (hD.disjoint hkm) ⟨u, hu, he.symm⟩ ⟨0, h2, rfl⟩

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
  (hD : ∀ a, (P a).IsRoots R (D a)) (ht : ∀ a k, curveDeriv (D a k) 0 1 = t a k)

include hg hμ hμN hz hp hx hΦ hΦ₀ hsum h₀ h hR hD₀ ht₀ hD ht in
/-- **The roots on the core.**  Let the limit have a pole at the mark `k`, and let `K` be a
connected compact set of parameters of its root there whose points lie on the core.  If `K` begins
near `0`, but does not contain it, then for `u` in `K` the same points of the core are on the
converging curves points of the roots with parameters near `u`. -/
theorem exists_tendsto_root_core {k : Fin n} (hk : (x₀ k).1 ≠ 0) :
    ∃ s > 0, ∀ (K : Set ℂ) (v : ℂ → C.carrier), IsCompact K → IsPreconnected K →
      K ⊆ rootDisc (μ k) R → (0 : ℂ) ∉ K → ContinuousOn v K →
      (∀ u ∈ K, v u ∈ F.core ∧
        i₀ (F.corePoint (F.familyParam 0) (F.norm_familyParam_lt 0) (v u)) = D₀ k u) →
      (∃ u ∈ K, ‖u‖ < s) →
      ∃ g : α → ℂ → ℂ, TendstoUniformlyOn g id l K ∧ ∀ᶠ a in l, ∀ u ∈ K,
        g a u ∈ rootDisc (μ k) R ∧
          i a (F.corePoint (F.familyParam (p a)) (F.norm_familyParam_lt (p a)) (v u)) =
            D a k (g a u) := by
  obtain ⟨s, hs, ζ, g₀, hg₀, hζ, hroot⟩ := exists_tendsto_root_mark hg hμ hμN hz hp hx hΦ hΦ₀ hsum
    h₀ h hR hD₀ ht₀ hD ht hk
  refine ⟨s, hs, fun K v hKc hK hKR h0 hv hvK ⟨u₀, hu₀, hu₀s⟩ => ?_⟩
  have hi₀ := h₀.curve.2.injective
  -- the compact set in the core
  let K' : Set F.core := Subtype.val ⁻¹' (v '' K)
  have hKe : Subtype.val '' K' = v '' K := by
    refine Subtype.image_preimage_coe _ _ |>.trans (inter_eq_right.2 ?_)
    rintro _ ⟨u, hu, rfl⟩
    exact (hvK u hu).1
  have hK' : IsCompact K' :=
    IsInducing.subtypeVal.isCompact_iff.2 (hKe ▸ hKc.image_of_continuousOn hv)
  have hne : ∀ u ∈ K, u ≠ 0 := fun u hu h => h0 (h ▸ hu)
  have hmark : ∀ m, markCore F (F.familyParam 0) (F.norm_familyParam_lt 0) m ∉ K' := by
    rintro m ⟨u, hu, hum⟩
    refine h₀.apply_mark_ne_root hμ hR hD₀ (hKR hu) (hne u hu) m ?_
    rw [← (hvK u hu).2, hum, F.corePoint_eq _ (Subtype.prop _)]
    rfl
  have hlim := tendstoUniformlyOn_polarFunction hμN hz (by simp) hp hx hμ (Eventually.of_forall hΦ)
    hΦ₀ hg hsum hK' hmark
  -- the functions along the path
  set A : α → ℂ → ℂ := fun a u =>
    Φ a (F.corePoint (F.familyParam (p a)) (F.norm_familyParam_lt (p a)) (v u)) with hA
  have hA₀ : ∀ u ∈ K, Φ₀ (F.corePoint (F.familyParam 0) (F.norm_familyParam_lt 0) (v u)) =
      (u ^ μ k)⁻¹ := fun u hu => by
    have h1 := h₀.apply_curve (F.corePoint (F.familyParam 0) (F.norm_familyParam_lt 0) (v u))
      fun m _ hm => h₀.apply_mark_ne_root hμ hR hD₀ (hKR hu) (hne u hu) m
        ((congrArg i₀ hm).trans (hvK u hu).2)
    rw [(hvK u hu).2, hD₀.toFun_apply k u (hKR hu),
      sphereInv_coe_of_ne (pow_ne_zero _ (hne u hu))] at h1
    exact (OnePoint.coe_injective h1).symm
  have hAlim : TendstoUniformlyOn A (fun u => (u ^ μ k)⁻¹) l K := by
    have h1 : TendstoUniformlyOn A
        (fun u => Φ₀ (F.corePoint (F.familyParam 0) (F.norm_familyParam_lt 0) (v u))) l K := by
      intro V hV
      filter_upwards [hlim V hV] with a ha u hu
      have h2 := ha ⟨v u, (hvK u hu).1⟩ ⟨u, hu, rfl⟩
      simp only [hA, F.corePoint_eq _ (hvK u hu).1]
      exact h2
    exact h1.congr_right hA₀
  have hAinv : TendstoUniformlyOn (fun a u => (A a u)⁻¹) (fun u => u ^ μ k) l K := by
    have h1 := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hKc).2 hAlim
    have h2 := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hKc).1
      (h1.inv₀ (ContinuousOn.inv₀ (by fun_prop) fun u hu => pow_ne_zero _ (hne u hu))
        fun u hu => inv_ne_zero (pow_ne_zero _ (hne u hu)))
    exact h2.congr_right fun u hu => inv_inv _
  -- the marks stay off the path
  have hwlim : ∀ m, Tendsto (fun a => (F.familyParam (p a)).2.2 m) l
      (𝓝 ((F.familyParam 0).2.2 m)) := fun m => by
    obtain ⟨ρ, hρ⟩ := exists_polarPartsTendsto_frame hN hμN hz (by simp) hp hx
    exact hρ.tendsto_mark m
  have hfin : ∀ᶠ a in l, ∀ u ∈ K, (P a).toFun
      (i a (F.corePoint (F.familyParam (p a)) (F.norm_familyParam_lt (p a)) (v u))) =
        sphereInv (((A a u)⁻¹ : ℂ) : OnePoint ℂ) := by
    have h1 : ∀ᶠ a in l, ∀ m, (F.coord (.inr m)).symm ((F.familyParam (p a)).2.2 m) ∉ v '' K := by
      refine eventually_all.2 fun m => ?_
      have h2 : (F.familyParam 0).2.2 m ∈ (F.coord (.inr m)).target := F.closedBall_subset _
        (mem_closedBall_zero_iff.2 ((Param.norm_mark_lt (F.norm_familyParam_lt 0) m).le.trans
          (by norm_num)))
      exact (((F.coord (.inr m)).continuousAt_symm h2).tendsto.comp (hwlim m)).eventually
        ((hKc.image_of_continuousOn hv).isClosed.isOpen_compl.mem_nhds (hmark m))
    filter_upwards [h1, Metric.tendstoUniformlyOn_iff.1 hAlim R⁻¹ (inv_pos.2 hR)] with a ha hAa u hu
    have h3 : A a u ≠ 0 := fun h3 => by
      have h4 := hAa u hu
      rw [h3, dist_zero_right, norm_inv, norm_pow,
        inv_lt_inv₀ (pow_pos (norm_pos_iff.2 (hne u hu)) _) hR] at h4
      exact h4.not_gt (hKR hu)
    rw [sphereInv_coe_of_ne (inv_ne_zero h3), inv_inv]
    refine (h a).apply_curve _ fun m _ hm => ha m ⟨u, hu, ?_⟩
    refine CoverDiscs.corePoint_injOn (F.norm_familyParam_lt (p a)) (hvK u hu).1
      (markCore F _ (F.norm_familyParam_lt (p a)) m).2 ?_
    exact hm.symm.trans (F.corePoint_eq _ (markCore F _ (F.norm_familyParam_lt (p a)) m).2).symm
  -- the base point
  obtain ⟨e, hes, -, -, heD, he, -⟩ := RiemannSurfaceInjective.exists_chart (U := rootDisc (μ k) R)
    (by rw [rootDisc_eq_ball (hμ k).ne' hR.le]; exact isOpen_ball)
    (fun u hu => ((hD₀.isLocalDiffeomorphAt k u hu).contMDiffAt.mdifferentiableAt
      (by simp)).mdifferentiableWithinAt) (hD₀.injOn k)
  have hu₀' : u₀ ∈ ball (0 : ℂ) s := mem_ball_zero_iff.2 hu₀s
  set ζ' : α → ℂ := fun a => (F.familyParam 0).2.2 k + ζ u₀ - (F.familyParam (p a)).2.2 k with hζ'
  have hζlim : Tendsto ζ' l (𝓝 (ζ u₀)) := by
    simpa [hζ'] using (tendsto_const_nhds (x := (F.familyParam 0).2.2 k + ζ u₀)).sub (hwlim k)
  have hζu : ‖ζ u₀‖ < 1 := (hζ u₀ hu₀').1.trans (by norm_num)
  have hi₀c : Continuous i₀ := h₀.curve.2.continuous
  have hpt : Tendsto (fun a => i₀ (familyPatch F hN k 0 (ζ' a))) l (𝓝 (D₀ k u₀)) := by
    rw [← (hζ u₀ hu₀').2]
    exact (hi₀c.tendsto _).comp
      ((mdifferentiableAt_familyPatch hζu).continuousAt.tendsto.comp hζlim)
  have hsrc : D₀ k u₀ ∈ e.source := hes ▸ ⟨u₀, hKR hu₀, rfl⟩
  have hulim : Tendsto (fun a => e (i₀ (familyPatch F hN k 0 (ζ' a)))) l (𝓝 u₀) := by
    have := (e.continuousAt hsrc).tendsto.comp hpt
    rwa [heD u₀ (hKR hu₀)] at this
  refine PolarMap.exists_tendstoUniformlyOn_root hD hR hK hKc hKR h0
    (κ := fun a u => i a (F.corePoint (F.familyParam (p a)) (F.norm_familyParam_lt (p a)) (v u)))
    (Eventually.of_forall fun a => (h a).curve.2.continuous.comp_continuousOn
      ((CoverDiscs.continuousOn_corePoint _).comp hv fun u hu => (hvK u hu).1))
    hfin hAinv hu₀ (v := fun a => g₀ a (e (i₀ (familyPatch F hN k 0 (ζ' a))))) ?_ ?_
  · refine (Metric.tendsto_nhds.2 fun ε hε => ?_)
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hg₀ _ (half_pos hε),
      hulim.eventually (isOpen_ball.mem_nhds hu₀'),
      hulim.eventually (ball_mem_nhds u₀ (half_pos hε))] with a h1 h2 h3
    have h4 := h1 _ h2
    rw [dist_comm] at h4
    exact (dist_triangle _ _ _).trans_lt (by simpa using add_lt_add h4 (mem_ball.1 h3))
  · filter_upwards [hroot, hulim.eventually (isOpen_ball.mem_nhds hu₀'),
      hpt.eventually (e.open_source.mem_nhds hsrc),
      hζlim.norm.eventually_lt_const hζu] with a ha hua hsa hza
    obtain ⟨u₁, hu₁, hu₁'⟩ : i₀ (familyPatch F hN k 0 (ζ' a)) ∈ D₀ k '' rootDisc (μ k) R :=
      hes ▸ hsa
    have h1 : e (i₀ (familyPatch F hN k 0 (ζ' a))) = u₁ := by rw [← hu₁', heD _ hu₁]
    rw [h1] at hua ⊢
    have h2 : ζ u₁ = ζ' a := by
      have h3 := hi₀ ((hζ u₁ hua).2.trans hu₁')
      rw [← familyCoord_familyPatch (hN := hN) (i := k) (a := 0)
        ((hζ u₁ hua).1.trans (by norm_num)), h3, familyCoord_familyPatch hza]
    rw [← ha u₁ hua, h2]
    refine congrArg (i a) ?_
    have h3 : v u₀ = (F.coord (.inr k)).symm ((F.familyParam 0).2.2 k + ζ u₀) := by
      refine CoverDiscs.corePoint_injOn (F.norm_familyParam_lt 0) (hvK u₀ hu₀).1
        (symm_mem_core ?_) (hi₀ ((hvK u₀ hu₀).2.trans (hζ u₀ hu₀').2.symm))
      exact (norm_mark_add_lt hζu).le.trans (by norm_num)
    rw [h3, familyPatch, hζ', add_sub_cancel]
    rfl

end GromovWitten
