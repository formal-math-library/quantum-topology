/-
Loops on a surface and ribbons about them are carried to another surface.
-/
import Canon.Lemmas.Bordism.GluingPlanar
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.LoopTime
import Canon.Lemmas.FurtherProofs.ContactClass.SurfacePage.ThinRibbon

/-!
# Carried ribbons

A neighbourhood of some loops at a point of a surface is identified with an open part of another
surface.  Then the loops and thin ribbons about them are ones on the other surface, too.

## Main results

* `FurtherProofs.ContactClass.IsLoopSystem.exists_forall_mem`: loops in a neighbourhood.
* `FurtherProofs.ContactClass.IsLoopSystem.carried`: the loops.
* `FurtherProofs.ContactClass.IsSurfaceRibbon.exists_carried`: the ribbons.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {S S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S']
  [ChartedSpace ℂ S'] {κ : Type*} {g : κ → ℝ → S} {w : S} {χ : ℂ → S} {a : κ × Bool → ℂ}
  {T : κ → ℝ × ℝ → S} {e : S → S'} {N : Set S}

/-- **Loops in a neighbourhood** are given by curves in this neighbourhood. -/
theorem IsLoopSystem.exists_forall_mem (h : IsLoopSystem (E := ℂ) g w χ a T) (hN : IsOpen N)
    (hgN : (⋃ k, g k '' Icc 0 1) ⊆ N) :
    ∃ g' : κ → ℝ → S, IsLoopSystem (E := ℂ) g' w χ a T ∧ (∀ k u, g' k u ∈ N) ∧
      ∀ k, EqOn (g' k) (g k) (Icc 0 1) := by
  have key : ∀ k, ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ u, 0 < deriv θ u) ∧ (∀ u, g k (θ u) ∈ N) ∧
      ∀ v ∈ Icc (0 : ℝ) 1, ∀ᶠ u in 𝓝 v, θ u = u := by
    intro k
    obtain ⟨δ, hδ, hδN⟩ := isCompact_Icc.exists_thickening_subset_open
      (hN.preimage (h.contMDiff k).continuous) fun u hu =>
        hgN (mem_iUnion.2 ⟨k, mem_image_of_mem _ hu⟩)
    obtain ⟨τ, hτ, hτ', hτδ, hτe⟩ := exists_squash_both (L := 1 / 2 + δ / 2) (by positivity)
      (half_pos hδ) (f := fun u => u - 1 / 2) (by fun_prop) fun u => by simp
    refine ⟨fun u => τ u + 1 / 2, hτ.add contDiff_const, fun u => by simpa using hτ' u,
      fun u => hδN ?_, fun v hv => ?_⟩
    · have h1 := abs_lt.1 (hτδ u)
      rw [Metric.mem_thickening_iff]
      refine ⟨max 0 (min 1 (τ u + 1 / 2)), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
        ?_⟩
      rw [Real.dist_eq, abs_lt]
      rcases max_cases 0 (min 1 (τ u + 1 / 2)) with h2 | h2 <;>
        rcases min_cases 1 (τ u + 1 / 2) with h3 | h3 <;> constructor <;> linarith
    · filter_upwards [Ioo_mem_nhds (show v - δ / 2 < v by linarith)
        (show v < v + δ / 2 by linarith)] with u hu
      rw [hτe u (abs_le.2 ⟨by linarith [hu.1, hv.1], by linarith [hu.2, hv.2]⟩)]
      ring
  choose θ hθ hθ' hθN hθe using key
  have hθ0 : ∀ k, ∀ v ∈ Icc (0 : ℝ) 1, θ k v = v := fun k v hv => (hθe k v hv).self_of_nhds
  refine ⟨fun k => g k ∘ θ k,
  { h with
    contMDiff := fun k => (h.contMDiff k).comp (hθ k).contMDiff
    mfderiv_ne_zero := fun k u h0 => ?_
    apply_zero := fun k => by rw [comp_apply, hθ0 k 0 (by simp), h.apply_zero]
    apply_one := fun k => by rw [comp_apply, hθ0 k 1 (by simp), h.apply_one]
    eq_of_eq := fun i k u hu v hv huv => by
      rw [comp_apply, comp_apply, hθ0 i u (Ioo_subset_Icc_self hu), hθ0 k v hv] at huv
      exact h.eq_of_eq i k u hu v hv huv
    apply_ray := fun k => ?_
    exists_apply_half := fun k => ?_ }, hθN, fun k u hu => congrArg (g k) (hθ0 k u hu)⟩
  · have h1 := mfderiv_comp u ((h.contMDiff k).mdifferentiable (by simp) (θ k u))
      ((hθ k).differentiable (by simp) u).mdifferentiableAt
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (θ k) u (1 : ℝ) = deriv (θ k) u • (1 : ℝ) := by
      rw [mfderiv_eq_fderiv, smul_eq_mul, mul_one]
      rfl
    have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (g k) (θ k u) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (θ k) u (1 : ℝ)) = 0 :=
      (DFunLike.congr_fun h1 (1 : ℝ)).symm.trans h0
    rw [h2] at h3
    exact h.mfderiv_ne_zero k _ ((smul_eq_zero.1 ((map_smul (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (g k)
      (θ k u)) (deriv (θ k) u) (1 : ℝ)).symm.trans h3)).resolve_left (hθ' k u).ne')
  · have h1 : Tendsto (fun u : ℝ => 1 - u) (𝓝 0) (𝓝 1) :=
      (by fun_prop : Continuous fun u : ℝ => 1 - u).tendsto' _ _ (by simp)
    filter_upwards [h.apply_ray k, hθe k 0 (by simp), h1.eventually (hθe k 1 (by simp))]
      with u hu h0 h1
    rwa [comp_apply, comp_apply, h0, h1]
  · obtain ⟨c, hc, hcu⟩ := h.exists_apply_half k
    have h1 : Tendsto (fun u : ℝ => 1 / 2 + u) (𝓝 0) (𝓝 (1 / 2)) :=
      (by fun_prop : Continuous fun u : ℝ => 1 / 2 + u).tendsto' _ _ (by simp)
    refine ⟨c, hc, ?_⟩
    filter_upwards [hcu, h1.eventually (hθe k (1 / 2) (by norm_num))] with u hu h1
    rwa [comp_apply, h1]

/-- **Carried loops.** -/
theorem IsLoopSystem.carried [Nonempty κ] (h : IsLoopSystem (E := ℂ) g w χ a T)
    (hgN : ∀ k u, g k u ∈ N) (he : ∀ x ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e x)
    (hi : InjOn e N) :
    IsLoopSystem (E := ℂ) (fun k => e ∘ g k) (e w) (e ∘ χ) a fun k => e ∘ T k where
  contMDiff k u := (he _ (hgN k u)).contMDiffAt.comp u (h.contMDiff k).contMDiffAt
  mfderiv_ne_zero k u h0 := by
    have h1 := mfderiv_comp u ((he _ (hgN k u)).mdifferentiableAt (by simp))
      ((h.contMDiff k).mdifferentiable (by simp) u)
    have h2 := ((he _ (hgN k u)).mfderivToContinuousLinearEquiv (by simp)).injective
    rw [← ContinuousLinearEquiv.coe_coe, IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe]
      at h2
    exact h.mfderiv_ne_zero k u ((h2.eq_iff' (map_zero _)).1
      ((DFunLike.congr_fun h1 (1 : ℝ)).symm.trans h0))
  apply_zero k := congrArg e (h.apply_zero k)
  apply_one k := congrArg e (h.apply_one k)
  eq_of_eq i k u hu v hv huv := h.eq_of_eq i k u hu v hv (hi (hgN i u) (hgN k v) huv)
  isLocalDiffeomorphAt_star := by
    obtain ⟨k⟩ := ‹Nonempty κ›
    have h1 : g k 0 = χ 0 := by simpa using (h.apply_ray k).self_of_nhds.1
    exact IsLocalDiffeomorphAt.comp (hf := h.isLocalDiffeomorphAt_star) (hg := he _ (h1 ▸ hgN k 0))
  injective_ray := h.injective_ray
  norm_ray := h.norm_ray
  apply_ray k := (h.apply_ray k).mono fun u hu => ⟨congrArg e hu.1, congrArg e hu.2⟩
  isLocalDiffeomorphAt_strip k := IsLocalDiffeomorphAt.comp (hf := h.isLocalDiffeomorphAt_strip k)
    (hg := he _ (h.apply_half k ▸ hgN k _))
  exists_apply_half k := (h.exists_apply_half k).imp fun c hc =>
    ⟨hc.1, hc.2.mono fun u hu => congrArg e hu⟩

/-- **Carried ribbons.**  The thin ones are images of the given ones. -/
theorem IsSurfaceRibbon.exists_carried [Nonempty S] [T2Space S] [T2Space S'] {Γ V : Set S}
    {ε ρ : ℝ} {f : S → ℝ} (hf : IsSurfaceRibbon (E := ℂ) T Γ V ε ρ f) (hρ : 0 < ρ) (hε : 0 < ε)
    (hN : IsOpen N) (hΓ : Γ ⊆ N) (he : ∀ x ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e x)
    (hi : InjOn e N) :
    ∃ V' ε' ρ' f', 0 < ρ' ∧ 0 < ε' ∧
      IsSurfaceRibbon (E := ℂ) (fun k => e ∘ T k) (e '' Γ) V' ε' ρ' f' ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), {y ∈ V' | f' y < t} = e '' {x ∈ V | f x < t} := by
  classical
  obtain ⟨δ, hδN, hδ⟩ := ((hf.eventually_mem hε isClosed_univ hN (by simpa using hΓ)).and
    (Ioo_mem_nhdsGT (lt_min hρ hε))).exists
  replace hδN : ∀ x ∈ V, f x ≤ δ → x ∈ N := fun x hx => hδN x ⟨hx, mem_univ x⟩
  have hW : IsOpen (V ∩ N) := hf.isOpen.inter hN
  let f' : S' → ℝ := fun y => if y ∈ e '' (V ∩ N) then min (f (invFunOn e (V ∩ N) y)) δ else δ
  have hin : ∀ x ∈ V ∩ N, f' (e x) = min (f x) δ := fun x hx => by
    have h1 : invFunOn e (V ∩ N) (e x) = x :=
      (hi.mono inter_subset_right).leftInvOn_invFunOn hx
    simp only [f', if_pos (mem_image_of_mem e hx), h1]
  have hout : ∀ y ∉ e '' (V ∩ N), f' y = δ := fun y hy => if_neg hy
  have hmap : ∀ x ∈ N, map e (𝓝 x) = 𝓝 (e x) := fun x hx => (he x hx).map_nhds_eq'
  have hlt : ∀ x ∈ V, f x < δ → f' (e x) = f x := fun x hx hxδ => by
    rw [hin x ⟨hx, hδN x hx hxδ.le⟩, min_eq_left hxδ.le]
  have hcomp : ∀ x ∈ V, f x < δ → f' ∘ e =ᶠ[𝓝 x] f := fun x hx hxδ => by
    filter_upwards [hf.isOpen.mem_nhds hx, hf.continuous.continuousAt.eventually_lt_const hxδ]
      with y hy hyδ using hlt y hy hyδ
  have hcompact : ∀ t ≤ δ, IsCompact (e '' {x ∈ V | f x ≤ t}) := fun t ht => by
    have h1 : t ≤ ε := ht.trans (hδ.2.le.trans (min_le_right _ _))
    refine (hf.isCompact.of_isClosed_subset (hf.isClosed_le h1) fun x hx => ⟨hx.1, hx.2.trans h1⟩)
      |>.image_of_continuousOn fun x hx => ?_
    exact (he x (hδN x hx.1 (hx.2.trans ht))).contMDiffAt.continuousAt.continuousWithinAt
  have hset : ∀ I ⊆ Iio δ, {y ∈ e '' {x ∈ V | f x < δ} | f' y ∈ I} = e '' {x ∈ V | f x ∈ I} := by
    refine fun I hI => Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨x, hx, rfl⟩, hxI⟩
      exact ⟨x, ⟨hx.1, hlt x hx.1 hx.2 ▸ hxI⟩, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨x, ⟨hx.1, hI hx.2⟩, rfl⟩, (hlt x hx.1 (hI hx.2)).symm ▸ hx.2⟩
  have hsmooth : ∀ x ∈ {x ∈ V | f x < δ}, 0 < f x → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ f' (e x) :=
    fun x hx h0 => Manifold.contMDiffAt_of_comp_isLocalDiffeomorphAt (he x (hδN x hx.1 hx.2.le))
      ((hf.contMDiffAt x hx.1 h0).congr_of_eventuallyEq (hcomp x hx.1 hx.2))
  refine ⟨e '' {x ∈ V | f x < δ}, δ / 2, δ / 2, f', half_pos hδ.1, half_pos hδ.1,
  { isOpen := isOpen_iff_mem_nhds.2 ?_
    subset := image_mono fun x hx => ⟨hf.subset hx, ?_⟩
    continuous := continuous_iff_continuousAt.2 fun y => ?_
    nonneg := fun y => ?_
    eq_zero_iff := ?_
    isCompact := ?_
    contMDiffAt := ?_
    mfderiv_ne_zero := ?_
    apply_square := fun k p hp => ?_ }, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [← hmap x (hδN x hx.1 hx.2.le)]
    exact image_mem_map ((hf.isOpen.inter (isOpen_Iio.preimage hf.continuous)).mem_nhds hx)
  · rw [(hf.eq_zero_iff x (hf.subset hx)).2 hx]
    exact hδ.1
  · by_cases hy : y ∈ e '' (V ∩ N)
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [ContinuousAt, ← hmap x hx.2, tendsto_map'_iff, hin x hx]
      exact ((hf.continuous.min continuous_const).tendsto x).congr'
        ((eventually_of_mem (hW.mem_nhds hx) fun z hz => (hin z hz).symm))
    · have h1 : y ∉ e '' {x ∈ V | f x ≤ δ} := fun ⟨x, hx, hxy⟩ =>
        hy ⟨x, ⟨hx.1, hδN x hx.1 hx.2⟩, hxy⟩
      refine (continuousAt_const (y := δ)).congr (eventually_of_mem
        ((hcompact δ le_rfl).isClosed.isOpen_compl.mem_nhds h1) fun z hz => ?_)
      by_cases hzW : z ∈ e '' (V ∩ N)
      · obtain ⟨x, hx, rfl⟩ := hzW
        rw [hin x hx, min_eq_right (not_le.1 fun h2 => hz ⟨x, ⟨hx.1, h2⟩, rfl⟩).le]
      · exact (hout z hzW).symm
  · by_cases hy : y ∈ e '' (V ∩ N)
    · obtain ⟨x, hx, rfl⟩ := hy
      exact (hin x hx).symm ▸ le_min (hf.nonneg x) hδ.1.le
    · exact (hout y hy).symm ▸ hδ.1.le
  · rintro _ ⟨x, hx, rfl⟩
    rw [hlt x hx.1 hx.2, hf.eq_zero_iff x hx.1, hi.mem_image_iff hΓ (hδN x hx.1 hx.2.le)]
  · exact (hset (Iic (δ / 2)) fun s hs => hs.trans_lt (half_lt_self hδ.1)).symm ▸
      hcompact _ (half_le_self hδ.1.le)
  · rintro _ ⟨x, hx, rfl⟩ h0
    exact hsmooth x hx (hlt x hx.1 hx.2 ▸ h0)
  · rintro _ ⟨x, hx, rfl⟩ h0 h1
    rw [hlt x hx.1 hx.2] at h0
    refine hf.mfderiv_ne_zero x hx.1 h0 ?_
    rw [← (hcomp x hx.1 hx.2).mfderiv_eq, mfderiv_comp x ((hsmooth x hx h0).mdifferentiableAt
      (by simp)) ((he x (hδN x hx.1 hx.2.le)).mdifferentiableAt (by simp)), h1]
    exact ContinuousLinearMap.zero_comp _
  · have h0 : δ / 2 ≤ ρ := (half_le_self hδ.1.le).trans (hδ.2.le.trans (min_le_left _ _))
    have h1 := hf.apply_square k p ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      by linarith [hp.2.1], by linarith [hp.2.2]⟩
    have h2 : f (T k p) < δ := by
      rw [h1.2, abs_lt]
      constructor <;> linarith [hp.1.1, hp.1.2, hδ.1]
    exact ⟨⟨_, ⟨h1.1, h2⟩, rfl⟩, (hlt _ h1.1 h2).trans h1.2⟩
  · filter_upwards [Ioo_mem_nhdsGT hδ.1] with t ht
    exact hset (Iio t) fun s hs => hs.trans ht.2

end FurtherProofs.ContactClass
