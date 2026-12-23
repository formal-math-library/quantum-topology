/-
The linking number of a curve with a Lagrangian is a finite sum of signs.
-/
import Canon.Geometry.Manifold.Symplectic.Tame
import Canon.Homfly.FramedAnnulus.SkeinCount.FourChain
import Canon.Lemmas.Manifold.Intersection
import Canon.Lemmas.FurtherProofs.SkeinCount.StrictCharts

/-!
# The intersections of a curve with a four-chain

Let a curve with boundary on a Lagrangian `L` be transverse to `L` and holomorphic at its boundary.
Near a boundary point it meets the four-chain only on its boundary: to first order a hit is a zero
of `(d, y, r) ↦ d + y ∂₀u - r Jv` with `d` tangent to `L`, and this map is injective, as `L` is
totally real.  At interior points the hits are isolated.  So the interior hits are finite in number.

## Main results

* `SkeinCount.FourChain.IsTransverse.eventually_mem_boundary`: the hits near the boundary.
* `SkeinCount.FourChain.IsTransverse.finite_setOf_eq`: the interior hits are finite in number.
* `SkeinCount.FourChain.IsTransverse.intersectionSign_eq_zero`: boundary points count `0`.
* `SkeinCount.FourChain.IsTransverse.exists_linkingNumber_eq_sum`: the linking number is a finite
  sum of signs.
-/

open scoped Manifold Topology ContDiff
open Set Filter Function Asymptotics Manifold

noncomputable section

namespace SkeinCount

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {i : M → X} {o : Manifold.Orientation IM M} {v : ∀ m : M, TangentSpace IM m}

namespace FourChain

variable (C : FourChain J i o v)

include C in
/-- The threefold is mapped differentiably. -/
theorem contMDiff_map : ContMDiff IM 𝓘(ℝ, E) 1 i := by
  have h := (C.isFourChain.contMDiff.of_le (by simp)).comp
    (C.isFourChain.isBoundary.1.comp ContMDiff.inl)
  exact h.congr fun m => (C.isFourChain.apply_edge (.inl m)).symm

/-- Tangent vectors of the threefold are images of tangent vectors of the boundary of the chain. -/
theorem exists_mfderiv_toFun_eq (mm : M ⊕ M) (a : F) : ∃ b : EuclideanSpace ℝ (Fin 4),
    (show EuclideanSpace ℝ (Fin 4) →L[ℝ] E from
      mfderiv (𝓡∂ 4) 𝓘(ℝ, E) C.toFun (C.edge mm)) b =
    (show F →L[ℝ] E from mfderiv IM 𝓘(ℝ, E) i (Sum.elim id id mm)) a := by
  have h1 := C.isFourChain.contMDiff.mdifferentiable (by simp)
  have h2 := C.isFourChain.isBoundary.1.mdifferentiable one_ne_zero
  rcases mm with m | m
  · have h3 : MDifferentiableAt IM IM (Sum.inl : M → M ⊕ M) m :=
      (ContMDiff.inl (n := 1)).mdifferentiable one_ne_zero m
    have h4 : C.toFun ∘ (C.edge ∘ Sum.inl) = i := funext fun m => C.isFourChain.apply_edge (.inl m)
    refine ⟨(show F →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv IM (𝓡∂ 4) (C.edge ∘ Sum.inl) m) a, ?_⟩
    have h5 := mfderiv_comp m (h1 _) ((h2 _).comp m h3)
    rw [h4] at h5
    exact (DFunLike.congr_fun h5 a).symm
  · have h3 : MDifferentiableAt IM IM (Sum.inr : M → M ⊕ M) m :=
      (ContMDiff.inr (n := 1)).mdifferentiable one_ne_zero m
    have h4 : C.toFun ∘ (C.edge ∘ Sum.inr) = i := funext fun m => C.isFourChain.apply_edge (.inr m)
    refine ⟨(show F →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv IM (𝓡∂ 4) (C.edge ∘ Sum.inr) m) a, ?_⟩
    have h5 := mfderiv_comp m (h1 _) ((h2 _).comp m h3)
    rw [h4] at h5
    exact (DFunLike.congr_fun h5 a).symm

/-- The chain leaves the threefold along `± J v`, with a coordinate of the vector normalised. -/
theorem exists_normalised_ray (mm : M ⊕ M) :
    ∃ (ν : EuclideanSpace ℝ (Fin 4)) (k : ℝ), ν 0 = 1 ∧ k ≠ 0 ∧
    (show EuclideanSpace ℝ (Fin 4) →L[ℝ] E from
      mfderiv (𝓡∂ 4) 𝓘(ℝ, E) C.toFun (C.edge mm)) ν =
    k • (show E from J (i (Sum.elim id id mm))
      (mfderiv IM 𝓘(ℝ, E) i (Sum.elim id id mm) (v (Sum.elim id id mm)))) := by
  have key : ∀ (w : C.carrier) (ν : EuclideanSpace ℝ (Fin 4)),
      Manifold.IsOutwardPointing (𝓡∂ 4) w ν → ν 0 < 0 := fun w ν ⟨hw, ε, hε, h⟩ => by
    have h1 := h (ε / 2) (by positivity) (by linarith)
    rw [interior_range_modelWithCornersEuclideanHalfSpace] at h1
    have h2 : (0 : ℝ) < (extChartAt (𝓡∂ 4) w w - (ε / 2) • ν) 0 := h1
    have h3 := (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero
      (mem_chart_source _ w)).1 hw
    rw [PiLp.sub_apply, h3, PiLp.smul_apply, smul_eq_mul] at h2
    by_contra hν
    nlinarith [mul_nonneg hε.le (not_lt.1 hν)]
  obtain ⟨(ν : EuclideanSpace ℝ (Fin 4)), hν, h⟩ := C.isFourChain.exists_ray mm
  have h0 : ν 0 ≠ 0 := (key _ _ hν).ne
  rcases mm with m | m
  · refine ⟨(ν 0)⁻¹ • ν, -(ν 0)⁻¹, by simp [h0], neg_ne_zero.2 (inv_ne_zero h0), ?_⟩
    rw [map_smul, neg_smul, ← smul_neg]
    exact congrArg _ h
  · refine ⟨(ν 0)⁻¹ • ν, (ν 0)⁻¹, by simp [h0], inv_ne_zero h0, ?_⟩
    rw [map_smul]
    exact congrArg _ h

variable {C} {u : S → X} [IsManifold (𝓡∂ 2) ∞ S]

/-- Boundary points of a transverse curve that lie on the chain lie on its boundary. -/
theorem IsTransverse.mem_range_edge (h : C.IsTransverse u) {p : S} (hp : p ∈ (𝓡∂ 2).boundary S)
    {w : C.carrier} (hw : u p = C.toFun w) : w ∈ range C.edge := by
  obtain ⟨m, hm, -⟩ := h.exists_linearIndependent p hp
  exact C.isFourChain.mem_range w (hw ▸ hm ▸ mem_range_self m)

/-- The boundary of a transverse curve is tangent to the threefold. -/
theorem IsTransverse.exists_mfderiv_eq (h : C.IsTransverse u) (hi : Topology.IsEmbedding i)
    (hinj : ∀ m, Injective (mfderiv IM 𝓘(ℝ, E) i m)) {p : S} (hp : p ∈ (𝓡∂ 2).boundary S) {m : M}
    (hm : i m = u p) : ∃ a : F, (show F →L[ℝ] E from mfderiv IM 𝓘(ℝ, E) i m) a =
      (show EuclideanSpace ℝ (Fin 2) →L[ℝ] E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p)
        (EuclideanSpace.single 1 1) := by
  set DL : F →L[ℝ] E := mfderiv IM 𝓘(ℝ, E) i m with hDL
  set Du : EuclideanSpace ℝ (Fin 2) →L[ℝ] E := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p with hDu
  set α := extChartAt (𝓡∂ 2) p with hα
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1 with he₁
  by_contra hnot
  let T : (F × ℝ) →ₗ[ℝ] E := DL.toLinearMap.comp (LinearMap.fst ℝ F ℝ) -
    (LinearMap.snd ℝ F ℝ).smulRight (Du e₁)
  have hT : LinearMap.ker T = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun x hx => ?_
    have hx' : DL x.1 = x.2 • Du e₁ := sub_eq_zero.1 hx
    by_cases h2 : x.2 = 0
    · rw [h2, zero_smul] at hx'
      exact Prod.ext (hinj m (hx'.trans (map_zero DL).symm)) h2
    · exact absurd ⟨x.2⁻¹ • x.1, by rw [map_smul, hx', smul_smul, inv_mul_cancel₀ h2, one_smul]⟩
        hnot
  have hα0 : α p 0 = 0 :=
    (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero (mem_chart_source _ p)).1 hp
  let z : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => α p + t • e₁
  have hz0 : ∀ t, z t 0 = 0 := fun t => by simp [z, hα0, he₁]
  have hz : Tendsto z (𝓝 0) (𝓝[range (𝓡∂ 2)] (α p)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => ?_⟩
    · have : Continuous z := by fun_prop
      simpa [z] using this.tendsto 0
    · rw [range_modelWithCornersEuclideanHalfSpace]
      exact (hz0 t).ge
  have hq : Tendsto (fun t => α.symm (z t)) (𝓝 0) (𝓝 p) := by
    have := ((continuousAt_extChartAt_symm (I := 𝓡∂ 2) p).tendsto.mono_left
      nhdsWithin_le_nhds).comp hz
    rwa [α.left_inv (mem_extChartAt_source p)] at this
  have hzt : ∀ᶠ t in 𝓝 (0 : ℝ), α (α.symm (z t)) = z t :=
    (hz.eventually (extChartAt_target_mem_nhdsWithin p)).mono fun t ht => α.right_inv ht
  have hb : ∀ᶠ t in 𝓝 (0 : ℝ), u (α.symm (z t)) ∈ range i := by
    filter_upwards [hz.eventually (extChartAt_target_mem_nhdsWithin p)] with t ht
    have hs := α.map_target ht
    obtain ⟨m', hm', -⟩ := h.exists_linearIndependent (α.symm (z t))
      ((Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero (x := p)
        (by rwa [← extChartAt_source (𝓡∂ 2)])).2 (by rw [← hα, α.right_inv ht, hz0]))
    exact ⟨m', hm'⟩
  obtain ⟨μ, hμ, hμ'⟩ := exists_tendsto_lift hi hb
    (hm ▸ (h.contMDiff.continuous.tendsto p).comp hq)
  have o₁ := (isLittleO_extChartAt (C.contMDiff_map.contMDiffAt (x := m)) hm).comp_tendsto
    (hμ.prodMk (tendsto_const_nhds (x := m)))
  have o₂ := (isLittleO_extChartAt ((h.contMDiff.of_le (by simp)).contMDiffAt (x := p))
    rfl).comp_tendsto (hq.prodMk (tendsto_const_nhds (x := p)))
  let ξ : ℝ → F × ℝ := fun t => (extChartAt IM m (μ t) - extChartAt IM m m, t)
  have b₁ : (fun t => extChartAt IM m (μ t) - extChartAt IM m m) =O[𝓝 0] ξ :=
    isBigO_of_le _ fun t => norm_fst_le (ξ t)
  have b₂ : (fun t => α (α.symm (z t)) - α p) =O[𝓝 0] ξ := by
    refine IsBigO.of_bound 1 (hzt.mono fun t ht => ?_)
    rw [ht, one_mul]
    simpa [z, he₁, norm_smul] using norm_snd_le (ξ t)
  have hξ : (fun t => T (ξ t)) =o[𝓝 0] ξ := by
    refine ((o₂.trans_isBigO b₂).sub (o₁.trans_isBigO b₁)).congr' ?_ EventuallyEq.rfl
    filter_upwards [hzt, hμ'] with t ht ht'
    simp only [comp_apply, ht', hm]
    change _ - Du (α (α.symm (z t)) - α p) - (_ - DL _) = DL _ - t • Du e₁
    rw [ht, show z t - α p = t • e₁ by simp [z], map_smul]
    abel
  obtain ⟨t, ht, ht'⟩ := ((eventually_nhdsWithin_of_eventually_nhds (s := {0}ᶜ)
    (eventually_eq_zero_of_isLittleO hT hξ)).and self_mem_nhdsWithin).exists
  exact ht' (congrArg Prod.snd ht)

/-- Near a boundary point of a transverse curve that is holomorphic there, the curve meets the
chain only on its boundary. -/
theorem IsTransverse.eventually_mem_boundary (h : C.IsTransverse u) (hi : Topology.IsEmbedding i)
    (hJ : ∀ (m : M) (a b : TangentSpace IM m),
      J (i m) (mfderiv IM 𝓘(ℝ, E) i m a) = mfderiv IM 𝓘(ℝ, E) i m b → a = 0)
    {p : S} (hp : p ∈ (𝓡∂ 2).boundary S)
    (hhol : (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p (EuclideanSpace.single 0 (1 : ℝ))) =
      (show E from J (u p) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p (EuclideanSpace.single 1 (1 : ℝ)))))
    {w : C.carrier} (hw : u p = C.toFun w) :
    ∀ᶠ x in 𝓝 (p, w), u x.1 = C.toFun x.2 → x.1 ∈ (𝓡∂ 2).boundary S := by
  obtain ⟨mm, rfl⟩ := h.mem_range_edge hp hw
  set m : M := Sum.elim id id mm with hmm
  have hm : i m = u p := (C.isFourChain.apply_edge mm).symm.trans hw.symm
  have hinj : ∀ m, Injective (mfderiv IM 𝓘(ℝ, E) i m) := fun m =>
    (injective_iff_map_eq_zero _).2 fun a ha => hJ m a 0 (by rw [ha, map_zero, map_zero])
  obtain ⟨a, ha⟩ := h.exists_mfderiv_eq hi hinj hp hm
  obtain ⟨ν, k, hν, hk, hray⟩ := C.exists_normalised_ray mm
  rw [← hmm] at hray
  obtain ⟨m', hm', hli⟩ := h.exists_linearIndependent p hp
  obtain rfl : m' = m := hi.injective (hm'.trans hm.symm)
  set DL : F →L[ℝ] E := mfderiv IM 𝓘(ℝ, E) i m with hDL
  set Du : EuclideanSpace ℝ (Fin 2) →L[ℝ] E := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p with hDu
  set DC : EuclideanSpace ℝ (Fin 4) →L[ℝ] E := mfderiv (𝓡∂ 4) 𝓘(ℝ, E) C.toFun (C.edge mm) with hDC
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 with he₀
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1 with he₁
  let T : (F × ℝ × ℝ) →ₗ[ℝ] E := DL.toLinearMap.comp (LinearMap.fst ℝ F (ℝ × ℝ)) +
    ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ F (ℝ × ℝ))).smulRight (Du e₀) -
    ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ F (ℝ × ℝ))).smulRight (DC ν)
  have hT : LinearMap.ker T = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun ⟨d, y, r⟩ hx => ?_
    change DL d + y • Du e₀ - r • DC ν = 0 at hx
    let Jm : E →L[ℝ] E := J (i m)
    let ξ : F := v m
    have h0 : Du e₀ = Jm (DL a) := by
      rw [ha]
      exact hhol.trans (congrArg (fun x => (show E →L[ℝ] E from J x) (Du e₁)) hm.symm)
    have h1 : DC ν = k • Jm (DL ξ) := hray
    have h2 : Jm (DL (y • a - (r * k) • ξ)) = DL (-d) := by
      rw [h0, h1, smul_smul] at hx
      simp only [map_sub, map_smul, map_neg]
      rw [eq_neg_iff_add_eq_zero, ← hx]
      abel
    have h3 : y • a - (r * k) • ξ = 0 := hJ m _ _ h2
    obtain ⟨hy, hr⟩ := (LinearIndependent.pair_iff.1 hli) y (-(r * k)) (by
      have h4 : y • Du e₁ - (r * k) • DL ξ = 0 := by
        rw [← ha, ← map_smul, ← map_smul, ← map_sub, h3, map_zero]
      rw [neg_smul, ← sub_eq_add_neg]
      exact h4)
    have hr0 : r = 0 := (mul_eq_zero.1 (neg_eq_zero.1 hr)).resolve_right hk
    rw [hy, hr0, zero_smul, zero_smul, add_zero, sub_zero] at hx
    rw [hy, hr0, hinj m (hx.trans (map_zero DL).symm)]
    rfl
  obtain ⟨π, hπ, hπ'⟩ := exists_tendsto_boundary hp (show e₀ 0 = 1 by simp [he₀])
  obtain ⟨ρ, hρ, hρ'⟩ := exists_tendsto_boundary
    (C.isFourChain.isBoundary.2.2.1 ▸ mem_range_self mm : C.edge mm ∈ (𝓡∂ 4).boundary C.carrier) hν
  set α := extChartAt (𝓡∂ 2) p with hα
  set β := extChartAt (𝓡∂ 4) (C.edge mm) with hβ
  rw [nhds_prod_eq]
  set l := 𝓝 p ×ˢ 𝓝 (C.edge mm) with hl
  have t₁ : Tendsto Prod.fst l (𝓝 p) := tendsto_fst
  have t₂ : Tendsto Prod.snd l (𝓝 (C.edge mm)) := tendsto_snd
  -- the points of the threefold below
  obtain ⟨μ₁, hμ₁, hμ₁'⟩ := exists_tendsto_lift hi (l := l) (g := fun x => u (π x.1))
    (y₀ := m) ((t₁.eventually hπ').mono fun x hx => by
      obtain ⟨m, hm, -⟩ := h.exists_linearIndependent _ hx.1
      exact ⟨m, hm⟩)
    (hm ▸ (h.contMDiff.continuous.tendsto p).comp (hπ.comp t₁))
  obtain ⟨μ₂, hμ₂, hμ₂'⟩ := exists_tendsto_lift hi (l := l) (g := fun x => C.toFun (ρ x.2))
    (y₀ := m) ((t₂.eventually hρ').mono fun x hx => by
      obtain ⟨m, hm⟩ := (C.isFourChain.isBoundary.2.2.1 ▸ hx.1 : ρ x.2 ∈ range C.edge)
      exact ⟨_, (C.isFourChain.apply_edge m).symm.trans (congrArg C.toFun hm)⟩)
    (hm.trans hw ▸ (C.isFourChain.contMDiff.continuous.tendsto _).comp (hρ.comp t₂))
  have o₁ := (isLittleO_extChartAt (C.contMDiff_map.contMDiffAt (x := m)) hm).comp_tendsto
    (hμ₁.prodMk hμ₂)
  have o₂ := (isLittleO_extChartAt ((h.contMDiff.of_le (by simp)).contMDiffAt (x := p))
    rfl).comp_tendsto (t₁.prodMk (hπ.comp t₁))
  have o₃ := (isLittleO_extChartAt ((C.isFourChain.contMDiff.of_le (by simp)).contMDiffAt
    (x := C.edge mm)) hw.symm).comp_tendsto (t₂.prodMk (hρ.comp t₂))
  let ξ : S × C.carrier → F × ℝ × ℝ := fun x =>
    (extChartAt IM m (μ₁ x) - extChartAt IM m (μ₂ x), α x.1 0, β x.2 0)
  have b₁ : (fun x => extChartAt IM m (μ₁ x) - extChartAt IM m (μ₂ x)) =O[l] ξ :=
    isBigO_of_le _ fun x => norm_fst_le (ξ x)
  have b₂ : (fun x : S × C.carrier => α x.1 - α (π x.1)) =O[l] ξ := by
    refine IsBigO.of_bound ‖e₀‖ ((t₁.eventually hπ').mono fun x hx => ?_)
    rw [hx.2, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left ((norm_fst_le (ξ x).2).trans (norm_snd_le (ξ x)))
      (norm_nonneg _)
  have b₃ : (fun x : S × C.carrier => β x.2 - β (ρ x.2)) =O[l] ξ := by
    refine IsBigO.of_bound ‖ν‖ ((t₂.eventually hρ').mono fun x hx => ?_)
    rw [hx.2, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left ((norm_snd_le (ξ x).2).trans (norm_snd_le (ξ x)))
      (norm_nonneg _)
  have hξ : (fun x => T (ξ x)) =o[l ⊓ 𝓟 {x | u x.1 = C.toFun x.2}] ξ := by
    refine ((((o₃.trans_isBigO b₃).sub (o₂.trans_isBigO b₂)).sub (o₁.trans_isBigO b₁)).mono
      inf_le_left).congr' ?_ EventuallyEq.rfl
    filter_upwards [(t₁.eventually hπ').filter_mono inf_le_left,
      (t₂.eventually hρ').filter_mono inf_le_left, hμ₁'.filter_mono inf_le_left,
      hμ₂'.filter_mono inf_le_left, mem_inf_of_right (mem_principal_self _)] with x h₂ h₃ h₁ h₁' hx
    simp only [comp_apply, h₁, h₁', show u x.1 = C.toFun x.2 from hx]
    change _ - DC (β x.2 - β (ρ x.2)) - (_ - Du (α x.1 - α (π x.1))) - (_ - DL _) =
      DL _ + α x.1 0 • Du e₀ - β x.2 0 • DC ν
    rw [h₂.2, h₃.2, map_smul, map_smul]
    abel
  filter_upwards [eventually_inf_principal.1 (eventually_eq_zero_of_isLittleO hT hξ),
    t₁.eventually (chart_source_mem_nhds (EuclideanHalfSpace 2) p)] with x hx hs hx'
  exact (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero hs).2
    (congrArg (fun y => y.2.1) (hx hx'))

/-- A transverse curve that is holomorphic at its boundary meets the chain in finitely many
interior points. -/
theorem IsTransverse.finite_setOf_eq [T2Space X] [CompactSpace S] (h : C.IsTransverse u)
    (hi : Topology.IsEmbedding i)
    (hJ : ∀ (m : M) (a b : TangentSpace IM m),
      J (i m) (mfderiv IM 𝓘(ℝ, E) i m a) = mfderiv IM 𝓘(ℝ, E) i m b → a = 0)
    (hE : Module.finrank ℝ E = 6)
    (hhol : ∀ p ∈ (𝓡∂ 2).boundary S,
      (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p (EuclideanSpace.single 0 (1 : ℝ))) =
      (show E from J (u p) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p (EuclideanSpace.single 1 (1 : ℝ))))) :
    {x : S × C.carrier | x.1 ∈ (𝓡∂ 2).interior S ∧ u x.1 = C.toFun x.2}.Finite := by
  have hE' : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hu := h.contMDiff.continuous
  have hC := C.isFourChain.contMDiff.continuous
  have hK : IsCompact {x : S × C.carrier | u x.1 = C.toFun x.2} :=
    (isCompact_univ.prod <| C.isFourChain.isProperMap.isCompact_preimage <|
      isCompact_range hu).of_isClosed_subset
      (isClosed_eq (hu.comp continuous_fst) (hC.comp continuous_snd))
      fun x hx => ⟨mem_univ _, x.1, hx⟩
  by_contra hinf
  obtain ⟨⟨p, w⟩, hx, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK
    fun x hx => hx.2
  rw [accPt_iff_frequently] at hacc
  rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint p with hp | hp
  · have hs := h.surjective_sumDeriv p hp w hx
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4)) =
        Module.finrank ℝ E := by simp [hE]
    obtain ⟨y, hy, hy'⟩ := (hacc.and_eventually (eventually_eq_of_injective_sumDeriv
      ((h.contMDiff.of_le (by simp)).contMDiffAt (x := p))
      ((C.isFourChain.contMDiff.of_le (by simp)).contMDiffAt (x := w)) hx
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).2 hs))).exists
    exact hy.1 (hy' hy.2.2)
  · obtain ⟨y, hy, hy'⟩ := (hacc.and_eventually
      (h.eventually_mem_boundary hi hJ hp (hhol p hp) hx)).exists
    exact (𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint y.1 |>.1 hy.2.1 (hy' hy.2.2)

/-- The boundary points of a transverse curve, which lie on the chain, have the sign `0`. -/
theorem IsTransverse.intersectionSign_eq_zero (h : C.IsTransverse u) (hi : Topology.IsEmbedding i)
    (hinj : ∀ m, Injective (mfderiv IM 𝓘(ℝ, E) i m)) (oS : Manifold.Orientation (𝓡∂ 2) S)
    (oX : Manifold.Orientation 𝓘(ℝ, E) X) {p : S} (hp : p ∈ (𝓡∂ 2).boundary S) (w : C.carrier) :
    Manifold.intersectionSign oS C.orientation oX u C.toFun p w = 0 := by
  by_contra hne
  obtain ⟨hw, hb⟩ := Manifold.intersectionSign_ne_zero_iff.1 hne
  obtain ⟨mm, rfl⟩ := h.mem_range_edge hp hw
  obtain ⟨a, ha⟩ := h.exists_mfderiv_eq hi hinj hp
    ((C.isFourChain.apply_edge mm).symm.trans hw.symm)
  obtain ⟨b, hb'⟩ := C.exists_mfderiv_toFun_eq mm a
  have h0 := hb.1 (a₁ := (EuclideanSpace.single 1 1, -b)) (a₂ := 0) (by
    rw [map_zero]
    exact (congrArg₂ (· + ·) ha.symm ((map_neg _ b).trans (congrArg Neg.neg hb'))).trans
      (add_neg_cancel _))
  have h1 := congrArg (fun x => x.1 1) h0
  simp at h1

end FourChain

/-- A Lagrangian is totally real for a tame almost complex structure. -/
theorem eq_zero_of_isLagrangianEmbedding {σ : SymplecticForm 𝓘(ℝ, E) X} (hσ : σ.IsTamed J)
    (hi : σ.IsLagrangianEmbedding IM i) (m : M) (a b : TangentSpace IM m)
    (h : J (i m) (mfderiv IM 𝓘(ℝ, E) i m a) = mfderiv IM 𝓘(ℝ, E) i m b) : a = 0 := by
  by_contra ha
  have h0 : mfderiv IM 𝓘(ℝ, E) i m a ≠ 0 := fun h0 =>
    ha (hi.1.injective_mfderiv m (h0.trans (map_zero _).symm))
  have h1 := hσ (i m) _ h0
  rw [h, hi.2.2 m a b] at h1
  exact lt_irrefl 0 h1

/-- Let a compact curve with boundary on a totally real threefold be transverse to it, and
holomorphic at the boundary.  Then it meets the chain in finitely many interior points, each of them
has the sign `1` or `-1`, and the linking number is the sum of these signs. -/
theorem FourChain.IsTransverse.exists_linkingNumber_eq_sum_of_totallyReal [T2Space X]
    [BorderedRiemannSurface S] [CompactSpace S] {C : FourChain J i o v} {u : S → X}
    (h : C.IsTransverse u)
    (hJ : IsAlmostComplexStructure J) (hE : Module.finrank ℝ E = 6) (hi : Topology.IsEmbedding i)
    (hi' : ∀ (m : M) (a b : TangentSpace IM m),
      J (i m) (mfderiv IM 𝓘(ℝ, E) i m a) = mfderiv IM 𝓘(ℝ, E) i m b → a = 0)
    (hhol : ∀ p ∈ (𝓡∂ 2).boundary S,
      (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p (EuclideanSpace.single 0 (1 : ℝ))) =
      (show E from J (u p) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p (EuclideanSpace.single 1 (1 : ℝ))))) :
    ∃ s : Finset (S × C.carrier),
      (∀ x, x ∈ s ↔ x.1 ∈ (𝓡∂ 2).interior S ∧ u x.1 = C.toFun x.2) ∧
      (∀ x ∈ s, Manifold.intersectionSign (BorderedRiemannSurface.orientation S) C.orientation
        (almostComplexOrientation hJ) u C.toFun x.1 x.2 ∈ ({1, -1} : Set ℤ)) ∧
      C.linkingNumber hJ u = ∑ x ∈ s, Manifold.intersectionSign
        (BorderedRiemannSurface.orientation S) C.orientation (almostComplexOrientation hJ) u
        C.toFun x.1 x.2 := by
  have hfin := h.finite_setOf_eq hi hi' hE hhol
  refine ⟨hfin.toFinset, fun x => hfin.mem_toFinset, fun x hx => ?_, ?_⟩
  · obtain ⟨hp, hx⟩ := hfin.mem_toFinset.1 hx
    have hs := h.surjective_sumDeriv x.1 hp x.2 hx
    have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4)) =
        Module.finrank ℝ E := by simp [hE]
    have hne := Manifold.intersectionSign_ne_zero_iff (oA := BorderedRiemannSurface.orientation S)
      (oB := C.orientation) (oN := almostComplexOrientation hJ) |>.2
      ⟨hx, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).2 hs, hs⟩
    rcases Manifold.intersectionSign_mem (BorderedRiemannSurface.orientation S) C.orientation
      (almostComplexOrientation hJ) u C.toFun x.1 x.2 with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
    · exact absurd h1 hne
  · refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
    refine hfin.mem_toFinset.2 ⟨?_, (Manifold.intersectionSign_ne_zero_iff.1 hx).1⟩
    by_contra hp
    exact hx (h.intersectionSign_eq_zero hi (fun m => (injective_iff_map_eq_zero _).2 fun a ha =>
      hi' m a 0 (by rw [ha, map_zero, map_zero])) _ _
      ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint x.1 |>.resolve_left hp) x.2)

/-- The same for a Lagrangian and a tame almost complex structure. -/
theorem FourChain.IsTransverse.exists_linkingNumber_eq_sum [T2Space X]
    [BorderedRiemannSurface S] [CompactSpace S] {C : FourChain J i o v} {u : S → X}
    (h : C.IsTransverse u)
    (hJ : IsAlmostComplexStructure J) {σ : SymplecticForm 𝓘(ℝ, E) X} (hσ : σ.IsTamed J)
    (hi : σ.IsLagrangianEmbedding IM i)
    (hhol : ∀ p ∈ (𝓡∂ 2).boundary S,
      (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p (EuclideanSpace.single 0 (1 : ℝ))) =
      (show E from J (u p) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p (EuclideanSpace.single 1 (1 : ℝ))))) :
    ∃ s : Finset (S × C.carrier),
      (∀ x, x ∈ s ↔ x.1 ∈ (𝓡∂ 2).interior S ∧ u x.1 = C.toFun x.2) ∧
      (∀ x ∈ s, Manifold.intersectionSign (BorderedRiemannSurface.orientation S) C.orientation
        (almostComplexOrientation hJ) u C.toFun x.1 x.2 ∈ ({1, -1} : Set ℤ)) ∧
      C.linkingNumber hJ u = ∑ x ∈ s, Manifold.intersectionSign
        (BorderedRiemannSurface.orientation S) C.orientation (almostComplexOrientation hJ) u
        C.toFun x.1 x.2 := by
  have hF : Module.finrank ℝ F + 1 = 4 := by
    obtain ⟨hF, -⟩ := C.isFourChain.isBoundary.2.2.2.2
    rwa [finrank_euclideanSpace_fin] at hF
  exact h.exists_linkingNumber_eq_sum_of_totallyReal hJ (by rw [hi.2.1]; omega) hi.1.isEmbedding
    (eq_zero_of_isLagrangianEmbedding hσ hi) hhol

end SkeinCount
