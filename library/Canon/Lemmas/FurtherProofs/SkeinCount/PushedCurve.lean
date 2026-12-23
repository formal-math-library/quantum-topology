/-
The linking number of a curve with a Lagrangian, by a shift of the curve off the Lagrangian.
-/
import Canon.Lemmas.Manifold.TubeIntersection.Count
import Canon.Lemmas.FurtherProofs.SkeinCount.ChainHits

/-!
# Curves that are pushed off the Lagrangian

Let a curve `u` with boundary on a Lagrangian `L` be transverse to `L` and holomorphic at its
boundary.  Along the boundary choose tangent vectors `ν` of `L` that are independent of the vector
field `v` and of the direction of the boundary, and shift `u` near its boundary in the direction
`Jν`.  The shifted curve meets the four-chain only where `u` does in interior points, so that its
intersection number with the chain is the linking number of `u`.

## Main results

* `SkeinCount.FourChain.IsTransverse.eventually_notMem_range`: the shifted part of the curve does
  not meet the chain.
* `SkeinCount.FourChain.IsTransverse.eventually_intersectionNumber_eq`: **the intersection number**
  of the shifted curve is the linking number.
* `SkeinCount.FourChain.IsTransverse.exists_mem_nhdsSet`: the neighbourhoods of the boundary in
  which the curve may be shifted.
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

variable {C : FourChain J i o v} {u : S → X}

/-- Near a boundary point of a transverse curve that is holomorphic there, the curves that are
shifted in the direction `Jν` do not meet the chain. -/
theorem IsTransverse.eventually_eq_zero [IsManifold (𝓡∂ 2) ∞ S] (h : C.IsTransverse u)
    {Φ : ℝ × S → X} (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ Φ) (hΦ0 : ∀ p, Φ (0, p) = u p)
    {p : S} (hp : p ∈ (𝓡∂ 2).boundary S)
    (hhol : (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p (EuclideanSpace.single 0 (1 : ℝ))) =
      (show E from J (u p) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p (EuclideanSpace.single 1 (1 : ℝ)))))
    {m : M} (hm : i m = u p) {ν : F}
    (hν : LinearIndependent ℝ
      ![(show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p (EuclideanSpace.single 1 (1 : ℝ))),
        (show E from mfderiv IM 𝓘(ℝ, E) i m (v m)), (show E from mfderiv IM 𝓘(ℝ, E) i m ν)])
    (hs : (show E from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => Φ (s, p)) 0 (1 : ℝ)) =
      J (i m) (mfderiv IM 𝓘(ℝ, E) i m ν))
    {w : C.carrier} (hw : u p = C.toFun w) :
    ∀ᶠ x : ℝ × S × C.carrier in 𝓝 (0, p, w), Φ (x.1, x.2.1) = C.toFun x.2.2 → x.1 = 0 := by
  have hrays (n : M ⊕ M) : ∃ (μ : EuclideanSpace ℝ (Fin 4)) (k : ℝ), k ≠ 0 ∧
      (show E from mfderiv (𝓡∂ 4) 𝓘(ℝ, E) C.toFun (C.edge n) μ) =
        k • (show E from J (i (Sum.elim id id n))
          (mfderiv IM 𝓘(ℝ, E) i (Sum.elim id id n) (v (Sum.elim id id n)))) := by
    rcases n with n | n
    · obtain ⟨μ, -, hμ'⟩ := C.exists_ray (Sum.inl n)
      refine ⟨μ, -1, by norm_num, ?_⟩
      rw [neg_one_smul]
      exact hμ'
    · obtain ⟨μ, -, hμ'⟩ := C.exists_ray (Sum.inr n)
      refine ⟨μ, 1, one_ne_zero, ?_⟩
      rw [one_smul]
      exact hμ'
  obtain ⟨σ, hσ, hiσ⟩ := C.isFourChain.exists_isLagrangianEmbedding
  have hi := hiσ.1.isEmbedding
  have hJ := eq_zero_of_isLagrangianEmbedding hσ hiσ
  obtain ⟨mm, rfl⟩ := h.mem_range_edge hp hw
  obtain rfl : Sum.elim id id mm = m :=
    hi.injective ((C.isFourChain.apply_edge mm).symm.trans (hw.symm.trans hm.symm))
  set m : M := Sum.elim id id mm with hmm
  have hinj : ∀ m, Injective (mfderiv IM 𝓘(ℝ, E) i m) := hiσ.1.injective_mfderiv
  obtain ⟨a, ha⟩ := h.exists_mfderiv_eq hi hinj hp hm
  obtain ⟨μ₀, k₀, hk₀, hray₀⟩ := hrays mm
  rw [← hmm] at hray₀
  set DL : F →L[ℝ] E := mfderiv IM 𝓘(ℝ, E) i m with hDL
  set Du : EuclideanSpace ℝ (Fin 2) →L[ℝ] E := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p with hDu
  set DC : EuclideanSpace ℝ (Fin 4) →L[ℝ] E := mfderiv (𝓡∂ 4) 𝓘(ℝ, E) C.toFun (C.edge mm) with hDC
  set DΦ : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] E :=
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) Φ (0, p) with hDΦ
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 with he₀
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1 with he₁
  let Jm : E →L[ℝ] E := J (i m)
  have hΦ' (t : ℝ) (δ : EuclideanSpace ℝ (Fin 2)) : DΦ (t, δ) = t • Jm (DL ν) + Du δ := by
    let DΦ' : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => Φ (s, p)) 0
    have h1 : (fun q => Φ (0, q)) = u := funext hΦ0
    have h2 := mfderiv_prod_eq_add_apply (v := ((t, δ) : ℝ × EuclideanSpace ℝ (Fin 2)))
      (hΦ.mdifferentiable (by simp) (0, p))
    dsimp only at h2
    rw [h1] at h2
    have h3 : DΦ' t = t • DΦ' 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    exact h2.trans (congrArg (· + Du δ) (h3.trans (congrArg (t • ·) hs)))
  let ξ₀ : F := v m
  have hray₁ : DC μ₀ = k₀ • Jm (DL ξ₀) := hray₀
  -- the ray is not tangent to the boundary of the chain, as the Lagrangian is totally real
  have hμ₀ : μ₀ 0 ≠ 0 := by
    intro h0
    have hv : ξ₀ ≠ 0 := C.field_ne_zero m
    let T₀ : (F × ℝ) →ₗ[ℝ] E := DL.toLinearMap.comp (LinearMap.fst ℝ F ℝ) -
      (LinearMap.snd ℝ F ℝ).smulRight (DC μ₀)
    have hT₀ : LinearMap.ker T₀ = ⊥ := by
      refine LinearMap.ker_eq_bot'.2 fun ⟨d, r⟩ hx => ?_
      change DL d - r • DC μ₀ = 0 at hx
      have h2 : Jm (DL ((r * k₀) • ξ₀)) = DL d := by
        rw [hray₁, smul_smul] at hx
        simp only [map_smul]
        exact (sub_eq_zero.1 hx).symm
      have h3 : (r * k₀) • ξ₀ = 0 := hJ m _ _ h2
      have hr : r = 0 := (mul_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right hv)).resolve_right hk₀
      rw [hr, zero_smul, sub_zero] at hx
      have hd : d = 0 := hinj m (hx.trans (map_zero DL).symm)
      exact Prod.ext hd hr
    have hb : C.edge mm ∈ (𝓡∂ 4).boundary C.carrier :=
      C.isFourChain.isBoundary.2.2.1 ▸ mem_range_self mm
    obtain ⟨e, he⟩ : ∃ e : EuclideanSpace ℝ (Fin 4), e 0 = 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    have he' : (e + μ₀) 0 = 1 := by simp [he, h0]
    obtain ⟨ρ₁, hρ₁, hρ₁'⟩ := exists_tendsto_boundary hb he
    obtain ⟨ρ₂, hρ₂, hρ₂'⟩ := exists_tendsto_boundary hb he'
    set β := extChartAt (𝓡∂ 4) (C.edge mm) with hβ
    have hd : ∀ᶠ x in 𝓝 (C.edge mm), β (ρ₁ x) - β (ρ₂ x) = β x 0 • μ₀ := by
      filter_upwards [hρ₁', hρ₂'] with x h₁ h₂
      calc β (ρ₁ x) - β (ρ₂ x) = (β x - β (ρ₂ x)) - (β x - β (ρ₁ x)) := by abel
        _ = β x 0 • (e + μ₀) - β x 0 • e := congrArg₂ (· - ·) h₂.2 h₁.2
        _ = β x 0 • μ₀ := by rw [smul_add, add_sub_cancel_left]
    obtain ⟨κ₁, hκ₁, hκ₁'⟩ := exists_tendsto_lift hi (l := 𝓝 (C.edge mm))
      (g := fun x => C.toFun (ρ₁ x)) (y₀ := m) (hρ₁'.mono fun x hx => by
        obtain ⟨n, hn⟩ := (C.isFourChain.isBoundary.2.2.1 ▸ hx.1 : ρ₁ x ∈ range C.edge)
        exact ⟨_, (C.isFourChain.apply_edge n).symm.trans (congrArg C.toFun hn)⟩)
      (hm.trans hw ▸ (C.isFourChain.contMDiff.continuous.tendsto _).comp hρ₁)
    obtain ⟨κ₂, hκ₂, hκ₂'⟩ := exists_tendsto_lift hi (l := 𝓝 (C.edge mm))
      (g := fun x => C.toFun (ρ₂ x)) (y₀ := m) (hρ₂'.mono fun x hx => by
        obtain ⟨n, hn⟩ := (C.isFourChain.isBoundary.2.2.1 ▸ hx.1 : ρ₂ x ∈ range C.edge)
        exact ⟨_, (C.isFourChain.apply_edge n).symm.trans (congrArg C.toFun hn)⟩)
      (hm.trans hw ▸ (C.isFourChain.contMDiff.continuous.tendsto _).comp hρ₂)
    have oL := (isLittleO_extChartAt (C.contMDiff_map.contMDiffAt (x := m)) hm).comp_tendsto
      (hκ₁.prodMk hκ₂)
    have oC := (isLittleO_extChartAt ((C.isFourChain.contMDiff.of_le (by simp)).contMDiffAt
      (x := C.edge mm)) hw.symm).comp_tendsto (hρ₁.prodMk hρ₂)
    let ξ : C.carrier → F × ℝ := fun x =>
      (extChartAt IM m (κ₁ x) - extChartAt IM m (κ₂ x), β x 0)
    have b₁ : (fun x => extChartAt IM m (κ₁ x) - extChartAt IM m (κ₂ x)) =O[𝓝 (C.edge mm)] ξ :=
      isBigO_of_le _ fun x => norm_fst_le (ξ x)
    have b₂ : (fun x => β (ρ₁ x) - β (ρ₂ x)) =O[𝓝 (C.edge mm)] ξ := by
      refine IsBigO.of_bound ‖μ₀‖ (hd.mono fun x hx => ?_)
      rw [hx, norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_left (norm_snd_le (ξ x)) (norm_nonneg _)
    have hξ : (fun x => T₀ (ξ x)) =o[𝓝 (C.edge mm)] ξ := by
      refine ((oC.trans_isBigO b₂).sub (oL.trans_isBigO b₁)).congr' ?_ EventuallyEq.rfl
      filter_upwards [hd, hκ₁', hκ₂'] with x hx h₁ h₂
      simp only [comp_apply, h₁, h₂]
      change _ - DC (β (ρ₁ x) - β (ρ₂ x)) -
        (_ - DL (extChartAt IM m (κ₁ x) - extChartAt IM m (κ₂ x))) =
        DL (extChartAt IM m (κ₁ x) - extChartAt IM m (κ₂ x)) - β x 0 • DC μ₀
      rw [hx, map_smul]
      abel
    have hz : ∀ᶠ x in 𝓝 (C.edge mm), β x 0 = 0 :=
      (eventually_eq_zero_of_isLittleO hT₀ hξ).mono fun x hx => congrArg Prod.snd hx
    have hz' : ∀ᶠ y : EuclideanSpace ℝ (Fin 4) in 𝓝[range (𝓡∂ 4)] (β (C.edge mm)), y 0 = 0 := by
      rw [hβ, ← map_extChartAt_nhds]
      exact hz
    have hR : range (𝓡∂ 4) = {y : EuclideanSpace ℝ (Fin 4) | 0 ≤ y 0} :=
      range_euclideanHalfSpace 4
    have hβ0 : β (C.edge mm) ∈ range (𝓡∂ 4) :=
      mem_range_self (chartAt (EuclideanHalfSpace 4) (C.edge mm) (C.edge mm))
    rw [hR] at hβ0
    have hβ0' : 0 ≤ β (C.edge mm) 0 := hβ0
    have hadd (y : EuclideanSpace ℝ (Fin 4)) (t : ℝ) : (y + t • e) 0 = y 0 + t := by simp [he]
    have ht : Tendsto (fun t : ℝ => β (C.edge mm) + t • e) (𝓝[>] 0)
        (𝓝[range (𝓡∂ 4)] (β (C.edge mm))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hc : Continuous fun t : ℝ => β (C.edge mm) + t • e :=
          continuous_const.add (continuous_id.smul continuous_const)
        exact (hc.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rw [hR]
        exact (add_nonneg hβ0' (le_of_lt ht)).trans_eq (hadd _ t).symm
    obtain ⟨t, ht₁, ht₂⟩ := ((ht.eventually hz').and eventually_mem_nhdsWithin).exists
    have ht₃ : β (C.edge mm) 0 + t = 0 := (hadd _ t).symm.trans ht₁
    have ht₄ : 0 < t := ht₂
    linarith
  obtain ⟨μ, k, hμ, hk, hray⟩ : ∃ (μ : EuclideanSpace ℝ (Fin 4)) (k : ℝ), μ 0 = 1 ∧ k ≠ 0 ∧
      DC μ = k • Jm (DL ξ₀) :=
    ⟨(μ₀ 0)⁻¹ • μ₀, (μ₀ 0)⁻¹ * k₀, by simp [hμ₀], mul_ne_zero (inv_ne_zero hμ₀) hk₀, by
      rw [map_smul, hray₁, smul_smul]⟩
  let T : (F × ℝ × ℝ × ℝ) →ₗ[ℝ] E := DL.toLinearMap.comp (LinearMap.fst ℝ F (ℝ × ℝ × ℝ)) +
    ((LinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (LinearMap.snd ℝ F (ℝ × ℝ × ℝ))).smulRight (Jm (DL ν)) +
    ((LinearMap.fst ℝ ℝ ℝ).comp ((LinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
      (LinearMap.snd ℝ F (ℝ × ℝ × ℝ)))).smulRight (Du e₀) -
    ((LinearMap.snd ℝ ℝ ℝ).comp ((LinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
      (LinearMap.snd ℝ F (ℝ × ℝ × ℝ)))).smulRight (DC μ)
  have hT : LinearMap.ker T = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun ⟨d, t, y, r⟩ hx => ?_
    change DL d + t • Jm (DL ν) + y • Du e₀ - r • DC μ = 0 at hx
    have h0 : Du e₀ = Jm (DL a) := by
      rw [ha]
      exact hhol.trans (congrArg (fun x => (show E →L[ℝ] E from J x) (Du e₁)) hm.symm)
    have h1 : DC μ = k • Jm (DL ξ₀) := hray
    have h2 : Jm (DL (t • ν + y • a - (r * k) • ξ₀)) = DL (-d) := by
      rw [h0, h1, smul_smul] at hx
      simp only [map_sub, map_add, map_smul, map_neg]
      rw [eq_neg_iff_add_eq_zero, ← hx]
      abel
    have h3 : t • ν + y • a - (r * k) • ξ₀ = 0 := hJ m _ _ h2
    have h4 := Fintype.linearIndependent_iff.1 hν ![y, -(r * k), t] (by
      rw [Fin.sum_univ_three]
      change y • Du e₁ + (-(r * k)) • DL ξ₀ + t • DL ν = 0
      rw [← ha, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add, neg_smul,
        ← (map_zero DL), ← h3]
      congr 1
      abel)
    have hy : y = 0 := h4 0
    have hr : r = 0 := (mul_eq_zero.1 (neg_eq_zero.1 (h4 1))).resolve_right hk
    have ht : t = 0 := h4 2
    rw [hy, hr, ht, zero_smul, zero_smul, zero_smul, add_zero, add_zero, sub_zero] at hx
    rw [hy, hr, ht, hinj m (hx.trans (map_zero DL).symm)]
    rfl
  obtain ⟨π, hπ, hπ'⟩ := exists_tendsto_boundary hp (show e₀ 0 = 1 by simp [he₀])
  obtain ⟨ρ, hρ, hρ'⟩ := exists_tendsto_boundary
    (C.isFourChain.isBoundary.2.2.1 ▸ mem_range_self mm : C.edge mm ∈ (𝓡∂ 4).boundary C.carrier) hμ
  set α := extChartAt (𝓡∂ 2) p with hα
  set β := extChartAt (𝓡∂ 4) (C.edge mm) with hβ
  set l := 𝓝 ((0 : ℝ), p, C.edge mm) with hl
  have t₀ : Tendsto Prod.fst l (𝓝 0) := continuous_fst.tendsto _
  have t₁ : Tendsto (fun x => x.2.1) l (𝓝 p) := (continuous_fst.comp continuous_snd).tendsto _
  have t₂ : Tendsto (fun x => x.2.2) l (𝓝 (C.edge mm)) :=
    (continuous_snd.comp continuous_snd).tendsto _
  -- the points of the threefold below
  obtain ⟨μ₁, hμ₁, hμ₁'⟩ := exists_tendsto_lift hi (l := l) (g := fun x => u (π x.2.1))
    (y₀ := m) ((t₁.eventually hπ').mono fun x hx => by
      obtain ⟨m, hm, -⟩ := h.exists_linearIndependent _ hx.1
      exact ⟨m, hm⟩)
    (hm ▸ (h.contMDiff.continuous.tendsto p).comp (hπ.comp t₁))
  obtain ⟨μ₂, hμ₂, hμ₂'⟩ := exists_tendsto_lift hi (l := l) (g := fun x => C.toFun (ρ x.2.2))
    (y₀ := m) ((t₂.eventually hρ').mono fun x hx => by
      obtain ⟨m, hm⟩ := (C.isFourChain.isBoundary.2.2.1 ▸ hx.1 : ρ x.2.2 ∈ range C.edge)
      exact ⟨_, (C.isFourChain.apply_edge m).symm.trans (congrArg C.toFun hm)⟩)
    (hm.trans hw ▸ (C.isFourChain.contMDiff.continuous.tendsto _).comp (hρ.comp t₂))
  have o₁ := (isLittleO_extChartAt (C.contMDiff_map.contMDiffAt (x := m)) hm).comp_tendsto
    (hμ₁.prodMk hμ₂)
  have o₂ := (isLittleO_extChartAt ((hΦ.of_le (by simp)).contMDiffAt (x := (0, p)))
    (hΦ0 p)).comp_tendsto ((t₀.prodMk_nhds t₁).prodMk
      ((tendsto_const_nhds (x := (0 : ℝ))).prodMk_nhds (hπ.comp t₁)))
  have o₃ := (isLittleO_extChartAt ((C.isFourChain.contMDiff.of_le (by simp)).contMDiffAt
    (x := C.edge mm)) hw.symm).comp_tendsto (t₂.prodMk (hρ.comp t₂))
  let ξ : ℝ × S × C.carrier → F × ℝ × ℝ × ℝ := fun x =>
    (extChartAt IM m (μ₁ x) - extChartAt IM m (μ₂ x), x.1, α x.2.1 0, β x.2.2 0)
  have b₁ : (fun x => extChartAt IM m (μ₁ x) - extChartAt IM m (μ₂ x)) =O[l] ξ :=
    isBigO_of_le _ fun x => norm_fst_le (ξ x)
  have hd : ∀ᶠ x : ℝ × S × C.carrier in l, extChartAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) ((0 : ℝ), p)
      (x.1, x.2.1) - extChartAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) ((0 : ℝ), p) (0, π x.2.1) =
      (x.1, α x.2.1 0 • e₀) := (t₁.eventually hπ').mono fun x hx => by
    rw [extChartAt_prod, ← hx.2]
    exact Prod.ext (sub_zero x.1) rfl
  have b₂ : (fun x : ℝ × S × C.carrier => extChartAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) ((0 : ℝ), p)
      (x.1, x.2.1) - extChartAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) ((0 : ℝ), p) (0, π x.2.1)) =O[l] ξ := by
    refine IsBigO.of_bound 1 (hd.mono fun x hx => ?_)
    rw [hx, one_mul]
    refine max_le ((norm_fst_le (ξ x).2).trans (norm_snd_le (ξ x))) ?_
    rw [norm_smul, he₀, PiLp.norm_single, norm_one, mul_one]
    exact (norm_fst_le (ξ x).2.2).trans ((norm_snd_le (ξ x).2).trans (norm_snd_le (ξ x)))
  have b₃ : (fun x : ℝ × S × C.carrier => β x.2.2 - β (ρ x.2.2)) =O[l] ξ := by
    refine IsBigO.of_bound ‖μ‖ ((t₂.eventually hρ').mono fun x hx => ?_)
    rw [hx.2, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left ((norm_snd_le (ξ x).2.2).trans
      ((norm_snd_le (ξ x).2).trans (norm_snd_le (ξ x)))) (norm_nonneg _)
  have hξ : (fun x => T (ξ x)) =o[l ⊓ 𝓟 {x | Φ (x.1, x.2.1) = C.toFun x.2.2}] ξ := by
    refine ((((o₃.trans_isBigO b₃).sub (o₂.trans_isBigO b₂)).sub (o₁.trans_isBigO b₁)).mono
      inf_le_left).congr' ?_ EventuallyEq.rfl
    filter_upwards [hd.filter_mono inf_le_left, (t₂.eventually hρ').filter_mono inf_le_left,
      hμ₁'.filter_mono inf_le_left, hμ₂'.filter_mono inf_le_left,
      mem_inf_of_right (mem_principal_self _)] with x h₂ h₃ h₁ h₁' hx
    simp only [comp_apply, h₁, h₁', show Φ (x.1, x.2.1) = C.toFun x.2.2 from hx, hΦ0, h₂]
    change _ - DC (β x.2.2 - β (ρ x.2.2)) - (_ - DΦ (x.1, α x.2.1 0 • e₀)) - (_ - DL _) =
      DL _ + x.1 • Jm (DL ν) + α x.2.1 0 • Du e₀ - β x.2.2 0 • DC μ
    rw [h₃.2, hΦ', map_smul, map_smul]
    abel
  filter_upwards [eventually_inf_principal.1 (eventually_eq_zero_of_isLittleO hT hξ)] with x hx hx'
  exact congrArg (fun y => y.2.1) (hx hx')

/-- Let a compact curve be transverse to the Lagrangian and holomorphic at its boundary.  Shift it
near its boundary in the direction `Jν`, where `ν` is tangent to the Lagrangian and independent of
the boundary and of the field.  Then the shifted part does not meet the chain. -/
theorem IsTransverse.eventually_notMem_range [T2Space X] [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S]
    (h : C.IsTransverse u)
    (hhol : ∀ p ∈ (𝓡∂ 2).boundary S,
      (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p (EuclideanSpace.single 0 (1 : ℝ))) =
      (show E from J (u p) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p (EuclideanSpace.single 1 (1 : ℝ)))))
    {Φ : ℝ × S → X} (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ Φ) (hΦ0 : ∀ p, Φ (0, p) = u p)
    (hs : ∀ p ∈ (𝓡∂ 2).boundary S, ∃ (m : M) (ν : F), i m = u p ∧ LinearIndependent ℝ
      ![(show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p (EuclideanSpace.single 1 (1 : ℝ))),
        (show E from mfderiv IM 𝓘(ℝ, E) i m (v m)), (show E from mfderiv IM 𝓘(ℝ, E) i m ν)] ∧
      (show E from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => Φ (s, p)) 0 (1 : ℝ)) =
        J (i m) (mfderiv IM 𝓘(ℝ, E) i m ν))
    {K : Set S} (hK : IsClosed K) (hKu : ∀ p ∈ K, p ∈ (𝓡∂ 2).interior S → u p ∉ range C.toFun) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ p ∈ K, Φ (s, p) ∉ range C.toFun := by
  have hΦc := hΦ.continuous
  have hI : IsCompact (Φ '' (Icc (-1) 1 ×ˢ univ)) := (isCompact_Icc.prod isCompact_univ).image hΦc
  have hQ : IsCompact (K ×ˢ (C.toFun ⁻¹' (Φ '' (Icc (-1) 1 ×ˢ univ)))) :=
    hK.isCompact.prod (C.isFourChain.isProperMap.isCompact_preimage hI)
  have key : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ K ×ˢ (C.toFun ⁻¹' (Φ '' (Icc (-1) 1 ×ˢ univ))),
      x.1 ∈ K → Φ (s, x.1) = C.toFun x.2 → s = 0 := by
    refine hQ.eventually_forall_of_forall_eventually fun x hx => ?_
    by_cases hxu : u x.1 = C.toFun x.2
    · rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint x.1 with hp | hp
      · exact absurd ⟨x.2, hxu.symm⟩ (hKu x.1 hx.1 hp)
      · obtain ⟨m, ν, hm, hν, hs⟩ := hs x.1 hp
        exact (h.eventually_eq_zero hΦ hΦ0 hp (hhol _ hp) hm hν hs hxu).mono fun y hy _ => hy
    · have h1 : Continuous fun y : ℝ × S × C.carrier => Φ (y.1, y.2.1) := by fun_prop
      have h2 : Continuous fun y : ℝ × S × C.carrier => C.toFun y.2.2 :=
        C.isFourChain.contMDiff.continuous.comp (continuous_snd.comp continuous_snd)
      filter_upwards [(isOpen_ne_fun h1 h2).mem_nhds
        (show Φ (0, x.1) ≠ C.toFun x.2 by rwa [hΦ0])] with y hy _ hy'
      exact absurd hy' hy
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds key, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (Icc_mem_nhds neg_one_lt_zero zero_lt_one)]
    with s hs h0 h1 p hp ⟨w, hw⟩
  exact h0 (hs (p, w) ⟨hp, (s, p), ⟨h1, mem_univ p⟩, hw.symm⟩ hp hw.symm)

/-- **The linking number is the number of intersections with the chain after a shift** of the curve
near its boundary along `Jν`, where `ν` is tangent to the Lagrangian and independent of the boundary
and of the field. -/
theorem IsTransverse.eventually_intersectionNumber_eq [T2Space X] [BorderedRiemannSurface S]
    [CompactSpace S] (h : C.IsTransverse u) (hJ : IsAlmostComplexStructure J)
    (hhol : ∀ p ∈ (𝓡∂ 2).boundary S,
      (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p (EuclideanSpace.single 0 (1 : ℝ))) =
      (show E from J (u p) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p (EuclideanSpace.single 1 (1 : ℝ)))))
    {Φ : ℝ × S → X} (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ Φ) (hΦ0 : ∀ p, Φ (0, p) = u p)
    (hs : ∀ p ∈ (𝓡∂ 2).boundary S, ∃ (m : M) (ν : F), i m = u p ∧ LinearIndependent ℝ
      ![(show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p (EuclideanSpace.single 1 (1 : ℝ))),
        (show E from mfderiv IM 𝓘(ℝ, E) i m (v m)), (show E from mfderiv IM 𝓘(ℝ, E) i m ν)] ∧
      (show E from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => Φ (s, p)) 0 (1 : ℝ)) =
        J (i m) (mfderiv IM 𝓘(ℝ, E) i m ν))
    {K : Set S} (hK : IsClosed K) (hKu : ∀ p ∈ K, p ∈ (𝓡∂ 2).interior S → u p ∉ range C.toFun)
    (hΦK : ∀ s, ∀ p ∉ K, Φ (s, p) = u p) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), Manifold.intersectionNumber (BorderedRiemannSurface.orientation S)
      C.orientation (almostComplexOrientation hJ) (fun p => Φ (s, p)) C.toFun =
        C.linkingNumber hJ u := by
  obtain ⟨σ, -, hiσ⟩ := C.isFourChain.exists_isLagrangianEmbedding
  filter_upwards [h.eventually_notMem_range hhol hΦ hΦ0 hs hK hKu] with s hs
  refine finsum_congr fun x => ?_
  have h0 (f : S → X) (hf : f x.1 ∉ range C.toFun) : Manifold.intersectionSign
      (BorderedRiemannSurface.orientation S) C.orientation (almostComplexOrientation hJ) f C.toFun
      x.1 x.2 = 0 := Manifold.intersectionSign_of_ne fun h' => hf ⟨x.2, h'.symm⟩
  by_cases hx : x.1 ∈ K
  · rw [h0 _ (hs x.1 hx)]
    rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint x.1 with hp | hp
    · exact (h0 u (hKu x.1 hx hp)).symm
    · exact (h.intersectionSign_eq_zero hiσ.1.isEmbedding hiσ.1.injective_mfderiv _ _ hp _).symm
  · exact Manifold.intersectionSign_congr_of_eventuallyEq
      (eventually_of_mem (hK.isOpen_compl.mem_nhds hx) fun p hp => hΦK s p hp)

/-- A neighbourhood of the boundary in which the curves may be shifted exists: its closure contains
no interior point of the curve on the chain. -/
theorem IsTransverse.exists_mem_nhdsSet [T2Space X] [BorderedRiemannSurface S] [CompactSpace S]
    (h : C.IsTransverse u)
    (hhol : ∀ p ∈ (𝓡∂ 2).boundary S,
      (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p (EuclideanSpace.single 0 (1 : ℝ))) =
      (show E from J (u p) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p (EuclideanSpace.single 1 (1 : ℝ))))) :
    ∃ K ∈ 𝓝ˢ ((𝓡∂ 2).boundary S), IsClosed K ∧
      ∀ p ∈ K, p ∈ (𝓡∂ 2).interior S → u p ∉ range C.toFun := by
  obtain ⟨σ, hσ, hiσ⟩ := C.isFourChain.exists_isLagrangianEmbedding
  have hF : Module.finrank ℝ F + 1 = 4 := by
    obtain ⟨hF, -⟩ := C.isFourChain.isBoundary.2.2.2.2
    rwa [finrank_euclideanSpace_fin] at hF
  have hfin := (h.finite_setOf_eq hiσ.1.isEmbedding (eq_zero_of_isLagrangianEmbedding hσ hiσ)
    (by rw [hiσ.2.1]; omega) hhol).image Prod.fst
  obtain ⟨U, hU, hbU, hUK⟩ := normal_exists_closure_subset
    ((𝓡∂ 2).isClosed_boundary (M := S) (n := ∞) (by simp)) hfin.isClosed.isOpen_compl (by
      rintro p hp ⟨x, hx, rfl⟩
      exact (𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x.1 |>.1 hx.1 hp)
  refine ⟨closure U, mem_of_superset (hU.mem_nhdsSet.2 hbU) subset_closure, isClosed_closure,
    fun p hp hpi ⟨w, hw⟩ => hUK hp ⟨(p, w), ⟨hpi, hw.symm⟩, rfl⟩⟩

end FourChain

end SkeinCount
