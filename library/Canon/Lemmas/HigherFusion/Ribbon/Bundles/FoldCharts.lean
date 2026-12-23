import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Folds

/-!
# Charts in which a link map keeps two coordinates

The derivative of a link map of manifolds with walls takes the first two coordinates onto those of
the target.  So these are coordinates of the source, together with the height where there is a wall.

## Main results

* `HigherFusion.WalledFamily.IsLinkMap.exists_isChartAt`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion.WalledFamily

section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : Set ℝ × Set ℝ}

/-- **Two coordinates of a map and a function are coordinates** if the derivative of the function
does not vanish, and those of the two coordinates are onto on its kernel. -/
theorem bijective_fderiv {F : (Fin 3 → ℝ) × V → Fin 3 → ℝ} {H : (Fin 3 → ℝ) × V → ℝ}
    {x : (Fin 3 → ℝ) × V} (hF : DifferentiableAt ℝ F x) (hH : DifferentiableAt ℝ H x)
    {v : Fin 3 → ℝ} (hv : fderiv ℝ H x (v, 0) = 1)
    (h : ∀ u : Fin 3 → ℝ, u 2 = 0 → ∃ a, fderiv ℝ H x (a, 0) = 0 ∧
      fderiv ℝ F x (a, 0) 0 = u 0 ∧ fderiv ℝ F x (a, 0) 1 = u 1) :
    Function.Bijective fun a => fderiv ℝ (fun y => ![F y 0, F y 1, H y]) x (a, 0) := by
  have h1 := hasFDerivAt_pi'.1 hF.hasFDerivAt
  have h3 : HasFDerivAt (fun y => ![F y 0, F y 1, H y])
      (.pi ![(ContinuousLinearMap.proj 0).comp (fderiv ℝ F x),
        (ContinuousLinearMap.proj 1).comp (fderiv ℝ F x), fderiv ℝ H x]) x := by
    refine hasFDerivAt_pi.2 fun i => ?_
    fin_cases i
    exacts [h1 0, h1 1, hH.hasFDerivAt]
  rw [h3.fderiv]
  let L : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ := (ContinuousLinearMap.pi
    ![(ContinuousLinearMap.proj 0).comp (fderiv ℝ F x),
      (ContinuousLinearMap.proj 1).comp (fderiv ℝ F x), fderiv ℝ H x]).toLinearMap ∘ₗ
        .inl ℝ (Fin 3 → ℝ) V
  have hL : Function.Surjective L := fun u => by
    obtain ⟨a, ha, h4, h5⟩ := h ![u 0 - u 2 * fderiv ℝ F x (v, 0) 0,
      u 1 - u 2 * fderiv ℝ F x (v, 0) 1, 0] rfl
    have h6 : ((a + u 2 • v, 0) : (Fin 3 → ℝ) × V) = (a, 0) + u 2 • (v, 0) :=
      Prod.ext rfl (by simp)
    refine ⟨a + u 2 • v, funext fun i => ?_⟩
    fin_cases i
    · change fderiv ℝ F x (a + u 2 • v, 0) 0 = u 0
      rw [h6, map_add, map_smul, Pi.add_apply, h4, Pi.smul_apply]
      exact sub_add_cancel _ _
    · change fderiv ℝ F x (a + u 2 • v, 0) 1 = u 1
      rw [h6, map_add, map_smul, Pi.add_apply, h5, Pi.smul_apply]
      exact sub_add_cancel _ _
    · change fderiv ℝ H x (a + u 2 • v, 0) = u 2
      rw [h6, map_add, map_smul, ha, hv, zero_add, smul_eq_mul, mul_one]
  exact ⟨LinearMap.injective_iff_surjective.2 hL, hL⟩

/-- The derivatives of two coordinates that are independent are so on the kernel of a linear
function. -/
theorem exists_covector {D : (Fin 3 → ℝ) × V →L[ℝ] Fin 3 → ℝ}
    (h : ∀ u : Fin 3 → ℝ, u 2 = 0 → ∃ a, D (a, 0) = u) :
    ∃ l : (Fin 3 → ℝ) →L[ℝ] ℝ, ∃ v, l v = 1 ∧ ∀ u : Fin 3 → ℝ, u 2 = 0 → ∃ a, l a = 0 ∧
      D (a, 0) 0 = u 0 ∧ D (a, 0) 1 = u 1 := by
  let L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ × ℝ :=
    ((LinearMap.proj 0).prod (LinearMap.proj 1)) ∘ₗ D.toLinearMap ∘ₗ .inl ℝ (Fin 3 → ℝ) V
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (L.ker_ne_bot_of_finrank_lt (by simp))
  obtain ⟨l, hl⟩ := SeparatingDual.exists_eq_one (R := ℝ) hv0
  have hL : D (v, 0) 0 = 0 ∧ D (v, 0) 1 = 0 := Prod.ext_iff.1 hv
  refine ⟨l, v, hl, fun u hu => ?_⟩
  obtain ⟨a, ha⟩ := h u hu
  have h6 : ((a - l a • v, 0) : (Fin 3 → ℝ) × V) = (a, 0) - l a • (v, 0) :=
    Prod.ext rfl (by simp)
  refine ⟨a - l a • v, by rw [map_sub, map_smul, hl, smul_eq_mul, mul_one, sub_self], ?_⟩
  rw [h6, map_sub, map_smul, ha, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, hL.1,
    hL.2, smul_zero, sub_zero, sub_zero]
  exact ⟨rfl, rfl⟩

/-- The derivative of a function vanishes in the direction of the third coordinate if the function
does not depend on it at the point. -/
theorem fderiv_single_eq_zero {s : (Fin 3 → ℝ) × V → ℝ} {x : (Fin 3 → ℝ) × V}
    (hs : DifferentiableAt ℝ s x) (h : ∀ t, s (Function.update x.1 2 t, x.2) = s x) :
    fderiv ℝ s x (Pi.single 2 1, 0) = 0 := by
  rw [← hs.lineDeriv_eq_fderiv, lineDeriv]
  refine (congrArg (deriv · 0) (funext fun t => ?_)).trans (deriv_const 0 (s x))
  rw [← h (x.1 2 + t)]
  refine congrArg s (Prod.ext (funext fun i => ?_) (by simp))
  fin_cases i <;> simp

/-- A function grows in the directions in which its derivative is positive. -/
theorem eventually_lt_of_fderiv_pos {H : V → ℝ} {H' : V →L[ℝ] ℝ} {x e : V}
    (h : HasStrictFDerivAt H H' x) (he : 0 < H' e) :
    ∀ᶠ y in 𝓝 (x, x), ∀ t : ℝ, 0 < t → y.2 = y.1 + t • e → H y.1 < H y.2 := by
  have he0 : 0 < ‖e‖ := norm_pos_iff.2 fun h => he.ne' (by rw [h, map_zero])
  filter_upwards [h.isLittleO.bound (div_pos he (mul_pos two_pos he0))]
    with y hy t ht hyt
  have h1 : y.1 - y.2 = -(t • e) := by rw [hyt, sub_add_cancel_left]
  rw [h1, map_neg, map_smul, norm_neg, norm_smul, Real.norm_of_nonneg ht.le, smul_eq_mul,
    Real.norm_eq_abs] at hy
  have h2 : H' e / (2 * ‖e‖) * (t * ‖e‖) = t * H' e / 2 := by field_simp
  have h3 := (abs_le.1 (hy.trans h2.le)).2
  have h4 := mul_pos ht he
  linarith

/-- Membership in the standard manifolds with walls only depends on the signs. -/
theorem mem_wallModels_iff_of_sign_eq (hm : m ∈ wallModels) {s t : ℝ}
    (h : SignType.sign s = SignType.sign t) : (s ∈ m.1 ↔ t ∈ m.1) ∧ (s ∈ m.2 ↔ t ∈ m.2) := by
  have h0 : s = 0 ↔ t = 0 := by rw [← sign_eq_zero_iff, h, sign_eq_zero_iff]
  have h1 : 0 ≤ s ↔ 0 ≤ t := by rw [← sign_nonneg_iff, h, sign_nonneg_iff]
  have h2 : s ≤ 0 ↔ t ≤ 0 := by rw [← sign_nonpos_iff, h, sign_nonpos_iff]
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [h0, h1, h2]

/-- Adding to the height a function that vanishes at height zero, and whose derivative in the
direction of the height vanishes at the point, does not change the signs near the point. -/
theorem eventually_sign_sub_eq {s : (Fin 3 → ℝ) × V → ℝ} {x : (Fin 3 → ℝ) × V}
    (hs : ContDiffAt ℝ ∞ s x) (h2 : fderiv ℝ s x (Pi.single 2 1, 0) = 0) (hx : x.1 2 = 0)
    (h0 : ∀ᶠ y in 𝓝 x, y.1 2 = 0 → s y = 0) :
    ∀ᶠ y in 𝓝 x, SignType.sign (y.1 2 - s y) = SignType.sign (y.1 2) := by
  let e : (Fin 3 → ℝ) × V := (Pi.single 2 1, 0)
  let u : (Fin 3 → ℝ) × V → (Fin 3 → ℝ) × V := fun y => y - y.1 2 • e
  have hu : Tendsto u (𝓝 x) (𝓝 x) := by
    have : Continuous u := by fun_prop
    exact this.tendsto' x x (by simp [u, hx])
  have hu2 : ∀ y, (u y).1 2 = 0 := fun y => by simp [u, e]
  have h1 := eventually_lt_of_fderiv_pos (e := e) (((ContinuousLinearMap.proj 2).comp
    (.fst ℝ (Fin 3 → ℝ) V)).hasStrictFDerivAt.sub (hs.hasStrictFDerivAt (by simp)))
      (by rw [sub_apply, h2]; simp [e])
  filter_upwards [(hu.prodMk_nhds tendsto_id).eventually h1,
    (tendsto_id.prodMk_nhds hu).eventually h1, hu.eventually h0, h0] with y h3 h4 h5 h6
  have h7 := h5 (hu2 y)
  rcases lt_trichotomy (y.1 2) 0 with h | h | h
  · have h8 : y.1 2 - s y < 0 := by
      simpa [hu2, h7] using h4 (-y.1 2) (neg_pos.2 h) (by simp [u, sub_eq_add_neg])
    rw [sign_neg h, sign_neg h8]
  · rw [h6 h, sub_zero]
  · have h8 : 0 < y.1 2 - s y := by simpa [hu2, h7] using h3 (y.1 2) h (by simp [u])
    rw [sign_pos h, sign_pos h8]

end

variable {Q : ParameterSpace} {C : Set Q.Point} {m m' : Set ℝ × Set ℝ} {W W' : WalledFamily Q}
  {w : Q.Points W.dim} {φ : (Fin W.dim → ℝ) × Q.Vec → Fin 3 → ℝ}
  {κ : (Fin 3 → ℝ) × Q.Vec → Fin W.dim → ℝ} {φ' : (Fin W'.dim → ℝ) × Q.Vec → Fin 3 → ℝ}
  {κ' : (Fin 3 → ℝ) × Q.Vec → Fin W'.dim → ℝ} {f : Q.Points W.dim → Fin W'.dim → ℝ}
  {g : (Fin W.dim → ℝ) × Q.Vec → Fin W'.dim → ℝ}

/-- The walls of the standard manifolds have height zero. -/
theorem subset_zero_of_mem_wallModels (hm : m ∈ wallModels) : m.2 ⊆ {0} := by
  rcases hm with rfl | rfl | rfl | rfl | rfl
  exacts [empty_subset _, Subset.rfl, Subset.rfl, Subset.rfl, Subset.rfl]

/-- Near a point of the walls they are the points of height zero. -/
theorem eventually_mem_wall_iff (h : (W.withFrame 0).IsChartAt C w m φ κ) (hw : w ∈ W.wall) :
    ∀ᶠ z in 𝓝 w, z ∈ W.space → (z ∈ W.wall ↔ φ (Q.toVec z) 2 = 0) := by
  have hm : m.2 = {0} := by
    have := (h.mem_wall.self_of_nhds.1 hw).2
    rcases h.mem_wallModels with rfl | rfl | rfl | rfl | rfl
    exacts [this.elim, rfl, rfl, rfl, rfl]
  filter_upwards [h.mem_wall] with z h1 hz
  rw [hm] at h1
  exact h1.trans (and_iff_right hz)

/-- A link map in terms of charts is smooth. -/
theorem eventually_contDiffAt_inCharts (h : (W.withFrame 0).IsChartAt C w m φ κ)
    (h' : (W'.withFrame 0).IsChartAt C (f w, w.2) m' φ' κ') (hw : w ∈ W.space)
    (hg : ∀ᶠ v in 𝓝 (Q.toVec w), ContDiffAt ℝ ∞ g v) (hfw : f w = g (Q.toVec w)) :
    ∀ᶠ y in 𝓝 (φ (Q.toVec w), Q.vec w.2), ContDiffAt ℝ ∞ (inCharts κ φ' g) y := by
  have hκ : κ (φ (Q.toVec w), Q.vec w.2) = w.1 := (h.mem_space.self_of_nhds.1 hw).2.2
  have h1 : Tendsto (fun y => (κ y, y.2)) (𝓝 (φ (Q.toVec w), Q.vec w.2)) (𝓝 (Q.toVec w)) := by
    have := h.contDiffAt_symm.self_of_nhds.continuousAt.tendsto
    rw [hκ] at this
    exact this.prodMk_nhds (continuous_snd.tendsto _)
  have h2 : Tendsto (fun y => (g (κ y, y.2), y.2)) (𝓝 (φ (Q.toVec w), Q.vec w.2))
      (𝓝 (Q.toVec (f w, w.2))) := by
    have := hg.self_of_nhds.continuousAt.tendsto.comp h1
    rw [← hfw] at this
    exact this.prodMk_nhds (continuous_snd.tendsto _)
  filter_upwards [h.contDiffAt_symm, h1.eventually hg, h2.eventually h'.contDiffAt] with y h3 h4 h5
  exact ContDiffAt.comp y (g := φ') h5 ((ContDiffAt.comp y (g := g) h4
    (h3.prodMk contDiffAt_snd)).prodMk contDiffAt_snd)

/-- **A chart in which a link map keeps the first two coordinates.** -/
theorem IsLinkMap.exists_isChartAt [FiniteDimensional ℝ Q.Vec] (hf : W.IsLinkMap W' id C f)
    (hW : W.IsManifold C) (hW' : W'.wall ⊆ W'.space) (hw : w ∈ W.space)
    (h' : (W'.withFrame 0).IsChartAt C (f w, w.2) m' φ' κ')
    (hg : ∀ᶠ v in 𝓝 (Q.toVec w), ContDiffAt ℝ ∞ g v)
    (hfg : ∀ᶠ y in 𝓝[W.space] w, f y = g (Q.toVec y)) :
    ∃ m φ κ, (W.withFrame 0).IsChartAt C w m φ κ ∧ φ (Q.toVec w) 2 = 0 ∧
      (w ∉ W.wall → m = (univ, ∅)) ∧ ∀ᶠ z in 𝓝[W.space] w,
        φ (Q.toVec z) 0 = φ' (Q.toVec (f z, z.2)) 0 ∧
          φ (Q.toVec z) 1 = φ' (Q.toVec (f z, z.2)) 1 := by
  obtain ⟨m, φ, κ, h⟩ := hW.exists_isChartAt w hw
  have hC := (h.mem_space.self_of_nhds.1 hw).1
  have hF := eventually_contDiffAt_inCharts h h' hw hg (hfg.self_of_nhdsWithin hw)
  have hd := fun {u : Fin 3 → ℝ} (hu : u 2 = 0) => hf.exists_fderiv_eq hC h h' hW.subset hW' hw
    hg.self_of_nhds (hfg.mono fun y hy _ => hy) fun _ => hu
  -- a linear function that is the height near a wall
  obtain ⟨l, v, m₁, hlv, hl, hm₁, hlm, hlw⟩ : ∃ (l : (Fin 3 → ℝ) →L[ℝ] ℝ) (v : Fin 3 → ℝ)
      (m₁ : Set ℝ × Set ℝ), l v = 1 ∧ (∀ u : Fin 3 → ℝ, u 2 = 0 → ∃ a, l a = 0 ∧
        fderiv ℝ (inCharts κ φ' g) (φ (Q.toVec w), Q.vec w.2) (a, 0) 0 = u 0 ∧
          fderiv ℝ (inCharts κ φ' g) (φ (Q.toVec w), Q.vec w.2) (a, 0) 1 = u 1) ∧
        m₁ ∈ wallModels ∧ (∀ᶠ y in 𝓝 (φ (Q.toVec w), Q.vec w.2),
          (l (y.1 - φ (Q.toVec w)) ∈ m₁.1 ↔ y.1 2 ∈ m.1) ∧
            (l (y.1 - φ (Q.toVec w)) ∈ m₁.2 ↔ y.1 2 ∈ m.2)) ∧ (w ∉ W.wall → m₁ = (univ, ∅)) := by
    by_cases hww : w ∈ W.wall
    · have h0 : φ (Q.toVec w) 2 = 0 :=
        subset_zero_of_mem_wallModels h.mem_wallModels (h.mem_wall.self_of_nhds.1 hww).2
      refine ⟨.proj 2, Pi.single 2 1, m, by simp, fun u hu => ?_, h.mem_wallModels,
        .of_forall fun y => ?_, fun h => (h hww).elim⟩
      · obtain ⟨a, ha, hau⟩ := hd hu
        exact ⟨a, ha hww, congrFun hau 0, congrFun hau 1⟩
      · rw [ContinuousLinearMap.proj_apply, Pi.sub_apply, h0, sub_zero]
        exact ⟨Iff.rfl, Iff.rfl⟩
    · obtain ⟨l, v, hlv, hl⟩ := exists_covector fun u hu => (hd hu).imp fun a ha => ha.2
      refine ⟨l, v, _, hlv, hl, .inl rfl, ?_, fun _ => rfl⟩
      have hc : Continuous fun y : (Fin 3 → ℝ) × Q.Vec => y.1 2 := by fun_prop
      filter_upwards [hc.continuousAt.eventually (FramedFamily.eventually_mem_wallModels
        h.mem_wallModels (h.mem_space.self_of_nhds.1 hw).2.1 fun hm =>
          hww (h.mem_wall.self_of_nhds.2 ⟨hw, hm⟩))] with y hy
      exact ⟨iff_of_true trivial hy.1, iff_of_false id hy.2⟩
  let Ψ : (Fin 3 → ℝ) × Q.Vec → Fin 3 → ℝ := fun y =>
    ![inCharts κ φ' g y 0, inCharts κ φ' g y 1, l (y.1 - φ (Q.toVec w))]
  have hΨ : ∀ᶠ y in 𝓝 (φ (Q.toVec w), Q.vec w.2), ContDiffAt ℝ ∞ Ψ y := by
    filter_upwards [hF] with y hy
    refine contDiffAt_pi.2 fun i => ?_
    have := contDiffAt_pi.1 hy
    fin_cases i
    exacts [this 0, this 1, l.contDiff.contDiffAt.comp y (contDiffAt_fst.sub contDiffAt_const)]
  have hl' : HasFDerivAt (fun y : (Fin 3 → ℝ) × Q.Vec => l (y.1 - φ (Q.toVec w)))
      (l.comp (.fst ℝ _ _)) (φ (Q.toVec w), Q.vec w.2) :=
    l.hasFDerivAt.comp _ (hasFDerivAt_fst.sub_const _)
  have hF' := hF.self_of_nhds.differentiableAt (by simp)
  obtain ⟨κ₁, h₁⟩ := h.exists_comp hm₁ hΨ (bijective_fderiv (v := v) hF' hl'.differentiableAt
    (by rw [hl'.fderiv]; exact hlv) (by rw [hl'.fderiv]; exact hl)) hlm
  refine ⟨m₁, _, κ₁, h₁, ?_, hlw, ?_⟩
  · change l (φ (Q.toVec w) - φ (Q.toVec w)) = 0
    rw [sub_self, map_zero]
  · filter_upwards [nhdsWithin_le_nhds h.mem_space, hfg, self_mem_nhdsWithin] with z h2 h3 hz
    have h4 : inCharts κ φ' g (φ (Q.toVec z), Q.vec z.2) = φ' (Q.toVec (f z, z.2)) := by
      rw [inCharts, (h2.1 hz).2.2, h3]
      rfl
    exact ⟨congrFun h4 0, congrFun h4 1⟩

/-- A chart may be sheared if this keeps the walls. -/
theorem exists_shear [FiniteDimensional ℝ Q.Vec] (h : (W.withFrame 0).IsChartAt C w m φ κ)
    {s : (Fin 3 → ℝ) × Q.Vec → ℝ}
    (hs : ∀ᶠ y in 𝓝 (φ (Q.toVec w), Q.vec w.2), ContDiffAt ℝ ∞ s y)
    (hs2 : fderiv ℝ s (φ (Q.toVec w), Q.vec w.2) (Pi.single 2 1, 0) = 0)
    (hm : m = (univ, ∅) ∨ φ (Q.toVec w) 2 = 0 ∧
      ∀ᶠ y in 𝓝 (φ (Q.toVec w), Q.vec w.2), y.1 2 = 0 → s y = 0) :
    ∃ κ', (W.withFrame 0).IsChartAt C w m (fun v => ![φ v 0, φ v 1, φ v 2 - s (φ v, v.2)]) κ' := by
  let l : (Fin 3 → ℝ) × Q.Vec →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 2).comp (.fst ℝ (Fin 3 → ℝ) Q.Vec)
  have h2 : HasFDerivAt (fun y : (Fin 3 → ℝ) × Q.Vec => y.1 2 - s y)
      (l - fderiv ℝ s (φ (Q.toVec w), Q.vec w.2)) (φ (Q.toVec w), Q.vec w.2) :=
    l.hasFDerivAt.sub (hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  refine h.exists_comp h.mem_wallModels (Ψ := fun y => ![y.1 0, y.1 1, y.1 2 - s y]) ?_
    (bijective_fderiv (F := Prod.fst) (v := Pi.single 2 1) differentiableAt_fst h2.differentiableAt
      ?_ fun u hu => ?_) ?_
  · filter_upwards [hs] with y hy
    refine contDiffAt_pi.2 fun i => ?_
    have := contDiffAt_pi.1 (contDiffAt_fst (𝕜 := ℝ) (n := ∞) (p := y))
    fin_cases i
    exacts [this 0, this 1, (this 2).sub hy]
  · rw [h2.fderiv, sub_apply, hs2, sub_zero]
    exact Pi.single_eq_same (M := fun _ => ℝ) 2 1
  · rw [h2.fderiv, fderiv_fst]
    have h4 : ((u + fderiv ℝ s (φ (Q.toVec w), Q.vec w.2) (u, 0) • Pi.single 2 1, 0) :
        (Fin 3 → ℝ) × Q.Vec) = (u, 0) + fderiv ℝ s (φ (Q.toVec w), Q.vec w.2) (u, 0) •
          (Pi.single 2 1, 0) := Prod.ext rfl (by simp)
    refine ⟨u + fderiv ℝ s (φ (Q.toVec w), Q.vec w.2) (u, 0) • Pi.single 2 1, ?_, by simp, by simp⟩
    rw [h4, map_add, map_smul, sub_apply, sub_apply, hs2]
    simp [l, hu]
  · rcases hm with rfl | ⟨hw, h0⟩
    · exact .of_forall fun _ => ⟨Iff.rfl, Iff.rfl⟩
    · exact (eventually_sign_sub_eq hs.self_of_nhds hs2 hw h0).mono fun y hy =>
        mem_wallModels_iff_of_sign_eq h.mem_wallModels hy

end HigherFusion.WalledFamily

end
