/-
Curves of a page that cross a strip once at each height.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.StripMatch

/-!
# Curves that cross a strip

A curve of a page that crosses the middle line of a strip once, and is not tangent to it, crosses
each thin strip about this line once at each height.

## Main definitions

* `FurtherProofs.ContactClass.CrossesOnce f γ m τ ν`: the curve `γ` crosses the strip `f` once at
  each height.

## Main results

* `FurtherProofs.ContactClass.exists_stripReader`: the coordinates of the points of a page near a
  strip.
* `FurtherProofs.ContactClass.exists_crossesOnce`: the crossings of thin strips.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- **The inverse of a function of one variable** near a point where the derivative is not zero. -/
theorem exists_localInverse {g : ℝ → ℝ} {x : ℝ} (hg : ∀ᶠ s in 𝓝 x, ContDiffAt ℝ ∞ g s)
    (h : deriv g x ≠ 0) : ∃ η : ℝ → ℝ, η (g x) = x ∧
      (∀ᶠ v in 𝓝 (g x), ContDiffAt ℝ ∞ η v ∧ g (η v) = v) ∧ ∀ᶠ s in 𝓝 x, η (g s) = s := by
  have hd : Bijective (fderiv ℝ g x) := by
    have h1 : ⇑(fderiv ℝ g x) = fun a => a * deriv g x := by
      ext a
      simp [fderiv_eq_smul_deriv]
    rw [h1]
    exact mulRight_bijective₀ _ h
  have hbij : Bijective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g x) := by
    rw [mfderiv_eq_fderiv]
    exact hd
  obtain ⟨Φ, hΦx, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (I := 𝓘(ℝ, ℝ))
    (J := 𝓘(ℝ, ℝ)) (n := ∞) (by simp) BoundarylessManifold.isInteriorPoint
    (hg.mono fun s hs => hs.contMDiffAt) hbij
  have ht : g x ∈ Φ.target := hΦ hΦx ▸ Φ.map_source hΦx
  refine ⟨Φ.symm, ?_, ?_, ?_⟩
  · rw [hΦ hΦx]
    exact Φ.left_inv hΦx
  · filter_upwards [Φ.open_target.mem_nhds ht] with v hv
    exact ⟨(Φ.symm.contMDiffOn_toFun.contMDiffAt (Φ.open_target.mem_nhds hv)).contDiffAt,
      (hΦ (Φ.map_target hv)).trans (Φ.right_inv hv)⟩
  · filter_upwards [Φ.open_source.mem_nhds hΦx] with s hs
    rw [hΦ hs]
    exact Φ.left_inv hs

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {B : Set M} {π : M → ℂ}

/-- **The inverse of a strip.**  Near a point of a strip in a page the coordinates of the points of
the page are a smooth function on the manifold. -/
theorem exists_stripReader (hB : IsClosed B)
    (hsm : ∀ x ∉ B, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0) {f : ℝ × ℝ → M} {p₀ : ℝ × ℝ}
    (hf : ∀ᶠ p in 𝓝 p₀, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ f p ∧
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f p) ∧ π (f p) = -1 ∧ f p ∉ B) :
    ∃ h : M → ℝ × ℝ, h (f p₀) = p₀ ∧
      ∀ᶠ y in 𝓝 (f p₀), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ h y ∧ (π y = -1 → f (h y) = y) := by
  obtain ⟨hf0, hf1, hf2, hf3⟩ := hf.self_of_nhds
  obtain ⟨ρ, U, hU, hpU, hUB, hρ, hρi, hρd⟩ := exists_pageReader hB hsm hf3 hf2
  have hρp : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ ρ (f p₀) := hρ.contMDiffAt (hU.mem_nhds hpU)
  have hfU : ∀ᶠ q in 𝓝 p₀, f q ∈ U := hf0.continuousAt.eventually (hU.mem_nhds hpU)
  have hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ρ ∘ f) p₀) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [mfderiv_comp p₀ (hρp.mdifferentiableAt (by simp)) (hf0.mdifferentiableAt (by simp))] at hv
    refine (injective_iff_map_eq_zero _).1 hf1 v (hρd _ hpU _ ?_ hv)
    have h1 : π ∘ f =ᶠ[𝓝 p₀] fun _ => (-1 : ℂ) := hf.mono fun q hq => hq.2.2.1
    have h2 := h1.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℂ))
    rw [mfderiv_const, mfderiv_comp p₀ ((hsm _ hf3).1.mdifferentiableAt (by simp))
      (hf0.mdifferentiableAt (by simp))] at h2
    exact DFunLike.congr_fun h2 v
  have hbij : Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ρ ∘ f) p₀) :=
    ⟨hinj, (LinearMap.injective_iff_surjective (f := (show ℝ × ℝ →ₗ[ℝ] ℝ × ℝ from
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ρ ∘ f) p₀).toLinearMap))).1 hinj⟩
  obtain ⟨Φ, hΦp, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (I := 𝓘(ℝ, ℝ × ℝ))
    (J := 𝓘(ℝ, ℝ × ℝ)) (n := ∞) (by simp) BoundarylessManifold.isInteriorPoint (by
      filter_upwards [hf, hfU] with q h1 h2
      exact (hρ.contMDiffAt (hU.mem_nhds h2)).comp q h1.1) hbij
  have hΦ0 : ρ (f p₀) = Φ p₀ := hΦ hΦp
  have ht : ρ (f p₀) ∈ Φ.target := hΦ0 ▸ Φ.map_source hΦp
  have hs0 : Φ.symm (ρ (f p₀)) = p₀ := by
    rw [hΦ0]
    exact Φ.left_inv hΦp
  have hsc : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ Φ.symm (ρ (f p₀)) :=
    Φ.symm.contMDiffOn_toFun.contMDiffAt (Φ.open_target.mem_nhds ht)
  have hh : Tendsto (fun y => Φ.symm (ρ y)) (𝓝 (f p₀)) (𝓝 p₀) := by
    have h := hsc.continuousAt.tendsto.comp hρp.continuousAt.tendsto
    rwa [hs0] at h
  refine ⟨fun y => Φ.symm (ρ y), hs0, ?_⟩
  filter_upwards [hU.mem_nhds hpU, hρp.continuousAt.eventually (Φ.open_target.mem_nhds ht),
    hh.eventually hf, hh.eventually hfU] with y hyU hyt hyf hyfU
  refine ⟨ContMDiffAt.comp (g := Φ.symm) y (Φ.symm.contMDiffOn_toFun.contMDiffAt
    (Φ.open_target.mem_nhds hyt)) (hρ.contMDiffAt (hU.mem_nhds hyU)), fun hy => ?_⟩
  refine hρi ⟨hyfU, hyf.2.2.1⟩ ⟨hyU, hy⟩ ?_
  exact (hΦ (Φ.map_target hyt)).trans (Φ.right_inv hyt)


/-- At each height `v` of the strip `f` the curve `γ` crosses it once, at the time `τ v`, in the
point over `m v`; near this time `ν` is the height. -/
structure CrossesOnce (f : ℝ × ℝ → M) (γ : ℝ → M) (m τ ν : ℝ → ℝ) : Prop where
  /-- The point moves smoothly with the height. -/
  contDiffAt : ∀ v ∈ Ioo (-1 : ℝ) 1, ContDiffAt ℝ ∞ m v
  /-- The crossings are inside the strip and the curve. -/
  mem : ∀ v ∈ Ioo (-1 : ℝ) 1, m v ∈ Ioo (0 : ℝ) 1 ∧ τ v ∈ Ioo (0 : ℝ) 1
  /-- The curve is not horizontal. -/
  height : ∀ v ∈ Ioo (-1 : ℝ) 1, ν (τ v) = v ∧ deriv ν (τ v) ≠ 0
  /-- Near a crossing the curve is a graph over the height. -/
  eventually_eq : ∀ v ∈ Ioo (-1 : ℝ) 1, ∀ᶠ u in 𝓝 (τ v),
    ContDiffAt ℝ ∞ ν u ∧ γ u = f (m (ν u), ν u)
  /-- There are no other crossings. -/
  eq_iff : ∀ v ∈ Ioo (-1 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
    f (s, v) = γ u ↔ s = m v ∧ u = τ v

/-- **Curves in thin strips.**  A curve of the page that crosses the middle line of a strip once and
is not tangent to it crosses each thin strip about this line once at each height. -/
theorem exists_crossesOnce [T2Space M] (hB : IsClosed B)
    (hsm : ∀ x ∉ B, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0) {f : ℝ × ℝ → M}
    (hf : ContinuousOn f (Icc 0 1 ×ˢ Icc (-1) 1)) (hfi : InjOn f (Icc 0 1 ×ˢ Icc (-1) 1))
    {s₀ u₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1)
    (hf' : ∀ᶠ p in 𝓝 (s₀, (0 : ℝ)), ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ f p ∧
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f p) ∧ π (f p) = -1 ∧ f p ∉ B) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) (hγπ : ∀ u, π (γ u) = -1) (h0 : f (s₀, 0) = γ u₀)
    (huniq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, f (s, 0) = γ u → u = u₀)
    (htr : ∀ a : ℝ, (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ u₀ (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) ≠
      a • mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f (s₀, 0) ((1 : ℝ), (0 : ℝ))) :
    ∃ m τ ν : ℝ → ℝ, τ 0 = u₀ ∧ ContinuousAt τ 0 ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      CrossesOnce (fun p => f (p.1, r * p.2)) γ (fun v => m (r * v)) (fun v => τ (r * v))
        fun u => ν u / r := by
  obtain ⟨h, hh0, hh⟩ := exists_stripReader hB hsm hf'
  rw [h0] at hh0 hh
  have hγc : Tendsto γ (𝓝 u₀) (𝓝 (γ u₀)) := hγ.continuous.continuousAt
  -- the curve in the coordinates of the strip
  let κ : ℝ → ℝ × ℝ := fun u => h (γ u)
  have hκ0 : κ u₀ = (s₀, 0) := hh0
  have hκ : ∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ ∞ κ u ∧ f (κ u) = γ u := by
    filter_upwards [hγc.eventually hh] with u hu
    exact ⟨contMDiffAt_iff_contDiffAt.1 (hu.1.comp u hγ.contMDiffAt), hu.2 (hγπ u)⟩
  have hκc : ContinuousAt κ u₀ := hκ.self_of_nhds.1.continuousAt
  have hbox : ∀ᶠ u in 𝓝 u₀, κ u ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by
    refine hκc.eventually (((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ?_))
    rw [hκ0]
    exact ⟨hs₀, by norm_num⟩
  let ν : ℝ → ℝ := fun u => (κ u).2
  have hν : ∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ ∞ ν u := hκ.mono fun u hu => contDiffAt_snd.comp u hu.1
  have hν0 : ν u₀ = 0 := congrArg Prod.snd hκ0
  have hν' : deriv ν u₀ ≠ 0 := by
    intro hd
    have hκd : HasDerivAt κ (deriv κ u₀) u₀ :=
      (hκ.self_of_nhds.1.differentiableAt (by simp)).hasDerivAt
    have h2 : (deriv κ u₀).2 = 0 := by
      rw [← hd]
      exact ((hasFDerivAt_snd (𝕜 := ℝ)).comp_hasDerivAt u₀ hκd).deriv.symm
    refine htr (deriv κ u₀).1 ?_
    have h3 : γ =ᶠ[𝓝 u₀] f ∘ κ := hκ.mono fun u hu => hu.2.symm
    have h4 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f (κ u₀) := by
      rw [hκ0]
      exact hf'.self_of_nhds.1.mdifferentiableAt (by simp)
    have h5 := h4.hasMFDerivAt.comp u₀ hκd.hasFDerivAt.hasMFDerivAt
    have h6 : deriv κ u₀ = (deriv κ u₀).1 • ((1 : ℝ), (0 : ℝ)) := Prod.ext (by simp) (by simp [h2])
    have h7 : ∀ q, κ u₀ = q → ∀ w : ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f (κ u₀) w :
        EuclideanSpace ℝ (Fin 3)) = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f q w := by
      rintro _ rfl w
      rfl
    have h8 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ u₀ (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f (κ u₀) ((1 : ℝ) • deriv κ u₀) :=
      (DFunLike.congr_fun h3.mfderiv_eq (1 : ℝ)).trans (DFunLike.congr_fun h5.mfderiv (1 : ℝ))
    rw [h8, one_smul, h7 _ hκ0, h6]
    simp only [Prod.smul_fst, smul_eq_mul, mul_one]
    exact ContinuousLinearMap.map_smul (show ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f (s₀, 0)) _ _
  obtain ⟨η, hη0, hη, hην⟩ := exists_localInverse hν hν'
  rw [hν0] at hη0 hη
  have hηc : Tendsto η (𝓝 0) (𝓝 u₀) := by
    have h1 := hη.self_of_nhds.1.continuousAt.tendsto
    rwa [hη0] at h1
  -- the crossings at small heights are near the crossing of the middle line
  have hU : ∀ᶠ v : ℝ in 𝓝 0, |v| < 1 ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, f (s, v) = γ u →
      κ u ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ∧ f (κ u) = γ u ∧ η (ν u) = u := by
    obtain ⟨U, hU, hUo, huU⟩ := mem_nhds_iff.1 (hbox.and (hκ.and hην))
    have h1 : IsClosed (γ '' (Icc 0 1 \ U)) :=
      ((isCompact_Icc.diff hUo).image hγ.continuous).isClosed
    have h2 : IsCompact ((Icc 0 1 ×ˢ Icc (-1 : ℝ) 1) ∩ f ⁻¹' (γ '' (Icc 0 1 \ U))) :=
      (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
        (hf.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) h1) inter_subset_left
    have h3 : (0 : ℝ) ∈ (Prod.snd '' ((Icc 0 1 ×ˢ Icc (-1 : ℝ) 1) ∩
        f ⁻¹' (γ '' (Icc 0 1 \ U))))ᶜ := by
      rintro ⟨⟨s, v⟩, ⟨hp, u, hu, hup⟩, rfl⟩
      exact hu.2 (huniq s hp.1 u hu.1 hup.symm ▸ huU)
    filter_upwards [(h2.image continuous_snd).isClosed.isOpen_compl.mem_nhds h3,
      Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with v hv hv1
    refine ⟨abs_lt.2 hv1, fun s hs u hu hsu => ?_⟩
    have huU : u ∈ U := by_contra fun h => hv ⟨(s, v), ⟨⟨hs, Ioo_subset_Icc_self hv1⟩, u, ⟨hu, h⟩,
      hsu.symm⟩, rfl⟩
    exact ⟨(hU huU).1, (hU huU).2.1.2, (hU huU).2.2⟩
  have hall : ∀ᶠ v : ℝ in 𝓝 0, (ContDiffAt ℝ ∞ η v ∧ ∀ᶠ v' in 𝓝 v, ν (η v') = v') ∧
      (∀ᶠ u in 𝓝 (η v), ContDiffAt ℝ ∞ κ u ∧ f (κ u) = γ u ∧ η (ν u) = u) ∧
      κ (η v) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ∧ η v ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [hη, hη.eventually_nhds, hηc.eventually (hκ.and hην).eventually_nhds,
      hηc.eventually hbox, hηc.eventually (Ioo_mem_nhds hu₀.1 hu₀.2)] with v h1 h2 h3 h4 h5
    exact ⟨⟨h1.1, h2.mono fun _ h => h.2⟩, h3.mono fun u hu => ⟨hu.1.1, hu.1.2, hu.2⟩, h4, h5⟩
  obtain ⟨r₀, hr₀, hr⟩ := Metric.eventually_nhds_iff_ball.1 (hU.and hall)
  refine ⟨fun v => (κ (η v)).1, η, ν, hη0, by rwa [ContinuousAt, hη0], ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr'
  have hrv : ∀ v ∈ Ioo (-1 : ℝ) 1, r * v ∈ Metric.ball (0 : ℝ) r₀ := fun v hv => by
    rw [mem_ball_zero_iff, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr'.1]
    have := abs_lt.2 hv
    nlinarith [hr'.1, hr'.2, abs_nonneg v]
  have hr0 : r ≠ 0 := hr'.1.ne'
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, fun v hv s hs u hu => ?_⟩
  all_goals obtain ⟨⟨h1, hU⟩, ⟨h2, h3⟩, h4, h5, h6⟩ := hr _ (hrv v hv)
  · have h7 : ContDiffAt ℝ ∞ (fun v => (κ (η v)).1) (r * v) :=
      contDiffAt_fst.comp _ (h4.self_of_nhds.1.comp _ h2)
    exact h7.comp v (by fun_prop)
  · exact ⟨h5.1, h6⟩
  · have h7 : HasDerivAt ν (deriv ν (η (r * v))) (η (r * v)) :=
      ((contDiffAt_snd.comp _ h4.self_of_nhds.1).differentiableAt (by simp)).hasDerivAt
    have h8 := (h7.comp (r * v) (h2.differentiableAt (by simp)).hasDerivAt).unique
      ((hasDerivAt_id (r * v)).congr_of_eventuallyEq h3)
    refine ⟨by rw [h3.self_of_nhds, mul_div_cancel_left₀ _ hr0], ?_⟩
    rw [(h7.div_const r).deriv]
    exact div_ne_zero (left_ne_zero_of_mul (h8 ▸ one_ne_zero)) hr0
  · filter_upwards [h4] with u hu
    refine ⟨(contDiffAt_snd.comp u hu.1).div_const r, ?_⟩
    rw [mul_div_cancel₀ _ hr0, hu.2.2]
    exact hu.2.1.symm
  · constructor
    · intro hsu
      obtain ⟨h7, h8, h9⟩ := hU s hs u hu hsu
      have h10 : (s, r * v) = κ u := hfi ⟨hs, (abs_lt.1 h1).1.le, (abs_lt.1 h1).2.le⟩
        ⟨Ioo_subset_Icc_self h7.1, Ioo_subset_Icc_self h7.2⟩ (hsu.trans h8.symm)
      have h11 : ν u = r * v := (congrArg Prod.snd h10).symm
      rw [h11] at h9
      exact ⟨by rw [h9, ← h10], h9.symm⟩
    · rintro ⟨rfl, rfl⟩
      show f ((κ (η (r * v))).1, r * v) = γ (η (r * v))
      rw [← h4.self_of_nhds.2.1]
      exact congrArg f (Prod.ext rfl h3.self_of_nhds.symm)

end FurtherProofs.ContactClass
