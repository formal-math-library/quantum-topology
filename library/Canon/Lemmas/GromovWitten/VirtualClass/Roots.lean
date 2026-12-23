/-
Roots of a map with poles over the outside of a circle.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.Coordinate
import Canon.Lemmas.GromovWitten.VirtualClass.PolarMap
import Canon.Lemmas.RiemannSurface.InjectiveMap
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Count
import Canon.Lemmas.StableMappingClass.Moduli.Compact.RingCover

/-!
# Roots of a polar map

Let a map with poles be unramified over `1 ≤ |z|`, apart from the poles.  Then the part of the curve
over this region is a union of discs round the poles, and each disc has a parameter `u` in which the
map is `u ^ (-m)`.  The parameter is unique up to a root of unity, and unique when its derivative at
the pole is given.

## Main results

* `GromovWitten.PolarMap.exists_isRoots`: the roots exist.
* `GromovWitten.PolarMap.IsRoots.exists_eq_mul`: they are unique up to roots of unity.
* `GromovWitten.PolarMap.IsRoots.exists_hasDerivAt`: the roots with given derivatives at the poles.
-/

open Function Set OnePoint Metric Manifold Filter Topology StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

/-- The points with `|1 / z| < R`, in the coordinate `1 / z`. -/
theorem sphereInv_mem_sphereDisc_iff {q : OnePoint ℂ} {R : ℝ} :
    sphereInv q ∈ sphereDisc R ↔ q ∈ chartInfty.source ∧ ‖chartInfty q‖ < R := by
  rw [chartInfty_source]
  constructor
  · rintro ⟨z, hz, h⟩
    exact ⟨⟨z, h⟩, by rwa [chartInfty_apply, ← h, chartZero_coe, ← mem_ball_zero_iff]⟩
  · rintro ⟨⟨z, h⟩, hz⟩
    rw [chartInfty_apply, ← h, chartZero_coe] at hz
    exact ⟨z, mem_ball_zero_iff.2 hz, h⟩

/-- A point with the coordinate `1 / z = w`. -/
theorem eq_sphereInv_of_chartInfty_eq {q : OnePoint ℂ} {w : ℂ} (hq : q ∈ chartInfty.source)
    (h : chartInfty q = w) : q = sphereInv (w : OnePoint ℂ) := by
  rw [← chartInfty_symm_apply, ← h, chartInfty.left_inv hq]

/-- The coordinate `1 / z` is defined at `∞`. -/
theorem infty_mem_chartInfty_source : (∞ : OnePoint ℂ) ∈ chartInfty.source := by
  rw [chartInfty_source, mem_preimage, sphereInv_infty]
  exact mem_range_self 0

/-- The coordinate `1 / z` is defined outside of a disc round `0`. -/
theorem mem_chartInfty_source_of_notMem {q : OnePoint ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (h : q ∉ sphereDisc ρ) : q ∈ chartInfty.source := by
  induction q using OnePoint.rec with
  | infty => exact infty_mem_chartInfty_source
  | coe z =>
    have hz : z ≠ 0 := by
      rintro rfl
      exact h ⟨0, mem_ball_self hρ, rfl⟩
    rw [chartInfty_source, mem_preimage, sphereInv_coe_of_ne hz]
    exact mem_range_self _

/-- A coordinate is a local biholomorphism. -/
theorem isLocalDiffeomorphAt_coord {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) {x : X}
    (hx : x ∈ e.source) : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω e x :=
  ⟨{ toPartialEquiv := e.toPartialEquiv
     open_source := e.open_source
     open_target := e.open_target
     contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas he
     contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas he }, hx, fun _ _ => rfl⟩

/-- The points of the sphere with `|z| < ρ` and those with `|z| > ρ`. -/
theorem sphereInv_notMem_sphereDisc {q : OnePoint ℂ} {ρ : ℝ} (h : q ∈ sphereDisc ρ) :
    sphereInv q ∉ sphereDisc ρ⁻¹ := by
  rintro ⟨w, hw, hwq⟩
  obtain ⟨z, hz, rfl⟩ := h
  rw [mem_ball_zero_iff] at hw hz
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hwq
  rw [sphereInv_coe_of_ne hz0, OnePoint.coe_eq_coe] at hwq
  rw [hwq, norm_inv] at hw
  exact hw.not_ge (inv_anti₀ (norm_pos_iff.2 hz0) hz.le)

variable {n : ℕ} {μ : Fin n → ℕ}

/-- Near a pole a polar map is not constant. -/
theorem PolarMap.not_eventually_eq (P : PolarMap μ) {x : P.curve.carrier}
    (hx : P.toFun x = (∞ : OnePoint ℂ)) :
    ¬∀ᶠ y in 𝓝 x, chartInfty (P.toFun y) = chartInfty (P.toFun x) := by
  intro h
  obtain ⟨i, rfl⟩ := (P.toFun_eq_infty_iff x).1 hx
  have h1 : RiemannSurface.order (fun x => chartInfty (P.toFun x)) (P.curve.mark i) = ⊤ := by
    rw [RiemannSurface.order, meromorphicOrderAt_eq_top_iff]
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    have hc := (chartAt ℂ (P.curve.mark i)).continuousAt_symm (mem_chart_target ℂ _)
    rw [ContinuousAt, (chartAt ℂ _).left_inv (mem_chart_source ℂ _)] at hc
    filter_upwards [hc.eventually h] with z hz
    rw [comp_apply, hz, hx, chartInfty_apply, sphereInv_infty, chartZero_coe]
  rw [P.order_mark i] at h1
  exact absurd h1 (by simp)

/-- A polar map that is unramified over `1 ≤ |z|` is so over a larger region. -/
theorem PolarMap.exists_radius (P : PolarMap μ)
    (hreg : ∀ x, P.toFun x ≠ (∞ : OnePoint ℂ) → P.toFun x ∉ sphereDisc 1 →
      IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω P.toFun x)
    (hbranch : ∀ p, P.toFun (P.curve.branch p) ∈ sphereDisc 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ (∀ p, P.toFun (P.curve.branch p) ∈ sphereDisc ρ) ∧
      ∀ x, P.toFun x ≠ (∞ : OnePoint ℂ) → P.toFun x ∉ sphereDisc ρ →
        IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (fun x => chartInfty (P.toFun x)) x := by
  classical
  have hfc : Continuous P.toFun := P.mdifferentiable.continuous
  set S := P.toFun ⁻¹' chartInfty.source with hSdef
  have hSo : IsOpen S := chartInfty.open_source.preimage hfc
  set H : P.curve.carrier → ℂ := fun x => chartInfty (P.toFun x) with hHdef
  have hH : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) H S := fun x hx =>
    ((mdifferentiableAt_atlas chartInfty_mem_atlas hx).comp x
      (P.mdifferentiable x)).mdifferentiableWithinAt
  let G : Set P.curve.carrier := {x | x ∉ range P.curve.branch ∧
    (P.toFun x = (∞ : OnePoint ℂ) ∨ IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω H x)}
  have hGo : IsOpen G := by
    refine (finite_range P.curve.branch).isClosed.isOpen_compl.inter
      (isOpen_iff_mem_nhds.2 fun x hx => ?_)
    rcases hx with hx | ⟨Φ, hxΦ, hΦ⟩
    · have hxS : x ∈ S := by
        rw [hSdef, mem_preimage, hx]
        exact infty_mem_chartInfty_source
      obtain ⟨k, V, ζ, hk, hVo, hxV, hVS, hζd, hζi, hζ0, hζH⟩ :=
        Necks.exists_power hSo hH hxS (P.not_eventually_eq hx)
      obtain ⟨e, he, hes, -, heζ⟩ := Necks.exists_chart_of_injOn hVo hζd hζi ⟨x, hxV⟩
      filter_upwards [hVo.mem_nhds hxV] with y hy
      by_cases hyx : y = x
      · exact Or.inl (hyx ▸ hx)
      have hy0 : ζ y ≠ 0 := fun h => hyx (hζi hy hxV (h.trans hζ0.symm))
      refine Or.inr (isLocalDiffeomorphAt_congr_of_eventuallyEq
        (IsLocalDiffeomorphAt.comp 𝓘(ℂ) ℂ (isLocalDiffeomorphAt_coord he (hes.symm ▸ hy))
          (isLocalDiffeomorphAt_of_deriv_ne_zero (h := fun v : ℂ => H x + v ^ k)
            (Eventually.of_forall fun v => contDiffAt_const.add (contDiffAt_id.pow _)) ?_)) ?_)
      · simp [heζ, hk, hy0]
      · filter_upwards [hVo.mem_nhds hy] with z hz
        rw [comp_apply, heζ, hζH z hz]
    · filter_upwards [Φ.open_source.mem_nhds hxΦ] with y hy
      exact Or.inr ⟨Φ, hy, hΦ⟩
  have hG1 : P.toFun '' Gᶜ ⊆ ⋃ ρ : Ioo (0 : ℝ) 1, sphereDisc ρ := by
    have h1 : sphereDisc 1 ⊆ ⋃ ρ : Ioo (0 : ℝ) 1, sphereDisc ρ := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨ρ, hρ, hρ1⟩ := exists_between (mem_ball_zero_iff.1 hz)
      exact mem_iUnion.2 ⟨⟨ρ, (norm_nonneg z).trans_lt hρ, hρ1⟩, z, mem_ball_zero_iff.2 hρ, rfl⟩
    rintro _ ⟨x, hx, rfl⟩
    refine h1 (by_contra fun hx1 => hx ⟨?_, ?_⟩)
    · rintro ⟨p, rfl⟩
      exact hx1 (hbranch p)
    · exact or_iff_not_imp_left.2 fun hxi => IsLocalDiffeomorphAt.comp 𝓘(ℂ) ℂ (hreg x hxi hx1)
        (isLocalDiffeomorphAt_coord (IsManifold.subset_maximalAtlas chartInfty_mem_atlas)
          (mem_chartInfty_source_of_notMem one_pos hx1))
  have : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨2⁻¹, by norm_num, by norm_num⟩⟩
  obtain ⟨⟨ρ, hρ0, hρ1⟩, hρ⟩ := (hGo.isClosed_compl.isCompact.image hfc).elim_directed_cover _
    (fun ρ => OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball) hG1
    (Monotone.directed_le fun ρ ρ' h => image_mono (ball_subset_ball h))
  refine ⟨ρ, hρ0, hρ1, fun p => hρ ⟨_, fun h => h.1 (mem_range_self p), rfl⟩, fun x hxi hx => ?_⟩
  have hxG : x ∈ G := by_contra fun h => hx (hρ ⟨x, h, rfl⟩)
  exact hxG.2.resolve_left hxi

/-- The order of a power in a local parameter. -/
theorem order_eq_of_pow {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    {H : X → ℂ} {A : ℂ → X} (hA : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω A 0) {c : ℂ} (hc : c ≠ 0) {k : ℕ}
    (h : ∀ᶠ u in 𝓝 0, H (A u) = c * u ^ k) : RiemannSurface.order H (A 0) = k := by
  have hm : MeromorphicAt (fun u : ℂ => c * u ^ k) 0 := by fun_prop
  have he : H ∘ A =ᶠ[𝓝[≠] 0] fun u => c * u ^ k := h.filter_mono nhdsWithin_le_nhds
  rw [← order_comp_isLocalDiffeomorphAt hA, order_eq_of_plane, meromorphicOrderAt_congr he]
  exact (meromorphicOrderAt_eq_int_iff (n := k) hm).2
    ⟨fun _ => c, analyticAt_const, hc, Eventually.of_forall fun u => by simp [mul_comm]⟩

/-- **Roots exist** over `ρ < |z|` for a polar map whose only critical points over `ρ ≤ |z|` are the
poles. -/
theorem PolarMap.exists_isRoots_inv (P : PolarMap μ) {ρ : ℝ} (hρ : 0 < ρ)
    (hρb : ∀ p, P.toFun (P.curve.branch p) ∈ sphereDisc ρ)
    (hρr : ∀ x, P.toFun x ≠ (∞ : OnePoint ℂ) → P.toFun x ∉ sphereDisc ρ →
      IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (fun x => chartInfty (P.toFun x)) x) :
    ∃ D, P.IsRoots ρ⁻¹ D := by
  classical
  rcases isEmpty_or_nonempty P.curve.carrier with hX | hX
  · exact ⟨fun i => isEmptyElim (P.curve.mark i),
      ⟨fun i => isEmptyElim (P.curve.mark i), fun i => isEmptyElim (P.curve.mark i),
      fun i => isEmptyElim (P.curve.mark i), fun i => isEmptyElim (P.curve.mark i),
      fun i => isEmptyElim (P.curve.mark i), fun x => isEmptyElim x,
      fun p => isEmptyElim (P.curve.branch p)⟩⟩
  have hfc : Continuous P.toFun := P.mdifferentiable.continuous
  set S := P.toFun ⁻¹' chartInfty.source with hSdef
  have hSo : IsOpen S := chartInfty.open_source.preimage hfc
  set H : P.curve.carrier → ℂ := fun x => chartInfty (P.toFun x) with hHdef
  have hH : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) H S := fun x hx =>
    ((mdifferentiableAt_atlas chartInfty_mem_atlas hx).comp x
      (P.mdifferentiable x)).mdifferentiableWithinAt
  have hH0 : ∀ x ∈ S, H x = 0 → P.toFun x = (∞ : OnePoint ℂ) := fun x hx h => by
    rw [eq_sphereInv_of_chartInfty_eq hx h, sphereInv_zero]
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have hlin : ∀ w c : ℂ, c ≠ 0 → IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (fun v : ℂ => c * v) w :=
    fun w c hc => isLocalDiffeomorphAt_of_deriv_ne_zero
      (Eventually.of_forall fun v => contDiffAt_const.mul contDiffAt_id) (by simpa using hc)
  have hnorm : ∀ x, ‖(ρ : ℂ) * H x‖ < 1 ↔ ‖H x‖ < ρ⁻¹ := fun x => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le, mul_comm, ← lt_div_iff₀ hρ,
      one_div]
  have hsym : Continuous fun w : ℂ => sphereInv ((ρ : ℂ)⁻¹ * w : ℂ) :=
    continuous_sphereInv.comp (OnePoint.continuous_coe.comp (continuous_const.mul continuous_id))
  have h1 : ∀ x ∈ S, ρ * H x ∈ ring 0 1 →
      IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (fun x => ρ * H x) x := fun x hxS hx => by
    have hx0 : P.toFun x ≠ (∞ : OnePoint ℂ) := fun h => by
      refine ne_zero_of_mem_ring le_rfl hx ?_
      simp [hHdef, h, chartInfty_apply]
    refine IsLocalDiffeomorphAt.comp 𝓘(ℂ) ℂ (hρr x hx0 fun h => ?_) (hlin _ _ hρc)
    exact sphereInv_notMem_sphereDisc h
      (sphereInv_mem_sphereDisc_iff.2 ⟨hxS, (hnorm x).1 hx.2⟩)
  have h2 : ∀ x ∈ S, ρ * H x = 0 → ¬∀ᶠ y in 𝓝 x, ρ * H y = ρ * H x := fun x hxS hx h => by
    refine P.not_eventually_eq (hH0 x hxS ((mul_eq_zero_iff_left hρc).1 hx)) ?_
    filter_upwards [h] with y hy using mul_left_cancel₀ hρc hy
  have h3 : ∀ K ⊆ ball (0 : ℂ) 1, IsCompact K →
      IsCompact (S ∩ (fun x => ρ * H x) ⁻¹' K) := fun K _ hKc => by
    have h : S ∩ (fun x => ρ * H x) ⁻¹' K =
        P.toFun ⁻¹' ((fun w : ℂ => sphereInv ((ρ : ℂ)⁻¹ * w : ℂ)) '' K) := by
      ext x
      constructor
      · rintro ⟨hxS, hx⟩
        refine ⟨_, hx, ?_⟩
        simp only [inv_mul_cancel_left₀ hρc]
        exact (eq_sphereInv_of_chartInfty_eq hxS rfl).symm
      · rintro ⟨w, hw, hwx⟩
        have h1 : P.toFun x = chartInfty.symm ((ρ : ℂ)⁻¹ * w) := hwx.symm
        have h2 : (ρ : ℂ)⁻¹ * w ∈ chartInfty.target := by
          rw [chartInfty_target]
          trivial
        refine ⟨?_, ?_⟩
        · rw [hSdef, mem_preimage, h1]
          exact chartInfty.map_target h2
        · simp only [mem_preimage, hHdef, h1, chartInfty.right_inv h2, mul_inv_cancel_left₀ hρc]
          exact hw
    rw [h]
    exact ((hKc.image hsym).isClosed.preimage hfc).isCompact
  obtain ⟨m, k, A, hk, hFA, hAd, hAi, hAdisj, hAU⟩ := exists_discs (F := fun x => ρ * H x) hSo
    (fun x hx => (DifferentiableAt.mdifferentiableAt (f := fun v : ℂ => ρ * v)
      (by fun_prop)).comp_mdifferentiableWithinAt x (hH x hx)) h1 h2 h3
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hAS : ∀ i, ∀ u ∈ ball (0 : ℂ) 1, A i u ∈ S := fun i u hu =>
    (hAU.subset (mem_iUnion.2 ⟨i, u, hu, rfl⟩)).1
  -- the discs are those round the marks
  have hcen : ∀ i, ∃ j, P.curve.mark j = A i 0 := fun i =>
    (P.toFun_eq_infty_iff _).1 (hH0 _ (hAS i 0 h0b)
      ((mul_eq_zero_iff_left hρc).1 ((hFA i 0 h0b).trans (zero_pow (hk i).ne'))))
  have hmark : ∀ j, ∃ i, A i 0 = P.curve.mark j := fun j => by
    have hj : P.toFun (P.curve.mark j) = (∞ : OnePoint ℂ) :=
      (P.toFun_eq_infty_iff _).2 (mem_range_self j)
    have hj0 : (ρ : ℂ) * H (P.curve.mark j) = 0 := by
      simp [hHdef, hj, chartInfty_apply]
    have hjS : P.curve.mark j ∈ S := by
      rw [hSdef, mem_preimage, hj]
      exact infty_mem_chartInfty_source
    obtain ⟨i, u, hu, hui⟩ := mem_iUnion.1 (hAU.symm.subset
      ⟨hjS, mem_preimage.2 (by rw [hj0]; exact h0b)⟩)
    have hu0 : u = 0 := by
      have h := hFA i u hu
      rw [hui, hj0] at h
      exact eq_zero_of_pow_eq_zero h.symm
    exact ⟨i, hu0 ▸ hui⟩
  choose τ hτ using hmark
  have hτs : Surjective τ := fun i => by
    obtain ⟨j, hj⟩ := hcen i
    refine ⟨j, by_contra fun h => disjoint_left.1 (hAdisj h) ⟨0, h0b, rfl⟩ ⟨0, h0b, ?_⟩⟩
    simp only [hτ, hj]
  have hτi : Injective τ := fun i j h => P.curve.injective_mark (by rw [← hτ i, ← hτ j, h])
  have hkμ : ∀ j, k (τ j) = μ j := fun j => by
    have h := order_eq_of_pow (H := H) (hAd (τ j) 0 h0b) (inv_ne_zero hρc) (k := k (τ j)) (by
      filter_upwards [isOpen_ball.mem_nhds h0b] with u hu
      rw [← hFA _ u hu, inv_mul_cancel_left₀ hρc])
    rw [hτ, P.order_mark j] at h
    exact_mod_cast h.symm
  -- the scale
  have hμ : ∀ j, μ j ≠ 0 := fun j => hkμ j ▸ (hk (τ j)).ne'
  set r : Fin n → ℂ := fun j => ((ρ ^ ((μ j : ℝ)⁻¹) : ℝ) : ℂ) with hrdef
  have hr : ∀ j, r j ^ μ j = ρ := fun j => by
    simp only [hrdef]
    exact_mod_cast Real.rpow_inv_natCast_pow hρ.le (hμ j)
  have hr0 : ∀ j, r j ≠ 0 := fun j h => hρc (by rw [← hr j, h, zero_pow (hμ j)])
  have hball : ∀ j u, r j * u ∈ ball (0 : ℂ) 1 ↔ u ∈ rootDisc (μ j) ρ⁻¹ := fun j u => by
    rw [mem_ball_zero_iff, ← pow_lt_one_iff_of_nonneg (norm_nonneg _) (hμ j), ← norm_pow,
      mul_pow, hr, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le, norm_pow, mul_comm,
      ← lt_div_iff₀ hρ, one_div]
    rfl
  have himg : ∀ j, (fun u => A (τ j) (r j * u)) '' rootDisc (μ j) ρ⁻¹ = A (τ j) '' ball 0 1 :=
    fun j => by
      ext x
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨_, (hball j u).2 hu, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        have h : r j * ((r j)⁻¹ * u) = u := mul_inv_cancel_left₀ (hr0 j) u
        exact ⟨(r j)⁻¹ * u, (hball j _).1 (h.symm ▸ hu), congrArg (A (τ j)) h⟩
  refine ⟨fun j u => A (τ j) (r j * u), ⟨fun j u hu => ?_, fun j u hu v hv h => ?_,
    fun i j hij => ?_, fun j => ?_, fun j u hu => ?_, fun x hx => ?_,
    fun p => sphereInv_notMem_sphereDisc (hρb p)⟩⟩
  · exact IsLocalDiffeomorphAt.comp 𝓘(ℂ) _ (hlin _ _ (hr0 j)) (hAd _ _ ((hball j u).2 hu))
  · exact mul_left_cancel₀ (hr0 j) (hAi _ ((hball j u).2 hu) ((hball j v).2 hv) h)
  · simp only [onFun, himg]
    exact hAdisj (hτi.ne hij)
  · simp only [mul_zero, hτ]
  · refine eq_sphereInv_of_chartInfty_eq (hAS _ _ ((hball j u).2 hu)) (mul_left_cancel₀ hρc ?_)
    have h := hFA (τ j) _ ((hball j u).2 hu)
    rwa [hkμ j, mul_pow, hr] at h
  · obtain ⟨hxS, hx1⟩ := sphereInv_mem_sphereDisc_iff.1 hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hAU.symm.subset
      ⟨hxS, mem_ball_zero_iff.2 ((hnorm x).2 hx1)⟩)
    obtain ⟨j, rfl⟩ := hτs i
    exact ⟨j, (himg j).symm.subset hi⟩

/-- **Roots exist** over more than `1 ≤ |z|` for a polar map whose only critical points over this
region are the poles. -/
theorem PolarMap.exists_isRoots (P : PolarMap μ)
    (hreg : ∀ x, P.toFun x ≠ (∞ : OnePoint ℂ) → P.toFun x ∉ sphereDisc 1 →
      IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω P.toFun x)
    (hbranch : ∀ p, P.toFun (P.curve.branch p) ∈ sphereDisc 1) :
    ∃ R > 1, ∃ D, P.IsRoots R D := by
  obtain ⟨ρ, hρ, hρ1, hρb, hρr⟩ := P.exists_radius hreg hbranch
  exact ⟨ρ⁻¹, (one_lt_inv₀ hρ).2 hρ1, P.exists_isRoots_inv hρ hρb hρr⟩

section Unique

variable {P : PolarMap μ} {R : ℝ} {D D' : Fin n → ℂ → P.curve.carrier}

/-- The orders of the poles are positive. -/
theorem PolarMap.order_pos (P : PolarMap μ) (i : Fin n) : 0 < μ i := by
  set p := P.curve.mark i
  have hp : P.toFun p = (∞ : OnePoint ℂ) := (P.toFun_eq_infty_iff _).2 (mem_range_self i)
  have ha : AnalyticAt ℂ ((fun x => chartInfty (P.toFun x)) ∘ (chartAt ℂ p).symm)
      (chartAt ℂ p p) := by
    refine analyticAt_chart (mem_chart_source ℂ p) ?_
    filter_upwards [(P.mdifferentiable p).continuousAt.preimage_mem_nhds
      (chartInfty.open_source.mem_nhds (hp ▸ infty_mem_chartInfty_source))] with x hx
    exact (mdifferentiableAt_atlas chartInfty_mem_atlas hx).comp x (P.mdifferentiable x)
  have h := P.order_mark i
  refine Nat.pos_of_ne_zero fun h0 => ?_
  rw [h0, RiemannSurface.order, ha.meromorphicOrderAt_eq] at h
  have h1 : analyticOrderAt ((fun x => chartInfty (P.toFun x)) ∘ (chartAt ℂ p).symm)
      (chartAt ℂ p p) = 0 := by
    generalize analyticOrderAt ((fun x => chartInfty (P.toFun x)) ∘ (chartAt ℂ p).symm)
      (chartAt ℂ p p) = k at h
    cases k with
    | top => simp at h
    | coe k => simpa using h
  refine ha.analyticOrderAt_eq_zero.1 h1 ?_
  rw [comp_apply, (chartAt ℂ p).left_inv (mem_chart_source ℂ p), hp, chartInfty_apply,
    sphereInv_infty, chartZero_coe]

/-- The numbers whose power is small are a disc. -/
theorem rootDisc_eq_ball {m : ℕ} (hm : m ≠ 0) (hR : 0 ≤ R) :
    rootDisc m R = ball 0 (R ^ ((m : ℝ)⁻¹)) := by
  ext u
  rw [mem_ball_zero_iff, ← pow_lt_pow_iff_left₀ (norm_nonneg u) (Real.rpow_nonneg hR _) hm,
    Real.rpow_inv_natCast_pow hR hm]
  rfl

/-- **Roots are unique** up to roots of unity. -/
theorem PolarMap.IsRoots.exists_eq_mul (hR : 0 < R) (hD : P.IsRoots R D) (hD' : P.IsRoots R D')
    (i : Fin n) : ∃ ζ : ℂ, ζ ^ μ i = 1 ∧ ∀ u ∈ rootDisc (μ i) R, D' i u = D i (ζ * u) := by
  have hμ : μ i ≠ 0 := (P.order_pos i).ne'
  have hU : ∀ j, rootDisc (μ j) R = ball 0 (R ^ ((μ j : ℝ)⁻¹)) := fun j =>
    rootDisc_eq_ball (P.order_pos j).ne' hR.le
  have hUo : ∀ j, IsOpen (rootDisc (μ j) R) := fun j => hU j ▸ isOpen_ball
  have hd : ∀ {D : Fin n → ℂ → P.curve.carrier}, P.IsRoots R D → ∀ j,
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (D j) (rootDisc (μ j) R) := fun hD j u hu =>
    (hD.isLocalDiffeomorphAt j u hu).contMDiffAt.mdifferentiableAt
      (by simp) |>.mdifferentiableWithinAt
  obtain ⟨e, hes, -, hesymm, heD, -, -⟩ :=
    RiemannSurfaceInjective.exists_chart (hUo i) (hd hD i) (hD.injOn i)
  have h0 : ∀ j, (0 : ℂ) ∈ rootDisc (μ j) R := fun j => by
    rw [rootDisc, mem_ofPred, norm_zero, zero_pow (P.order_pos j).ne']
    exact hR
  have hTo : ∀ j, IsOpen (D j '' rootDisc (μ j) R) := fun j =>
    RiemannSurfaceOpenMapping.isOpen_image_of_mdifferentiableOn_of_injOn (hUo j) (hd hD j)
      (hD.injOn j)
  have hTd : ∀ j k y, y ∈ D j '' rootDisc (μ j) R → y ∈ D k '' rootDisc (μ k) R → j = k :=
    fun j k y hj hk => by_contra fun h => disjoint_left.1 (hD.disjoint h) hj hk
  -- the disc of the second root lies in that of the first
  have hsub : D' i '' rootDisc (μ i) R ⊆ D i '' rootDisc (μ i) R := by
    have hc : IsPreconnected (D' i '' rootDisc (μ i) R) :=
      (hU i ▸ (convex_ball _ _).isPreconnected).image _ (hd hD' i).continuousOn
    have h : ∀ y ∈ D' i '' rootDisc (μ i) R, ∃ j ∈ univ, y ∈ D j '' rootDisc (μ j) R := by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨j, hj⟩ := hD.exists_apply_eq (D' i u) (by
        rw [hD'.toFun_apply i u hu, sphereInv_sphereInv]
        exact ⟨_, by rwa [mem_ball_zero_iff, norm_pow], rfl⟩)
      exact ⟨j, mem_univ j, hj⟩
    obtain ⟨j, -, hj⟩ := exists_subset_of_isPreconnected hc ⟨_, 0, h0 i, rfl⟩
      (fun j _ => hTo j) (fun j _ k _ y => hTd j k y) h
    obtain rfl : j = i := hTd j i _ (hj ⟨0, h0 i, hD'.apply_zero i⟩) ⟨0, h0 i, hD.apply_zero i⟩
    exact hj
  have hψ : ∀ u ∈ rootDisc (μ i) R, D i (e (D' i u)) = D' i u ∧ e (D' i u) ^ μ i = u ^ μ i := by
    intro u hu
    have h1 : D i (e (D' i u)) = D' i u := by
      rw [← hesymm]
      exact e.left_inv (hes ▸ hsub ⟨u, hu, rfl⟩)
    obtain ⟨v, hv, hvu⟩ := hsub ⟨u, hu, rfl⟩
    have h2 : e (D' i u) = v := by
      rw [← hvu, heD v hv]
    have h3 := hD.toFun_apply i v hv
    rw [hvu, hD'.toFun_apply i u hu] at h3
    refine ⟨h1, ?_⟩
    rw [h2]
    exact OnePoint.coe_injective (sphereInvHomeomorph.injective h3.symm)
  -- the quotient of the parameters is a root of unity
  have hring : IsPreconnected (rootDisc (μ i) R \ {0}) := by
    rw [hU i, ← closedBall_zero]
    exact Necks.isPreconnected_ring 0 le_rfl _
  have hcont : ContinuousOn (fun u => e (D' i u) / u) (rootDisc (μ i) R \ {0}) := by
    refine ContinuousOn.div ?_ continuousOn_id fun u hu => hu.2
    exact (e.continuousOn.comp (hd hD' i).continuousOn fun u hu => hes ▸ hsub ⟨u, hu, rfl⟩).mono
      sdiff_subset
  have hfin : {ζ : ℂ | ζ ^ μ i = 1}.Finite :=
    (Polynomial.nthRoots (μ i) (1 : ℂ)).toFinset.finite_toSet.subset fun ζ hζ => by
      simpa [Polynomial.mem_nthRoots (P.order_pos i)] using hζ
  obtain ⟨ζ, hζ, h⟩ := hring.eqOn_const_of_mapsTo hfin.isDiscrete hcont (fun u hu => by
    rw [mem_ofPred, div_pow, (hψ u hu.1).2, div_self (pow_ne_zero _ hu.2)]) ⟨1, one_pow _⟩
  refine ⟨ζ, hζ, fun u hu => ?_⟩
  by_cases hu0 : u = 0
  · rw [hu0, mul_zero, hD.apply_zero, hD'.apply_zero]
  · have h1 : e (D' i u) / u = ζ := h ⟨hu, hu0⟩
    rw [← h1, div_mul_cancel₀ _ hu0, (hψ u hu).1]

/-- Roots of unity turn roots into roots. -/
theorem PolarMap.IsRoots.mul (hD : P.IsRoots R D) {ζ : Fin n → ℂ} (hζ : ∀ i, ζ i ^ μ i = 1) :
    P.IsRoots R fun i u => D i (ζ i * u) := by
  have hn : ∀ i, ‖ζ i‖ ^ μ i = 1 := fun i => by rw [← norm_pow, hζ, norm_one]
  have h0 : ∀ i, ζ i ≠ 0 := fun i h => by
    have h1 := hζ i
    rw [h, zero_pow (P.order_pos i).ne'] at h1
    exact zero_ne_one h1
  have hmem : ∀ i u, ζ i * u ∈ rootDisc (μ i) R ↔ u ∈ rootDisc (μ i) R := fun i u => by
    simp only [rootDisc, mem_ofPred, norm_mul, mul_pow, hn, one_mul]
  have himg : ∀ i, (fun u => D i (ζ i * u)) '' rootDisc (μ i) R = D i '' rootDisc (μ i) R :=
    fun i => by
      ext x
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨_, (hmem i u).2 hu, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        have h : ζ i * ((ζ i)⁻¹ * u) = u := mul_inv_cancel_left₀ (h0 i) u
        exact ⟨(ζ i)⁻¹ * u, (hmem i _).1 (h.symm ▸ hu), congrArg (D i) h⟩
  refine ⟨fun i u hu => ?_, fun i u hu v hv h => ?_, fun i j hij => ?_, fun i => ?_,
    fun i u hu => ?_, fun x hx => ?_, hD.toFun_branch⟩
  · exact IsLocalDiffeomorphAt.comp 𝓘(ℂ) _ (isLocalDiffeomorphAt_of_deriv_ne_zero
      (h := fun v : ℂ => ζ i * v) (Eventually.of_forall fun v => contDiffAt_const.mul contDiffAt_id)
      (by simpa using h0 i)) (hD.isLocalDiffeomorphAt i _ ((hmem i u).2 hu))
  · exact mul_left_cancel₀ (h0 i) (hD.injOn i ((hmem i u).2 hu) ((hmem i v).2 hv) h)
  · simp only [onFun, himg]
    exact hD.disjoint hij
  · simp only [mul_zero, hD.apply_zero]
  · simp only [hD.toFun_apply i _ ((hmem i u).2 hu), mul_pow, hζ, one_mul]
  · obtain ⟨i, hi⟩ := hD.exists_apply_eq x hx
    exact ⟨i, (himg i).symm ▸ hi⟩

/-- **Normalised roots.**  Let `z i` be holomorphic functions at the poles that vanish there, and
let `a i` be numbers such that `z ^ μ * P` is near `a ^ μ` at every pole.  Then there are roots with
`z = a u + …`, and only one choice of them. -/
theorem PolarMap.IsRoots.exists_hasDerivAt (hR : 0 < R) (hD : P.IsRoots R D)
    {z : Fin n → P.curve.carrier → ℂ}
    (hz : ∀ i, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (z i) (P.curve.mark i))
    (hz0 : ∀ i, z i (P.curve.mark i) = 0) {a : Fin n → ℂ} (ha : ∀ i, a i ≠ 0)
    (hlim : ∀ i, Tendsto (fun x => z i x ^ μ i * FixedMaps.coordinate (P.toFun x))
      (𝓝[≠] P.curve.mark i) (𝓝 (a i ^ μ i))) :
    ∃ D', P.IsRoots R D' ∧ (∀ i, HasDerivAt (fun u => z i (D' i u)) (a i) 0) ∧
      ∀ D'', P.IsRoots R D'' → (∀ i, HasDerivAt (fun u => z i (D'' i u)) (a i) 0) →
        ∀ i, EqOn (D'' i) (D' i) (rootDisc (μ i) R) := by
  have h0 : ∀ i, (0 : ℂ) ∈ rootDisc (μ i) R := fun i => by
    rw [rootDisc, mem_ofPred, norm_zero, zero_pow (P.order_pos i).ne']
    exact hR
  have hnhds : ∀ i, rootDisc (μ i) R ∈ 𝓝 (0 : ℂ) := fun i => by
    rw [rootDisc_eq_ball (P.order_pos i).ne' hR.le]
    exact ball_mem_nhds _ (Real.rpow_pos_of_pos hR _)
  have hd : ∀ i, DifferentiableAt ℂ (fun u => z i (D i u)) 0 := fun i => by
    refine mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (0 : ℂ) (g := z i) ?_
      ((hD.isLocalDiffeomorphAt i 0 (h0 i)).contMDiffAt.mdifferentiableAt (by simp)))
    rw [hD.apply_zero]
    exact hz i
  set c : Fin n → ℂ := fun i => deriv (fun u => z i (D i u)) 0 with hc
  have hca : ∀ i, c i ^ μ i = a i ^ μ i := fun i => by
    have h1 : Tendsto (D i) (𝓝[≠] 0) (𝓝[≠] P.curve.mark i) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h := (hD.isLocalDiffeomorphAt i 0 (h0 i)).contMDiffAt.continuousAt
        rw [ContinuousAt, hD.apply_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hnhds i)] with u hu0 hu h
        exact hu0 (hD.injOn i hu (h0 i) (h.trans (hD.apply_zero i).symm))
    have h2 : Tendsto (fun u => (u⁻¹ * z i (D i u)) ^ μ i) (𝓝[≠] 0) (𝓝 (c i ^ μ i)) := by
      have h := (hasDerivAt_iff_tendsto_slope.1 (hd i).hasDerivAt).pow (μ i)
      refine h.congr fun u => ?_
      simp [slope, hD.apply_zero, hz0]
    refine tendsto_nhds_unique h2 (((hlim i).comp h1).congr' ?_)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hnhds i)] with u hu0 hu
    rw [comp_apply, hD.toFun_apply i u hu, sphereInv_coe_of_ne (pow_ne_zero _ hu0),
      FixedMaps.coordinate_coe, mul_pow, inv_pow, mul_comm]
  have hc0 : ∀ i, c i ≠ 0 := fun i h => pow_ne_zero (μ i) (ha i) (by
    rw [← hca i, h, zero_pow (P.order_pos i).ne'])
  have hζ : ∀ i, (a i / c i) ^ μ i = 1 := fun i => by
    rw [div_pow, hca, div_self (pow_ne_zero _ (ha i))]
  have hmul : ∀ {h : ℂ → ℂ} {b : ℂ} (ξ : ℂ), HasDerivAt h b 0 →
      HasDerivAt (fun u => h (ξ * u)) (b * ξ) 0 := fun ξ hh => by
    refine HasDerivAt.comp_of_eq (0 : ℂ) hh ?_ (mul_zero ξ).symm
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul ξ
  have h1 : ∀ i, HasDerivAt (fun u => z i (D i (a i / c i * u))) (a i) 0 := fun i => by
    have h := hmul (a i / c i) (hd i).hasDerivAt
    rwa [show deriv (fun u => z i (D i u)) 0 = c i from rfl, mul_div_cancel₀ _ (hc0 i)] at h
  refine ⟨_, hD.mul hζ, h1, fun D'' hD'' h'' i u hu => ?_⟩
  obtain ⟨ξ, -, hξ⟩ := (hD.mul hζ).exists_eq_mul hR hD'' i
  have h2 : HasDerivAt (fun u => z i (D'' i u)) (a i * ξ) 0 := (hmul ξ (h1 i)).congr_of_eventuallyEq
    (by filter_upwards [hnhds i] with v hv using congrArg (z i) (hξ v hv))
  have h3 : ξ = 1 := mul_left_cancel₀ (ha i) (((h'' i).unique h2).symm.trans (mul_one _).symm)
  rw [hξ u hu, h3, one_mul]

end Unique

end GromovWitten
