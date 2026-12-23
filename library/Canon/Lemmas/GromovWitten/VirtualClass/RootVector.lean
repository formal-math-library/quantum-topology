/-
Root vectors of polar maps, and polynomials on spheres with one pole.
-/
import Canon.Lemmas.GromovWitten.LocalDegree.PoleExpansion
import Canon.Lemmas.GromovWitten.VirtualClass.PolarJoinIso
import Canon.Lemmas.GromovWitten.VirtualClass.Roots
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Boundary.DegreeOne

/-!
# Root vectors

A root vector `u` of a pole of order `m` gives its polar part in a coordinate `z` the form
`Q (u / z)` with a monic polynomial `Q`.  A component of genus zero with one pole is the sphere with
a monic polynomial as map, and a root vector at the pole fixes the coordinate of the sphere.

## Main results

* `GromovWitten.exists_eq_polarPart`: the polar part in a coordinate.
* `GromovWitten.PolarMap.IsRootVector.tendsto`: root vectors in any parameter.
* `GromovWitten.exists_sphere_of_vector`: coordinates of spheres.
* `GromovWitten.PolarMap.IsRootVector.exists_polynomial`: components with one pole.
-/

open Function Set Filter Topology OnePoint StableMappingClass.Moduli StableMappingClass.Recon
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

/-- **The polar part of a pole**, in a coordinate `z` and with a root `u` of the leading
coefficient. -/
theorem exists_eq_polarPart {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    {F z : X → ℂ} {p₀ : X} {m : ℕ} (hm : 0 < m) {u : ℂ} (hu : u ≠ 0)
    (hz : ∀ᶠ y in 𝓝 p₀, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) z y) (hz0 : z p₀ = 0)
    (hz1 : curveDeriv z p₀ 1 ≠ 0) (hF : ∀ᶠ y in 𝓝[≠] p₀, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F y)
    (hlim : Tendsto (fun y => z y ^ m * F y) (𝓝[≠] p₀) (𝓝 (u ^ m))) :
    ∃ (a : Fin (m - 1) → ℂ) (H : X → ℂ), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H p₀ ∧
      ∀ᶠ y in 𝓝[≠] p₀, F y = polarPart (polarPolynomial m a) u z y + H y := by
  set φ := chartAt ℂ p₀
  set x := φ p₀
  have hxp : φ.symm x = p₀ := φ.left_inv (mem_chart_source ℂ p₀)
  have hT : AnalyticAt ℂ (z ∘ φ.symm) x := analyticAt_chart (mem_chart_source ℂ _) hz
  have hT0 : (z ∘ φ.symm) x = 0 := by rw [comp_apply, hxp, hz0]
  have hT1 : deriv (z ∘ φ.symm) x ≠ 0 := by rwa [← curveDeriv_eq_deriv hz.self_of_nhds]
  have hsymm : Tendsto φ.symm (𝓝[≠] x) (𝓝[≠] p₀) := tendsto_chartAt_symm_punctured p₀
  set T := z ∘ φ.symm
  have hne : ∀ᶠ ζ in 𝓝[≠] x, T ζ ≠ 0 := by
    have h := (hT.differentiableAt.hasDerivAt).eventually_ne hT1 (c := 0)
    exact h
  have hTl : Tendsto T (𝓝[≠] x) (𝓝 0) := hT0 ▸ hT.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim' : Tendsto (fun ζ => T ζ ^ m * F (φ.symm ζ)) (𝓝[≠] x) (𝓝 (u ^ m)) := hlim.comp hsymm
  -- the function is a quotient of holomorphic functions
  have hK : AnalyticAt ℂ (update (fun ζ => T ζ ^ m * F (φ.symm ζ)) x (u ^ m)) x := by
    refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      (continuousAt_update_same.2 hlim')
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (φ.open_target.mem_nhds
      (φ.map_source (mem_chart_source ℂ p₀))), hsymm.eventually hF,
      nhdsWithin_le_nhds hT.eventually_analyticAt] with ζ (hζ : ζ ≠ x) hζt hζF hζT
    refine DifferentiableAt.congr_of_eventuallyEq (f := fun ζ => T ζ ^ m * F (φ.symm ζ)) ?_ ?_
    · exact (hζT.differentiableAt.pow m).mul (mdifferentiableAt_iff_differentiableAt.1
        (hζF.comp ζ (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ p₀) hζt)))
    · filter_upwards [isOpen_ne.mem_nhds hζ] with ξ hξ using update_of_ne hξ _ _
  have hs := TopologicalRecursion.analyticAt_dslope_self hT
  obtain ⟨p, H, hH, hp⟩ := exists_eq_sum_inv_pow (φ := F ∘ φ.symm) hT hT0 hT1 m
    (hK.mul ((hs.pow m).inv (pow_ne_zero _ (by rwa [dslope_same])))) (by
      filter_upwards [hne, self_mem_nhdsWithin] with ζ hζ (hζx : ζ ≠ x)
      have h1 : (ζ - x) * dslope T x ζ = T ζ := by simpa [hT0] using sub_smul_dslope T x ζ
      have h2 : dslope T x ζ ≠ 0 := fun h => hζ (by rw [← h1, h, mul_zero])
      rw [Pi.mul_apply, update_of_ne hζx, ← h1]
      simp only [Pi.inv_apply, Pi.pow_apply, comp_apply]
      field_simp [sub_ne_zero.2 hζx]
      rw [mul_pow]
      ring)
  -- the leading coefficient
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm.ne'
  have hlead : p m = u ^ (m + 1) := by
    refine tendsto_nhds_unique ?_ hlim'
    have h1 : Tendsto (fun ζ => (∑ k ∈ Finset.range m, p k * T ζ ^ (m - k)) + p m +
        T ζ ^ (m + 1) * H ζ) (𝓝[≠] x) (𝓝 ((∑ k ∈ Finset.range m, p k * 0 ^ (m - k)) + p m +
          0 ^ (m + 1) * H x)) :=
      ((tendsto_finsetSum _ fun k _ => (hTl.pow _).const_mul _).add_const _).add
        ((hTl.pow _).mul (hH.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
    rw [Finset.sum_eq_zero fun k hk => by
      rw [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hk)), mul_zero], zero_add,
      zero_pow m.succ_ne_zero, zero_mul, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hp, hne] with ζ hζ hζ0
    rw [comp_apply] at hζ
    rw [hζ, Finset.sum_range_succ, mul_add, mul_add, Finset.mul_sum]
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      have : m + 1 = (m - k) + (k + 1) := by
        have := Finset.mem_range.1 hk
        omega
      rw [this, pow_add]
      field_simp
    · field_simp
  have hφ : Tendsto φ (𝓝[≠] p₀) (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(φ.continuousAt (mem_chart_source ℂ _)).tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (φ.open_source.mem_nhds (mem_chart_source ℂ p₀))] with y hy hys he
    exact hy (φ.injOn hys (mem_chart_source ℂ _) he)
  refine ⟨fun j => p j / u ^ (j.1 + 1), H ∘ φ,
    (mdifferentiableAt_iff_differentiableAt.2 hH.differentiableAt).comp _
      (mdifferentiableAt_atlas (chart_mem_atlas ℂ _) (mem_chart_source ℂ _)), ?_⟩
  filter_upwards [hφ.eventually hp, mem_nhdsWithin_of_mem_nhds
    (φ.open_source.mem_nhds (mem_chart_source ℂ p₀))] with y hy hys
  simp only [comp_apply, T, φ.left_inv hys] at hy
  rw [hy, Finset.sum_range_succ, hlead, polarPart, polarPolynomial, Finset.sum_range]
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, comp_apply]
  rw [add_comm (∑ _, _)]
  congr 1
  congr 1
  · rw [div_pow, div_eq_mul_inv]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [div_pow]
    field_simp

/-- The derivative as a limit of quotients. -/
theorem tendsto_div_chartAt {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {h : X → ℂ} {p : X}
    (hh : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) h p) :
    Tendsto (fun y => (h y - h p) / (chartAt ℂ p y - chartAt ℂ p p)) (𝓝[≠] p)
      (𝓝 (curveDeriv h p 1)) := by
  set φ := chartAt ℂ p
  have h1 : DifferentiableAt ℂ (h ∘ φ.symm) (φ p) := by
    refine differentiableWithinAt_univ.1 ?_
    simpa [writtenInExtChartAt, extChartAt, φ, chartAt_self_eq] using
      hh.differentiableWithinAt_writtenInExtChartAt
  have h2 := (hasDerivAt_iff_tendsto_slope.1 h1.hasDerivAt).comp (tendsto_chartAt_punctured p)
  rw [← curveDeriv_eq_deriv hh] at h2
  refine h2.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (φ.open_source.mem_nhds (mem_chart_source ℂ p))] with y hy
  rw [comp_apply, slope_def_field, comp_apply, comp_apply, φ.left_inv hy,
    φ.left_inv (mem_chart_source ℂ p)]

variable {n : ℕ} {μ : Fin n → ℕ}

/-- **Root vectors in any parameter.** -/
theorem PolarMap.IsRootVector.tendsto {P : PolarMap μ} {k : Fin n} {t : ℂ}
    (ht : P.IsRootVector k t) {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    {A : X → P.curve.carrier} {p : X} (hAp : A p = P.curve.mark k)
    (hA : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) A p) (hA1 : curveDeriv A p 1 ≠ 0) {z : X → ℂ}
    (hz : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) z p) (hz0 : z p = 0) {v : ℂ} (hv : curveDeriv A p v = t) :
    Tendsto (fun y => z y ^ μ k * FixedMaps.coordinate (P.toFun (A y))) (𝓝[≠] p)
      (𝓝 (curveDeriv z p v ^ μ k)) := by
  set ψ := chartAt ℂ (A p)
  have hψA : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (ψ ∘ A) p :=
    (mdifferentiableAt_atlas (chart_mem_atlas ℂ (A p)) (mem_chart_source ℂ (A p))).comp p hA
  have h1 := tendsto_div_chartAt hψA
  have h2 := tendsto_div_chartAt hz
  rw [show curveDeriv (ψ ∘ A) p 1 = curveDeriv A p 1 by
    rw [curveDeriv, curveDeriv, hψA.mfderiv, hA.mfderiv]
    rfl] at h1
  have hne : ∀ᶠ y in 𝓝[≠] p, (ψ ∘ A) y - (ψ ∘ A) p ≠ 0 :=
    (h1.eventually_ne hA1).mono fun y hy h => hy (by rw [h, zero_div])
  have hA' : Tendsto A (𝓝[≠] p) (𝓝[≠] P.curve.mark k) := by
    rw [← hAp]
    refine tendsto_nhdsWithin_iff.2 ⟨hA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    exact hne.mono fun y hy h => hy (by rw [comp_apply, comp_apply, h, sub_self])
  have h3 := ht.comp hA'
  have hlin : ∀ L : ℂ →L[ℂ] ℂ, L v = v * L 1 := fun L => by
    rw [← smul_eq_mul, ← _root_.map_smul, smul_eq_mul, mul_one]
  have h4 := ((h2.div h1 hA1).pow (μ k)).mul h3
  rw [← mul_pow, ← hv, hlin (curveDeriv A p), mul_left_comm, div_mul_cancel₀ _ hA1, ← hlin] at h4
  refine h4.congr' ?_
  have h5 : ∀ᶠ y in 𝓝[≠] P.curve.mark k, P.toFun y ≠ ((0 : ℂ) : OnePoint ℂ) := by
    refine ((P.mdifferentiable _).continuousAt.eventually_ne ?_).filter_mono nhdsWithin_le_nhds
    rw [(P.toFun_eq_infty_iff _).2 (mem_range_self k)]
    exact OnePoint.infty_ne_coe 0
  filter_upwards [hne, hA'.eventually h5, h1.eventually_ne hA1] with y hy hy0 hy1
  have h6 : FixedMaps.coordinate (P.toFun (A y)) = (chartInfty (P.toFun (A y)))⁻¹ := by
    generalize P.toFun (A y) = q at hy0
    induction q using OnePoint.rec with
    | infty => simp [chartInfty_apply]
    | coe w =>
      have hw : w ≠ 0 := fun h => hy0 (by rw [h])
      rw [FixedMaps.coordinate_coe, chartInfty_apply, sphereInv_coe_of_ne hw, chartZero_coe,
        inv_inv]
  have h7 : chartAt ℂ p y - chartAt ℂ p p ≠ 0 := fun h => hy1 (by rw [h, div_zero])
  rw [h6, Pi.div_apply, comp_apply, ← hAp]
  simp only [hz0, sub_zero]
  change _ * ((ψ (A y) - ψ (A p)) ^ μ k / _) = _
  have h8 : ψ (A y) - ψ (A p) ≠ 0 := hy
  simp only [comp_apply]
  field_simp
  rw [← mul_pow, div_mul_cancel₀ _ h8]

/-- A root vector is not zero. -/
theorem PolarMap.IsRootVector.ne_zero {P : PolarMap μ} {k : Fin n} {t : ℂ}
    (ht : P.IsRootVector k t) : t ≠ 0 := by
  set q := P.curve.mark k
  set φ := chartAt ℂ q
  have hk : meromorphicOrderAt ((fun x => chartInfty (P.toFun x)) ∘ φ.symm) (φ q) =
      ((μ k : ℤ) : WithTop ℤ) := P.order_mark k
  have hm : MeromorphicAt ((fun x => chartInfty (P.toFun x)) ∘ φ.symm) (φ q) :=
    meromorphicAt_of_meromorphicOrderAt_ne_zero (by
      rw [hk]
      exact_mod_cast (P.order_pos k).ne')
  obtain ⟨G, hG, hG0, hGe⟩ := (meromorphicOrderAt_eq_int_iff hm).1 hk
  have h1 : Tendsto (fun w => (w - φ q) ^ μ k / chartInfty (P.toFun (φ.symm w))) (𝓝[≠] φ q)
      (𝓝 (G (φ q))⁻¹) := by
    refine ((hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).inv₀ hG0).congr' ?_
    filter_upwards [hGe, self_mem_nhdsWithin] with w hw (hwq : w ≠ φ q)
    rw [comp_apply] at hw
    have := sub_ne_zero.2 hwq
    rw [hw, smul_eq_mul, zpow_natCast]
    field_simp
  have h2 := ht.comp (tendsto_chartAt_symm_punctured q)
  rintro rfl
  refine inv_ne_zero hG0 ((tendsto_nhds_unique (h1.congr' ?_) h2).trans
    (zero_pow (P.order_pos k).ne'))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (φ.open_target.mem_nhds (mem_chart_target ℂ q))]
    with w hw
  rw [comp_apply, φ.right_inv hw]

/-- A compact surface of genus zero is the sphere, with any two points at `0` and `∞`. -/
theorem exists_biholomorph_of_genus_eq_zero {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] (hX : Surface.genus X = 0) {p b : X}
    (hpb : b ≠ p) : ∃ e : RiemannSurface.Biholomorph (OnePoint ℂ) X,
      e.toEquiv ∞ = p ∧ e.toEquiv ((0 : ℂ) : OnePoint ℂ) = b := by
  have h0 : Module.finrank ℂ (RiemannSurface.holomorphicOneForms X) = 0 :=
    (finrank_holomorphicOneForms X).trans hX
  have := Module.finrank_zero_iff.1 h0
  obtain ⟨f, hf, hfd, hfp⟩ := exists_order_eq_neg_one (p := p) fun θ hθ => by
    have h : θ = 0 := congrArg Subtype.val
      (Subsingleton.elim (⟨θ, hθ⟩ : RiemannSurface.holomorphicOneForms X) 0)
    simp [h]
  obtain ⟨e, he, hef⟩ := exists_biholomorph_sphere hf hfd hfp
  let a := ComplementaryLemmas.Plumbing.affine 1 one_ne_zero (f b)
  have ha : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) a := ComplementaryLemmas.Plumbing.mdifferentiable_of_finite
    a.continuous finite_empty (g := fun z => 1 * z + f b) fun z _ => ⟨by fun_prop, rfl⟩
  refine ⟨biholTrans (ComplementaryLemmas.Plumbing.toBiholomorph a ha) (biholSymm e), ?_, ?_⟩
  · exact e.toEquiv.symm_apply_eq.2 he.symm
  · refine e.toEquiv.symm_apply_eq.2 ((hef b hpb).trans ?_).symm
    change _ = ((1 * 0 + f b : ℂ) : OnePoint ℂ)
    rw [mul_zero, zero_add]

/-- **A tangent vector at the image of `∞` fixes the coordinate** of a sphere, up to translation. -/
theorem exists_sphere_of_vector {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [RiemannSurface Y] {s₁ : OnePoint ℂ → Y} (hs₁ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) s₁)
    (hs₁e : IsOpenEmbedding s₁) {t : ℂ} (ht : t ≠ 0) :
    ∃ s : OnePoint ℂ → Y, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) s ∧ IsOpenEmbedding s ∧ range s = range s₁ ∧
      s ((0 : ℂ) : OnePoint ℂ) = s₁ ((0 : ℂ) : OnePoint ℂ) ∧ s ∞ = s₁ ∞ ∧
        curveDeriv (fun w : ℂ => s (sphereInv (w : OnePoint ℂ))) (0 : ℂ) 1 = t := by
  set A₁ : ℂ → Y := fun w => s₁ (sphereInv (w : OnePoint ℂ))
  have hA₁ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) A₁ := hs₁.comp mdifferentiable_sphereInv_coe
  have hA₁e : IsOpenEmbedding A₁ :=
    hs₁e.comp (sphereInvHomeomorph.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe)
  have hκ : curveDeriv A₁ 0 1 ≠ 0 := fun h =>
    one_ne_zero (injective_curveDeriv hA₁ hA₁e 0 (h.trans (map_zero _).symm))
  have hc : curveDeriv A₁ 0 1 / t ≠ 0 := div_ne_zero hκ ht
  set c := curveDeriv A₁ 0 1 / t
  let a := ComplementaryLemmas.Plumbing.affine c hc 0
  have ha : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) a := ComplementaryLemmas.Plumbing.mdifferentiable_of_finite
    a.continuous finite_empty (g := fun z => c * z + 0) fun z _ => ⟨by fun_prop, rfl⟩
  have haz : ∀ z : ℂ, a z = ((c * z + 0 : ℂ) : OnePoint ℂ) := fun _ => rfl
  have hAA : (fun w : ℂ => (s₁ ∘ a) (sphereInv (w : OnePoint ℂ))) = A₁ ∘ fun w => c⁻¹ * w := by
    funext w
    rcases eq_or_ne w 0 with rfl | hw
    · simp only [A₁, comp_apply, mul_zero, sphereInv_zero]
      rfl
    · simp only [A₁, comp_apply]
      rw [sphereInv_coe_of_ne hw, sphereInv_coe_of_ne (mul_ne_zero (inv_ne_zero hc) hw), haz,
        mul_inv, inv_inv, add_zero]
  refine ⟨s₁ ∘ a, hs₁.comp ha, hs₁e.comp a.isOpenEmbedding, a.surjective.range_comp s₁, ?_, rfl, ?_⟩
  · rw [comp_apply, haz, mul_zero, zero_add]
  · have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w : ℂ => c⁻¹ * w) 0 :=
      DifferentiableAt.mdifferentiableAt (by fun_prop)
    have h2 : curveDeriv (fun w : ℂ => c⁻¹ * w) 0 1 = c⁻¹ := by
      rw [curveDeriv_eq_deriv h1]
      simp [chartAt_self_eq]
    have h3 : curveDeriv A₁ (c⁻¹ * 0) c⁻¹ = c⁻¹ * curveDeriv A₁ 0 1 := by
      rw [mul_zero, ← smul_eq_mul, ← _root_.map_smul, smul_eq_mul, mul_one]
    rw [hAA, curveDeriv_comp_at (hA₁ _) h1, h2, h3, inv_mul_eq_div]
    exact div_div_cancel₀ hκ

/-- **The polar part at the point `∞` of a sphere** is a polynomial. -/
theorem PolarMap.IsRootVector.exists_tendsto_sub {P : PolarMap μ} {k : Fin n} {t : ℂ}
    (ht : P.IsRootVector k t) {s : OnePoint ℂ → P.curve.carrier} (hs : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) s)
    (hsi : s ∞ = P.curve.mark k)
    (hst : curveDeriv (fun w : ℂ => s (sphereInv (w : OnePoint ℂ))) (0 : ℂ) 1 = t) :
    ∃ (a : Fin (μ k - 1) → ℂ) (L : ℂ), Tendsto (fun w : ℂ =>
      FixedMaps.coordinate (P.toFun (s w)) - (polarPolynomial (μ k) a).eval w)
        (cocompact ℂ) (𝓝 L) := by
  set A : ℂ → P.curve.carrier := fun w => s (sphereInv (w : OnePoint ℂ))
  have hA : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) A := hs.comp mdifferentiable_sphereInv_coe
  have hlim := ht.tendsto (A := A) ((congrArg s sphereInv_zero).trans hsi) (hA 0)
    (hst.trans_ne ht.ne_zero) mdifferentiableAt_id rfl hst
  rw [curveDeriv_id] at hlim
  obtain ⟨a, H, hH, ha⟩ := exists_eq_polarPart (p₀ := (0 : ℂ)) (z := id) (P.order_pos k) one_ne_zero
    (Eventually.of_forall fun _ => mdifferentiableAt_id) rfl (by simp [curveDeriv_id])
    (F := fun w => FixedMaps.coordinate (P.toFun (A w))) (by
      filter_upwards [hlim.eventually_ne (pow_ne_zero _ one_ne_zero)] with w hw
      refine FixedMaps.mdifferentiableAt_coordinate ((P.mdifferentiable _).comp w (hA w)) ?_
      intro h
      exact right_ne_zero_of_mul hw (by rw [h]; rfl)) hlim
  refine ⟨a, H 0, ?_⟩
  rw [← Metric.cobounded_eq_cocompact]
  refine (hH.continuousAt.tendsto.comp tendsto_inv₀_cobounded).congr' ?_
  filter_upwards [tendsto_inv₀_cobounded'.eventually ha,
    (tendsto_inv₀_cobounded' (α := ℂ)).eventually self_mem_nhdsWithin] with w hw (hw0 : w⁻¹ ≠ 0)
  have h : A w⁻¹ = s w := by
    change s (sphereInv (w⁻¹ : ℂ)) = s w
    rw [sphereInv_coe_of_ne hw0, inv_inv]
  rw [h, polarPart, id, one_div, inv_inv] at hw
  rw [comp_apply, hw, add_sub_cancel_left]

/-- **A component with one pole and genus zero is a sphere with a polynomial.** -/
theorem PolarMap.IsRootVector.exists_polynomial {P : PolarMap μ} {k : Fin n} {t : ℂ}
    (ht : P.IsRootVector k t) (hg : Surface.genus (connectedComponent (P.curve.mark k)) = 0)
    (hm : ∀ l, P.curve.mark l ∈ connectedComponent (P.curve.mark k) → l = k) {b : P.curve.carrier}
    (hb : b ∈ connectedComponent (P.curve.mark k)) (hbk : b ≠ P.curve.mark k) :
    ∃ (s : OnePoint ℂ → P.curve.carrier) (a : Fin (μ k - 1) → ℂ), MDifferentiable 𝓘(ℂ) 𝓘(ℂ) s ∧
      IsOpenEmbedding s ∧ range s = connectedComponent (P.curve.mark k) ∧
      s ((0 : ℂ) : OnePoint ℂ) = b ∧ s ∞ = P.curve.mark k ∧
      t = curveDeriv (fun w : ℂ => s (sphereInv (w : OnePoint ℂ))) (0 : ℂ) 1 ∧
      ∀ w : ℂ, P.toFun (s w) =
        ((polarPolynomial (μ k) a).eval w + FixedMaps.coordinate (P.toFun b) : ℂ) := by
  have : LocallyConnectedSpace P.curve.carrier := ChartedSpace.locallyConnectedSpace ℂ _
  set q := P.curve.mark k
  let K : TopologicalSpace.Opens P.curve.carrier :=
    ⟨connectedComponent q, isOpen_connectedComponent⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace K := Subtype.connectedSpace isConnected_connectedComponent
  obtain ⟨e, he, he0⟩ := exists_biholomorph_of_genus_eq_zero (X := K) hg
    (p := ⟨q, mem_connectedComponent⟩) (b := ⟨b, hb⟩) fun h => hbk (congrArg Subtype.val h)
  set s₁ : OnePoint ℂ → P.curve.carrier := Subtype.val ∘ e.toEquiv
  have hs₁ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) s₁ :=
    ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero).comp e.mdifferentiable_toFun
  have hs₁e : IsOpenEmbedding s₁ :=
    K.isOpen.isOpenEmbedding_subtypeVal.comp (biholHomeomorph e).isOpenEmbedding
  obtain ⟨s, hs, hse, hsr', hs0', hsi', hAt⟩ := exists_sphere_of_vector hs₁ hs₁e ht.ne_zero
  have hsr : range s = connectedComponent q := by
    rw [hsr', range_comp, e.toEquiv.surjective.range_eq, image_univ, Subtype.range_val]
    rfl
  have hs0 : s ((0 : ℂ) : OnePoint ℂ) = b := hs0'.trans (congrArg Subtype.val he0)
  have hsi : s ∞ = q := hsi'.trans (congrArg Subtype.val he)
  -- the polar part
  have hfin : ∀ w : ℂ, P.toFun (s w) ≠ ∞ := fun w h => by
    obtain ⟨l, hl⟩ := (P.toFun_eq_infty_iff _).1 h
    obtain rfl := hm l (hl ▸ hsr.subset (mem_range_self _))
    exact OnePoint.coe_ne_infty w (hse.injective (hl.symm.trans hsi.symm))
  have hd : ∀ w : ℂ, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun w : ℂ => FixedMaps.coordinate (P.toFun (s w))) w := fun w =>
    FixedMaps.mdifferentiableAt_coordinate ((P.mdifferentiable _).comp w
      ((hs _).comp w (CFT.mdifferentiable_coe_onePoint w))) (hfin w)
  obtain ⟨α, L, hlim⟩ := ht.exists_tendsto_sub hs hsi hAt
  have hE : Differentiable ℂ fun w : ℂ =>
      FixedMaps.coordinate (P.toFun (s w)) - (polarPolynomial (μ k) α).eval w := fun w =>
    (mdifferentiableAt_iff_differentiableAt.1 (hd w)).sub (Polynomial.differentiable _ w)
  refine ⟨s, α, hs, hse, hsr, hs0, hsi, hAt.symm, fun w => ?_⟩
  have h1 := (hE.apply_eq_of_tendsto_cocompact w hlim).trans
    (hE.apply_eq_of_tendsto_cocompact 0 hlim).symm
  simp only [hs0, eval_zero_polarPolynomial (P.order_pos k), sub_zero] at h1
  rw [← FixedMaps.coe_coordinate (hfin w), ← h1, add_sub_cancel]

end GromovWitten

end
