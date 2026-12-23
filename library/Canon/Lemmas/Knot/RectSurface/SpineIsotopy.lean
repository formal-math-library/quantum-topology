/-
Isotopies of curves close to a compact spine.
-/
import Canon.Knot.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Canon.Lemmas.Analysis.ImmersionOpen
import Canon.Lemmas.Knot.Isotopy
import Mathlib.Topology.Separation.Hausdorff

/-!
# Curves close to a spine

Let `G : E → W` cut out a surface `{G = 0}` of a finite dimensional space `E` near a compact set
`Γ`, and let `f t`, `t ∈ [0, 1]`, be a family of maps to `ℝ³` each of which is injective on
`Γ` and has, at every point of `Γ`, a derivative that is injective on the kernel of the derivative
of `G`.  Then all `f t` are injective immersions of the surface near `Γ`.  So closed curves of the
surface close to `Γ` are carried by `f 0` and `f 1` to isotopic knots.

## Main results

* `Knot.exists_nhdsSet_injOn_levelSet`: the uniform neighbourhood of the spine.
* `Knot.exists_isotopic_near_spine`: the isotopy of the images of a curve near the spine.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Knot

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Near a compact spine `Γ` of the surface `G = 0`, all members of a family of maps that are
injective on `Γ` and immersive on the surface along `Γ` are injective immersions of the surface. -/
theorem exists_nhdsSet_injOn_levelSet {f : ℝ → E → EuclideanSpace ℝ (Fin 3)} {G : E → W}
    {Γ : Set E} (hΓ : IsCompact Γ) (hGs : ∀ q ∈ Γ, ContDiffAt ℝ 1 G q)
    (hfs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ Γ, ContDiffAt ℝ 1 (uncurry f) (t, q))
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (f t) Γ)
    (himm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ Γ, ∀ v,
      fderiv ℝ (f t) q v = 0 → fderiv ℝ G q v = 0 → v = 0) :
    ∃ U ∈ 𝓝ˢ Γ, ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ q ∈ U, ∀ q' ∈ U, G q = 0 → G q' = 0 → f t q = f t q' → q = q') ∧
        ∀ q ∈ U, ∀ v, fderiv ℝ (f t) q v = 0 → fderiv ℝ G q v = 0 → v = 0 := by
  -- the maps completed by the equations of the surface
  set K : ℝ → E → EuclideanSpace ℝ (Fin 3) × W := fun t q => (f t q, G q) with hK
  have hKs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ Γ, ContDiffAt ℝ 1 (uncurry K) (t, q) :=
    fun t ht q hq => (hfs t ht q hq).prodMk ((hGs q hq).comp (t, q) contDiffAt_snd)
  have hdiff : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ Γ, DifferentiableAt ℝ (f t) q := fun t ht q hq =>
    ((hfs t ht q hq).comp q (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero
  have hKd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ Γ, Injective (fderiv ℝ (K t) q) := by
    intro t ht q hq
    rw [hK, (hdiff t ht q hq).fderiv_prodMk ((hGs q hq).differentiableAt one_ne_zero)]
    intro v w hvw
    rw [← sub_eq_zero] at hvw ⊢
    rw [← map_sub] at hvw
    simp only [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hvw
    exact himm t ht q hq _ hvw.1 hvw.2
  -- injectivity
  obtain ⟨u, hu, huinj⟩ : ∃ u ∈ 𝓝ˢ (Icc (0 : ℝ) 1 ×ˢ Γ),
      InjOn (fun x : ℝ × E => (x.1, K x.1 x.2)) u := by
    refine InjOn.exists_mem_nhdsSet ?_ (isCompact_Icc.prod hΓ) ?_ ?_
    · rintro ⟨t, q⟩ ⟨ht, hq⟩ ⟨t', q'⟩ ⟨-, hq'⟩ h
      simp only [hK, Prod.mk.injEq] at h
      obtain ⟨rfl, h, -⟩ := h
      exact congrArg (Prod.mk t) (hinj t ht hq hq' h)
    · rintro ⟨t, q⟩ ⟨ht, hq⟩
      exact continuousAt_fst.prodMk (hKs t ht q hq).continuousAt
    · rintro ⟨t, q⟩ ⟨ht, hq⟩
      obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1
        (ImmersionOpen.eventually_eq_of_injective_fderiv (hKs t ht q hq) (hKd t ht q hq))
      obtain ⟨B₁, hB₁, B₂, hB₂, hB12⟩ := mem_nhds_prod_iff.1 hB
      refine ⟨A ×ˢ (B₁ ∩ B₂), prod_mem_nhds hA (inter_mem hB₁ hB₂), ?_⟩
      rintro ⟨s, y⟩ ⟨hs, hy⟩ ⟨s', y'⟩ ⟨-, hy'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have h2 : K s y = K s y' → y = y' :=
        hAB (mk_mem_prod hs (hB12 (mk_mem_prod hy.1 hy'.2)))
      rw [h2 h]
  rw [isCompact_Icc.nhdsSet_prod_eq hΓ] at hu
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 hu
  -- immersivity
  have hC : ∀ᶠ q in 𝓝ˢ Γ, ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (f t) q ∧ DifferentiableAt ℝ G q ∧ Injective (fderiv ℝ (K t) q) := by
    refine eventually_nhdsSet_iff_forall.2 fun q hq =>
      isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have h1 : ∀ᶠ x : ℝ × E in 𝓝 (t, q),
        ContDiffAt ℝ 1 (uncurry f) x ∧ ContDiffAt ℝ 1 G x.2 :=
      ((hfs t ht q hq).eventually (by simp)).and
        (continuousAt_snd.eventually ((hGs q hq).eventually (by simp)))
    have h2 : ∀ᶠ x : ℝ × E in 𝓝 (t, q), Injective (fderiv ℝ (K x.1) x.2) :=
      (ImmersionOpen.continuousAt_fderiv (hKs t ht q hq)).eventually
        (ContinuousLinearMap.isOpen_injective.mem_nhds (hKd t ht q hq))
    have hswap : Tendsto Prod.swap (𝓝 (q, t)) (𝓝 (t, q)) := continuous_swap.tendsto (q, t)
    filter_upwards [hswap.eventually (h1.and h2)] with z hz
    exact ⟨(hz.1.1.comp z.1 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero,
      hz.1.2.differentiableAt one_ne_zero, hz.2⟩
  refine ⟨B ∩ {q | ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (f t) q ∧ DifferentiableAt ℝ G q ∧
    Injective (fderiv ℝ (K t) q)}, inter_mem hB hC, fun t ht => ⟨?_, ?_⟩⟩
  · rintro q ⟨hq, -⟩ q' ⟨hq', -⟩ hq0 hq0' h
    have h2 := huinj (hAB (mk_mem_prod (subset_of_mem_nhdsSet hA ht) hq))
      (hAB (mk_mem_prod (subset_of_mem_nhdsSet hA ht) hq'))
      (show (t, K t q) = (t, K t q') by simp only [hK, h, hq0, hq0'])
    exact (Prod.ext_iff.1 h2).2
  · rintro q ⟨-, hq⟩ v hv hv'
    obtain ⟨h1, h2, h3⟩ := hq t ht
    refine h3 ?_
    rw [map_zero, hK, h1.fderiv_prodMk h2, ContinuousLinearMap.prod_apply, hv, hv']
    rfl

/-- Let `γ u`, `u > 0`, be closed curves of the surface `G = 0` which run close to the spine `Γ`
for small `u`.  If the maps `f t` are injective on `Γ` and immersive on the surface along `Γ`,
then for all small `u` the knots `f 0 ∘ γ u` and `f 1 ∘ γ u` exist and are isotopic. -/
theorem exists_isotopic_near_spine {f : ℝ → E → EuclideanSpace ℝ (Fin 3)} {G : E → W}
    {Γ O : Set E} (hΓ : IsCompact Γ) (hO : IsOpen O) (hΓO : Γ ⊆ O)
    (hGs : ContDiffOn ℝ ∞ G O) (hfs : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ O))
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (f t) Γ)
    (himm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ Γ, ∀ v,
      fderiv ℝ (f t) q v = 0 → fderiv ℝ G q v = 0 → v = 0)
    {γ : ℝ → ℝ → E} (hγs : ∀ u > 0, ContDiff ℝ ∞ (γ u))
    (hγG : ∀ u > 0, ∀ θ, G (γ u θ) = 0)
    (hγper : ∀ u > 0, Periodic (γ u) (2 * Real.pi))
    (hγinj : ∀ u > 0, ∀ s θ, γ u s = γ u θ → ∃ k : ℤ, s - θ = k * (2 * Real.pi))
    (hγd : ∀ u > 0, ∀ θ, deriv (γ u) θ ≠ 0)
    (hγlim : ∀ U ∈ 𝓝ˢ Γ, ∃ u₀ > 0, ∀ u ∈ Ioc 0 u₀, ∀ θ, γ u θ ∈ U) :
    ∃ u₀ > 0, ∀ u ∈ Ioc 0 u₀,
      ∃ K₀ K₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
        (∀ θ, K₀ 0 θ = f 0 (γ u θ)) ∧ (∀ θ, K₁ 0 θ = f 1 (γ u θ)) ∧ K₀.IsotopicB K₁ := by
  have hfat : ∀ t : ℝ, ∀ q ∈ O, ContDiffAt ℝ ∞ (uncurry f) (t, q) := fun t q hq =>
    hfs.contDiffAt ((isOpen_univ.prod hO).mem_nhds ⟨trivial, hq⟩)
  obtain ⟨U, hU, hUf⟩ := exists_nhdsSet_injOn_levelSet hΓ
    (fun q hq => (hGs.contDiffAt (hO.mem_nhds (hΓO hq))).of_le (by simp))
    (fun t _ q hq => (hfat t q (hΓO hq)).of_le (by simp)) hinj himm
  obtain ⟨u₀, hu₀, hlim⟩ := hγlim (U ∩ O) (inter_mem hU (hO.mem_nhdsSet.2 hΓO))
  refine ⟨u₀, hu₀, fun u hu => ?_⟩
  have hu1 : 0 < u := hu.1
  have hmem : ∀ s, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hfd : ∀ t, ∀ q ∈ O, DifferentiableAt ℝ (f t) q := fun t q hq =>
    ((hfat t q hq).comp q (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hγdiff : ∀ θ, DifferentiableAt ℝ (γ u) θ := fun θ =>
    ((hγs u hu1).differentiable (by simp)) θ
  have hjoint : ContDiff ℝ ∞ fun p : ℝ × ℝ => f (Real.smoothTransition p.1) (γ u p.2) := by
    refine contDiff_iff_contDiffAt.2 fun p => ?_
    exact (hfat _ _ (hlim u hu p.2).2).comp p
      (((Real.smoothTransition.contDiff).comp contDiff_fst).prodMk
        ((hγs u hu1).comp contDiff_snd)).contDiffAt
  let F : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 := fun s =>
    { toFun := fun _ θ => f (Real.smoothTransition s) (γ u θ)
      contMDiff' := fun _ => contMDiff_iff_contDiff.2
        (hjoint.comp (contDiff_const.prodMk contDiff_id))
      periodic' := fun _ θ => by simp only [hγper u hu1 θ]
      mfderiv_ne_zero' := fun _ θ h => by
        set t := Real.smoothTransition s
        have h1 : fderiv ℝ (f t) (γ u θ) (deriv (γ u) θ) = 0 := by
          rw [← fderiv_comp_deriv θ (hfd t _ (hlim u hu θ).2) (hγdiff θ)]
          have h' : fderiv ℝ (f t ∘ γ u) θ = 0 := by
            rw [← mfderiv_eq_fderiv]
            exact h
          rw [← fderiv_apply_one_eq_deriv, h']
          rfl
        have h2 : fderiv ℝ G (γ u θ) (deriv (γ u) θ) = 0 := by
          rw [← fderiv_comp_deriv θ
            ((hGs.contDiffAt (hO.mem_nhds (hlim u hu θ).2)).differentiableAt (by simp)) (hγdiff θ),
            show G ∘ γ u = fun _ => (0 : W) from funext (hγG u hu1), deriv_const]
        exact hγd u hu1 θ ((hUf t (hmem s)).2 _ (hlim u hu θ).1 _ h1 h2)
      injective' := fun i j a b h => ⟨Subsingleton.elim i j, hγinj u hu1 a b
        ((hUf _ (hmem s)).1 _ (hlim u hu a).1 _ (hlim u hu b).1 (hγG u hu1 a) (hγG u hu1 b) h)⟩ }
  refine ⟨F 0, F 1, fun θ => ?_, fun θ => ?_,
    Link.isotopic_of_isSmoothFamily (F := F) (fun _ => ?_) 0 1⟩
  · show f _ _ = _
    rw [Real.smoothTransition.zero]
  · show f _ _ = _
    rw [Real.smoothTransition.one]
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]
    exact hjoint

end Knot
