/-
Isomorphisms of polar maps are isomorphisms of functions with polar parts.
-/
import Canon.Lemmas.GromovWitten.BranchMap.PolarBundle
import Canon.Lemmas.GromovWitten.VirtualClass.GluedMap
import Canon.Lemmas.GromovWitten.VirtualClass.PolarJoin
import Canon.Lemmas.RiemannSurface.SphereGenus
import Canon.Lemmas.StableMappingClass.Moduli.Contraction.Stable
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Presentation
import Canon.Lemmas.StatementNotions.OpenModuli.Automorphisms.HalfPlaneCovering

/-!
# Isomorphisms of polar maps

A polar map that comes from a function on a stable curve determines the curve, the function and its
polar parts up to isomorphism.  The curve consists of the components with at least three special
points, counted with twice the genus, and the other components are the spheres joined to it.

## Main results

* `GromovWitten.IsPolarJoin.exists_isIso`: the polar map is determined by the function.
* `GromovWitten.IsPolarJoin.exists_isNodalIso_eq`: the function is determined by the polar map.
* `GromovWitten.IsPolarJoin.exists_iso_iff`: isomorphisms correspond.
-/

open Function Set Filter Topology OnePoint StableMappingClass.Moduli StableMappingClass.Recon
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface
  sigmaChartedSpace riemannSurface_sigma

noncomputable section

namespace GromovWitten

section OpenEmbedding

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]

/-- The derivative of a holomorphic open embedding is injective. -/
theorem injective_curveDeriv {f : X → Y} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (he : IsOpenEmbedding f) (x : X) : Injective (curveDeriv f x) := by
  have : Nonempty X := ⟨x⟩
  have hx : f x ∈ range f := mem_range_self x
  have hd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (invFun f) (f x) :=
    (mdifferentiableOn_invFun hf he (f x) hx).mdifferentiableAt (he.isOpen_range.mem_nhds hx)
  refine LeftInverse.injective (g := curveDeriv (invFun f) (f x)) fun v => ?_
  rw [← curveDeriv_comp_at hd (hf x), (leftInverse_invFun he.injective).comp_eq_id, curveDeriv_id]
  rfl

end OpenEmbedding

/-- The coordinate `1 / z` of the sphere, inverted. -/
theorem mdifferentiable_sphereInv_coe :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun w : ℂ => sphereInv (w : OnePoint ℂ) :=
  mdifferentiable_sphereInv.comp CFT.mdifferentiable_coe_onePoint

/-- Two embeddings of the sphere with the same image that agree at `∞`, as do their derivatives
there, differ by a translation. -/
theorem exists_apply_add_eq {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    {j j' : OnePoint ℂ → X} (hj : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) j) (he : IsOpenEmbedding j)
    (hj' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) j') (he' : IsOpenEmbedding j') (hr : range j ⊆ range j')
    (hi : j ∞ = j' ∞) (ht : curveDeriv (fun w : ℂ => j (sphereInv (w : OnePoint ℂ))) (0 : ℂ) 1 =
      curveDeriv (fun w : ℂ => j' (sphereInv (w : OnePoint ℂ))) (0 : ℂ) 1) :
    ∃ v : ℂ, ∀ z : ℂ, j z = j' ((z + v : ℂ) : OnePoint ℂ) := by
  have hex (w : ℂ) : ∃ v : ℂ, j' v = j w := by
    obtain ⟨v, hv⟩ := hr (mem_range_self (w : OnePoint ℂ))
    induction v using OnePoint.rec with
    | infty => exact absurd (he.injective (hi.trans hv)) (infty_ne_coe w)
    | coe v => exact ⟨v, hv⟩
  choose F hF using hex
  have hinj : Injective F := fun v w e => OnePoint.coe_injective
    (he.injective (by rw [← hF, ← hF, e]))
  have hd : Differentiable ℂ F := fun w => by
    have hw : j w ∈ range j' := hF w ▸ mem_range_self _
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (invFun j') (j w) :=
      (mdifferentiableOn_invFun hj' he' _ hw).mdifferentiableAt (he'.isOpen_range.mem_nhds hw)
    have h2 (w : ℂ) : invFun j' (j w) = F w := by rw [← hF, leftInverse_invFun he'.injective]
    have h3 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) chartZero (invFun j' (j w)) :=
      mdifferentiableAt_atlas chartZero_mem_atlas (by rw [chartZero_source, h2]; exact ⟨_, rfl⟩)
    have h4 := h3.comp w (h1.comp w ((hj _).comp w (CFT.mdifferentiable_coe_onePoint w)))
    refine (h4.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)).differentiableAt
    simp only [comp_apply, h2, chartZero_coe]
  obtain ⟨a, ha⟩ := StatementNotions.OpenModuli.exists_affine_of_injective hd hinj
  have ha0 : a ≠ 0 := fun e => one_ne_zero (hinj ((ha 1).trans (by rw [e, zero_mul, zero_add])))
  have h0 : a + F 0 * 0 ≠ 0 := by rwa [mul_zero, add_zero]
  -- the derivatives at `∞`
  have hw : (fun w : ℂ => j (sphereInv (w : OnePoint ℂ))) =ᶠ[𝓝 0]
      (fun w : ℂ => j' (sphereInv (w : OnePoint ℂ))) ∘ fun w => w / (a + F 0 * w) := by
    have hc : Continuous fun w => a + F 0 * w := by fun_prop
    filter_upwards [hc.continuousAt.eventually_ne h0] with w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · simp only [comp_apply, zero_div, sphereInv_zero, hi]
    · rw [comp_apply, sphereInv_coe_of_ne hw0, sphereInv_coe_of_ne (div_ne_zero hw0 hw), inv_div,
        ← hF, ha, add_div, mul_div_cancel_right₀ _ hw0, div_eq_mul_inv]
  have hq : HasDerivAt (fun w => w / (a + F 0 * w)) a⁻¹ 0 := by
    refine ((hasDerivAt_id (0 : ℂ)).div
      (((hasDerivAt_id (0 : ℂ)).const_mul (F 0)).const_add a) h0).congr_deriv ?_
    simp [sq]
  have hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun w : ℂ => j' (sphereInv (w : OnePoint ℂ)) :=
    hj'.comp mdifferentiable_sphereInv_coe
  have h1 : curveDeriv (fun w : ℂ => j (sphereInv (w : OnePoint ℂ))) (0 : ℂ) 1 =
      curveDeriv (fun w : ℂ => j' (sphereInv (w : OnePoint ℂ))) (0 : ℂ) a⁻¹ := by
    have h2 : curveDeriv (fun w => w / (a + F 0 * w)) 0 1 = a⁻¹ := by
      rw [curveDeriv, mfderiv_eq_fderiv]
      exact (fderiv_eq_smul_deriv 1).trans (by rw [hq.deriv, one_smul])
    rw [curveDeriv, hw.mfderiv_eq]
    refine (curveDeriv_comp_at (hg _) hq.differentiableAt.mdifferentiableAt 1).trans ?_
    rw [h2, zero_div]
  have ha1 : a⁻¹ = 1 := injective_curveDeriv hg (he'.comp
    (sphereInvHomeomorph.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe)) 0 (h1.symm.trans ht)
  exact ⟨F 0, fun z => by rw [← hF, ha, inv_eq_one.1 ha1, one_mul]⟩

/-- Two polynomials in `u / z` with the same constant term are equal, if their difference is bounded
near a simple zero of `z`. -/
theorem eq_of_polarPart_sub {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    {Q Q' : Polynomial ℂ} (h0 : Q.eval 0 = Q'.eval 0) {u : ℂ} (hu : u ≠ 0) {z : X → ℂ} {p : X}
    (hz : RiemannSurface.order z p = 1) {b : X → ℂ} (hb : ContinuousAt b p)
    (h : ∀ᶠ y in 𝓝[≠] p, polarPart Q u z y - polarPart Q' u z y = b y) : Q = Q' := by
  by_contra hne
  have hR : 0 < (Q - Q').degree := by
    by_contra hd
    rw [not_lt] at hd
    have h1 := Polynomial.eq_C_of_degree_le_zero hd
    refine hne (sub_eq_zero.1 (h1.trans ?_))
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_sub, h0, sub_self, Polynomial.C_0]
  set φ := chartAt ℂ p
  have hp : p ∈ φ.source := mem_chart_source ℂ p
  have hζ1 : meromorphicOrderAt (z ∘ φ.symm) (φ p) = 1 := hz
  have hmer : MeromorphicAt (z ∘ φ.symm) (φ p) :=
    meromorphicAt_of_meromorphicOrderAt_ne_zero (by simp [hζ1])
  have h1 : Tendsto (z ∘ φ.symm) (𝓝[≠] φ p) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
    ⟨(tendsto_zero_iff_meromorphicOrderAt_pos hmer).2 (by simp [hζ1]),
      (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hmer).1 (by simp [hζ1])⟩
  have h2 : Tendsto (fun w => ‖u / z (φ.symm w)‖) (𝓝[≠] φ p) atTop := by
    simp only [div_eq_mul_inv, norm_mul]
    exact (tendsto_norm_inv_nhdsNE_zero_atTop.comp h1).const_mul_atTop (norm_pos_iff.2 hu)
  have hto : Tendsto φ.symm (𝓝 (φ p)) (𝓝 p) := by
    have := (φ.continuousAt_symm (φ.map_source hp)).tendsto
    rwa [φ.left_inv hp] at this
  have hto' : Tendsto φ.symm (𝓝[≠] φ p) (𝓝[≠] p) := tendsto_nhdsWithin_iff.2
    ⟨hto.mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (φ.open_target.mem_nhds
        (φ.map_source hp))] with w hw hwt hwp
      exact hw (by rw [mem_singleton_iff, ← φ.right_inv hwt]; exact congrArg φ hwp)⟩
  refine not_tendsto_nhds_of_tendsto_atTop (Polynomial.tendsto_norm_atTop _ hR h2) ‖b p‖
    (((hb.norm.tendsto.comp hto).mono_left nhdsWithin_le_nhds).congr' ?_)
  filter_upwards [hto'.eventually h] with w hw
  simp only [comp_apply, ← hw, polarPart, Polynomial.eval_sub]

namespace IsPolarJoin

variable {g n : ℕ} {μ : Fin n → ℕ} {C C' : StableNodalCurve g n}
  {x x' : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)} {f : C.carrier → ℂ} {f' : C'.carrier → ℂ}
  {P P' : PolarMap μ} {t t' : Fin n → ℂ} {i : C.carrier → P.curve.carrier}
  {j : Fin n → OnePoint ℂ → P.curve.carrier}

/-- The domain is the disjoint union of the curve and the spheres. -/
theorem exists_biholomorph (h : IsPolarJoin C x f P t i j) :
    ∃ E : RiemannSurface.Biholomorph (C.carrier ⊕ Σ _ : {k // (x k).1 = 0}, OnePoint ℂ)
        P.curve.carrier,
      (∀ y, E.toEquiv (.inl y) = i y) ∧ ∀ k w, E.toEquiv (.inr ⟨k, w⟩) = j k w := by
  have hb : Bijective (Sum.elim i fun p : Σ _ : {k // (x k).1 = 0}, OnePoint ℂ => j p.1 p.2) := by
    convert h.bijective.comp (Equiv.sumCongr (Equiv.refl _)
      (Equiv.sigmaEquivProd {k // (x k).1 = 0} (OnePoint ℂ))).bijective using 1
    ext (p | p) <;> rfl
  obtain ⟨E, hE⟩ := exists_biholomorph_of_bijective (mdifferentiable_sumElim h.curve.1
    (mdifferentiable_of_comp_sigmaMk fun k : {k // (x k).1 = 0} => (h.sphere k k.2).1))
    (.of_continuous_injective_isOpenMap
      (continuous_sumElim.2 ⟨h.curve.2.continuous,
        continuous_sigma fun k => (h.sphere k k.2).2.continuous⟩) hb.1
      (isOpenMap_sumElim.2 ⟨h.curve.2.isOpenMap,
        isOpenMap_sigma.2 fun k => (h.sphere k k.2).2.isOpenMap⟩)) hb
  exact ⟨E, fun y => congrFun hE _, fun k w => congrFun hE _⟩

/-- **The polar map is determined** by the function and its polar parts. -/
theorem exists_isIso (h : IsPolarJoin C x f P t i j) {i' : C.carrier → P'.curve.carrier}
    {j' : Fin n → OnePoint ℂ → P'.curve.carrier} (h' : IsPolarJoin C x f P' t' i' j') :
    ∃ e : RiemannSurface.Biholomorph P.curve.carrier P'.curve.carrier, P.IsIso P' e ∧
      (∀ k, curveDeriv e.toEquiv (P.curve.mark k) (t k) = t' k) ∧ ∀ y, e.toEquiv (i y) = i' y := by
  obtain ⟨E, hE, hE'⟩ := h.exists_biholomorph
  obtain ⟨F, hF, hF'⟩ := h'.exists_biholomorph
  set H := biholTrans (biholSymm E) F with hH
  have h₁ (y) : H.toEquiv (i y) = i' y := by
    rw [← hE, ← hF]
    exact congrArg F.toEquiv (E.toEquiv.symm_apply_apply _)
  have h₂ (k) (hk : (x k).1 = 0) (w) : H.toEquiv (j k w) = j' k w := by
    rw [← hE' ⟨k, hk⟩, ← hF' ⟨k, hk⟩]
    exact congrArg F.toEquiv (E.toEquiv.symm_apply_apply _)
  have hm (k) : H.toEquiv (P.curve.mark k) = P'.curve.mark k := by
    by_cases hk : (x k).1 = 0
    · rw [h.mark_sphere k hk, h'.mark_sphere k hk, h₂ k hk]
    · rw [h.mark_curve k hk, h'.mark_curve k hk, h₁]
  have hinj : Injective (Sym2.map H.toEquiv) := Sym2.map.injective H.toEquiv.injective
  have hi' : i' = H.toEquiv ∘ i := funext fun y => (h₁ y).symm
  have key (w) : Sym2.map H.toEquiv w ∈ P'.curve.nodePairs ↔ w ∈ P.curve.nodePairs := by
    rw [h.mem_nodePairs, h'.mem_nodePairs, hi', Sym2.map_comp, image_comp, hinj.mem_set_image]
    refine or_congr_right (exists_congr fun k => and_congr_right fun hk => ?_)
    rw [comp_apply, ← h₂ k hk, ← Sym2.map_mk, hinj.eq_iff]
  refine ⟨H, ⟨?_, hm, fun y => ?_⟩, fun k => ?_, h₁⟩
  · refine Subset.antisymm (image_subset_iff.2 fun w hw => (key w).2 hw) fun z hz => ?_
    obtain ⟨w, rfl⟩ : ∃ w, Sym2.map H.toEquiv w = z := ⟨Sym2.map H.toEquiv.symm z, by
      rw [Sym2.map_map, Equiv.self_comp_symm, Sym2.map_id, id]⟩
    exact ⟨w, (key w).1 hz, rfl⟩
  · by_cases hy : y ∈ range P.curve.mark
    · rw [(P.toFun_eq_infty_iff y).2 hy, P'.toFun_eq_infty_iff]
      obtain ⟨k, rfl⟩ := hy
      exact ⟨k, (hm k).symm⟩
    obtain ⟨y | ⟨k, w⟩, rfl⟩ := E.toEquiv.surjective y
    · rw [hE] at hy ⊢
      have hy' (k) (hk : (x k).1 ≠ 0) : C.mark k ≠ y := fun e =>
        hy ⟨k, (h.mark_curve k hk).trans (congrArg i e)⟩
      rw [h₁, h.apply_curve y hy', h'.apply_curve y hy']
    · rw [hE'] at hy ⊢
      rw [h₂ k k.2]
      induction w using OnePoint.rec with
      | infty => exact absurd ⟨k, h.mark_sphere k k.2⟩ hy
      | coe w => rw [h.apply_sphere k k.2, h'.apply_sphere k k.2]
  · by_cases hk : (x k).1 = 0
    · rw [h.vector_sphere k hk, h'.vector_sphere k hk, h.mark_sphere k hk,
        show j' k = H.toEquiv ∘ j k from funext fun w => (h₂ k hk w).symm]
      refine ((curveDeriv_comp_at (x := (0 : ℂ)) (H.mdifferentiable_toFun _)
        (((h.sphere k hk).1 _).comp _ (mdifferentiable_sphereInv_coe 0)) 1).trans ?_).symm
      rw [comp_apply, sphereInv_zero]
      rfl
    · rw [h.vector_curve k hk, h'.vector_curve k hk, h.mark_curve k hk, hi']
      exact (curveDeriv_comp_at (H.mdifferentiable_toFun _) (h.curve.1 _) _).symm

/-- The function and its polar parts can be replaced by isomorphic ones. -/
theorem comp {i' : C'.carrier → P.curve.carrier} (h : IsPolarJoin C' x' f' P t i' j)
    {φ : RiemannSurface.Biholomorph C.carrier C'.carrier} (hφ : IsNodalIso C C' φ)
    (h₁ : ∀ k, (x' k).1 = markDeriv k φ (x k).1) (h₂ : ∀ k, (x' k).2 = (x k).2)
    (hf : ∀ y, (∀ k, (x k).1 ≠ 0 → C.mark k ≠ y) → f' (φ.toEquiv y) = f y) :
    IsPolarJoin C x f P t (i' ∘ φ.toEquiv) j := by
  have h0 (k) : (x k).1 = 0 ↔ (x' k).1 = 0 := by rw [h₁, (markDeriv k φ).map_eq_zero_iff]
  have hm (k) : (i' ∘ φ.toEquiv) (C.mark k) = i' (C'.mark k) := congrArg i' (hφ.2 k).symm
  refine ⟨⟨h.curve.1.comp φ.mdifferentiable_toFun,
    h.curve.2.comp (biholHomeomorph φ).isOpenEmbedding⟩, fun k hk => h.sphere k ((h0 k).1 hk), ?_,
    fun y hy => ?_, fun k hk w => ?_, fun z => ?_, fun k hk => ?_,
    fun k hk => h.mark_sphere k ((h0 k).1 hk), fun k hk => ?_,
    fun k hk => h.vector_sphere k ((h0 k).1 hk)⟩
  · convert h.bijective.comp (Equiv.sumCongr φ.toEquiv
      ((Equiv.subtypeEquivRight h0).prodCongr (Equiv.refl (OnePoint ℂ)))).bijective using 1
    ext (p | p) <;> rfl
  · rw [comp_apply, h.apply_curve _ fun k hk e => hy k (mt (h0 k).1 hk)
      (φ.toEquiv.injective ((hφ.2 k).symm.trans e)), hf y hy]
  · rw [h.apply_sphere k ((h0 k).1 hk), h₂, hφ.2, hf]
    exact fun l hl e => hl (C.injective_mark e ▸ hk)
  · rw [h.mem_nodePairs, Sym2.map_comp, image_comp, hφ.1]
    exact or_congr_right (exists_congr fun k => and_congr (h0 k).symm (by rw [hm]))
  · rw [hm, h.mark_curve k (mt (h0 k).2 hk)]
  · rw [h.vector_curve k (mt (h0 k).2 hk), h₁, hφ.2]
    exact (curveDeriv_comp_at (h.curve.1 _) (φ.mdifferentiable_toFun _) _).symm

/-- The polar map can be replaced by an isomorphic one. -/
theorem map (h : IsPolarJoin C x f P t i j)
    {e : RiemannSurface.Biholomorph P.curve.carrier P'.curve.carrier} (he : P.IsIso P' e)
    (ht : ∀ k, curveDeriv e.toEquiv (P.curve.mark k) (t k) = t' k) :
    IsPolarJoin C x f P' t' (e.toEquiv ∘ i) fun k => e.toEquiv ∘ j k := by
  have hemb := (biholHomeomorph e).isOpenEmbedding
  refine ⟨⟨e.mdifferentiable_toFun.comp h.curve.1, hemb.comp h.curve.2⟩,
    fun k hk => ⟨e.mdifferentiable_toFun.comp (h.sphere k hk).1, hemb.comp (h.sphere k hk).2⟩, ?_,
    fun y hy => (he.2.2 _).trans (h.apply_curve y hy),
    fun k hk w => (he.2.2 _).trans (h.apply_sphere k hk w), fun z => ?_, fun k hk => ?_,
    fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · convert e.toEquiv.bijective.comp h.bijective using 1
    ext (p | p) <;> rfl
  · rw [← he.1]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rcases (h.mem_nodePairs w).1 hw with ⟨z, hz, rfl⟩ | ⟨k, hk, rfl⟩
      exacts [.inl ⟨z, hz, (Sym2.map_map z).symm⟩, .inr ⟨k, hk, rfl⟩]
    · rintro (⟨w, hw, rfl⟩ | ⟨k, hk, rfl⟩)
      exacts [⟨_, (h.mem_nodePairs _).2 (.inl ⟨w, hw, rfl⟩), Sym2.map_map _⟩,
        ⟨_, (h.mem_nodePairs _).2 (.inr ⟨k, hk, rfl⟩), rfl⟩]
  · rw [← he.2.1, h.mark_curve k hk, comp_apply]
  · rw [← he.2.1, h.mark_sphere k hk, comp_apply]
  · rw [← ht, h.mark_curve k hk, h.vector_curve k hk]
    exact (curveDeriv_comp_at (e.mdifferentiable_toFun _) (h.curve.1 _) _).symm
  · rw [← ht, h.mark_sphere k hk, h.vector_sphere k hk]
    refine ((curveDeriv_comp_at (x := (0 : ℂ)) (e.mdifferentiable_toFun _)
      (((h.sphere k hk).1 _).comp _ (mdifferentiable_sphereInv_coe 0)) 1).trans ?_).symm
    rw [comp_apply, sphereInv_zero]
    rfl

variable {i' : C'.carrier → P.curve.carrier} {j' : Fin n → OnePoint ℂ → P.curve.carrier}

/-- A point of a sphere is not one of the curve. -/
theorem sphere_ne_curve (h : IsPolarJoin C x f P t i j) {k : Fin n} (hk : (x k).1 = 0)
    (w : OnePoint ℂ) (y : C.carrier) : j k w ≠ i y := fun e =>
  Sum.inr_ne_inl (h.bijective.1 (a₁ := .inr (⟨k, hk⟩, w)) (a₂ := .inl y) e)

/-- The spheres are disjoint. -/
theorem eq_of_sphere_eq (h : IsPolarJoin C x f P t i j) {k l : Fin n} (hk : (x k).1 = 0)
    (hl : (x l).1 = 0) {w w' : OnePoint ℂ} (e : j k w = j l w') : k = l :=
  congrArg (fun p : {k // (x k).1 = 0} × OnePoint ℂ => p.1.1) (Sum.inr_injective
    (h.bijective.1 (a₁ := .inr (⟨k, hk⟩, w)) (a₂ := .inr (⟨l, hl⟩, w')) e))

/-- A sphere is a component. -/
theorem connectedComponent_sphere (h : IsPolarJoin C x f P t i j) {k : Fin n} (hk : (x k).1 = 0)
    (w : OnePoint ℂ) : connectedComponent (j k w) = range (j k) := by
  have hj := (h.sphere k hk).2
  rw [← image_connectedComponent_eq hj (isCompact_range hj.continuous).isClosed,
    PreconnectedSpace.connectedComponent_eq_univ, image_univ]

/-- The special points of a sphere are `0` and `∞`. -/
theorem specialSet_inter_range_subset (h : IsPolarJoin C x f P t i j) {k : Fin n}
    (hk : (x k).1 = 0) :
    P.curve.specialSet ∩ range (j k) ⊆ {j k ((0 : ℂ) : OnePoint ℂ), j k ∞} := by
  rintro _ ⟨hs, w, rfl⟩
  rcases hs with hb | ⟨l, hl⟩
  · obtain ⟨z, hz, hw⟩ := P.curve.mem_branchSet_iff_exists_pair.1 hb
    rcases (h.mem_nodePairs z).1 hz with ⟨z, -, rfl⟩ | ⟨l, hl, rfl⟩
    · obtain ⟨y, -, hy⟩ := Sym2.mem_map.1 hw
      exact absurd hy.symm (h.sphere_ne_curve hk _ _)
    · rcases Sym2.mem_iff.1 hw with hw | hw
      · exact absurd hw (h.sphere_ne_curve hk _ _)
      · obtain rfl := h.eq_of_sphere_eq hk hl hw
        exact .inl hw
  · by_cases hxl : (x l).1 = 0
    · rw [h.mark_sphere l hxl] at hl
      obtain rfl := h.eq_of_sphere_eq hxl hk hl
      exact .inr hl.symm
    · rw [h.mark_curve l hxl] at hl
      exact absurd hl.symm (h.sphere_ne_curve hk _ _)

/-- The special points of the curve are special points of the domain. -/
theorem apply_mem_specialSet (h : IsPolarJoin C x f P t i j) {y : C.carrier}
    (hy : y ∈ range C.mark ∪ C.branchSet) : i y ∈ P.curve.specialSet := by
  rcases hy with ⟨k, rfl⟩ | hy
  · by_cases hk : (x k).1 = 0
    · exact .inl (P.curve.mem_branchSet_iff_exists_pair.2
        ⟨_, (h.mem_nodePairs _).2 (.inr ⟨k, hk, rfl⟩), Sym2.mem_mk_left _ _⟩)
    · exact .inr ⟨k, h.mark_curve k hk⟩
  · obtain ⟨z, hz, hy⟩ := mem_branchSet_iff.1 hy
    exact .inl (P.curve.mem_branchSet_iff_exists_pair.2
      ⟨_, (h.mem_nodePairs _).2 (.inl ⟨z, hz, rfl⟩), Sym2.mem_map.2 ⟨y, hy, rfl⟩⟩)

/-- **The curve is determined as a set**: it consists of the components that are stable. -/
theorem range_subset (h : IsPolarJoin C x f P t i j) (h' : IsPolarJoin C' x' f' P t' i' j') :
    range i ⊆ range i' := by
  rintro _ ⟨y, rfl⟩
  by_contra hy
  have := C.compactSpace
  obtain ⟨y' | ⟨⟨k, hk⟩, w⟩, hw⟩ := h'.bijective.2 (i y)
  · exact hy ⟨y', hw⟩
  have hc : i '' connectedComponent y = range (j' k) := by
    rw [image_connectedComponent_eq h.curve.2 (isCompact_range h.curve.2.continuous).isClosed,
      ← hw, ← h'.connectedComponent_sphere hk w]
    rfl
  have hg : Surface.genus (connectedComponent y) = 0 := genus_eq_zero_of_homeomorph
    ((h.curve.2.isEmbedding.homeomorphImage _).trans ((Homeomorph.setCongr hc).trans
      (h'.sphere k hk).2.isEmbedding.toHomeomorph.symm))
  have h3 := three_le_genus_add_ncard C y
  have h2 : ((range C.mark ∪ C.branchSet) ∩ connectedComponent y).ncard ≤ 2 := by
    rw [← ncard_image_of_injective _ h.curve.2.injective]
    refine (ncard_le_ncard (subset_trans ?_ (h'.specialSet_inter_range_subset hk))
      (toFinite _)).trans ((ncard_insert_le _ _).trans (by rw [ncard_singleton]))
    rintro _ ⟨y', ⟨hs, hy'⟩, rfl⟩
    exact ⟨h.apply_mem_specialSet hs, hc.le (mem_image_of_mem i hy')⟩
  omega

/-- The pole at a mark lies on the curve where the number is not zero. -/
theorem mark_mem_range_iff (h : IsPolarJoin C x f P t i j) {k : Fin n} :
    P.curve.mark k ∈ range i ↔ (x k).1 ≠ 0 := by
  refine ⟨?_, fun hk => ⟨_, (h.mark_curve k hk).symm⟩⟩
  rintro ⟨y, hy⟩ hk
  exact h.sphere_ne_curve hk ∞ y ((h.mark_sphere k hk).symm.trans hy.symm)

/-- The nodes on the curve. -/
theorem map_mem_nodePairs_iff (h : IsPolarJoin C x f P t i j) {z : Sym2 C.carrier} :
    Sym2.map i z ∈ P.curve.nodePairs ↔ z ∈ C.nodePairs := by
  rw [h.mem_nodePairs, (Sym2.map.injective h.curve.2.injective).mem_set_image]
  refine or_iff_left ?_
  rintro ⟨k, hk, hz⟩
  obtain ⟨y, -, hy⟩ := Sym2.mem_map.1
    (hz ▸ Sym2.mem_mk_right _ _ : j k ((0 : ℂ) : OnePoint ℂ) ∈ Sym2.map i z)
  exact h.sphere_ne_curve hk _ _ hy.symm

/-- A sphere is determined by its image, the points `0` and `∞`, and the root vector. -/
theorem sphere_eq (h : IsPolarJoin C x f P t i j) (h' : IsPolarJoin C' x' f' P t i' j') {k : Fin n}
    (hk : (x k).1 = 0) (hk' : (x' k).1 = 0) (hr : range (j k) = range (j' k))
    (h0 : j k ((0 : ℂ) : OnePoint ℂ) = j' k ((0 : ℂ) : OnePoint ℂ)) : j k = j' k := by
  have hi : j k ∞ = j' k ∞ := (h.mark_sphere k hk).symm.trans (h'.mark_sphere k hk')
  obtain ⟨v, hv⟩ := exists_apply_add_eq (h.sphere k hk).1 (h.sphere k hk).2 (h'.sphere k hk').1
    (h'.sphere k hk').2 hr.le hi ((h.vector_sphere k hk).symm.trans (h'.vector_sphere k hk'))
  have hv0 : 0 + v = 0 := OnePoint.coe_injective
    ((h'.sphere k hk').2.injective ((hv 0).symm.trans h0))
  funext w
  induction w using OnePoint.rec with
  | infty => exact hi
  | coe w => rw [hv, ← zero_add v, hv0, add_zero]

/-- **The curve and the spheres are determined** by the polar map and its root vectors. -/
theorem exists_isNodalIso (h : IsPolarJoin C x f P t i j) (h' : IsPolarJoin C' x' f' P t i' j') :
    ∃ φ : RiemannSurface.Biholomorph C.carrier C'.carrier, IsNodalIso C C' φ ∧
      i = i' ∘ φ.toEquiv ∧ (∀ k, (x k).1 = 0 ↔ (x' k).1 = 0) ∧ ∀ k, (x k).1 = 0 → j k = j' k := by
  have hr := (h.range_subset h').antisymm (h'.range_subset h)
  have h0 (k) : (x k).1 = 0 ↔ (x' k).1 = 0 := by
    rw [← not_iff_not]
    exact h.mark_mem_range_iff.symm.trans (hr ▸ h'.mark_mem_range_iff)
  have hjr (k) (hk : (x k).1 = 0) : range (j k) = range (j' k) := by
    rw [← h.connectedComponent_sphere hk ∞, ← h'.connectedComponent_sphere ((h0 k).1 hk) ∞,
      ← h.mark_sphere k hk, h'.mark_sphere k ((h0 k).1 hk)]
  have hnode (k) (hk : (x k).1 = 0) : i (C.mark k) = i' (C'.mark k) ∧
      j k ((0 : ℂ) : OnePoint ℂ) = j' k ((0 : ℂ) : OnePoint ℂ) := by
    rcases (h'.mem_nodePairs _).1 ((h.mem_nodePairs _).2 (.inr ⟨k, hk, rfl⟩)) with
      ⟨z, -, hz⟩ | ⟨l, hl, hz⟩
    · obtain ⟨y, -, hy⟩ := Sym2.mem_map.1
        (hz ▸ Sym2.mem_mk_right _ _ : j k ((0 : ℂ) : OnePoint ℂ) ∈ Sym2.map i' z)
      obtain ⟨y', hy'⟩ := hr.ge (mem_range_self y)
      exact absurd (hy.symm.trans hy'.symm) (h.sphere_ne_curve hk _ _)
    · rcases Sym2.eq_iff.1 hz with ⟨h1, h2⟩ | ⟨h1, -⟩
      · obtain ⟨w, hw⟩ := (hjr k hk).le (mem_range_self ((0 : ℂ) : OnePoint ℂ))
        obtain rfl := h'.eq_of_sphere_eq ((h0 k).1 hk) hl (hw.trans h2)
        exact ⟨h1, h2⟩
      · obtain ⟨y', hy'⟩ := hr.le (mem_range_self (C.mark k))
        exact absurd (h1.symm.trans hy'.symm) (h'.sphere_ne_curve hl _ _)
  -- the isomorphism
  have := nonempty_carrier C'
  have hinv (y) : i' (invFun i' (i y)) = i y := invFun_eq (hr.le (mem_range_self y))
  have hcomp : i' ∘ invFun i' ∘ i = i := funext hinv
  obtain ⟨φ, hφ⟩ := exists_biholomorph_of_bijective (f := invFun i' ∘ i)
    (fun y => ((mdifferentiableOn_invFun h'.curve.1 h'.curve.2 _
      (hr.le (mem_range_self y))).mdifferentiableAt (h'.curve.2.isOpen_range.mem_nhds
        (hr.le (mem_range_self y)))).comp y (h.curve.1 y))
    (.of_comp _ h'.curve.2 (by rw [hcomp]; exact h.curve.2))
    ⟨fun y y' e => h.curve.2.injective (by rw [← hinv, ← hinv y']; exact congrArg i' e),
      fun y' => by
        obtain ⟨y, hy⟩ := hr.ge (mem_range_self y')
        exact ⟨y, h'.curve.2.injective ((hinv y).trans hy)⟩⟩
  have hi : i = i' ∘ φ.toEquiv := by rw [hφ, hcomp]
  refine ⟨φ, ⟨?_, fun k => h'.curve.2.injective ?_⟩, hi, h0,
    fun k hk => h.sphere_eq h' hk ((h0 k).1 hk) (hjr k hk) (hnode k hk).2⟩
  · have key (z) : Sym2.map φ.toEquiv z ∈ C'.nodePairs ↔ z ∈ C.nodePairs := by
      rw [← h'.map_mem_nodePairs_iff, ← h.map_mem_nodePairs_iff, Sym2.map_map, ← hi]
    refine Subset.antisymm (image_subset_iff.2 fun z hz => (key z).2 hz) fun z hz => ?_
    obtain ⟨w, rfl⟩ : ∃ w, Sym2.map φ.toEquiv w = z := ⟨Sym2.map φ.toEquiv.symm z, by
      rw [Sym2.map_map, Equiv.self_comp_symm, Sym2.map_id, id]⟩
    exact ⟨w, (key w).1 hz, rfl⟩
  · change _ = (i' ∘ φ.toEquiv) (C.mark k)
    rw [← hi]
    by_cases hk : (x k).1 = 0
    · exact (hnode k hk).1.symm
    · rw [← h.mark_curve k hk, h'.mark_curve k (mt (h0 k).2 hk)]

/-- The tangent vectors at the marks are determined. -/
theorem fst_eq_markDeriv (h : IsPolarJoin C x f P t i j) (h' : IsPolarJoin C' x' f' P t i' j')
    {φ : RiemannSurface.Biholomorph C.carrier C'.carrier} (hφ : IsNodalIso C C' φ)
    (hi : i = i' ∘ φ.toEquiv) (h0 : ∀ k, (x k).1 = 0 ↔ (x' k).1 = 0) (k : Fin n) :
    (x' k).1 = markDeriv k φ (x k).1 := by
  by_cases hk : (x k).1 = 0
  · rw [hk, map_zero, (h0 k).1 hk]
  · refine injective_curveDeriv h'.curve.1 h'.curve.2 (C'.mark k) ?_
    rw [← h'.vector_curve k (mt (h0 k).2 hk), h.vector_curve k hk, hi, hφ.2]
    exact curveDeriv_comp_at (h'.curve.1 _) (φ.mdifferentiable_toFun _) _

end IsPolarJoin

/-- Isomorphic functions have the same polynomials at their poles. -/
theorem IsPolarFunction.snd_eq {g n N : ℕ} {μ : Fin n → ℕ}
    {z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ} (hz : IsMarkCoordinates (N + 1) z)
    (hN : ∀ i, μ i ≤ N) (hμ : ∀ i, 0 < μ i) {C C' : StableNodalCurve g n}
    {x x' : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)} {f : C.carrier → ℂ} {f' : C'.carrier → ℂ}
    (hf : IsPolarFunction C (polarParts x (z C)) f)
    (hf' : IsPolarFunction C' (polarParts x' (z C')) f')
    {φ : RiemannSurface.Biholomorph C.carrier C'.carrier} (hφ : IsNodalIso C C' φ)
    (hfφ : ∀ y, (∀ i, C.mark i ≠ y) → f' (φ.toEquiv y) = f y) {i : Fin n} (hi : (x i).1 ≠ 0)
    (h : (x' i).1 = markDeriv i φ (x i).1) : (x' i).2 = (x i).2 := by
  have hp : φ.toEquiv.symm (C'.mark i) = C.mark i := φ.toEquiv.symm_apply_eq.2 (hφ.2 i)
  have hψ : ContinuousAt φ.toEquiv.symm (C'.mark i) :=
    φ.mdifferentiable_invFun.continuous.continuousAt
  have h1 := (hf.sub i).continuousAt.comp_of_eq hψ hp
  have h2 := (hf'.sub i).continuousAt
  have h3 := (hz.mdifferentiableAt_polarParts (k := μ) hN hφ x i).continuousAt.comp_of_eq hψ hp
  refine polarPolynomial_injective (eq_of_polarPart_sub (u := (x' i).1)
    ((eval_zero_polarPolynomial (hμ i) _).trans (eval_zero_polarPolynomial (hμ i) _).symm)
    (fun h0 => hi ((markDeriv i φ).map_eq_zero_iff.1 (h.symm.trans h0))) (hz.order_mark C' i)
    ((h1.sub h2).sub h3) ?_)
  filter_upwards [nhdsNE_le_cofinite _ (finite_range C'.mark).compl_mem_cofinite] with y hy
  have h4 : f' y = f (φ.toEquiv.symm y) := by
    have := hfφ (φ.toEquiv.symm y) fun l hl => hy ⟨l, by rw [hφ.2, hl, Equiv.apply_symm_apply]⟩
    rwa [Equiv.apply_symm_apply] at this
  have h5 : polarParts ((polarBundle g μ μ).map φ hφ x) (z C') i y =
      polarPart (polarPolynomial (μ i) (x i).2) (x' i).1 (z C' i) y := by rw [h]; rfl
  have h6 : polarParts x' (z C') i y =
      polarPart (polarPolynomial (μ i) (x' i).2) (x' i).1 (z C' i) y := rfl
  simp only [Pi.sub_apply, comp_apply, Equiv.apply_symm_apply, h4, h5, h6]
  ring

/-- **The function and its polar parts are determined** by the polar map and its root vectors. -/
theorem IsPolarJoin.exists_isNodalIso_eq {g n N : ℕ} {μ : Fin n → ℕ}
    {z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ} (hz : IsMarkCoordinates (N + 1) z)
    (hN : ∀ i, μ i ≤ N) (hμ : ∀ i, 0 < μ i) {C C' : StableNodalCurve g n}
    {x x' : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)} {f : C.carrier → ℂ} {f' : C'.carrier → ℂ}
    (hf : IsPolarFunction C (polarParts x (z C)) f)
    (hf' : IsPolarFunction C' (polarParts x' (z C')) f') {P : PolarMap μ} {t : Fin n → ℂ}
    {i : C.carrier → P.curve.carrier} {j : Fin n → OnePoint ℂ → P.curve.carrier}
    {i' : C'.carrier → P.curve.carrier} {j' : Fin n → OnePoint ℂ → P.curve.carrier}
    (h : IsPolarJoin C x f P t i j) (h' : IsPolarJoin C' x' f' P t i' j') :
    ∃ φ : RiemannSurface.Biholomorph C.carrier C'.carrier, IsNodalIso C C' φ ∧
      (∀ l, (markDeriv l φ (x l).1, (x l).2) = x' l) ∧
        (∀ y, (∀ k, (x k).1 ≠ 0 → C.mark k ≠ y) → f' (φ.toEquiv y) = f y) ∧
          i = i' ∘ φ.toEquiv ∧ ∀ k, (x k).1 = 0 → j k = j' k := by
  obtain ⟨φ, hφ, hi, h0, hj⟩ := h.exists_isNodalIso h'
  have hf0 (y) (hy : ∀ k, (x k).1 ≠ 0 → C.mark k ≠ y) : f' (φ.toEquiv y) = f y := by
    refine OnePoint.coe_injective ((h'.apply_curve _ fun k hk e => hy k (mt (h0 k).1 hk)
      (φ.toEquiv.injective ((hφ.2 k).symm.trans e))).symm.trans ?_)
    rw [← h.apply_curve y hy, hi, comp_apply]
  have h1 := h.fst_eq_markDeriv h' hφ hi h0
  refine ⟨φ, hφ, fun l => Prod.ext (h1 l).symm (Eq.symm ?_), hf0, hi, hj⟩
  by_cases hl : (x l).1 = 0
  · have key (w : ℂ) : (polarPolynomial (μ l) (x' l).2).eval w + f' (C'.mark l) =
        (polarPolynomial (μ l) (x l).2).eval w + f (C.mark l) := OnePoint.coe_injective
      ((h'.apply_sphere l ((h0 l).1 hl) w).symm.trans (by rw [← hj l hl, h.apply_sphere l hl]))
    have hc := key 0
    rw [eval_zero_polarPolynomial (hμ l), eval_zero_polarPolynomial (hμ l), zero_add,
      zero_add] at hc
    exact polarPolynomial_injective (Polynomial.funext fun w => add_right_cancel
      ((key w).trans (congrArg _ hc.symm)))
  · exact hf.snd_eq hz hN hμ hf' hφ (fun y hy => hf0 y fun k _ => hy k) hl (h1 l)

/-- **Isomorphisms of polar maps** are isomorphisms of the functions with polar parts. -/
theorem IsPolarJoin.exists_iso_iff {g n N : ℕ} {μ : Fin n → ℕ}
    {z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ} (hz : IsMarkCoordinates (N + 1) z)
    (hN : ∀ i, μ i ≤ N) (hμ : ∀ i, 0 < μ i) {C C' : StableNodalCurve g n} {k : Fin n → ℕ}
    {x : (polarBundle g μ k).fibre C} {x' : (polarBundle g μ k).fibre C'}
    {f : C.carrier → ℂ} {f' : C'.carrier → ℂ} (hf : IsPolarFunction C (polarParts x (z C)) f)
    (hf' : IsPolarFunction C' (polarParts x' (z C')) f') {P P' : PolarMap μ} {t t' : Fin n → ℂ}
    {i : C.carrier → P.curve.carrier} {j : Fin n → OnePoint ℂ → P.curve.carrier}
    {i' : C'.carrier → P'.curve.carrier} {j' : Fin n → OnePoint ℂ → P'.curve.carrier}
    (h : IsPolarJoin C x f P t i j) (h' : IsPolarJoin C' x' f' P' t' i' j') :
    (∃ e : RiemannSurface.Biholomorph P.curve.carrier P'.curve.carrier, P.IsIso P' e ∧
      ∀ k, curveDeriv e.toEquiv (P.curve.mark k) (t k) = t' k) ↔
      ∃ (φ : RiemannSurface.Biholomorph C.carrier C'.carrier) (hφ : IsNodalIso C C' φ),
        (polarBundle g μ k).map φ hφ x = x' ∧
          ∀ y, (∀ k, (x k).1 ≠ 0 → C.mark k ≠ y) → f' (φ.toEquiv y) = f y := by
  constructor
  · rintro ⟨e, he, ht⟩
    obtain ⟨φ, hφ, hx, hfφ, -⟩ := (h.map he ht).exists_isNodalIso_eq hz hN hμ hf hf' h'
    exact ⟨φ, hφ, funext hx, hfφ⟩
  · rintro ⟨φ, hφ, rfl, hfφ⟩
    obtain ⟨e, he, ht, -⟩ := h.exists_isIso (h'.comp hφ (fun _ => rfl) (fun _ => rfl) hfφ)
    exact ⟨e, he, ht⟩

end GromovWitten
