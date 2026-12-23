/-
Isomorphisms of the covers of solutions.
-/
import Canon.Lemmas.GromovWitten.Hurwitz.Bridge.Solution

/-!
# Isomorphisms of the covers of solutions

The covers of two solutions of the branch equation are isomorphic exactly when an isomorphism of
their curves carries one vector to the other.

## Main results

* `GromovWitten.IsBranchSolution.comp`: an isomorphism of curves carries solutions to solutions.
* `GromovWitten.IsBranchSolution.isIso_cover_iff`: isomorphisms of the covers.
-/

open Set Filter Topology Function StableMappingClass.Moduli StableMappingClass.Recon
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

variable {g n r N : ℕ} {μ k : Fin n → ℕ} {C D : StableNodalCurve g n}
  {z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ} {β : Fin r → ℂ}

/-- A biholomorphism that respects a mark changes the coordinate there by its derivative. -/
theorem IsMarkCoordinates.tendsto_div (hz : IsMarkCoordinates N z)
    {e : RiemannSurface.Biholomorph C.carrier D.carrier} {i : Fin n}
    (he : e.toEquiv (C.mark i) = D.mark i) :
    Tendsto (fun y => z D i (e.toEquiv y) / z C i y) (𝓝[≠] C.mark i)
      (𝓝 (curveDeriv e.toEquiv (C.mark i) 1)) := by
  set χ := chartAt ℂ (C.mark i)
  have hx : C.mark i ∈ χ.source := mem_chart_source ℂ _
  have key : ∀ {f : C.carrier → ℂ}, (∀ᶠ y in 𝓝 (C.mark i), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) →
      f (C.mark i) = 0 → Tendsto (fun y => (χ y - χ (C.mark i))⁻¹ * f y) (𝓝[≠] C.mark i)
        (𝓝 (curveDeriv f (C.mark i) 1)) := fun {f} hf h0 => by
    have h1 := (analyticAt_chart hx hf).differentiableAt.hasDerivAt.tendsto_slope.comp
      (tendsto_chartAt_nhdsNE (C.mark i))
    rw [curveDeriv_eq_deriv hf.self_of_nhds]
    refine h1.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (χ.open_source.mem_nhds hx)] with y hy
    simp only [Function.comp_apply, slope_def_module]
    rw [χ.left_inv hy, χ.left_inv hx, h0, sub_zero, smul_eq_mul]
  have hd := hz.mdifferentiableAt D i
  have h1 := key (f := z D i ∘ e.toEquiv)
    (((e.mdifferentiable_toFun (C.mark i)).continuousAt.eventually (he ▸ hd)).mono fun y hy =>
      hy.comp y (e.mdifferentiable_toFun y)) (by rw [Function.comp_apply, he, hz.apply_mark])
  have h2 := key (hz.mdifferentiableAt C i) (hz.apply_mark C i)
  have h3 : curveDeriv (z D i ∘ e.toEquiv) (C.mark i) 1 = curveDeriv e.toEquiv (C.mark i) 1 := by
    have h4 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (z D i) (e.toEquiv (C.mark i)) := he ▸ hd.self_of_nhds
    have h5 : curveDeriv (z D i ∘ e.toEquiv) (C.mark i) 1 =
        curveDeriv (z D i) (e.toEquiv (C.mark i)) (curveDeriv e.toEquiv (C.mark i) 1 • 1) :=
      (curveDeriv_comp_at h4 (e.mdifferentiable_toFun _) 1).trans (congrArg _ (mul_one _).symm)
    rwa [map_smul, he, hz.curveDeriv_mark, smul_eq_mul, mul_one] at h5
  rw [h3] at h1
  rw [hz.curveDeriv_mark] at h2
  have h4 := h1.div h2 one_ne_zero
  rw [div_one] at h4
  refine h4.congr' ?_
  filter_upwards [(tendsto_nhdsWithin_iff.1 (tendsto_chartAt_nhdsNE (C.mark i))).2] with y hy
  exact mul_div_mul_left _ _ (inv_ne_zero (sub_ne_zero.2 hy))

/-- Two monic polynomials without constant term whose values at `u / z` differ by a bounded function
are equal. -/
theorem polarPolynomial_eq_of_tendsto {X : Type*} {l : Filter X} [l.NeBot] {d : ℕ} (hd : 0 < d)
    {a b : Fin (d - 1) → ℂ} {u : ℂ} (hu : u ≠ 0) {z : X → ℂ} (hz : Tendsto z l (𝓝[≠] 0)) {c : ℂ}
    (h : Tendsto (fun y => polarPart (polarPolynomial d a) u z y -
      polarPart (polarPolynomial d b) u z y) l (𝓝 c)) : a = b := by
  refine polarPolynomial_injective (sub_eq_zero.1 ?_)
  set P := polarPolynomial d a - polarPolynomial d b
  have h0 : P.eval 0 = 0 := by
    rw [Polynomial.eval_sub, eval_zero_polarPolynomial hd, eval_zero_polarPolynomial hd, sub_zero]
  have h1 : Tendsto (fun y => ‖u / z y‖) l atTop := by
    simp only [norm_div]
    refine (tendsto_norm_inv_nhdsNE_zero_atTop.comp hz).const_mul_atTop (norm_pos_iff.2 hu) |>.congr
      fun y => ?_
    rw [Function.comp_apply, norm_inv, div_eq_mul_inv]
  have h2 : ¬ 0 < P.degree := fun h3 => by
    refine not_tendsto_nhds_of_tendsto_atTop (P.tendsto_norm_atTop h3 h1) ‖c‖
      (h.norm.congr fun y => ?_)
    rw [Polynomial.eval_sub]
    rfl
  rw [Polynomial.eq_C_of_degree_le_zero (not_lt.1 h2), Polynomial.coeff_zero_eq_eval_zero, h0,
    map_zero]

namespace IsBranchSolution

/-- **An isomorphism of curves** carries solutions to solutions. -/
theorem comp (hz : IsMarkCoordinates (N + 1) z) (hN : ∀ i, μ i ≤ N) (hμ : ∀ i, 0 < μ i)
    {e : RiemannSurface.Biholomorph C.carrier D.carrier} (he : IsNodalIso C D e)
    {v : (polarBundle g μ k).fibre C} {f : D.carrier → ℂ}
    (h : IsBranchSolution D (z D) β ((polarBundle g μ k).map e he v) f) :
    IsBranchSolution C (z C) β v fun y => f (e.toEquiv y) where
  isPolarFunction := h.isPolarFunction.comp he (hz.mdifferentiableAt_polarParts hN he v)
  branch := (branchDivisor_comp he (u := fun i => (v i).1)
    (fun i => (markDeriv i e).map_eq_zero_iff) (fun i => polarPolynomial (μ i) (v i).2)
      (h.isPolarFunction.hasMarkPoles_polarParts hμ (hz.order_mark D))).trans h.branch

/-- **Isomorphisms of the covers** of solutions. -/
theorem isIso_cover_iff (hz : IsMarkCoordinates (N + 1) z) (hN : ∀ i, μ i ≤ N)
    (hμ : ∀ i, 0 < μ i) (hβ : Injective β) (hr : 0 < r) {v : (polarBundle g μ k).fibre C}
    {v' : (polarBundle g μ k).fibre D} {f : C.carrier → ℂ} {f' : D.carrier → ℂ}
    (h : IsBranchSolution C (z C) β v f) (h' : IsBranchSolution D (z D) β v' f')
    (e : RiemannSurface.Biholomorph C.carrier D.carrier) :
    (h.cover hz hμ hβ).IsIso (h'.cover hz hμ hβ) e ↔
      ∃ he : IsNodalIso C D e, (polarBundle g μ k).map e he v = v' := by
  have hu' := (h'.exists_isSimpleCover hz hμ hβ).2.1
  have hquot : ∀ {i}, e.toEquiv (C.mark i) = D.mark i → ∀ a b : ℂ,
      Tendsto (fun x => z D i (e.toEquiv x) / b / (z C i x / a)) (𝓝[≠] C.mark i)
        (𝓝 (markDeriv i e a / b)) := fun {i} hi a b => by
    rw [markDeriv_eq_mul]
    refine (((hz.tendsto_div hi).mul_const a).div_const b).congr fun x => ?_
    rw [div_div_div_eq, mul_comm b, div_mul_eq_mul_div, div_div]
  constructor
  · intro hK
    have hm : ∀ i, e.toEquiv (C.mark i) = D.mark i := hK.pole
    have he : IsNodalIso C D e := by
      have h1 := (h.exists_isSimpleCover hz hμ hβ).1
      have h2 := (h'.exists_isSimpleCover hz hμ hβ).1
      have h3 : IsEmpty (Fin C.nodes) := h1 ▸ Fin.isEmpty
      have h4 : IsEmpty (Fin D.nodes) := h2 ▸ Fin.isEmpty
      refine ⟨?_, fun i => (hm i).symm⟩
      rw [StableNodalCurve.nodePairs, StableNodalCurve.nodePairs, range_eq_empty, range_eq_empty,
        image_empty]
    refine ⟨he, funext fun i => ?_⟩
    have hne := neBot_nhdsNE (C.mark i)
    have h1 : markDeriv i e (v i).1 = (v' i).1 := (div_eq_one_iff_eq (hu' i)).1
      (tendsto_nhds_unique (hquot (hm i) (v i).1 (v' i).1) (hK.coord i))
    refine Prod.ext h1 ?_
    have hz' : Tendsto (fun y => z D i (e.toEquiv y)) (𝓝[≠] C.mark i) (𝓝[≠] 0) := by
      refine (hz.tendsto_mark D i).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · rw [← hm]
        exact (e.mdifferentiable_toFun _).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy hy'
        exact hy (e.toEquiv.injective ((mem_singleton_iff.1 hy').trans (hm i).symm))
    have h2 := (hz.mdifferentiableAt_polarParts hN he v i).continuousAt.tendsto
    have h3 := (h.isPolarFunction.sub i).continuousAt.tendsto
    have h4 := (h'.isPolarFunction.sub i)
    rw [← hm] at h4
    have h5 := (h4.comp _ (e.mdifferentiable_toFun _)).continuousAt.tendsto
    refine polarPolynomial_eq_of_tendsto (hμ i) (hu' i) hz'
      ((((h2.sub h3).add h5).mono_left nhdsWithin_le_nhds).congr' ?_)
    have hfin : (range C.mark \ {C.mark i}).Finite := (finite_range _).sdiff
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (hfin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)] with y hy hy'
    have h6 : f' (e.toEquiv y) = f y := hK.apply y fun h => hy' ⟨h, hy⟩
    have h7 : polarParts ((polarBundle g μ k).map e he v) (z D) i (e.toEquiv y) =
        polarPart (polarPolynomial (μ i) (v i).2) (v' i).1 (fun y => z D i (e.toEquiv y)) y :=
      congrArg (fun u => (polarPolynomial (μ i) (v i).2).eval (u / z D i (e.toEquiv y))) h1
    rw [Function.comp_apply, h6, sub_sub_sub_cancel_right, sub_add_sub_cancel, h7]
    rfl
  · rintro ⟨he, rfl⟩
    have hf : (fun y => f' (e.toEquiv y)) = f := (h'.comp hz hN hμ he).eq hr h
    refine ⟨fun i => (he.2 i).symm, fun x _ => congrFun hf x, fun i => ?_⟩
    have h1 := hquot (he.2 i).symm (v i).1 (markDeriv i e (v i).1)
    rwa [div_self (show markDeriv i e (v i).1 ≠ 0 from hu' i)] at h1

end IsBranchSolution

end GromovWitten
