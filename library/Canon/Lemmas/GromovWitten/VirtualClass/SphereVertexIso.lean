/-
Isomorphisms of polar maps on spheres.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.NodeCurve
import Canon.Lemmas.GromovWitten.VirtualClass.PointVertex
import Canon.Lemmas.GromovWitten.VirtualClass.PolarJoinIso
import Canon.Lemmas.GromovWitten.VirtualClass.Roots

/-!
# Isomorphisms of polar maps on spheres

The coordinate of a sphere on which a polar map is a polynomial is given by the root vector up to a
translation.  So the coefficients of a polynomial without a term below the leading one, and those of
a function on a curve `z w = b`, are determined by the polar map with its root vectors.

## Main results

* `GromovWitten.IsPointMap.exists_iso_iff`: polynomials.
* `GromovWitten.IsNodeMap.exists_iso_iff`: functions on the curves `z w = b`.
-/

open Function Set Filter Topology OnePoint StableMappingClass.Moduli StableMappingClass.Recon
open Canon.Models.RiemannSphereOnePoint Polynomial
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

/-- The derivative at `∞` of a sphere that is mapped on. -/
theorem curveDeriv_apply_infty {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] {e : X → Y} (he : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e)
    {j : OnePoint ℂ → X} (hj : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) j) :
    curveDeriv e (j ∞) (curveDeriv (fun w : ℂ => j (sphereInv (w : OnePoint ℂ))) (0 : ℂ) 1) =
      curveDeriv (fun w : ℂ => e (j (sphereInv (w : OnePoint ℂ)))) (0 : ℂ) 1 := by
  refine ((curveDeriv_comp_at (x := (0 : ℂ)) (he _)
    ((hj _).comp _ (mdifferentiable_sphereInv_coe 0)) 1).trans ?_).symm
  rw [comp_apply, sphereInv_zero]
  rfl

/-- Translated polynomials without a term below the leading one are equal. -/
theorem eq_of_centredPolynomial_add {d : ℕ} {a a' : Fin (d - 1) → ℂ} {v : ℂ}
    (h : ∀ z, (centredPolynomial d a).eval z = (centredPolynomial d a').eval (z + v)) : a = a' := by
  have h1 : centredPolynomial d a = taylor v (centredPolynomial d a') := Polynomial.funext fun z =>
    by rw [h, taylor_eval]
  funext i
  have hi := i.2
  have hd : d - 1 ≠ d := by omega
  have h2 := congrArg (fun P => P.coeff (d - 1)) h1
  simp only [taylor_coeff] at h2
  rw [coeff_centredPolynomial, if_neg hd, dif_neg (lt_irrefl _), eval_eq_sum_range' (n := 2)
    ((natDegree_hasseDeriv_le _ _).trans_lt (by rw [natDegree_centredPolynomial]; omega)),
    Finset.sum_range_succ, Finset.sum_range_one, hasseDeriv_coeff, hasseDeriv_coeff,
    show 1 + (d - 1) = d by omega, zero_add, coeff_centredPolynomial, coeff_centredPolynomial,
    if_neg hd, dif_neg (lt_irrefl _), if_pos rfl, mul_zero, zero_mul, zero_add, mul_one, pow_one,
    zero_eq_mul, Nat.cast_eq_zero, Nat.choose_eq_zero_iff] at h2
  rw [h2.resolve_left (by omega), taylor_zero] at h1
  have h3 := congrArg (fun P => P.coeff i) h1
  simpa [coeff_centredPolynomial, show (i : ℕ) ≠ d by omega] using h3

namespace IsPointMap

variable {μ : Fin 1 → ℕ} {Q : ℂ[X]} {P P' : PolarMap μ} {t t' : Fin 1 → ℂ}
  {j : OnePoint ℂ → P.curve.carrier} {j' : OnePoint ℂ → P'.curve.carrier}

theorem isOpenEmbedding (h : IsPointMap Q P t j) : IsOpenEmbedding j :=
  .of_continuous_injective_isOpenMap h.mdifferentiable.continuous h.bijective.1 fun _ hU =>
    RiemannSurfaceOpenMapping.isOpen_image_of_mdifferentiableOn_of_injOn hU
      h.mdifferentiable.mdifferentiableOn h.bijective.1.injOn

/-- The polar map can be replaced by an isomorphic one. -/
theorem map (h : IsPointMap Q P t j)
    {e : RiemannSurface.Biholomorph P.curve.carrier P'.curve.carrier} (he : P.IsIso P' e)
    (ht : ∀ k, curveDeriv e.toEquiv (P.curve.mark k) (t k) = t' k) :
    IsPointMap Q P' t' (e.toEquiv ∘ j) where
  mdifferentiable := e.mdifferentiable_toFun.comp h.mdifferentiable
  bijective := e.toEquiv.bijective.comp h.bijective
  nodes := by
    by_contra h0
    obtain ⟨_, ⟨k, -⟩, -⟩ := he.1.ge (mem_range_self ⟨0, Nat.pos_of_ne_zero h0⟩)
    exact (Fin.cast h.nodes k).elim0
  toFun_apply := fun z => (he.2.2 _).trans (h.toFun_apply z)
  mark := by rw [← he.2.1, h.mark, comp_apply]
  vector := by
    rw [← ht, h.mark, h.vector]
    exact curveDeriv_apply_infty e.mdifferentiable_toFun h.mdifferentiable

/-- **The polar map is determined** by the polynomial. -/
theorem exists_isIso (h : IsPointMap Q P t j) (h' : IsPointMap Q P' t' j') :
    ∃ e : RiemannSurface.Biholomorph P.curve.carrier P'.curve.carrier, P.IsIso P' e ∧
      ∀ k, curveDeriv e.toEquiv (P.curve.mark k) (t k) = t' k := by
  obtain ⟨E, hE⟩ := exists_biholomorph_of_bijective h.mdifferentiable h.isOpenEmbedding h.bijective
  obtain ⟨F, hF⟩ :=
    exists_biholomorph_of_bijective h'.mdifferentiable h'.isOpenEmbedding h'.bijective
  set e := biholTrans (biholSymm E) F
  have he : ∀ x, e.toEquiv (j x) = j' x := fun x => by
    rw [← hE, ← hF]
    exact congrArg F.toEquiv (E.toEquiv.symm_apply_apply _)
  have hP : ∀ {P : PolarMap μ}, P.curve.nodes = 0 → P.curve.nodePairs = ∅ := fun {P} h => by
    have : IsEmpty (Fin P.curve.nodes) := by rw [h]; infer_instance
    exact range_eq_empty _
  refine ⟨e, ⟨?_, fun k => ?_, fun y => ?_⟩, fun k => ?_⟩
  · rw [hP h.nodes, hP h'.nodes, image_empty]
  · rw [Subsingleton.elim k 0, h.mark, h'.mark, he]
  · obtain ⟨x, rfl⟩ := h.bijective.2 y
    rw [he]
    induction x using OnePoint.rec with
    | infty => rw [← h.mark, ← h'.mark, (P.toFun_eq_infty_iff _).2 (mem_range_self _),
        (P'.toFun_eq_infty_iff _).2 (mem_range_self _)]
    | coe z => rw [h.toFun_apply, h'.toFun_apply]
  · rw [Subsingleton.elim k 0, h.mark, h.vector, h'.vector]
    refine (curveDeriv_apply_infty (e := e.toEquiv) e.mdifferentiable_toFun
      h.mdifferentiable).trans ?_
    simp only [he]

/-- **Isomorphic polynomials** without a term below the leading one are equal. -/
theorem exists_iso_iff {a a' : Fin (μ 0 - 1) → ℂ} (h : IsPointMap (centredPolynomial (μ 0) a) P t j)
    (h' : IsPointMap (centredPolynomial (μ 0) a') P' t' j') :
    (∃ e : RiemannSurface.Biholomorph P.curve.carrier P'.curve.carrier, P.IsIso P' e ∧
      ∀ k, curveDeriv e.toEquiv (P.curve.mark k) (t k) = t' k) ↔ a = a' := by
  constructor
  · rintro ⟨e, he, ht⟩
    have h1 := h.map he ht
    obtain ⟨v, hv⟩ := exists_apply_add_eq h1.mdifferentiable h1.isOpenEmbedding h'.mdifferentiable
      h'.isOpenEmbedding (h'.bijective.2.range_eq ▸ subset_univ _) (h1.mark.symm.trans h'.mark)
      (h1.vector.symm.trans h'.vector)
    refine eq_of_centredPolynomial_add (v := v) fun z => OnePoint.coe_injective ?_
    rw [← h1.toFun_apply, hv, h'.toFun_apply]
  · rintro rfl
    exact h.exists_isIso h'

end IsPointMap

/-- If the sum of a polynomial without constant term and one in `b / z` is constant, the first one
is zero. -/
theorem eq_zero_of_eval_add_eval_div {D E : ℂ[X]} (hD : D.eval 0 = 0) {b c : ℂ}
    (h : ∀ z ≠ 0, D.eval z + E.eval (b / z) = c) : D = 0 := by
  by_contra h0
  have hd : 0 < D.degree := by
    by_contra hd
    have h1 := eq_C_of_degree_le_zero (not_lt.1 hd)
    rw [coeff_zero_eq_eval_zero, hD, C_0] at h1
    exact h0 h1
  have h1 : Tendsto (fun z => c - E.eval (b / z)) (Bornology.cobounded ℂ) (𝓝 (c - E.eval 0)) := by
    have h1 := tendsto_inv₀_cobounded.const_mul b
    simp only [mul_zero, ← div_eq_mul_inv] at h1
    exact tendsto_const_nhds.sub ((E.continuous.tendsto 0).comp h1)
  refine not_tendsto_nhds_of_tendsto_atTop (D.tendsto_norm_atTop hd
    tendsto_norm_cobounded_atTop) _ (h1.norm.congr' ?_)
  filter_upwards [Bornology.eventually_ne_cobounded (0 : ℂ)] with z hz
  rw [← h z hz, add_sub_cancel_right]

namespace IsNodeMap

variable {μ : Fin 2 → ℕ} {p q p' q' : ℂ[X]} {b c b' c' : ℂ} {P P' : PolarMap μ} {t t' : Fin 2 → ℂ}
  {j : Fin 2 → OnePoint ℂ → P.curve.carrier}

/-- The polar map can be replaced by an isomorphic one. -/
theorem map (h : IsNodeMap p q b c P t j)
    {e : RiemannSurface.Biholomorph P.curve.carrier P'.curve.carrier} (he : P.IsIso P' e)
    (ht : ∀ k, curveDeriv e.toEquiv (P.curve.mark k) (t k) = t' k) :
    IsNodeMap p q b c P' t' fun k => e.toEquiv ∘ j k where
  mdifferentiable := fun k => e.mdifferentiable_toFun.comp (h.mdifferentiable k)
  injective := fun k => e.toEquiv.injective.comp (h.injective k)
  exists_apply_eq := fun y => by
    obtain ⟨k, x, hx⟩ := h.exists_apply_eq (e.toEquiv.symm y)
    exact ⟨k, x, by rw [comp_apply, hx, Equiv.apply_symm_apply]⟩
  apply_eq_iff := fun x y => e.toEquiv.injective.eq_iff.trans (h.apply_eq_iff x y)
  mem_nodePairs := fun z => by
    rw [← he.1]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨hb, rfl⟩ := (h.mem_nodePairs w).1 hw
      exact ⟨hb, rfl⟩
    · rintro ⟨hb, rfl⟩
      exact ⟨_, (h.mem_nodePairs _).2 ⟨hb, rfl⟩, rfl⟩
  toFun_left := fun z hz => (he.2.2 _).trans (h.toFun_left z hz)
  toFun_right := fun z hz => (he.2.2 _).trans (h.toFun_right z hz)
  mark := fun k => by rw [← he.2.1, h.mark, comp_apply]
  vector := fun k => by
    rw [← ht, h.mark, h.vector]
    exact curveDeriv_apply_infty e.mdifferentiable_toFun (h.mdifferentiable k)

/-- The map of the curves given by the coordinates. -/
theorem exists_apply (h : IsNodeMap p q b c P t j) {j' : Fin 2 → OnePoint ℂ → P'.curve.carrier}
    (h' : IsNodeMap p' q' b c' P' t' j') :
    ∃ f : P.curve.carrier → P'.curve.carrier, ∀ k x, f (j k x) = j' k x := by
  choose κ ξ hξ using h.exists_apply_eq
  refine ⟨fun y => j' (κ y) (ξ y), fun k x => ?_⟩
  have h1 := hξ (j k x)
  change j' (κ (j k x)) (ξ (j k x)) = j' k x
  rcases eq_or_ne (κ (j k x)) k with hk | hk
  · rw [hk] at h1 ⊢
    rw [h.injective k h1]
  · exact (h'.apply_eq_iff_of_ne hk).2 ((h.apply_eq_iff_of_ne hk).1 h1)

/-- The values of the polar map are determined by the polynomials. -/
theorem toFun_eq (h : IsNodeMap p q b c P t j) {j' : Fin 2 → OnePoint ℂ → P'.curve.carrier}
    (h' : IsNodeMap p q b c P' t' j') (k : Fin 2) (x : OnePoint ℂ) :
    P'.toFun (j' k x) = P.toFun (j k x) := by
  induction x using OnePoint.rec with
  | infty => rw [h.toFun_infty, h'.toFun_infty]
  | coe z =>
    by_cases hz : b ≠ 0 → z ≠ 0
    · obtain rfl | rfl := Fin.exists_fin_two.1 ⟨k, rfl⟩
      · rw [h.toFun_left z hz, h'.toFun_left z hz]
      · rw [h.toFun_right z hz, h'.toFun_right z hz]
    · push Not at hz
      obtain ⟨hb, rfl⟩ := hz
      obtain ⟨l, hl⟩ := exists_ne k
      rw [(h.apply_eq_iff_of_ne hl.symm).2 ⟨hb, (by simp : _ = OnePoint.map (b * ·) (sphereInv ∞))⟩,
        (h'.apply_eq_iff_of_ne hl.symm).2
          ⟨hb, (by simp : _ = OnePoint.map (b * ·) (sphereInv ∞))⟩, h.toFun_infty, h'.toFun_infty]

/-- **The polar map is determined** by the polynomials and the curve. -/
theorem exists_isIso (h : IsNodeMap p q b c P t j) {j' : Fin 2 → OnePoint ℂ → P'.curve.carrier}
    (h' : IsNodeMap p q b c P' t' j') :
    ∃ e : RiemannSurface.Biholomorph P.curve.carrier P'.curve.carrier, P.IsIso P' e ∧
      ∀ k, curveDeriv e.toEquiv (P.curve.mark k) (t k) = t' k := by
  obtain ⟨f, hf⟩ := h.exists_apply h'
  obtain ⟨f', hf'⟩ := h'.exists_apply h
  let e : RiemannSurface.Biholomorph P.curve.carrier P'.curve.carrier :=
    { toFun := f
      invFun := f'
      left_inv := fun y => by
        obtain ⟨k, x, rfl⟩ := h.exists_apply_eq y
        rw [hf, hf']
      right_inv := fun y => by
        obtain ⟨k, x, rfl⟩ := h'.exists_apply_eq y
        rw [hf', hf]
      mdifferentiable_toFun := h.mdifferentiable_of_apply h' hf
      mdifferentiable_invFun := h'.mdifferentiable_of_apply h hf' }
  refine ⟨e, ⟨?_, fun k => ?_, fun y => ?_⟩, fun k => ?_⟩
  · ext z
    rw [h'.mem_nodePairs]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨hb, rfl⟩ := (h.mem_nodePairs w).1 hw
      exact ⟨hb, by rw [Sym2.map_mk, ← hf, ← hf]; rfl⟩
    · rintro ⟨hb, rfl⟩
      exact ⟨_, (h.mem_nodePairs _).2 ⟨hb, rfl⟩, by rw [Sym2.map_mk, ← hf, ← hf]; rfl⟩
  · rw [h.mark, h'.mark]
    exact hf k ∞
  · obtain ⟨k, x, rfl⟩ := h.exists_apply_eq y
    exact (congrArg P'.toFun (hf k x)).trans (h.toFun_eq h' k x)
  · rw [h.mark, h.vector, h'.vector]
    refine (curveDeriv_apply_infty (e := f) e.mdifferentiable_toFun (h.mdifferentiable k)).trans ?_
    simp only [hf]

/-- The sphere of a pole is the component of the pole. -/
theorem range_eq (h : IsNodeMap p q b c P t j) (k : Fin 2) :
    range (j k) = connectedComponent (P.curve.mark k) := by
  have hj := h.isOpenEmbedding k
  rw [h.mark, ← image_connectedComponent_eq hj (isCompact_range hj.continuous).isClosed,
    PreconnectedSpace.connectedComponent_eq_univ, image_univ]

/-- The curve has a node when the number `b` is zero. -/
theorem eq_zero_iff (h : IsNodeMap p q b c P t j) : b = 0 ↔ P.curve.nodePairs.Nonempty :=
  ⟨fun hb => ⟨_, (h.mem_nodePairs _).2 ⟨hb, rfl⟩⟩, fun ⟨z, hz⟩ => ((h.mem_nodePairs z).1 hz).1⟩

/-- **The coordinates are determined** by the polar map with its root vectors. -/
theorem apply_eq (h : IsNodeMap p q b c P t j) {j' : Fin 2 → OnePoint ℂ → P.curve.carrier}
    (h' : IsNodeMap p' q' b' c' P t j') (k : Fin 2) (x : OnePoint ℂ) : j k x = j' k x := by
  have hi : ∀ k, j k ∞ = j' k ∞ := fun k => (h.mark k).symm.trans (h'.mark k)
  have hv : ∀ k, ∃ v : ℂ, ∀ z : ℂ, j k z = j' k ((z + v : ℂ) : OnePoint ℂ) := fun k =>
    exists_apply_add_eq (h.mdifferentiable k) (h.isOpenEmbedding k) (h'.mdifferentiable k)
      (h'.isOpenEmbedding k) ((h.range_eq k).trans (h'.range_eq k).symm).le (hi k)
      ((h.vector k).symm.trans (h'.vector k))
  have h0 : ∀ k, j k ((0 : ℂ) : OnePoint ℂ) = j' k ((0 : ℂ) : OnePoint ℂ) := fun k => by
    by_cases hb : b = 0
    · obtain ⟨hb', l, hl⟩ := h'.mem_branchSet.1 (h.mem_branchSet.2 ⟨hb, k, rfl⟩)
      rcases eq_or_ne k l with rfl | hk
      · exact hl
      · obtain ⟨v, hv⟩ := hv k
        exact absurd hb' ((h'.apply_eq_iff_of_ne hk).1 ((hv 0).symm.trans hl)).1
    · have hb' : b' ≠ 0 := fun hb' => hb (h.eq_zero_iff.2 (h'.eq_zero_iff.1 hb'))
      obtain ⟨l, hl⟩ := exists_ne k
      rw [(h.apply_eq_iff_of_ne hl.symm).2 ⟨hb, (by simp : _ = OnePoint.map (b * ·) (sphereInv ∞))⟩,
        hi, (h'.apply_eq_iff_of_ne hl.symm).2
          ⟨hb', (by simp : _ = OnePoint.map (b' * ·) (sphereInv ∞))⟩]
  obtain ⟨v, hv⟩ := hv k
  have hv0 : 0 + v = 0 :=
    OnePoint.coe_injective (h'.injective k ((hv 0).symm.trans (h0 k)))
  induction x using OnePoint.rec with
  | infty => exact hi k
  | coe z => rw [hv, ← zero_add v, hv0, add_zero]

/-- **The polynomials and the curve are determined** by the polar map with its root vectors. -/
theorem eq_of_eval_zero (h : IsNodeMap p q b c P t j) {j' : Fin 2 → OnePoint ℂ → P.curve.carrier}
    (h' : IsNodeMap p' q' b' c' P t j') (hp : p.eval 0 = p'.eval 0) (hq : q.eval 0 = q'.eval 0) :
    p = p' ∧ q = q' ∧ b = b' ∧ c = c' := by
  obtain rfl : j = j' := funext fun k => funext fun x => h.apply_eq h' k x
  obtain rfl : b = b' := by
    by_cases hb : b = 0
    · exact hb.trans (h'.eq_zero_iff.2 (h.eq_zero_iff.1 hb)).symm
    · have h1 := (h'.coe_eq_coe_iff zero_ne_one).1
        ((h.coe_eq_coe_iff (zero_ne_one (α := Fin 2)) (z := b) (w := 1)).2 ⟨hb, mul_one b⟩)
      rw [← h1.2, mul_one]
  have h1 : p - p' = 0 := eq_zero_of_eval_add_eval_div (E := q - q') (b := b) (c := c' - c)
    (by rw [eval_sub, hp, sub_self]) fun z hz => by
      have h1 := OnePoint.coe_injective
        ((h.toFun_left z fun _ => hz).symm.trans (h'.toFun_left z fun _ => hz))
      rw [eval_sub, eval_sub]
      linear_combination h1
  have h2 : q - q' = 0 := eq_zero_of_eval_add_eval_div (E := p - p') (b := b) (c := c' - c)
    (by rw [eval_sub, hq, sub_self]) fun z hz => by
      have h1 := OnePoint.coe_injective
        ((h.toFun_right z fun _ => hz).symm.trans (h'.toFun_right z fun _ => hz))
      rw [eval_sub, eval_sub]
      linear_combination h1
  rw [sub_eq_zero] at h1 h2
  subst h1 h2
  exact ⟨rfl, rfl, rfl, add_left_cancel (OnePoint.coe_injective
    ((h.toFun_left 1 fun _ => one_ne_zero).symm.trans (h'.toFun_left 1 fun _ => one_ne_zero)))⟩

/-- **Isomorphic functions** on the curves `z w = b` are equal. -/
theorem exists_iso_iff {a a' : Fin (μ 0 - 1) → ℂ} {q q' : Fin (μ 1 - 1) → ℂ}
    {j' : Fin 2 → OnePoint ℂ → P'.curve.carrier}
    (h : IsNodeMap (polarPolynomial (μ 0) a) (polarPolynomial (μ 1) q) b c P t j)
    (h' : IsNodeMap (polarPolynomial (μ 0) a') (polarPolynomial (μ 1) q') b' c' P' t' j') :
    (∃ e : RiemannSurface.Biholomorph P.curve.carrier P'.curve.carrier, P.IsIso P' e ∧
      ∀ k, curveDeriv e.toEquiv (P.curve.mark k) (t k) = t' k) ↔
        a = a' ∧ q = q' ∧ b = b' ∧ c = c' := by
  constructor
  · rintro ⟨e, he, ht⟩
    have h0 : ∀ k (a a' : Fin (μ k - 1) → ℂ),
        (polarPolynomial (μ k) a).eval 0 = (polarPolynomial (μ k) a').eval 0 := fun k a a' => by
      rw [eval_zero_polarPolynomial (P.order_pos k), eval_zero_polarPolynomial (P.order_pos k)]
    obtain ⟨h1, h2, h3⟩ := (h.map he ht).eq_of_eval_zero h' (h0 0 _ _) (h0 1 _ _)
    exact ⟨polarPolynomial_injective h1, polarPolynomial_injective h2, h3⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact h.exists_isIso h'

end IsNodeMap

end GromovWitten
