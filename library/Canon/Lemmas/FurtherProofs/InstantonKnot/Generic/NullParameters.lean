/-
Parameters with a degenerate solution form a null set.
-/
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Null sets of parameters

A family of solutions with parameters in an inner product space, in which every sequence of
solutions near a given one has limits of difference quotients, and in which these limits form an
isotropic space: the parameters of degenerate solutions form a null set. This is Sard's theorem for
Lagrangian families, without a chart on the space of solutions.

## Main results

* `FurtherProofs.InstantonKnot.exists_forall_add_smul_eq_zero`: an isotropic space is the graph
  of a map in some direction.
* `FurtherProofs.InstantonKnot.measure_image_eq_zero`: the null set.
-/

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Isotropic spaces are graphs**: on an isotropic space some sum of the two projections is
injective. -/
theorem exists_forall_add_smul_eq_zero (W : Submodule ℝ (V × V))
    (hW : ∀ p ∈ W, ∀ q ∈ W, ⟪p.1, q.2⟫ = ⟪q.1, p.2⟫) :
    ∃ t : ℕ, ∀ p ∈ W, p.1 + (t : ℝ) • p.2 = 0 → p = 0 := by
  by_contra! h
  choose p hp hp0 hne using h
  have h1 (t : ℕ) : (p t).1 = -((t : ℝ) • (p t).2) := eq_neg_of_add_eq_zero_left (hp0 t)
  have h2 (t : ℕ) : (p t).2 ≠ 0 := fun h => hne t (Prod.ext (by rw [h1, h]; simp) h)
  have h3 : Pairwise fun s t : ℕ => ⟪(p s).2, (p t).2⟫ = 0 := fun s t hst => by
    have h := hW _ (hp s) _ (hp t)
    rw [h1, h1 t, inner_neg_left, inner_neg_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm (p s).2 (p t).2] at h
    have h4 : ((s : ℝ) - t) * ⟪(p s).2, (p t).2⟫ = 0 := by linarith
    exact (mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 (Nat.cast_injective.ne hst))
  exact not_finite_iff_infinite.2 inferInstance
    (linearIndependent_of_ne_zero_of_inner_eq_zero h2 h3).finite

/-- The limits of difference quotients of `c` and `d` along sequences that tend to `x`, up to the
relation `R`, lie in the space `W` and do not vanish. -/
def HasQuotients {X : Type*} [PseudoMetricSpace X] (R : X → X → Prop) (c d : X → V) (x : X)
    (W : Submodule ℝ (V × V)) : Prop :=
  ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → (∀ n, ¬R (u n) x) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (y : ℕ → X) (δ : ℕ → ℝ) (K : ℝ), ∃ p ∈ W, p ≠ 0 ∧
      (∀ᶠ n in atTop, R (u (φ n)) (y n) ∧ 0 < δ n ∧ dist (y n) x ≤ K * δ n) ∧
      Tendsto (fun n => (δ n)⁻¹ • (c (u (φ n)) - c x)) atTop (𝓝 p.1) ∧
      Tendsto (fun n => (δ n)⁻¹ • (d (u (φ n)) - d x)) atTop (𝓝 p.2)

variable {X : Type*} [PseudoMetricSpace X] {R : X → X → Prop} {c d : X → V} {x : X}
  {W : Submodule ℝ (V × V)} {t : ℝ}

omit [FiniteDimensional ℝ V] in
/-- Near `x` the values of `c + t d` control the distance to `x`, up to the relation. -/
theorem HasQuotients.exists_dist_le (h : HasQuotients R c d x W)
    (ht : ∀ p ∈ W, p.1 + t • p.2 = 0 → p = 0) :
    ∃ k : ℕ, ∀ x', dist x' x < 1 / (k + 1 : ℝ) →
      ∃ y, R x' y ∧ dist y x ≤ k * ‖c x' + t • d x' - (c x + t • d x)‖ := by
  by_contra! hk
  choose u hu hu' using hk
  have hux : Tendsto u atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero
    (fun _ => dist_nonneg) (fun n => (hu n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ, hφ, y, δ, K, p, hp, hp0, hy, h1, h2⟩ := h u hux fun n hn =>
    ((hu' n x hn).trans_le (dist_self x).le).not_ge (by positivity)
  refine hp0 (ht p hp (norm_eq_zero.1 (tendsto_nhds_unique (h1.add (h2.const_smul t)).norm ?_)))
  have h3 : Tendsto (fun n => K / (φ n : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat K).comp hφ.tendsto_atTop
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h3
  filter_upwards [eventually_gt_atTop 0, hy] with n hn ⟨hR, hδ, hd⟩
  have hφn : 0 < (φ n : ℝ) := Nat.cast_pos.2 (hn.trans_le (hφ.id_le n))
  have h4 : (φ n : ℝ) * ‖c (u (φ n)) + t • d (u (φ n)) - (c x + t • d x)‖ < K * δ n :=
    (hu' (φ n) (y n) hR).trans_le hd
  have h5 : (δ n)⁻¹ • (c (u (φ n)) - c x) + t • (δ n)⁻¹ • (d (u (φ n)) - d x) =
      (δ n)⁻¹ • (c (u (φ n)) + t • d (u (φ n)) - (c x + t • d x)) := by module
  rw [h5, norm_smul, norm_inv, Real.norm_of_nonneg hδ.le, le_div_iff₀ hφn, inv_mul_eq_div,
    div_mul_eq_mul_div, div_le_iff₀ hδ, mul_comm _ (φ n : ℝ)]
  exact h4.le

/-- **The derivative along a piece**: if the values of `c + t d` control the distance, then `c` is a
differentiable function of them, and its derivative kills the `d`-part of a degenerate direction. -/
theorem HasQuotients.exists_hasFDerivWithinAt (h : HasQuotients R c d x W)
    (hR : ∀ x y, R x y → c x = c y ∧ d x = d y) (ht : ∀ p ∈ W, p.1 + t • p.2 = 0 → p = 0) {v : V}
    (hv : v ≠ 0) (hvW : (0, v) ∈ W) {Z : Set X} {k : ℕ} (hx : x ∈ Z)
    (hZ : ∀ x' ∈ Z, ∃ y, R x' y ∧ dist y x ≤ k * ‖c x' + t • d x' - (c x + t • d x)‖) {f : V → V}
    (hf : ∀ x' ∈ Z, f (c x' + t • d x') = c x') :
    ∃ f' : V →L[ℝ] V, f'.det = 0 ∧
      HasFDerivWithinAt f f' ((fun x => c x + t • d x) '' Z) (c x + t • d x) := by
  set S : W →ₗ[ℝ] V := (LinearMap.fst ℝ V V + t • LinearMap.snd ℝ V V) ∘ₗ W.subtype
  have hS (p : W) : S p = p.1.1 + t • p.1.2 := rfl
  obtain ⟨T, hT⟩ := S.exists_leftInverse_of_injective <| LinearMap.ker_eq_bot'.2 fun p hp =>
    Subtype.ext (ht p.1 p.2 hp)
  set f' : V →L[ℝ] V := (LinearMap.fst ℝ V V ∘ₗ W.subtype ∘ₗ T).toContinuousLinearMap
  have hf' (p : V × V) (hp : p ∈ W) : f' (p.1 + t • p.2) = p.1 :=
    congrArg (fun q : W => q.1.1) (LinearMap.congr_fun hT ⟨p, hp⟩)
  refine ⟨f', ?_, ?_⟩
  · have h1 : f' (t • v) = 0 := by simpa using hf' _ hvW
    have h2 : t • v ≠ 0 := fun h0 => hv (Prod.ext_iff.1 (ht _ hvW (by simpa using h0))).2
    exact LinearMap.det_eq_zero_iff_ker_ne_bot.2 fun h3 => h2 ((LinearMap.ker_eq_bot'.1 h3) _ h1)
  · rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    by_contra! hcon
    obtain ⟨ε, hε, hcon⟩ := hcon
    obtain ⟨s, hs, hs'⟩ := exists_seq_forall_of_frequently (hcon.and_eventually self_mem_nhdsWithin)
    choose hs1 z hz hzs using hs'
    simp only [← hzs, hf _ hx, hf _ (hz _)] at hs1
    choose y hy hyx using fun n => hZ (z n) (hz n)
    have hc (n) := (hR _ _ (hy n)).1
    have hd (n) := (hR _ _ (hy n)).2
    simp only [hc, hd] at hs1 hyx hzs
    have h0 : Tendsto (fun n => c (y n) + t • d (y n) - (c x + t • d x)) atTop (𝓝 0) := by
      simpa [hzs] using (tendsto_nhdsWithin_iff.1 hs).1.sub_const (c x + t • d x)
    have hyx' : Tendsto y atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.2 <|
      squeeze_zero (fun _ => dist_nonneg) hyx (by simpa using h0.norm.const_mul (k : ℝ))
    obtain ⟨φ, hφ, y', δ, K, p, hp, hp0, hy', h1, h2⟩ := h y hyx' fun n hn => by
      have h3 := hs1 n
      rw [(hR _ _ hn).1, (hR _ _ hn).2] at h3
      simp at h3
    have h3 := h1.add (h2.const_smul t)
    have h4 : Tendsto (fun n => (δ n)⁻¹ • (c (y (φ n)) - c x) - f' ((δ n)⁻¹ • (c (y (φ n)) - c x) +
        t • (δ n)⁻¹ • (d (y (φ n)) - d x))) atTop (𝓝 0) := by
      have h5 := h1.sub ((f'.continuous.tendsto _).comp h3)
      rwa [hf' p hp, sub_self] at h5
    refine hp0 (ht p hp (norm_le_zero_iff.1 (le_of_mul_le_mul_left (a := ε) ?_ hε)))
    rw [mul_zero, ← norm_zero (E := V)]
    refine le_of_tendsto_of_tendsto (h3.norm.const_mul ε) h4.norm ?_
    filter_upwards [hy'] with n hn
    have hδ := inv_pos.2 hn.2.1
    have h5 : (δ n)⁻¹ • (c (y (φ n)) - c x) + t • (δ n)⁻¹ • (d (y (φ n)) - d x) =
        (δ n)⁻¹ • (c (y (φ n)) + t • d (y (φ n)) - (c x + t • d x)) := by module
    rw [h5, map_smul, ← smul_sub, norm_smul, norm_smul, Real.norm_of_nonneg hδ.le, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hs1 (φ n)).le hδ.le

variable [MeasurableSpace V] [BorelSpace V] {C : Set X}

/-- **Parameters with a degenerate solution form a null set.** -/
theorem measure_image_eq_zero [SecondCountableTopology X] (μ : Measure V) [μ.IsAddHaarMeasure]
    (hc : Continuous c) (hR : ∀ x y, R x y → c x = c y ∧ d x = d y)
    (W : X → Submodule ℝ (V × V)) (hW : ∀ x ∈ C, ∀ p ∈ W x, ∀ q ∈ W x, ⟪p.1, q.2⟫ = ⟪q.1, p.2⟫)
    (h0 : ∀ x ∈ C, ∃ v : V, v ≠ 0 ∧ (0, v) ∈ W x) (hq : ∀ x ∈ C, HasQuotients R c d x (W x)) :
    μ (c '' C) = 0 := by
  set G : ℕ → X → V := fun t x => c x + (t : ℝ) • d x
  have hG (t : ℕ) {x y : X} (h : R x y) : G t x = G t y := by
    simp only [G, hR x y h]
  -- the pieces
  set Y : ℕ → ℕ → Set X := fun t k => {x ∈ C | (∀ p ∈ W x, p.1 + (t : ℝ) • p.2 = 0 → p = 0) ∧
    ∀ x', dist x' x < 1 / (k + 1 : ℝ) → ∃ y, R x' y ∧ dist y x ≤ k * ‖G t x' - G t x‖}
  have hY : C ⊆ ⋃ t, ⋃ k, Y t k := fun x hx => by
    obtain ⟨t, ht⟩ := exists_forall_add_smul_eq_zero (W x) (hW x hx)
    obtain ⟨k, hk⟩ := (hq x hx).exists_dist_le ht
    exact mem_iUnion₂.2 ⟨t, k, hx, ht, hk⟩
  refine measure_mono_null (image_mono hY) ?_
  simp only [image_iUnion, measure_iUnion_null_iff]
  intro t k
  have hk0 : (0 : ℝ) < 1 / (k + 1 : ℝ) / 2 := by positivity
  obtain ⟨s, hs, hsu⟩ := TopologicalSpace.countable_cover_nhds fun q : X =>
    Metric.ball_mem_nhds q hk0
  have hcov : Y t k ⊆ ⋃ q ∈ s, Y t k ∩ Metric.ball q (1 / (k + 1 : ℝ) / 2) := by
    rw [← inter_iUnion₂, hsu, inter_univ]
  refine measure_mono_null (image_mono hcov) ?_
  simp only [image_iUnion]
  refine (measure_biUnion_null_iff hs).2 fun q _ => ?_
  set Z := Y t k ∩ Metric.ball q (1 / (k + 1 : ℝ) / 2)
  have hZ : ∀ x ∈ Z, ∀ x' ∈ Z, ∃ y, R x' y ∧ dist y x ≤ k * ‖G t x' - G t x‖ :=
    fun x hx x' hx' => hx.1.2.2 x' <| (dist_triangle_right x' x q).trans_lt <| by
      linarith [Metric.mem_ball.1 hx.2, Metric.mem_ball.1 hx'.2]
  -- on a piece `c` is a function of `G t`
  have hf : ∀ x ∈ Z, ∀ x' ∈ Z, G t x' = G t x → c x' = c x := fun x hx x' hx' h => by
    obtain ⟨y, hy, hd⟩ := hZ x hx x' hx'
    rw [h, sub_self, norm_zero, mul_zero] at hd
    rw [(hR x' y hy).1]
    exact ((Metric.inseparable_iff.2 (hd.antisymm dist_nonneg)).map hc).eq
  have hfac : Function.FactorsThrough (fun z : Z => c z) fun z : Z => G t z :=
    fun z z' h => hf z' z'.2 z z.2 h
  set f : V → V := Function.extend (fun z : Z => G t z) (fun z : Z => c z) 0
  have hfc (z) (hz : z ∈ Z) : f (G t z) = c z := hfac.extend_apply 0 ⟨z, hz⟩
  have hd : ∀ v ∈ G t '' Z, ∃ f' : V →L[ℝ] V, f'.det = 0 ∧ HasFDerivWithinAt f f' (G t '' Z) v := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨v, hv, hvW⟩ := h0 x hx.1.1
    exact (hq x hx.1.1).exists_hasFDerivWithinAt hR hx.1.2.1 hv hvW hx (hZ x hx) hfc
  choose! f' hf0 hf' using hd
  have himage : f '' (G t '' Z) = c '' Z := by
    rw [image_image]
    exact image_congr hfc
  exact himage ▸ addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ hf' hf0

end FurtherProofs.InstantonKnot
