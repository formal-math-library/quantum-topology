/-
Regular solutions of an equation of gauge theory persist for nearby values of further parameters.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.LevelNumber

/-!
# Regular solutions persist

The parameters of a problem are pairs of a parameter `l` and of a further parameter `w`, for example
a small change of the perturbation.  If for one value of `w` all solutions are regular, and if the
solutions for nearby values are compact up to gauge transformations, then all solutions for nearby
values are regular, and their classes correspond to each other.  So the number of solutions does not
change if there is at most one class.

## Main definitions

* `FurtherProofs.InstantonKnot.Persists G π z`: near `z` there is one class of solutions for each
  value of `π`.
* `FurtherProofs.InstantonKnot.Problem.IsRegularAt z`: the solution `z` is regular for a fixed
  value of the further parameter.
* `FurtherProofs.InstantonKnot.Problem.ClassesAt K w`: the classes of solutions for the value `w`.

## Main results

* `FurtherProofs.InstantonKnot.IsTranslateChart.persists`: regular solutions persist.
* `FurtherProofs.InstantonKnot.exists_finset_persists`: near a value the solutions are a finite
  covering.
* `FurtherProofs.InstantonKnot.Problem.HasSlices.eventually_nonempty_equiv`: for nearby values the
  solutions are regular and have the same classes.
* `FurtherProofs.InstantonKnot.Problem.abs_count_eq`: the number of solutions if there is at most
  one class.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

section Persists

variable {G S W : Type*} [Group G] [MulAction G S] [PseudoEMetricSpace S]

/-- **The class of `z` persists**: near `z` there is exactly one class of solutions for each value
of `π` near that at `z`. -/
structure Persists (G : Type*) [Group G] [MulAction G S] [TopologicalSpace W] (π : S → W)
    (z : S) : Prop where
  nhds_le_map : 𝓝 (π z) ≤ map π (𝓝 z)
  exists_smul_eq : ∃ V ∈ 𝓝 z, ∀ y ∈ V, ∀ y' ∈ V, π y = π y' → ∃ g : G, g • y = y'

/-- **Persisting classes are a finite covering** of the values near `w₀`, if the solutions near this
value are compact modulo the group. -/
theorem exists_finset_persists [MetricSpace W] {π : S → W} {w₀ : W} [IsIsometricSMul G S]
    (hπ : Continuous π) (hG : ∀ (g : G) y, π (g • y) = π y)
    (hcompact : ∀ y : ℕ → S, Tendsto (fun n => π (y n)) atTop (𝓝 w₀) →
      ∃ (z : S) (φ : ℕ → ℕ) (g : ℕ → G),
        StrictMono φ ∧ Tendsto (fun n => g n • y (φ n)) atTop (𝓝 z))
    (h : ∀ z, π z = w₀ → Persists G π z) :
    ∃ R : Finset S, ((∀ r ∈ R, π r = w₀) ∧ ∀ y, π y = w₀ → ∃! r, r ∈ R ∧ ∃ g : G, g • y = r) ∧
      ∀ N : S → Set S, (∀ r ∈ R, N r ∈ 𝓝 r) → ∀ᶠ w in 𝓝 w₀, ∃ f : S → S,
        (∀ r ∈ R, f r ∈ N r ∧ π (f r) = w) ∧
          ∀ y, π y = w → ∃! r, r ∈ R ∧ ∃ g : G, g • y = f r := by
  classical
  choose! V hV hV' using fun z (hz : π z = w₀) => (h z hz).exists_smul_eq
  obtain ⟨R, hR, hR'⟩ := PropertyP.Invariance.exists_finset_representatives (G := G)
    (τ := fun y => dist (π y) w₀) (a := 0) (fun g y => by rw [hG]) (hπ.dist continuous_const)
    (fun y hy => hcompact y (tendsto_const_nhds.congr fun n => (dist_eq_zero.1 (hy n)).symm))
    fun z hz => by
      have hz := dist_eq_zero.1 hz
      filter_upwards [hV z hz] with y hy h1
      rw [hz, dist_self, dist_eq_zero] at h1
      exact hV' z hz z (mem_of_mem_nhds (hV z hz)) y hy (hz.trans h1.symm)
  simp only [dist_eq_zero] at hR hR'
  refine ⟨R, ⟨hR, hR'⟩, fun N hN => ?_⟩
  -- the classes of different solutions are apart
  obtain ⟨ε, hε, hεV⟩ : ∃ ε > 0, ∀ r ∈ R, Metric.eball r ε ⊆ V r := by
    choose! e he he' using fun r (hr : r ∈ R) => EMetric.mem_nhds_iff.1 (hV r (hR r hr))
    exact ⟨R.inf e, (Finset.lt_inf_iff ENNReal.zero_lt_top).2 he, fun r hr =>
      (Metric.eball_subset_eball (Finset.inf_le hr)).trans (he' r hr)⟩
  have h1 : ∀ᶠ w in 𝓝 w₀, ∀ r ∈ R, ∃ y ∈ N r ∩ Metric.eball r (ε / 2), π y = w :=
    (Finset.eventually_all R).2 fun r hr => by
      have h2 := (h r (hR r hr)).nhds_le_map (image_mem_map (inter_mem (hN r hr)
        (Metric.eball_mem_nhds r (ENNReal.half_pos hε.ne'))))
      rwa [hR r hr] at h2
  have h2 : ∀ᶠ w in 𝓝 w₀, ∀ y, π y = w → ∃ r ∈ R, ∃ g : G, g • y ∈ V r := by
    by_contra h2
    obtain ⟨w, hw, h2⟩ := exists_seq_forall_of_frequently (not_eventually.1 h2)
    push Not at h2
    choose y hy hyV using h2
    obtain ⟨z, φ, g, hφ, hz⟩ := hcompact y (hw.congr fun n => (hy n).symm)
    have hz₀ : π z = w₀ := tendsto_nhds_unique ((hπ.tendsto z).comp hz)
      ((hw.comp hφ.tendsto_atTop).congr fun n => by simp only [Function.comp_apply, hG, hy])
    obtain ⟨r, ⟨hr, g', rfl⟩, -⟩ := hR' z hz₀
    have h3 := (((isometry_smul S g').continuous.tendsto z).comp hz).eventually
      (hV _ (hR _ hr))
    obtain ⟨n, hn⟩ := h3.exists
    exact hyV (φ n) _ hr (g' * g n) (by rwa [mul_smul])
  filter_upwards [h1, h2] with w h1 h2
  choose! f hf hfw using h1
  refine ⟨f, fun r hr => ⟨(hf r hr).1, hfw r hr⟩, fun y hy => ?_⟩
  obtain ⟨r, hr, g, hg⟩ := h2 y hy
  have hfV {r} (hr : r ∈ R) : f r ∈ V r :=
    hεV r hr (Metric.eball_subset_eball ENNReal.half_le_self (hf r hr).2)
  obtain ⟨g', hg'⟩ := hV' r (hR r hr) (g • y) hg (f r) (hfV hr) (by rw [hG, hy, hfw r hr])
  refine ⟨r, ⟨hr, g' * g, by rw [mul_smul, hg']⟩, fun s ⟨hs, k, hk⟩ => ?_⟩
  have h3 : (k * (g' * g)⁻¹) • f r = f s := by
    rw [← hg', ← mul_smul g' g y, mul_smul, inv_smul_smul, hk]
  have h4 : edist ((k * (g' * g)⁻¹) • r) s < ε := by
    refine (edist_triangle _ (f s) _).trans_lt ?_
    rw [← ENNReal.add_halves ε, ← h3, edist_smul_left, h3]
    exact ENNReal.add_lt_add (by rw [edist_comm]; exact (hf r hr).2) (hf s hs).2
  obtain ⟨m, hm⟩ := hV' s (hR s hs) _ (hεV s hs h4) s (mem_of_mem_nhds (hV s (hR s hs)))
    (by rw [hG, hR r hr, hR s hs])
  exact (hR' r (hR r hr)).unique ⟨hs, m * (k * (g' * g)⁻¹), by rw [mul_smul, hm]⟩
    ⟨hr, 1, one_smul _ _⟩

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Regular solutions persist.**  The value of `π` is a linear function of the translates, and the
linearised equation with this function is an isomorphism. -/
theorem IsTranslateChart.persists {t : X → S → Prop} {z : S} {Ψ : X → F} {U : Set X}
    (h : IsTranslateChart G t z Ψ U) (ht0 : t 0 z)
    (ht : ∀ x y y', t x y → t x y' → ∃ g : G, g • y = y') {π : S → W}
    (hG : ∀ (g : G) y, π (g • y) = π y) {q : X →L[ℝ] W} (hπ : ∀ x y, t x y → π y = π z + q x)
    (hL : ((fderiv ℝ Ψ 0).prod q).IsInvertible) : Persists G π z := by
  obtain ⟨e, he⟩ := hL
  have hΨ := (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds h.zero_mem)).hasStrictFDerivAt one_ne_zero
  have hΨ0 : Ψ 0 = 0 := by
    by_contra h0
    obtain ⟨x, hx, hx0, -⟩ :=
      (h.eventually_exists _ (hΨ.continuousAt.eventually_ne h0)).self_of_nhds
    exact hx hx0
  have h1 : HasStrictFDerivAt (fun x => (Ψ x, q x)) (e : X →L[ℝ] F × W) 0 :=
    he ▸ hΨ.prodMk q.hasStrictFDerivAt
  constructor
  · intro N hN
    have h2 := h1.map_nhds_eq_of_equiv ▸ image_mem_map
      (inter_mem (h.isOpen.mem_nhds h.zero_mem) (h.eventually_mem ht0 hN))
    have h3 : Tendsto (fun w => ((0 : F), w - π z)) (𝓝 (π z)) (𝓝 (Ψ 0, q 0)) := by
      rw [hΨ0, map_zero]
      have : Continuous fun w => ((0 : F), w - π z) := by fun_prop
      simpa using this.tendsto (π z)
    filter_upwards [h3 h2] with w ⟨x, ⟨hx, hx'⟩, hxw⟩
    obtain ⟨h5, h6⟩ := Prod.ext_iff.1 hxw
    obtain ⟨y, hy⟩ := h.exists_of_eq_zero x hx h5
    have h7 : π y = w := (hπ x y hy).trans ((congrArg (π z + ·) h6).trans (add_sub_cancel _ _))
    exact h7 ▸ hx' y hy
  · have h2 := h1.toOpenPartialHomeomorph.open_source.mem_nhds h1.mem_toOpenPartialHomeomorph_source
    refine ⟨_, h.eventually_exists _ (inter_mem h2 (h.isOpen.mem_nhds h.zero_mem)), ?_⟩
    rintro y ⟨x, hx, hx0, g, hg⟩ y' ⟨x', hx', hx0', g', hg'⟩ hy
    have h3 : π z + q x = π z + q x' := by rw [← hπ x _ hg, ← hπ x' _ hg', hG, hG, hy]
    obtain rfl : x = x' := h1.toOpenPartialHomeomorph.injOn hx.1 hx'.1
      (Prod.ext (hx0.trans hx0'.symm) (add_left_cancel h3))
    obtain ⟨k, hk⟩ := ht x _ _ hg hg'
    exact ⟨g'⁻¹ * (k * g), by rw [mul_smul, mul_smul, hk, inv_smul_smul]⟩

end Persists

section Operator

variable {Λ Λ' J Y : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- An operator which is an isomorphism for fixed values of the further parameter. -/
theorem isInvertible_prod_parameter {L : (Λ × Λ') × J →L[ℝ] Y}
    (h : (L ∘L (ContinuousLinearMap.inl ℝ Λ Λ').prodMap (.id ℝ J)).IsInvertible) :
    (L.prod (.snd ℝ Λ Λ' ∘L .fst ℝ (Λ × Λ') J)).IsInvertible := by
  obtain ⟨e, he⟩ := h
  have h1 : L.prod (.snd ℝ Λ Λ' ∘L .fst ℝ (Λ × Λ') J) =
      (ContinuousLinearEquiv.prodComm ℝ Λ' Y).toContinuousLinearMap ∘L
      ((ContinuousLinearEquiv.refl ℝ Λ').skewProd e (L ∘L .inl ℝ (Λ × Λ') J ∘L .inr ℝ Λ Λ')
        ).toContinuousLinearMap ∘L (((ContinuousLinearEquiv.prodComm ℝ Λ Λ').prodCongr (.refl ℝ J)
        ).trans (.prodAssoc ℝ Λ' Λ J)).toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun x => Prod.ext ?_ rfl
    refine Eq.trans ?_ (congrArg (· + _) (DFunLike.congr_fun he (x.1.1, x.2)).symm)
    refine Eq.trans ?_ (map_add L _ _)
    simp
  rw [h1]
  exact ContinuousLinearMap.isInvertible_equiv.comp
    (ContinuousLinearMap.isInvertible_equiv.comp ContinuousLinearMap.isInvertible_equiv)

/-- Compositions stay isomorphisms near an isomorphism. -/
theorem eventually_isInvertible_comp [CompleteSpace J] {L : Λ →L[ℝ] Y} {C : J →L[ℝ] Λ}
    (h : (L ∘L C).IsInvertible) : ∀ᶠ L' in 𝓝 L, (L' ∘L C).IsInvertible :=
  (continuous_id.clm_comp continuous_const).continuousAt.eventually h.eventually_nhds

/-- The part of an isomorphism with further equations. -/
theorem IsPart.isInvertible_prod {X₁ X F₁ F : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace X₁] [CompleteSpace F₁] [CompleteSpace Y]
    {i : X₁ →L[ℝ] X} {q : F₁ →L[ℝ] F} {L₁ : X₁ →L[ℝ] F₁} {L : X →L[ℝ] F} (h : IsPart i q L₁ L)
    {m : X →L[ℝ] Y} (hm : (L.prod m).IsInvertible) : (L₁.prod (m ∘L i)).IsInvertible := by
  obtain ⟨e, he⟩ := hm
  have he (x : X) : e x = (L x, m x) := DFunLike.congr_fun he x
  refine ⟨.ofBijective _ (LinearMap.ker_eq_bot.2 fun x x' hx => h.injective (e.injective ?_))
    (LinearMap.range_eq_top.2 fun y => ?_), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hx
    rw [he, he, ← h.apply_eq, ← h.apply_eq]
    exact Prod.ext (congrArg q h1) h2
  · have h1 := (he _).symm.trans (e.apply_symm_apply (q y.1, y.2))
    obtain ⟨x, hx, hx'⟩ := h.exists_apply_eq (congrArg Prod.fst h1)
    exact ⟨x, Prod.ext hx' ((congrArg m hx).trans (congrArg Prod.snd h1))⟩

end Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D]
  [InnerProductSpace ℝ D] {𝒯 : Theory T V D} {Λ Λ' Φ : Type*}

namespace Problem

section Classes

variable [Zero Φ] {P : Problem 𝒯 (Λ × Λ') Φ} {K : Set ((Λ × Λ') × (M → V))}

/-- The classes of the solutions in `K` for the value `w` of the further parameter. -/
abbrev ClassesAt (P : Problem 𝒯 (Λ × Λ') Φ) (K : Set ((Λ × Λ') × (M → V))) (w : Λ') : Type _ :=
  Quotient ((P.comp fun l => (l, w)).setoid {z | ((z.1, w), z.2) ∈ K})

omit [FiniteDimensional ℝ E] in
theorem mem_solutions_comp_iff {w : Λ'} {z : Λ × (M → V)} :
    z ∈ (P.comp fun l => (l, w)).solutions {z | ((z.1, w), z.2) ∈ K} ↔
      ((z.1, w), z.2) ∈ P.solutions K :=
  ⟨fun h => ⟨⟨h.1.1, h.1.2, h.1.3⟩, h.2⟩, fun h => ⟨⟨h.1.1, h.1.2, h.1.3⟩, h.2⟩⟩

end Classes

variable [FiniteDimensional ℝ D] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- **The number of solutions** if there is at most one class. -/
theorem abs_count_eq {P : Problem 𝒯 Λ Φ} {K : Set (Λ × (M → V))} {σ : Λ × (M → V) → ℤ}
    [Subsingleton (Quotient (P.setoid K))] (h : ∀ z ∈ P.solutions K, P.IsRegular z ∧ |σ z| = 1) :
    |P.count K σ| = Nat.card (Quotient (P.setoid K)) := by
  rcases isEmpty_or_nonempty (Quotient (P.setoid K)) with h' | ⟨⟨c⟩⟩
  · rw [count, finsum_of_isEmpty, abs_zero, Nat.card_of_isEmpty, Nat.cast_zero]
  · have := uniqueOfSubsingleton c
    have h1 := h _ (default : Quotient (P.setoid K)).out.2
    rw [count, finsum_unique, if_pos h1.1, h1.2, Nat.card_unique, Nat.cast_one]

variable [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']

/-- The linearised problem for parameters which depend on others. -/
private theorem IsLinearization.comp {P : Problem 𝒯 Λ Φ} {f : Λ' → Λ} {f' : Λ' →L[ℝ] Λ} {l : Λ'}
    (hf : ∀ l' (s : ℝ), f (l + s • l') = f l + s • f' l') {A : M → V}
    {L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ} (h : P.IsLinearization (f l, A) L) :
    (P.comp f).IsLinearization (l, A) (L ∘L f'.prodMap (.id ℝ _)) := by
  intro l' J w hJ y
  obtain ⟨h1, h2⟩ := h (f' l') J w hJ
  constructor
  · filter_upwards [h1] with x hx
    refine hx.congr_of_eventuallyEq (.of_forall fun s => ?_)
    change 𝒯.equation (P.metric (f (l + s • l'))) _ x + P.term (f (l + s • l')) _ x + _ = _
    rw [hf]
    rfl
  · refine h2.congr_of_eventuallyEq (.of_forall fun s => ?_)
    change P.condition (f (l + s • l')) _ = _
    rw [hf]
    rfl

variable {P : Problem 𝒯 (Λ × Λ') Φ}

/-- The solution `z` is regular for the fixed value `z.1.2` of the further parameter. -/
def IsRegularAt (P : Problem 𝒯 (Λ × Λ') Φ) (z : (Λ × Λ') × (M → V)) : Prop :=
  (P.comp fun l => (l, z.1.2)).IsRegular (z.1.1, z.2)

theorem isRegularAt_iff {z : (Λ × Λ') × (M → V)}
    {L : (Λ × Λ') × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ} (hL : P.IsLinearization z L) :
    P.IsRegularAt z ↔ (L ∘L (ContinuousLinearMap.inl ℝ Λ Λ').prodMap (.id ℝ _)).IsInvertible := by
  have h1 := hL.comp (f := fun l => (l, z.1.2)) (f' := .inl ℝ Λ Λ') (l := z.1.1) fun l s =>
    Prod.ext rfl (by simp)
  exact ⟨fun ⟨L', hL', hi⟩ => h1.eq hL' ▸ hi, fun hi => ⟨_, h1, hi⟩⟩

variable {X Y S G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {W : SliceSpaces 𝒯 (Λ × Λ') X Y} [PseudoEMetricSpace S] [Group G]
  [MulAction G S] {K : Set ((Λ × Λ') × (M → V))} {f : S → (Λ × Λ') × (M → V)}
  (h : P.HasSlices W K G f)
include h

private theorem HasSlices.nonempty_equiv {w : Λ'} {R : Finset S} {k : S → S}
    (hR : ∀ r ∈ R, (f (k r)).1.2 = w)
    (hR' : ∀ y, (f y).1.2 = w → ∃! r, r ∈ R ∧ ∃ g : G, g • y = k r) :
    Nonempty (R ≃ P.ClassesAt K w) := by
  let φ (r : R) : P.ClassesAt K w := ⟦⟨((f (k r)).1.1, (f (k r)).2), mem_solutions_comp_iff.2 (by
    have := h.mem_solutions (k r)
    rwa [← hR r r.2])⟩⟧
  refine ⟨.ofBijective φ ⟨fun r r' hr => ?_, fun c => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := Quotient.exact hr
    obtain ⟨g, hg⟩ := h.exists_smul_eq_iff (y := k r) (y' := k r').2
      ⟨Prod.ext h1 ((hR r r.2).trans (hR r' r'.2).symm), h2⟩
    exact Subtype.ext ((hR' (k r) (hR r r.2)).unique ⟨r.2, 1, one_smul _ _⟩ ⟨r'.2, g, hg⟩)
  · induction c using Quotient.inductionOn with
    | _ z =>
      have h1 := mem_solutions_comp_iff.1 z.2
      rw [← h.range_eq] at h1
      obtain ⟨y, hy⟩ := h1
      obtain ⟨r, ⟨hr, hg⟩, -⟩ := hR' y (by rw [hy])
      obtain ⟨h2, h3⟩ := h.exists_smul_eq_iff.1 hg
      rw [hy] at h2 h3
      exact ⟨⟨r, hr⟩, Quotient.sound
        ⟨congrArg (fun l : Λ × Λ' => l.1) h2.symm, 𝒯.equivalence.symm h3⟩⟩

/-- The further parameter is continuous on a space of solutions. -/
private theorem HasSlices.continuous_parameter : Continuous fun y => (f y).1.2 := by
  refine continuous_iff_continuousAt.2 fun z N hN => ?_
  obtain ⟨Ψ, U, hΨ⟩ := h.exists_isSlice z
  have h1 : Tendsto (fun x : (Λ × Λ') × X => (f z).1.2 + x.1.2) (𝓝 0) (𝓝 (f z).1.2) := by
    have : Continuous fun x : (Λ × Λ') × X => (f z).1.2 + x.1.2 := by fun_prop
    simpa using this.tendsto 0
  refine (hΨ.eventually_exists _ (h1 hN)).mono fun y hy => ?_
  obtain ⟨x, hx, -, g, hg⟩ := hy
  show (f y).1.2 ∈ N
  rw [← h.fst_smul g, hg.fst_eq]
  exact hx

section Persists

variable [CompleteSpace Λ] [CompleteSpace Λ'] [CompleteSpace Φ] [CompleteSpace X] [CompleteSpace Y]
  [BoundarylessManifold I M]

/-- **Regular solutions persist** for nearby values of the further parameter. -/
theorem HasSlices.persists {z : S} (hz : P.IsRegularAt (f z)) :
    Persists G (fun y => (f y).1.2) z := by
  obtain ⟨Ψ, U, hΨ⟩ := h.exists_isSlice z
  exact hΨ.toIsTranslateChart.persists (by
      rw [Prod.fst_zero, Prod.snd_zero, map_zero]
      exact Theory.isTranslate_zero _)
    (fun x y y' h1 h2 => h.exists_smul_eq (h1.eq h2)) (fun g y => by rw [h.fst_smul])
    (q := (.snd ℝ Λ Λ' ∘L .fst ℝ (Λ × Λ') _) ∘L (ContinuousLinearMap.id ℝ _).prodMap W.variation)
    (fun x y hy => by rw [hy.fst_eq]; rfl)
    (hΨ.isPart.isInvertible_prod (isInvertible_prod_parameter
      ((isRegularAt_iff hΨ.isLinearization).1 hz)))

end Persists

variable [CompleteSpace Λ] (hG : ∀ z ∈ P.solutions K, ∀ z' ∈ P.solutions K, z.1 = z'.1 →
  𝒯.IsGaugeEquivalent z.2 z'.2 → P.IsRegularAt z → P.IsRegularAt z')
include hG

/-- Solutions near a regular one are regular. -/
theorem HasSlices.eventually_isRegularAt {z : S} (hz : P.IsRegularAt (f z)) :
    ∀ᶠ y in 𝓝 z, P.IsRegularAt (f y) := by
  obtain ⟨Ψ, U, hΨ⟩ := h.exists_isSlice z
  have h1 := eventually_isInvertible_comp ((isRegularAt_iff hΨ.isLinearization).1 hz)
  refine (hΨ.eventually_exists _ (hΨ.eventually_linearization_mem _ h1)).mono fun y hy => ?_
  obtain ⟨x, hx, hx0, g, hg⟩ := hy
  obtain ⟨Ψ', U', hΨ'⟩ := h.exists_isSlice (g • y)
  obtain ⟨h2, h3⟩ := h.exists_smul_eq_iff.1 ⟨g, rfl⟩
  exact hG _ (h.mem_solutions _) _ (h.mem_solutions y) h2.symm (𝒯.equivalence.symm h3)
    ((isRegularAt_iff hΨ'.isLinearization).2 (hx hx0 _ hg))

/-- **Regular problems near a regular one.**  If the solutions for the value `w₀` are regular, and
if the solutions for nearby values are compact, then for nearby values the solutions are regular and
have the same classes. -/
theorem HasSlices.eventually_nonempty_equiv [CompleteSpace Λ'] [CompleteSpace Φ] [CompleteSpace X]
    [CompleteSpace Y] [BoundarylessManifold I M] [IsIsometricSMul G S] {w₀ : Λ'}
    (hcompact : ∀ y : ℕ → S, Tendsto (fun n => (f (y n)).1.2) atTop (𝓝 w₀) →
      ∃ (z : S) (φ : ℕ → ℕ) (g : ℕ → G),
        StrictMono φ ∧ Tendsto (fun n => g n • y (φ n)) atTop (𝓝 z))
    (hreg : ∀ z ∈ P.solutions K, z.1.2 = w₀ → P.IsRegularAt z) :
    ∀ᶠ w in 𝓝 w₀, (∀ z ∈ P.solutions K, z.1.2 = w → P.IsRegularAt z) ∧
      Nonempty (P.ClassesAt K w₀ ≃ P.ClassesAt K w) := by
  have hr {z} (hz : (f z).1.2 = w₀) := hreg (f z) (h.mem_solutions z) hz
  obtain ⟨R, ⟨hR, hR'⟩, hN⟩ := exists_finset_persists (G := G) (π := fun y => (f y).1.2) (w₀ := w₀)
    h.continuous_parameter (fun g y => by rw [h.fst_smul]) hcompact fun z hz => h.persists (hr hz)
  obtain ⟨e⟩ := h.nonempty_equiv (k := id) hR hR'
  filter_upwards [hN (fun _ => {y | P.IsRegularAt (f y)}) fun r hr' =>
    h.eventually_isRegularAt hG (hr (hR r hr'))] with w ⟨k, hk, hk'⟩
  obtain ⟨e'⟩ := h.nonempty_equiv (fun r hr => (hk r hr).2) hk'
  refine ⟨fun z hz hzw => ?_, ⟨e.symm.trans e'⟩⟩
  rw [← h.range_eq] at hz
  obtain ⟨y, rfl⟩ := hz
  obtain ⟨r, ⟨hr, hg⟩, -⟩ := hk' y hzw
  obtain ⟨h2, h3⟩ := h.exists_smul_eq_iff.1 hg
  exact hG _ (h.mem_solutions _) _ (h.mem_solutions y) h2.symm (𝒯.equivalence.symm h3) (hk r hr).1

end Problem

end FurtherProofs.InstantonKnot
