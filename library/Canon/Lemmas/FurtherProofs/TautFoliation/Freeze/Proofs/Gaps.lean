/-
Times when orbits are off thin slabs and off small closed sets.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Freeze.Proofs.ReebField
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.SteepClock

/-!
# Gaps between slabs and small sets

On a closed three-manifold finitely many steep charts of a field are given.  The orbits cross their
slabs, so if the slabs are thin, every orbit is soon off them for some time.  If the field has no
zeros, every orbit soon leaves any finite family of small disjoint closed sets.

## Main results

* `FurtherProofs.TautFoliation.exists_thin_slabs`: thin slabs leave gaps;
* `FurtherProofs.TautFoliation.exists_forall_notMem`: small closed sets leave gaps.
-/

noncomputable section

open Set Filter Topology
open Canon Canon.MorseDynamics
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [T2Space M] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {e : M → E} {X : M → Space} {c : ℝ}

/-- The slabs of a steep chart are closed. -/
theorem IsSteepChart.isClosed_slab {χ : OpenPartialHomeomorph M Space}
    (hχ : IsSteepChart X α e c χ) {a b : ℝ} (ha : -4 ≤ a) (hb : b ≤ 4) :
    IsClosed (slab χ a b) := by
  have hc : ∀ l, Continuous fun y : Space => y l := fun l => by fun_prop
  set K : Set Space := {y | |y 0| ≤ 3 / 2 ∧ |y 1| ≤ 3 / 2 ∧ y 2 ∈ Icc a b}
  have hb2 : ∀ y ∈ K, |y 2| ≤ 4 := fun y hy => abs_le.2 ⟨ha.trans hy.2.2.1, hy.2.2.2.trans hb⟩
  have hK : IsCompact K := by
    refine (isCompact_closedBall (0 : Space) 5).of_isClosed_subset
      ((isClosed_le (hc 0).abs continuous_const).inter ((isClosed_le (hc 1).abs
        continuous_const).inter (isClosed_Icc.preimage (hc 2)))) fun y hy => ?_
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg (y 0), abs_nonneg (y 1), abs_nonneg (y 2), hy.1, hy.2.1, hb2 y hy]
  have hKt : K ⊆ χ.target := fun y hy => hχ.subset_target
    ⟨hy.1.trans (by norm_num), hy.2.1.trans (by norm_num), hb2 y hy⟩
  have h : slab χ a b = χ.symm '' K := by
    ext x
    constructor
    · exact fun hx => ⟨χ x, hx.2, χ.left_inv hx.1⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨χ.map_target (hKt hy), ?_⟩
      rwa [χ.right_inv (hKt hy)]
  rw [h]
  exact (hK.image_of_continuousOn (χ.continuousOn_symm.mono hKt)).isClosed

variable [CompactSpace M] [IsManifold (𝓡 3) ∞ M] {φ : ℝ → M → M}

/-- **Thin slabs leave gaps**: every orbit is off them for some time soon. -/
theorem exists_thin_slabs (hφ : IsFlowOf φ X) {n : ℕ} {χ : Fin n → OpenPartialHomeomorph M Space}
    (hχ : ∀ i, IsSteepChart X α e c (χ i)) {a b : Fin n → ℝ} (ha : ∀ i, 2 < a i)
    (hab : ∀ i, a i < b i) (hb : ∀ i, b i < 3) {θ : ℝ} (hθ : 0 < θ) :
    ∃ a' b' : Fin n → ℝ, (∀ i, a i < a' i ∧ a' i < b' i ∧ b' i < b i) ∧ ∃ κ > 0, ∀ x, ∃ s,
      0 ≤ s ∧ s + κ ≤ θ ∧ ∀ t ∈ Icc s (s + κ), ∀ i, φ t x ∉ slab (χ i) (a' i) (b' i) := by
  have hflow : Continuous fun p : ℝ × M => φ p.1 p.2 := hφ.contMDiff.continuous
  set m : Fin n → ℝ := fun i => (a i + b i) / 2
  have hm i : 2 < m i ∧ m i < 3 := by
    constructor <;> simp only [m] <;> linarith [ha i, hab i, hb i]
  have hcl i {ε : ℝ} (hε : ε ≤ 1) : IsClosed (slab (χ i) (m i - ε) (m i + ε)) :=
    (hχ i).isClosed_slab (by linarith [hm i]) (by linarith [hm i])
  -- an orbit is soon off the middle sections
  have h1 x i : ∀ᶠ s in 𝓝[>] 0, φ s x ∉ slab (χ i) (m i - 0) (m i + 0) := by
    by_cases hx : x ∈ slab (χ i) (m i - 0) (m i + 0)
    · obtain ⟨k, hk, hkX⟩ := (hχ i).exists_vertical
      have h0 : φ 0 x ∈ (χ i).source := (hφ.map_zero x).symm ▸ hx.1
      have h2 : HasDerivAt (fun s => χ i (φ s x) 2) k 0 := by
        have h3 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (RimField.hasDerivAt_chart (hχ i).mem_maximalAtlas hφ h0)
        refine h3.congr_deriv ((congrArg (fun y : Space => y 2) (hkX _ h0)).trans (by simp))
      refine ((h2.eventually_ne hk.ne' (c := m i)).filter_mono
        (nhdsWithin_mono _ fun s hs => hs.ne')).mono fun s hs h => hs ?_
      exact le_antisymm (by simpa using h.2.2.2.2) (by simpa using h.2.2.2.1)
    · have h2 : ContinuousAt (fun s => φ s x) 0 :=
        (hflow.comp (continuous_id.prodMk continuous_const)).continuousAt
      exact (h2.eventually ((hcl i zero_le_one).isOpen_compl.mem_nhds
        (show φ 0 x ∈ _ from (hφ.map_zero x).symm ▸ hx))).filter_mono nhdsWithin_le_nhds
  have h2 i p (hp : p ∉ slab (χ i) (m i - 0) (m i + 0)) :
      ∀ᶠ q : ℝ × M in 𝓝 (0, p), q.2 ∉ slab (χ i) (m i - q.1) (m i + q.1) := by
    obtain ⟨ε, hε, hpε⟩ : ∃ ε ∈ Ioc (0 : ℝ) 1, p ∉ slab (χ i) (m i - ε) (m i + ε) := by
      by_contra! h
      have h3 := h 1 ⟨one_pos, le_rfl⟩
      have h4 : ∀ ε > 0, m i - 0 ≤ χ i p 2 + ε ∧ χ i p 2 ≤ m i + 0 + ε := fun ε hε => by
        have h5 := (h (min ε 1) ⟨lt_min hε one_pos, min_le_right _ _⟩).2.2.2
        constructor <;> linarith [h5.1, h5.2, min_le_left ε 1]
      exact hp ⟨h3.1, h3.2.1, h3.2.2.1, le_of_forall_pos_le_add fun ε hε => (h4 ε hε).1,
        le_of_forall_pos_le_add fun ε hε => (h4 ε hε).2⟩
    filter_upwards [prod_mem_nhds (Iic_mem_nhds hε.1) ((hcl i hε.2).isOpen_compl.mem_nhds hpε)]
      with q hq h
    exact hq.2 ⟨h.1, h.2.1, h.2.2.1, by linarith [h.2.2.2.1, mem_Iic.1 hq.1],
      by linarith [h.2.2.2.2, mem_Iic.1 hq.1]⟩
  have h3 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ univ, ∃ s, 0 ≤ s ∧ s + ε ≤ θ ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ i,
      φ (s + ε * u) x ∉ slab (χ i) (m i - ε) (m i + ε) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
    obtain ⟨s, hs, hsθ⟩ := ((eventually_all.2 (h1 x)).and (Ioo_mem_nhdsGT hθ)).exists
    have h4 : ∀ᶠ z : ℝ × M in 𝓝 (0, x), ∀ u ∈ Icc (0 : ℝ) 1, ∀ i,
        φ (s + z.1 * u) z.2 ∉ slab (χ i) (m i - z.1) (m i + z.1) := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun u _ =>
        eventually_all.2 fun i => ?_
      have h5 : ContinuousAt (fun z : (ℝ × M) × ℝ => (z.1.1, φ (s + z.1.1 * z.2) z.1.2))
          ((0, x), u) :=
        ((continuous_fst.comp continuous_fst).prodMk (hflow.comp ((continuous_const.add
          ((continuous_fst.comp continuous_fst).mul continuous_snd)).prodMk
            (continuous_snd.comp continuous_fst)))).continuousAt
      exact h5.eventually (p := fun q : ℝ × M => q.2 ∉ slab (χ i) (m i - q.1) (m i + q.1))
        (by simpa using h2 i _ (hs i))
    filter_upwards [h4, continuous_fst.continuousAt.eventually
      (Iio_mem_nhds (show ((0 : ℝ), x).1 < θ - s by linarith [hsθ.2]))] with z hz hzθ
    exact ⟨s, hsθ.1.le, by linarith, hz⟩
  have h4 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i, ε < (b i - a i) / 2 := eventually_all.2 fun i =>
    Iio_mem_nhds (half_pos (sub_pos.2 (hab i)))
  obtain ⟨ε, ⟨h3, h4⟩, hε⟩ := (((h3.and h4).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi 0))).exists
  have hε : 0 < ε := hε
  refine ⟨fun i => m i - ε, fun i => m i + ε, fun i => ?_, ε, hε, fun x => ?_⟩
  · have h5 := h4 i
    refine ⟨?_, by linarith, ?_⟩ <;> simp only [m] <;> linarith
  · obtain ⟨s, hs, hsθ, h⟩ := h3 x (mem_univ x)
    refine ⟨s, hs, hsθ, fun t ht i => ?_⟩
    have h6 := h ((t - s) / ε) ⟨div_nonneg (by linarith [ht.1]) hε.le, by
      rw [div_le_one hε]
      linarith [ht.2]⟩ i
    rwa [mul_div_cancel₀ _ hε.ne', add_sub_cancel] at h6

/-- There is a short time after which no orbit is back. -/
theorem exists_forall_flow_ne (hφ : IsFlowOf φ X) (hX : ∀ x, X x ≠ 0) {κ : ℝ} (hκ : 0 < κ) :
    ∃ t ∈ Ioo 0 κ, ∀ x, φ t x ≠ x := by
  have hflow : Continuous fun p : ℝ × M => φ p.1 p.2 := hφ.contMDiff.continuous
  have h1 x : ∃ s, φ s x ≠ x := by
    by_contra! h
    have h2 := (hφ.isIntegralCurve x 0).mfderiv
    rw [show (fun t => φ t x) = fun _ => x from funext h, mfderiv_const] at h2
    exact hX x ((one_smul ℝ _).symm.trans (DFunLike.congr_fun h2 (1 : ℝ)).symm)
  have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ univ, 0 < t → φ t x ≠ x := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
    obtain ⟨s, hs⟩ := h1 x
    -- the multiples of a short time come near to `s`
    have h3 : Tendsto (fun t => s - t * Int.fract (s / t)) (𝓝 0) (𝓝 (s - 0)) := by
      refine tendsto_const_nhds.sub (squeeze_zero_norm (fun t => ?_) tendsto_norm_zero)
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (by
        rw [Real.norm_of_nonneg (Int.fract_nonneg _)]
        exact (Int.fract_lt_one _).le)
    have h4 : Tendsto (fun z : ℝ × M => (φ (s - z.1 * Int.fract (s / z.1)) z.2, z.2)) (𝓝 (0, x))
        (𝓝 (φ s x, x)) := by
      have h5 := continuous_snd.tendsto ((0 : ℝ), x)
      rw [sub_zero] at h3
      exact ((hflow.tendsto (s, x)).comp
        ((h3.comp (continuous_fst.tendsto ((0 : ℝ), x))).prodMk_nhds h5)).prodMk_nhds h5
    filter_upwards [h4.eventually (isClosed_diagonal.isOpen_compl.mem_nhds hs)] with z hz hz0 h
    have hp : Function.Periodic (fun s => φ s z.2) z.1 := fun s => by
      simp only
      rw [hφ.map_add, h]
    have h5 : s - z.1 * Int.fract (s / z.1) = ⌊s / z.1⌋ * z.1 := by
      rw [Int.fract, mul_sub, mul_div_cancel₀ _ hz0.ne']
      ring
    exact hz (h5 ▸ (hp.int_mul_eq _).trans (hφ.map_zero _))
  obtain ⟨t, h, ht⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hκ)).exists
  exact ⟨t, ht, fun x => h x (mem_univ x) ht.1⟩

omit [NormedSpace ℝ E] in
/-- **Small closed sets leave gaps**, if the field has no zeros. -/
theorem exists_forall_notMem (hφ : IsFlowOf φ X) (hX : ∀ x, X x ≠ 0) (he : Continuous e)
    (hei : Function.Injective e) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ > 0, ∀ (N : ℕ) (S : Fin N → Set M), (∀ i, IsClosed (S i)) →
      (∀ i, ∀ x ∈ S i, ∀ y ∈ S i, dist (e x) (e y) ≤ δ) →
        (Pairwise fun i j => Disjoint (S i) (S j)) → ∀ x, ∃ t ∈ Icc 0 κ, ∀ i, φ t x ∉ S i := by
  have hflow : Continuous fun p : ℝ × M => φ p.1 p.2 := hφ.contMDiff.continuous
  obtain ⟨τ, hτ, h⟩ := exists_forall_flow_ne hφ hX hκ
  obtain ⟨δ, hδ, h1⟩ := isCompact_univ.exists_forall_le'
    (f := fun x => dist (e (φ τ x)) (e x)) (a := 0) (by
      have := he.comp (hflow.comp (continuous_const.prodMk continuous_id) :
        Continuous fun x => φ τ x)
      exact (this.dist he).continuousOn) fun x _ => dist_pos.2 (hei.ne (h x))
  refine ⟨δ / 2, half_pos hδ, fun N S hS hSδ hd x => ?_⟩
  by_contra! h2
  have hT i : IsClosed {t | φ t x ∈ S i} :=
    (hS i).preimage (hflow.comp (continuous_id.prodMk continuous_const))
  obtain ⟨i, hi⟩ := h2 0 ⟨le_rfl, hκ.le⟩
  have h3 : Icc 0 τ ⊆ {t | φ t x ∈ S i} := by
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_Icc _
      (⋃ j : {j // j ≠ i}, {t | φ t x ∈ S j}) (hT i) (isClosed_iUnion_of_finite fun j => hT j)
        (fun t ht => ?_) ?_).resolve_right fun h3 => ?_
    · obtain ⟨j, hj⟩ := h2 t ⟨ht.1, ht.2.trans hτ.2.le⟩
      rcases eq_or_ne j i with rfl | hji
      · exact .inl hj
      · exact .inr (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩)
    · refine eq_empty_of_forall_notMem fun t ⟨_, ht, ht'⟩ => ?_
      obtain ⟨j, hj⟩ := mem_iUnion.1 ht'
      exact disjoint_left.1 (hd j.2) hj ht
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (h3 ⟨le_rfl, hτ.1.le⟩)
      exact disjoint_left.1 (hd j.2) hj hi
  have h4 := hSδ i _ (h3 ⟨hτ.1.le, le_rfl⟩) _ (h3 ⟨le_rfl, hτ.1.le⟩)
  rw [hφ.map_zero] at h4
  linarith [h1 x (mem_univ x)]

end FurtherProofs.TautFoliation

end
