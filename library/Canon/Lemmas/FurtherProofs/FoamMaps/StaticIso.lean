/-
Isomorphisms of marked connections on a cobordism of webs which are static far out on the ends.
-/
import Canon.Lemmas.Analysis.DecayInequality
import Canon.Lemmas.GaugeAnalysis.CritFinite.GaugeLimit
import Canon.Lemmas.FurtherProofs.Orbifold.Official.StaticSlice
import Canon.Lemmas.FurtherProofs.Webs.CarriedInstantons

/-!
# Isomorphisms of connections with limits

Let two marked connections on a cobordism of webs tend to limits at the ends, exponentially.  The
time derivative of an isomorphism of them is exponentially small there, so it tends to an
isomorphism of the limits, and the two differ by unit quaternions near one.  After a gauge
transformation of determinant one the isomorphism is static far out on the ends.

## Main result

* `InstantonWeb.CylinderCobordism.exists_static`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb
open FarTopology.Excision.EndOperators (pderiv_succ)
open FarTopology.Excision.FrameHolonomy (isBundleIso_star isRotation_star mul_star_of_isRotation)
open FarTopology.Excision.ParallelFrame
open GaugeAnalysis GaugeAnalysis.BifoldConnection

noncomputable section

namespace FurtherProofs.Orbifold.Official

section Limit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S₄ U₄ w₄ : Set (ℝ × M)} {A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) (ℝ × M) S₄} {S U w : Set M}
  {A₃ : BifoldAtlas 3 I M S} {g : BifoldMetric A} {g₃ : BifoldMetric A₃} {T T' : Set ℝ}
  {e : ProductEnd g g₃ T} {c c' : MarkedConnection A U₄ w₄} {α α' : MarkedConnection A₃ U w}

/-- A connection is exponentially near its limit. -/
private theorem exists_norm_le (hc : e.IsAsymptotic c α T') :
    ∃ δ > 0, ∀ i (C : Set (Coord 3)), IsCompact C → C ⊆ A₃.domain i → ∃ K, ∀ t ∈ T', ∀ x ∈ C,
      ‖c.form (e.index i) (timeCons t x) 0‖ ≤ K * Real.exp (-δ * |t|) ∧ ∀ μ : Fin 3,
        ‖c.form (e.index i) (timeCons t x) μ.succ - α.form i x μ‖ ≤ K * Real.exp (-δ * |t|) := by
  obtain ⟨δ, hδ, h⟩ := hc.2.2.2
  refine ⟨δ, hδ, fun i C hC hCi => ?_⟩
  obtain ⟨K, hK⟩ := h i C hC hCi 0
  refine ⟨K, fun t ht x hx => ?_⟩
  have h1 := hK t ht x hx
  simp only [norm_iteratedFDeriv_zero] at h1
  refine ⟨?_, fun μ => ?_⟩
  · simpa [ProductEnd.oneFormPath] using h1.1
  · simpa [ProductEnd.oneFormPath, ProductEnd.slice] using h1.2 μ

variable {τ : FrameZeroForm A} {ε r : ℝ}

/-- **The isomorphisms tend to a limit** on each compact subset of a chart. -/
private theorem exists_limit (hc : e.IsAsymptotic c α T') (hc' : e.IsAsymptotic c' α' T')
    (hτ : c.IsIso c' τ) (hε : |ε| = 1) (hr : 0 ≤ r) (hT : ∀ s, r ≤ s → ε * s ∈ T ∩ T') :
    ∃ (ρ : FrameZeroForm A₃) (δ : ℝ), 0 < δ ∧ ∀ i, ∀ C, IsCompact C → C ⊆ A₃.domain i →
      ∃ K, ∀ s ≥ r, ∀ x ∈ C,
        ‖τ (e.index i) (timeCons (ε * s) x) - ρ i x‖ ≤ K * Real.exp (-δ * s) := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_norm_le hc
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_norm_le hc'
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have h (i) {C : Set (Coord 3)} (hC : IsCompact C) (hCi : C ⊆ A₃.domain i) : ∃ K, ∀ x ∈ C, ∃ L,
      Tendsto (fun s => τ (e.index i) (timeCons (ε * s) x)) atTop (𝓝 L) ∧
        ∀ s ≥ r, ‖τ (e.index i) (timeCons (ε * s) x) - L‖ ≤
          K / min δ₁ δ₂ * Real.exp (-min δ₁ δ₂ * s) := by
    obtain ⟨K₁, hK₁⟩ := h₁ i C hC hCi
    obtain ⟨K₂, hK₂⟩ := h₂ i C hC hCi
    refine ⟨|K₁| + |K₂|, fun x hx => ?_⟩
    have hd (s) (hs : r ≤ s) : timeCons (ε * s) x ∈ A.domain (e.index i) := by
      rw [e.domain_index]
      exact ⟨(hT s hs).1, hCi hx⟩
    have h3 (s) (hs : r ≤ s) : HasDerivAt (fun s => τ (e.index i) (timeCons (ε * s) x))
        (ε • pderiv 0 (τ (e.index i)) (timeCons (ε * s) x)) s := by
      have h4 := (((hτ.1.1 (e.index i)).contDiffAt ((A.isOpen_domain _).mem_nhds
        (hd s hs))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
          (timeEquiv.hasFDerivAt.comp_hasDerivAt s
            (((hasDerivAt_id s).const_mul ε).prodMk (hasDerivAt_const s x)))
      have h5 : timeEquiv (ε * 1, 0) = ε • EuclideanSpace.single 0 1 := by
        ext j
        refine Fin.cases ?_ (fun j => ?_) j <;> simp [timeCons]
      exact h4.congr_deriv ((congrArg _ h5).trans (map_smul _ _ _))
    refine DecayInequality.exists_limit_of_deriv_exp_bound hδ
      (fun s hs => (h3 s hs).hasDerivWithinAt)
      (fun s hs => (h3 s hs).continuousAt.continuousWithinAt) fun s hs => ?_
    have h4 := hτ.2.1 _ _ (hd s hs) 0
    have h5 : |ε * s| = s := by rw [abs_mul, hε, one_mul, abs_of_nonneg (hr.trans hs)]
    have h6 := (hK₁ _ (hT s hs).2 x hx).1
    have h7 := (hK₂ _ (hT s hs).2 x hx).1
    have h8 := mem_unitary_of_isRotation (hτ.1.2.1 _ _ (hd s hs))
    rw [h5] at h6 h7
    have h9 : pderiv 0 (τ (e.index i)) (timeCons (ε * s) x) =
        τ (e.index i) (timeCons (ε * s) x) * c.form (e.index i) (timeCons (ε * s) x) 0 -
          c'.form (e.index i) (timeCons (ε * s) x) 0 * τ (e.index i) (timeCons (ε * s) x) := by
      rw [h4, sub_sub_cancel]
    rw [norm_smul, Real.norm_eq_abs, hε, one_mul, h9]
    refine (norm_sub_le _ _).trans ?_
    rw [CStarRing.norm_mem_unitary_mul _ h8, CStarRing.norm_mul_mem_unitary _ h8, add_mul]
    have h10 {K δ : ℝ} (hδ' : min δ₁ δ₂ ≤ δ) :
        K * Real.exp (-δ * s) ≤ |K| * Real.exp (-min δ₁ δ₂ * s) :=
      mul_le_mul (le_abs_self K) (Real.exp_le_exp.2 (by nlinarith [hr.trans hs]))
        (Real.exp_pos _).le (abs_nonneg K)
    exact add_le_add (h6.trans (h10 (min_le_left _ _))) (h7.trans (h10 (min_le_right _ _)))
  refine ⟨fun i x => limUnder atTop fun s => τ (e.index i) (timeCons (ε * s) x), min δ₁ δ₂, hδ,
    fun i C hC hCi => ?_⟩
  obtain ⟨K, hK⟩ := h i hC hCi
  refine ⟨K / min δ₁ δ₂, fun s hs x hx => ?_⟩
  obtain ⟨L, hL, h3⟩ := hK x hx
  beta_reduce
  rw [hL.limUnder_eq]
  exact h3 s hs

/-- **The isomorphism tends to an isomorphism of the limits.** -/
private theorem exists_isIso_limit [CompactSpace M] (hTo : IsOpen T)
    (hm : ∀ t ∈ T, {p | (t, p) ∈ U₄} = U ∧ {p | (t, p) ∈ w₄} = w) (hc : e.IsAsymptotic c α T')
    (hc' : e.IsAsymptotic c' α' T') (hτ : c.IsIso c' τ) (hε : |ε| = 1) (hr : 0 ≤ r)
    (hT : ∀ s, r ≤ s → ε * s ∈ T ∩ T') :
    ∃ ρ, α.IsIso α' ρ ∧ ∀ᶠ s in atTop, ∀ i, ∀ x ∈ A₃.domain i,
      ‖τ (e.index i) (timeCons (ε * s) x) - ρ i x‖ < 1 := by
  have hp := e.isPiece hTo
  have hP : IsPullBack c.bundle α.bundle T e.index := hc.1
  have hP' : IsPullBack c'.bundle α'.bundle T e.index := hc'.1
  obtain ⟨ρ, δ, hδ, h⟩ := exists_limit hc hc' hτ hε hr hT
  let f (n : ℕ) (i : A₃.Index) (x : Coord 3) : End3 := τ (e.index i) (timeCons (ε * (r + n)) x)
  have ht (n : ℕ) := hT (r + n) (le_add_of_nonneg_right n.cast_nonneg)
  have hf (n : ℕ) := hp.isBundleIso_slice hP hP' hτ.1 (ht n).1
  have hz {δ : ℝ} (hδ : 0 < δ) (K : ℝ) :
      Tendsto (fun s : ℝ => K * Real.exp (-δ * s)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hδ))).const_mul K
  have hn : Tendsto (fun n : ℕ => r + n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hl {i x} (hx : x ∈ A₃.domain i) : Tendsto (fun n => f n i x) atTop (𝓝 (ρ i x)) := by
    obtain ⟨K, hK⟩ := h i {x} isCompact_singleton (singleton_subset_iff.2 hx)
    exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => hK _ (le_add_of_nonneg_right n.cast_nonneg) x rfl) ((hz hδ K).comp hn))
  have hpar (i) : IsNearlyParallel atTop (A₃.domain i) (α.form i) (α'.form i) fun n => f n i := by
    refine ⟨fun n => (hf n).1 i, fun n x hx => ?_, fun C hC hCi η hη => ?_⟩
    · exact (CStarRing.norm_of_mem_unitary (mem_unitary_of_isRotation ((hf n).2.1 i x hx))).le
    · obtain ⟨δ₁, hδ₁, h₁⟩ := exists_norm_le hc
      obtain ⟨δ₂, hδ₂, h₂⟩ := exists_norm_le hc'
      obtain ⟨K₁, h₁⟩ := h₁ i C hC hCi
      obtain ⟨K₂, h₂⟩ := h₂ i C hC hCi
      have h3 := ((hz hδ₁ K₁).comp hn).add ((hz hδ₂ K₂).comp hn)
      rw [add_zero] at h3
      filter_upwards [h3.eventually_le_const hη] with n h4 x hx μ
      have hx' := hp.timeCons_mem (ht n).1 (hCi hx)
      have h5 : |ε * (r + n)| = r + n := by rw [abs_mul, hε, one_mul, abs_of_nonneg (by positivity)]
      have h6 := (h₁ _ (ht n).2 x hx).2 μ
      have h7 := (h₂ _ (ht n).2 x hx).2 μ
      rw [h5] at h6 h7
      refine le_trans ?_ ((add_le_add h6 h7).trans h4)
      have h8 := mem_unitary_of_isRotation (hτ.1.2.1 _ _ hx')
      have h9 := hτ.2.1 _ _ hx' μ.succ
      rw [pderiv_succ (((hτ.1.1 _).contDiffAt
        ((A.isOpen_domain _).mem_nhds hx')).differentiableAt (by simp))] at h9
      have h10 : pderiv μ (f n i) x - (f n i x * α.form i x μ - α'.form i x μ * f n i x) =
          τ (e.index i) (timeCons (ε * (r + n)) x) *
            (c.form (e.index i) (timeCons (ε * (r + n)) x) μ.succ - α.form i x μ) -
          (c'.form (e.index i) (timeCons (ε * (r + n)) x) μ.succ - α'.form i x μ) *
            τ (e.index i) (timeCons (ε * (r + n)) x) := by
        rw [sub_mul, h9, mul_sub]
        simp only [f]
        abel
      rw [h10]
      exact (norm_sub_le _ _).trans (add_le_add (CStarRing.norm_mem_unitary_mul _ h8).le
        (CStarRing.norm_mul_mem_unitary _ h8).le)
  have hb (μ i) := α.isConnection.1 i μ
  have hb' (μ i) := α'.isConnection.1 i μ
  have hρ : α.bundle.IsBundleIso α'.bundle ρ := by
    refine ⟨fun i => contDiffOn_frameLimit (A₃.isOpen_domain i) (hb · i) (hb' · i) (hpar i)
      fun x hx => hl hx, fun i x hx => isCompact_setOf_isRotation.isClosed.mem_of_tendsto (hl hx)
        (.of_forall fun n => (hf n).2.1 i x hx), fun i j x y hx hy e => ?_⟩
    exact tendsto_nhds_unique (((hl hx.1).const_mul _).congr fun n => (hf n).2.2 i j x y hx hy e)
      ((hl hy.1).mul_const _)
  have hn : ∀ᶠ s in atTop, ∀ i, ∀ x ∈ A₃.domain i,
      ‖τ (e.index i) (timeCons (ε * s) x) - ρ i x‖ < 1 := by
    refine eventually_map.1 (hp.eventually_norm_sub_lt hP hP' hτ.1 hρ (l := map (ε * ·) atTop)
      (mem_map.2 ((eventually_ge_atTop r).mono fun s hs => (hT s hs).1)) fun i x hx => ?_)
    obtain ⟨R, hR, hRi⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((A₃.isOpen_domain i).mem_nhds hx)
    obtain ⟨K, hK⟩ := h i _ (isCompact_closedBall x R) hRi
    rw [Filter.prod_map_left]
    refine eventually_map.2 ?_
    filter_upwards [((eventually_ge_atTop r).and ((hz hδ K).eventually_lt_const
      (show (0 : ℝ) < 1 / 2 by norm_num))).prod_mk (Metric.closedBall_mem_nhds x hR)]
      with p hp' using (hK _ hp'.1.1 _ hp'.2).trans_lt hp'.1.2
  refine ⟨ρ, ⟨hρ, fun i x hx μ => ?_, ?_⟩, hn⟩
  · rw [pderiv, (hasFDerivAt_frameLimit (A₃.isOpen_domain i) (fun μ => (hb μ i).continuousOn)
      (fun μ => (hb' μ i).continuousOn) (hpar i) (fun y hy => hl hy) hx).fderiv,
      ofCoordValues_single, sub_sub_cancel]
  · obtain ⟨s, hs, hs'⟩ := (hn.and (eventually_ge_atTop r)).exists
    have h1 := e.isCompatible_slice hTo hP' ⟨hc.2.1, hc.2.2.1⟩ ⟨hc'.2.1, hc'.2.2.1⟩ hτ.1
      (hT s hs').1 (hm _ (hT s hs').1) hτ.2.2
    have h2 := hp.isBundleIso_slice hP hP' hτ.1 (hT s hs').1
    have h3 := isCompatible_of_near_one (isBundleIso_trans hρ (isBundleIso_star h2))
      (fun i x hx => ?_) α.spin (U \ (S ∪ w))
    · refine isCompatible_congr (isCompatible_trans h2 subset_rfl h3 h1) fun i x hx => ?_
      rw [← mul_assoc, mul_star_of_isRotation (h2.2.1 i x hx), one_mul]
    · have h4 := hs i x hx.1
      rwa [norm_sub_rev, ← CStarRing.norm_mem_unitary_mul _ (mem_unitary_of_isRotation
        (isRotation_star (h2.2.1 i x hx.1))), mul_sub, (h2.2.1 i x hx.1).1] at h4

end Limit

end FurtherProofs.Orbifold.Official

namespace InstantonWeb.CylinderCobordism

open FurtherProofs.Orbifold.Official

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w S' U' w' : Set M} {A : BifoldAtlas 3 I M S} {A' : BifoldAtlas 3 I M S'}
  {g : BifoldMetric A} {π : Perturbation A U w} {g' : BifoldMetric A'}
  {π' : Perturbation A' U' w'} {S₄ U₄ w₄ : Set (ℝ × M)}
  (X : CylinderCobordism g π g' π' S₄ U₄ w₄) {T T' : X.Triple}

/-- **Isomorphisms of connections with limits** are static far out on the ends, up to automorphisms
of determinant one, and there they are isomorphisms of the limits. -/
theorem exists_static [CompactSpace M] (h : X.HasLimits T) (h' : X.HasLimits T')
    {τ : FrameZeroForm X.atlas} (hτ : T.1.IsIso T'.1 τ) :
    ∃ (q : X.atlas.Index → Coord 4 → ℍ[ℝ]) (σ : FrameZeroForm A) (ρ : FrameZeroForm A') (r : ℝ),
      IsUnitSection T.1.bundle q ∧ T.2.1.IsIso T'.2.1 σ ∧ T.2.2.IsIso T'.2.2 ρ ∧
      (∀ i, ∀ t < -r, ∀ x ∈ A.domain i, τ (X.left.index i) (timeCons t x) *
        conjTurn (q (X.left.index i) (timeCons t x)) = σ i x) ∧
      ∀ i, ∀ t > r, ∀ x ∈ A'.domain i, τ (X.right.index i) (timeCons t x) *
        conjTurn (q (X.right.index i) (timeCons t x)) = ρ i x := by
  obtain ⟨-, -, hl, hr⟩ := h
  obtain ⟨-, -, hl', hr'⟩ := h'
  obtain ⟨σ, hσ, h1⟩ := exists_isIso_limit (ε := -1) isOpen_Iio X.marking_left hl hl' hτ (by simp)
    zero_le_one fun s hs => ⟨show -1 * s < 0 by linarith, show -1 * s ≤ -1 by linarith⟩
  obtain ⟨ρ, hρ, h2⟩ := exists_isIso_limit (ε := 1) isOpen_Ioi X.marking_right hr hr' hτ (by simp)
    zero_le_two fun s hs => ⟨show 1 < 1 * s by linarith, show 2 ≤ 1 * s by linarith⟩
  obtain ⟨r, h3⟩ := eventually_atTop.1 (h1.and (h2.and (eventually_ge_atTop 2)))
  have hr₂ := (h3 r le_rfl).2.2
  have hpl := X.left.isPiece isOpen_Iio
  have hpr := X.right.isPiece isOpen_Ioi
  have hχ (ε : ℝ) : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition (ε * t - r) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hχ' {ε t : ℝ} (ht : t ∈ tsupport fun t : ℝ => Real.smoothTransition (ε * t - r)) :
      r ≤ ε * t := by
    refine closure_minimal (fun t ht => ?_) (isClosed_le continuous_const
      (continuous_const.mul continuous_id)) ht
    exact not_lt.1 fun h : ε * t < r => ht (Real.smoothTransition.zero_of_nonpos (by linarith))
  obtain ⟨f, hf, hf₁, hf₂, hf₃, hf₄⟩ := hpl.exists_nearTurn hl.1 hl'.1 hτ.1 hσ.1 (hχ (-1))
    (fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
    fun i t ht x hx => by simpa using (h3 _ (hχ' ht.1)).1 i x hx
  obtain ⟨f', hf', hf₁', hf₂', hf₃', hf₄'⟩ := hpr.exists_nearTurn hr.1 hr'.1 hτ.1 hρ.1 (hχ 1)
    (fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
    fun i t ht x hx => by simpa using (h3 _ (hχ' ht.1)).2.1 i x hx
  have h4 (i) {z} (hz : z ∈ X.atlas.domain (X.left.index i)) : z 0 < 0 ∧
      (X.atlas.chart (X.left.index i) z).1 = z 0 := by
    have h4 := hpl.domain_eq i ▸ hz
    exact ⟨h4.1, congrArg Prod.fst ((congrArg _ (timeEquiv.apply_symm_apply z).symm).trans
      (hpl.chart_timeCons i h4.1 h4.2))⟩
  have h5 (i) {z} (hz : z ∈ X.atlas.domain (X.right.index i)) : 1 < z 0 ∧
      (X.atlas.chart (X.right.index i) z).1 = z 0 := by
    have h5 := hpr.domain_eq i ▸ hz
    exact ⟨h5.1, congrArg Prod.fst ((congrArg _ (timeEquiv.apply_symm_apply z).symm).trans
      (hpr.chart_timeCons i h5.1 h5.2))⟩
  obtain ⟨q, hq, hq'⟩ := exists_isUnitSection_eq (P := T.1.bundle)
    (k := Sum.elim X.left.index X.right.index) (f := Sum.elim f f') (Sum.rec hf hf')
    (fun {a b y z} hy hz e => by
      obtain a | a := a <;> obtain b | b := b
      · exact hf₃ hy hz e
      · have h6 := h4 a hy.1
        have h7 := h5 b hz.1
        have h8 := congrArg Prod.fst e
        simp only [Sum.elim_inl, Sum.elim_inr] at h8
        linarith
      · have h6 := h5 a hy.1
        have h7 := h4 b hz.1
        have h8 := congrArg Prod.fst e
        simp only [Sum.elim_inl, Sum.elim_inr] at h8
        linarith
      · exact hf₃' hy hz e) (Sum.rec hf₁ hf₁')
    (C := {p : ℝ × M | r ≤ -p.1} ∪ {p | r ≤ p.1})
    ((isClosed_le continuous_const continuous_fst.neg).union
      (isClosed_le continuous_const continuous_fst))
    (fun a z hz hC => by
      obtain a | a := a
      · refine hf₂ a z (Real.smoothTransition.zero_of_nonpos (not_lt.1 fun h6 => hC (.inl ?_)))
        show r ≤ -(X.atlas.chart (X.left.index a) z).1
        linarith [(h4 a hz).2]
      · refine hf₂' a z (Real.smoothTransition.zero_of_nonpos (not_lt.1 fun h6 => hC (.inr ?_)))
        show r ≤ (X.atlas.chart (X.right.index a) z).1
        linarith [(h5 a hz).2]) <| by
    rintro ⟨t, m⟩ (ht | ht)
    · have ht' : t ∈ Iio (0 : ℝ) := show t < 0 by linarith [show r ≤ -t from ht]
      obtain ⟨i, x, hx, rfl⟩ := A.exists_chart m
      exact mem_iUnion.2 ⟨.inl i, _, hpl.timeCons_mem ht' hx, hpl.chart_timeCons i ht' hx⟩
    · have ht' : t ∈ Ioi (1 : ℝ) := show 1 < t by linarith [show r ≤ t from ht]
      obtain ⟨i, x, hx, rfl⟩ := A'.exists_chart m
      exact mem_iUnion.2 ⟨.inr i, _, hpr.timeCons_mem ht' hx, hpr.chart_timeCons i ht' hx⟩
  refine ⟨q, σ, ρ, r + 1, hq, hσ, hρ, fun i t ht x hx => ?_, fun i t ht x hx => ?_⟩
  · have ht' : t ∈ Iio (0 : ℝ) := show t < 0 by linarith
    exact (congrArg (fun q => τ _ _ * conjTurn q) (hq' (.inl i) _ (hpl.timeCons_mem ht' hx))).trans
      (hf₄ i t ht' (Real.smoothTransition.one_of_one_le (by linarith)) x hx)
  · have ht' : t ∈ Ioi (1 : ℝ) := show 1 < t by linarith
    exact (congrArg (fun q => τ _ _ * conjTurn q) (hq' (.inr i) _ (hpr.timeCons_mem ht' hx))).trans
      (hf₄' i t ht' (Real.smoothTransition.one_of_one_le (by linarith)) x hx)

end InstantonWeb.CylinderCobordism
