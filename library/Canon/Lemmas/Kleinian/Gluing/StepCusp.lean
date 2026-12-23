/-
The deep cusps of the discs carry little of the mass of a differential.
-/
import Canon.Lemmas.Kleinian.Gluing.ChartMass
import Canon.Lemmas.Kleinian.Gluing.CuspTail
import Canon.Lemmas.Kleinian.Gluing.JoinPlane
import Canon.Lemmas.Kleinian.Gluing.StepMass
import Canon.Lemmas.Kleinian.Gluing.ThickPart

/-!
# The cusp part of an exceptional set

A group tiles a domain, and a torsion-free subgroup of index at most `N` is read in a half-plane
chart.  The points that a parabolic element of the subgroup moves very little carry at most `κ` of
the mass on the tile of a differential of mass at most one there, with one threshold for all such
groups, charts and differentials.  Hence the same holds over finitely many discs at once.

## Main results

* `Kleinian.Gluing.pullback_chart_smul`: an automorphic differential is automorphic in a chart.
* `Kleinian.Gluing.exists_deepCusps_chart_le`: the bound on one disc.
* `Kleinian.Gluing.exists_deepCusps_discs_le`: the bound over finitely many discs.
-/

open MeasureTheory Set Function Metric Complex Kleinian.PoincareSeries
open scoped Pointwise ENNReal NNReal UpperHalfPlane MatrixGroups

noncomputable section

namespace MeasureTheory.IsFundamentalDomain

section Index

variable {G α : Type*} [Group G] [Countable G] [MulAction G α] [MeasurableSpace α] {μ : Measure α}
  [MeasurableConstSMul G α] [SMulInvariantMeasure G α μ] {D F : Set α} {K : Subgroup G}

/-- An invariant density has on a fundamental domain of a subgroup of finite index at most the
index times its integral over a fundamental domain of the group. -/
theorem setLIntegral_le_index_mul (hD : IsFundamentalDomain G D μ) [K.FiniteIndex]
    (hF : IsFundamentalDomain K F μ) {f : α → ℝ≥0∞} (hf : ∀ (g : G) x, f (g • x) = f x) :
    ∫⁻ x in F, f x ∂μ ≤ K.index * ∫⁻ x in D, f x ∂μ := by
  classical
  have : Fintype (G ⧸ K) := Subgroup.fintypeQuotientOfFiniteIndex
  have hmove : ∀ g : G, ∫⁻ x in g • D, f x ∂μ = ∫⁻ x in D, f x ∂μ := fun g =>
    (hD.smul g).setLIntegral_eq hD f hf
  have hcover : F ≤ᵐ[μ] ⋃ q : G ⧸ K, ⋃ k : K, F ∩ k • (q.out⁻¹ : G) • D := by
    filter_upwards [hD.ae_covers] with x ⟨g, hg⟩ hx
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K g
    refine mem_iUnion.2 ⟨(g : G ⧸ K), mem_iUnion.2 ⟨k, hx, ?_⟩⟩
    rw [Subgroup.smul_def, smul_smul, mem_smul_set_iff_inv_smul_mem, mul_inv_rev, inv_inv, hk,
      mul_inv_cancel_right]
    exact hg
  calc ∫⁻ x in F, f x ∂μ
      ≤ ∫⁻ x in ⋃ q : G ⧸ K, ⋃ k : K, F ∩ k • (q.out⁻¹ : G) • D, f x ∂μ :=
        lintegral_mono' (Measure.restrict_mono_ae hcover) le_rfl
    _ ≤ ∑' q : G ⧸ K, ∫⁻ x in ⋃ k : K, F ∩ k • (q.out⁻¹ : G) • D, f x ∂μ :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' q : G ⧸ K, ∑' k : K, ∫⁻ x in F ∩ k • (q.out⁻¹ : G) • D, f x ∂μ :=
        ENNReal.tsum_le_tsum fun q => lintegral_iUnion_le _ _
    _ = ∑' q : G ⧸ K, ∫⁻ x in (q.out⁻¹ : G) • D, f x ∂μ := by
        refine tsum_congr fun q => ?_
        rw [hF.setLIntegral_eq_tsum' f]
        refine tsum_congr fun k => ?_
        rw [inter_comm]
        exact lintegral_congr fun x => (hf _ x).symm
    _ = K.index * ∫⁻ x in D, f x ∂μ := by
        simp [hmove, tsum_fintype, Finset.card_univ, Subgroup.index_eq_card,
          Nat.card_eq_fintype_card]

/-- On a set invariant under a subgroup the part in a fundamental domain of the group has at most
the integral of the part in one of the subgroup. -/
theorem setLIntegral_inter_le (hD : IsFundamentalDomain G D μ) (hF : IsFundamentalDomain K F μ)
    {f : α → ℝ≥0∞} (hf : ∀ (k : K) x, f (k • x) = f x) {S : Set α}
    (hS : ∀ (k : K) x, k • x ∈ S ↔ x ∈ S) (hSm : MeasurableSet S) :
    ∫⁻ x in D ∩ S, f x ∂μ ≤ ∫⁻ x in F ∩ S, f x ∂μ := by
  have hsets : ∀ k : K, k • (D ∩ S) ∩ F = (k : G) • D ∩ (F ∩ S) := fun k => by
    ext x
    simp only [mem_inter_iff, mem_smul_set_iff_inv_smul_mem, hS k⁻¹ x]
    rw [Subgroup.smul_def, Subgroup.coe_inv]
    tauto
  have hdisj : Pairwise (Function.onFun (AEDisjoint μ) fun k : K => (k : G) • D ∩ (F ∩ S)) :=
    fun k k' hne => (hD.aedisjoint (Subtype.coe_ne_coe.2 hne)).mono inter_subset_left
      inter_subset_left
  rw [hF.setLIntegral_eq_tsum' f]
  refine le_trans (le_of_eq ?_) (lintegral_mono_set (iUnion_subset
    fun k : K => (inter_subset_right : (k : G) • D ∩ (F ∩ S) ⊆ F ∩ S)))
  rw [lintegral_iUnion₀ (fun k => (hD.nullMeasurableSet_smul _).inter
    (hF.nullMeasurableSet.inter hSm.nullMeasurableSet)) hdisj]
  refine tsum_congr fun k => ?_
  rw [hsets]
  exact lintegral_congr fun x => hf _ x

end Index

/-- A group with a fundamental domain in the half-plane has finitely many elements moving a point
at most a given distance. -/
theorem finite_setOf_dist_le {G : Type*} [Group G] [Countable G] [MulAction G ℍ]
    [IsIsometricSMul G ℍ] [SMulInvariantMeasure G ℍ (volume : Measure ℍ)] {F : Set ℍ}
    (hF : IsFundamentalDomain G F (volume : Measure ℍ)) (τ : ℍ) (r : ℝ) :
    {g : G | dist τ (g • τ) ≤ r}.Finite := by
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : G, volume (ball τ 1 ∩ g₀ • F) ≠ 0 := by
    by_contra! h
    refine (Kleinian.Gluing.volume_ball_pos τ one_pos).ne' ?_
    rw [hF.measure_eq_tsum, ENNReal.tsum_eq_zero]
    intro g
    have h' := h g⁻¹
    rw [← measure_smul volume g, smul_set_inter, smul_inv_smul] at h'
    exact h'
  set E := ball τ 1 ∩ g₀ • F
  set S := {g : G | dist τ (g • τ) ≤ r}
  have hd : Pairwise (Function.onFun (AEDisjoint volume) fun g : S => (g : G) • E) :=
    fun g g' hne =>
      (hF.aedisjoint fun e : (g : G) * g₀ = g' * g₀ =>
        hne (Subtype.ext (mul_right_cancel e))).mono
      ((smul_set_mono inter_subset_right).trans (smul_smul (g : G) g₀ F).subset)
      ((smul_set_mono inter_subset_right).trans (smul_smul (g' : G) g₀ F).subset)
  have hsub : ⋃ g : S, (g : G) • E ⊆ ball τ (r + 1) := iUnion_subset fun g => by
    rintro _ ⟨x, hx, rfl⟩
    have h1 := dist_triangle ((g : G) • x) ((g : G) • τ) τ
    rw [dist_smul, dist_comm ((g : G) • τ)] at h1
    have h2 : dist τ ((g : G) • τ) ≤ r := g.2
    have h3 := mem_ball.1 hx.1
    exact mem_ball.2 (by linarith)
  have hfinite : ∑' g : S, volume ((g : G) • E) ≠ ⊤ := by
    rw [← measure_iUnion₀ hd fun g => (measurableSet_ball.nullMeasurableSet.inter
      (hF.nullMeasurableSet_smul _)).smul _]
    exact ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hsub)
  have h := ENNReal.finite_const_le_of_tsum_ne_top hfinite hg₀
  simp only [measure_smul, le_refl, ofPred_true] at h
  exact Set.finite_coe_iff.1 (Set.finite_univ_iff.1 h)

end MeasureTheory.IsFundamentalDomain

namespace Kleinian.Gluing

variable {h φ : ℂ → ℂ}

/-- An automorphic differential read in the half-plane chart is automorphic for a real Möbius map
that the chart carries to one of the maps it is automorphic for. -/
theorem pullback_chart_smul (hh : DifferentiableOn ℂ h {z : ℂ | 0 < z.im}) {M : SL(2, ℝ)}
    {τ : ℍ} {S : ℂ → ℂ} (hS : DifferentiableAt ℂ S (h τ))
    (heq : ∀ σ : ℍ, h ↑(M • σ) = S (h σ)) (hφ : pullback S φ (h τ) = φ (h τ)) :
    pullback h φ ↑(M • τ) = ((M 1 0 : ℂ) * τ + M 1 1) ^ 4 * pullback h φ τ := by
  have hden : UpperHalfPlane.denom (M : GL (Fin 2) ℝ) τ = (M 1 0 : ℂ) * τ + M 1 1 := by
    simp [UpperHalfPlane.denom]
  have hchain := deriv_chart_smul hh hS heq
  rw [hden, eq_div_iff (pow_ne_zero 2 (hden ▸ UpperHalfPlane.denom_ne_zero _ τ))] at hchain
  simp only [pullback] at hφ ⊢
  rw [show h ↑(M • τ) = S (h τ) from heq τ, ← hchain]
  linear_combination (deriv h τ ^ 2 * ((M 1 0 : ℂ) * τ + M 1 1) ^ 4) * hφ

/-- **The deep cusps of one disc.**  For a bound `N` of the index there is for each `κ` one
threshold below which the points moved by parabolic elements of a torsion-free subgroup carry at
most `κ` of the mass of a differential of mass at most one on the tile. -/
theorem exists_deepCusps_chart_le (N : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ₀ > 0, ∀ (G : Type*) [Group G] [Countable G] [MulAction G ℍ] (T : G → ℂ → ℂ) (V D : Set ℂ)
      (h φ : ℂ → ℂ) (K : Subgroup G) [K.FiniteIndex],
      K.index ≤ N → (∀ a ∈ K, IsOfFinOrder a → a = 1) → IsTiling T V D →
      DifferentiableOn ℂ h {z : ℂ | 0 < z.im} → InjOn h {z : ℂ | 0 < z.im} →
      h '' {z : ℂ | 0 < z.im} = V → (∀ (a : G) (τ : ℍ), h ↑(a • τ) = T a (h τ)) →
      DifferentiableOn ℂ φ V → (∀ a, ∀ z ∈ V, pullback (T a) φ z = φ z) →
      ∫⁻ τ in (fun τ : ℍ => h τ) ⁻¹' D, chartDensity h (‖φ ·‖ₑ) τ ≤ 1 →
      IsOpen (deepCusps K δ₀) ∧
        ∫⁻ τ in (fun τ : ℍ => h τ) ⁻¹' D ∩ deepCusps K δ₀, chartDensity h (‖φ ·‖ₑ) τ ≤
          ENNReal.ofReal κ := by
  classical
  set n : ℝ := N + 1 with hn
  have hn0 : 0 < n := by positivity
  obtain ⟨δ₀, hδ₀, htail⟩ := exists_cuspTail (div_pos hκ hn0)
  refine ⟨δ₀, hδ₀, fun G _ _ A T V D h φ K _ hN htf htile hh hinj himage hsmul hφ hφT hone => ?_⟩
  obtain ⟨A', iso, hinvm, hM, hsmul', hdom⟩ := exists_chartAction hh hinj himage htile
  obtain rfl : A = A' := MulAction.ext (funext fun a => funext fun τ =>
    UpperHalfPlane.ext (hinj (UpperHalfPlane.im_pos _) (UpperHalfPlane.im_pos _)
      ((hsmul a τ).trans (hsmul' a τ).symm)))
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hmaps : MapsTo h {z : ℂ | 0 < z.im} V := fun z hz => himage ▸ mem_image_of_mem h hz
  have : IsIsometricSMul K ℍ := ⟨fun a => isometry_smul ℍ (a : G)⟩
  have : SMulInvariantMeasure K ℍ (volume : Measure ℍ) :=
    ⟨fun a _ hs => SMulInvariantMeasure.measure_preimage_smul (a : G) hs⟩
  obtain ⟨F, hF, -⟩ := hdom.exists_subgroup K
  have hfin : ∀ (τ : ℍ) (r : ℝ), {g : K | dist τ (g • τ) ≤ r}.Finite := fun τ r =>
    (hdom.finite_setOf_dist_le τ r).preimage Subtype.val_injective.injOn
  have hfree : ∀ g : K, g ≠ 1 → ∀ τ : ℍ, g • τ ≠ τ := fun g hg τ hfix => by
    have hpow : (Set.range fun k : ℕ => g ^ k).Finite := (hfin τ 0).subset <| by
      rintro _ ⟨k, rfl⟩
      show dist τ (g ^ k • τ) ≤ 0
      rw [show g ^ k • τ = τ by
        induction k with
        | zero => rw [pow_zero, one_smul]
        | succ k ih => rw [pow_succ, mul_smul, hfix, ih], dist_self]
    refine hg (Subtype.ext (htf g g.2 ?_))
    rw [Submonoid.isOfFinOrder_coe]
    exact finite_powers.1 hpow
  -- the differential in the chart
  set ψ : ℂ → ℂ := {z : ℂ | 0 < z.im}.piecewise (pullback h φ) 0 with hψ
  have hψτ : ∀ τ : ℍ, ψ τ = pullback h φ τ := fun τ => piecewise_eq_of_mem _ _ _ τ.im_pos
  have hψd : DifferentiableOn ℂ ψ {z : ℂ | 0 < z.im} :=
    ((hφ.comp hh hmaps).mul ((hh.deriv hopen).pow 2)).congr fun z hz =>
      piecewise_eq_of_mem _ _ _ hz
  have hψm : Measurable ψ := (hψd.continuousOn.congr fun z hz =>
      (piecewise_eq_of_mem _ _ _ hz).symm).measurable_piecewise continuousOn_const
    hopen.measurableSet
  have hauto : ∀ (g : K) (τ : ℍ) (B : SL(2, ℝ)), (∀ σ : ℍ, g • σ = B • σ) →
      ψ (g • τ : ℍ) = ((B 1 0 : ℂ) * τ + B 1 1) ^ 4 * ψ τ := fun g τ B hB => by
    rw [hψτ, hψτ, hB]
    exact pullback_chart_smul hh
      ((htile.differentiableOn _).differentiableAt (htile.isOpen.mem_nhds (hmaps τ.im_pos)))
      (fun σ => by rw [← hB]; exact hsmul (g : G) σ) (hφT _ _ (hmaps τ.im_pos))
  set f : ℍ → ℝ≥0∞ := chartDensity h (‖φ ·‖ₑ) with hf
  have hfψ : ∀ τ : ℍ, ENNReal.ofReal (τ.im ^ 2) * ‖ψ τ‖ₑ = f τ := fun τ => by
    rw [hψτ, enorm_pullback]
    rfl
  have hinv : ∀ (a : G) (τ : ℍ), f (a • τ) = f τ := fun a τ => by
    obtain ⟨B, hB⟩ := hM a
    rw [hB]
    exact chartDensity_smul_eq hh
      ((htile.differentiableOn a).differentiableAt (htile.isOpen.mem_nhds (hmaps τ.im_pos)))
      (fun σ => by rw [← hB]; exact hsmul a σ)
      (by rw [← enorm_pullback, hφT a _ (hmaps τ.im_pos)])
  set c : ℂ := ((n⁻¹ : ℝ) : ℂ)
  have hc : ∀ τ : ℍ, ENNReal.ofReal (τ.im ^ 2) * ‖c * ψ τ‖ₑ = ENNReal.ofReal n⁻¹ * f τ := by
    intro τ
    rw [enorm_mul, mul_left_comm, hfψ, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hmass : ∫⁻ τ in F, ENNReal.ofReal (τ.im ^ 2) * ‖c * ψ τ‖ₑ ≤ 1 := by
    rw [lintegral_congr hc, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal n⁻¹ * ∫⁻ τ in F, f τ
        ≤ ENNReal.ofReal n⁻¹ * ENNReal.ofReal n := by
          gcongr
          refine (hdom.setLIntegral_le_index_mul hF hinv).trans ?_
          calc (K.index : ℝ≥0∞) * ∫⁻ τ in (fun τ : ℍ => h τ) ⁻¹' D, f τ
              ≤ (N : ℝ≥0∞) * 1 := by gcongr
            _ ≤ ENNReal.ofReal n := by
              rw [mul_one, ← ENNReal.ofReal_natCast, hn]
              exact ENNReal.ofReal_le_ofReal (by linarith)
      _ = 1 := by
          rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hn0.ne', ENNReal.ofReal_one]
  obtain ⟨hop, hdinv, htail⟩ := htail K F (fun z => c * ψ z) hfin (fun g => hM g) hfree hF
    (hψd.const_mul c) (hψm.const_mul c) (fun g τ B hB => by rw [hauto g τ B hB]; ring) hmass
  refine ⟨hop, (hdom.setLIntegral_inter_le hF (fun k τ => hinv k τ) hdinv hop.measurableSet).trans
    ?_⟩
  rw [lintegral_congr hc, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at htail
  calc ∫⁻ τ in F ∩ deepCusps K δ₀, f τ
      = ENNReal.ofReal n * (ENNReal.ofReal n⁻¹ * ∫⁻ τ in F ∩ deepCusps K δ₀, f τ) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hn0.le, mul_inv_cancel₀ hn0.ne', ENNReal.ofReal_one,
          one_mul]
    _ ≤ ENNReal.ofReal n * ENNReal.ofReal (κ / n) := by gcongr
    _ = ENNReal.ofReal κ := by rw [← ENNReal.ofReal_mul hn0.le, mul_div_cancel₀ _ hn0.ne']

/-- **The deep cusps of finitely many discs.**  One threshold serves for all tilings, charts and
differentials: at most `κ` of the mass of the points of the tiles lies in the deep cusps. -/
theorem exists_deepCusps_discs_le (J : Type*) [Fintype J] [MeasurableSpace J]
    [MeasurableSingletonClass J] (N : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ₀ > 0, ∀ (G : J → Type*) [∀ j, Group (G j)] [∀ j, Countable (G j)]
      [∀ j, MulAction (G j) ℍ] (T : ∀ j, G j → ℂ → ℂ) (V D : J → Set ℂ) (h φ : J → ℂ → ℂ)
      (K : ∀ j, Subgroup (G j)) [∀ j, (K j).FiniteIndex],
      (∀ j, (K j).index ≤ N) → (∀ j, ∀ a ∈ K j, IsOfFinOrder a → a = 1) →
      (∀ j, IsTiling (T j) (V j) (D j)) →
      (∀ j, DifferentiableOn ℂ (h j) {z : ℂ | 0 < z.im}) →
      (∀ j, InjOn (h j) {z : ℂ | 0 < z.im}) → (∀ j, h j '' {z : ℂ | 0 < z.im} = V j) →
      (∀ j (a : G j) (τ : ℍ), h j ↑(a • τ) = T j a (h j τ)) →
      (∀ j, DifferentiableOn ℂ (φ j) (V j)) →
      (∀ j a, ∀ z ∈ V j, pullback (T j a) (φ j) z = φ j z) →
      (∀ j, ∫⁻ τ in (fun τ : ℍ => h j τ) ⁻¹' D j, chartDensity (h j) (‖φ j ·‖ₑ) τ ≤ 1) →
      MeasurableSet {q : J × ℍ | q.2 ∈ deepCusps (K q.1) δ₀} ∧
        tileMass h D φ {q : J × ℍ | q.2 ∈ deepCusps (K q.1) δ₀} ≤ ENNReal.ofReal κ := by
  set n : ℝ := Fintype.card J + 1 with hn
  have hn0 : 0 < n := by positivity
  obtain ⟨δ₀, hδ₀, hone⟩ := exists_deepCusps_chart_le N (div_pos hκ hn0)
  refine ⟨δ₀, hδ₀, fun G _ _ _ T V D h φ K _ hN htf htile hh hinj himage hsmul hφ hφT hmass => ?_⟩
  have key := fun j => hone (G j) (T j) (V j) (D j) (h j) (φ j) (K j) (hN j) (htf j) (htile j)
    (hh j) (hinj j) (himage j) (hsmul j) (hφ j) (hφT j) (hmass j)
  set B := {q : J × ℍ | q.2 ∈ deepCusps (K q.1) δ₀}
  have hB : MeasurableSet B := by
    rw [show B = ⋃ j, {j} ×ˢ deepCusps (K j) δ₀ by ext ⟨j, τ⟩; simp [B]]
    exact .iUnion fun j => (measurableSet_singleton j).prod (key j).1.measurableSet
  refine ⟨hB, ?_⟩
  rw [tileMass, Measure.sum_apply _ hB, tsum_fintype]
  refine le_trans (Finset.sum_le_sum fun j _ => le_trans (le_of_eq ?_) (key j).2) ?_
  · rw [Measure.map_apply measurable_prodMk_left hB,
      Measure.restrict_apply (measurable_prodMk_left hB), inter_comm,
      withDensity_apply _ (((continuous_chart (hh j)).measurable (htile j).measurableSet).inter
        (measurable_prodMk_left hB))]
    rfl
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_div_assoc', div_le_iff₀ hn0, hn]
  nlinarith

end Kleinian.Gluing

end
