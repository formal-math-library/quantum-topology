/-
A contact form made vertical on small sets.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Freeze.Proofs.LocalVertical
import Canon.Lemmas.FurtherProofs.TautFoliation.Freeze.SteepChartExists
import Canon.Lemmas.FurtherProofs.TautFoliation.TwoFlows.Proofs.Near

/-!
# A contact form made vertical on small sets

A contact form `l` is positive on a field `X`.  On finitely many small sets that are far from each
other it is changed so that `X` spans the kernel of its differential.  The new form is near to `l`,
and its Reeb vectors are near to the cones spanned by `X` and the old ones.

## Main results

* `FurtherProofs.TautFoliation.exists_vertical_ball`: one small ball;
* `FurtherProofs.TautFoliation.exists_vertical_discs`: several small sets.
-/

open Set Filter Canon
open scoped Manifold ContDiff Topology
open GaugeAnalysis.ContactExistence (Space3)

noncomputable section

namespace FurtherProofs.TautFoliation

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {o : Manifold.Orientation (𝓡 3) M} {X : M → Space3}
  {e : M → E} {x : M} {l : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {ε k : ℝ}
  {φ : OpenPartialHomeomorph M Space3} {a : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ} {V : Set Space3}

/-- If a Reeb vector points upwards in the chart, the differential of the reading has on horizontal
planes the sign of the contact volume. -/
theorem IsReading.pos_of_mem_reebAt (h : IsReading X l φ k a V) (hl : Manifold3.IsContactForm o l)
    (hx : x ∈ φ.source) (hxV : φ x ∈ V) {v : Space3} (hv : v ∈ reebAt l x)
    (hv2 : 0 < differential (𝓡 3) (𝓡 3) φ x v 2) :
    0 < volumeOf a (φ x) * extDeriv a (φ x) ![unitFrame 0, unitFrame 1] := by
  have h0 := h.volumeOf_ne_zero hl hx hxV
  obtain ⟨D, hD, -, h1⟩ := h.exists_equiv (contMDiff_const (c := (0 : ℝ))) hx
  obtain ⟨h2, h3⟩ := h1 l a h.contDiff (h.eventually_eq_pullback hx hxV)
  rw [← hD] at hv2
  have h4 : 0 < a (φ x) ![D v] := hv.1.trans_eq (h2 v)
  have h5 : ∀ w, extDeriv a (φ x) ![D v, w] = 0 := fun w => by
    have := (h3 v (D.symm w)).symm.trans (hv.2 _)
    rwa [D.apply_symm_apply] at this
  have h6 : Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) (a (φ x)) (extDeriv a (φ x)) ≠ 0 :=
    fun h6 => h0 (by
      have h7 := wedgeOneAt_eq (f := unitFrame) (extDeriv a (φ x)) (a (φ x))
      rw [h6] at h7
      exact h7.symm)
  have h7 := eq_smul_of_wedgeOneAt_ne_zero h6 (apply_kernelVector _ span_unitFrame) h5 h4.ne'
  have h8 : kernelVector unitFrame (extDeriv a (φ x)) 2 =
      extDeriv a (φ x) ![unitFrame 0, unitFrame 1] := by
    simp [kernelVector_apply, unitFrame]
  rw [← h8, h7]
  change 0 < volumeOf a (φ x) * (volumeOf a (φ x) / a (φ x) ![D v] * D v 2)
  have h9 : 0 < volumeOf a (φ x) ^ 2 := by positivity
  calc 0 < volumeOf a (φ x) ^ 2 / a (φ x) ![D v] * D v 2 := by positivity
    _ = _ := by ring

/-- Near a point a map with injective derivative changes distances by bounded factors. -/
theorem exists_forall_mul_dist_le {F : Space3 → E} {y₀ : Space3} (hF : ContDiffAt ℝ ∞ F y₀)
    (hi : Function.Injective (fderiv ℝ F y₀)) :
    ∃ c > 0, ∃ C > 0, ∃ R > 0, ∀ y ∈ Metric.ball y₀ R, ∀ z ∈ Metric.ball y₀ R,
      c * dist y z ≤ dist (F y) (F z) ∧ dist (F y) (F z) ≤ C * dist y z := by
  obtain ⟨K, hK, h⟩ := (fderiv ℝ F y₀).toLinearMap.exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 hi)
  have hK' : (0 : ℝ) < K := hK
  obtain ⟨s, hs, h1⟩ := (hF.hasStrictFDerivAt (by simp)).approximates_deriv_on_nhds
    (c := (2 * K)⁻¹) (Or.inr (by positivity))
  obtain ⟨R, hR, hRs⟩ := Metric.mem_nhds_iff.1 hs
  refine ⟨(2 * (K : ℝ))⁻¹, by positivity, ‖fderiv ℝ F y₀‖ + (2 * (K : ℝ))⁻¹, by positivity, R, hR,
    fun y hy z hz => ?_⟩
  have h2 := h1 y (hRs hy) z (hRs hz)
  have h3 := h.le_mul_dist y z
  have h4 := (fderiv ℝ F y₀).le_opNorm (y - z)
  simp only [dist_eq_norm, ContinuousLinearMap.coe_coe, ← map_sub] at h3 ⊢
  have h5 := norm_sub_norm_le (F y - F z) (fderiv ℝ F y₀ (y - z))
  have h6 := norm_sub_norm_le (fderiv ℝ F y₀ (y - z)) (F y - F z)
  rw [norm_sub_rev (fderiv ℝ F y₀ (y - z))] at h6
  have h8 : (K : ℝ)⁻¹ * ‖y - z‖ ≤ ‖fderiv ℝ F y₀ (y - z)‖ := by
    rwa [inv_mul_le_iff₀ hK']
  have h9 : (K : ℝ)⁻¹ = (2 * K : ℝ)⁻¹ + (2 * K : ℝ)⁻¹ := by field_simp; norm_num
  rw [h9, add_mul] at h8
  rw [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_two] at h2
  rw [add_mul]
  constructor <;> linarith

/-- The Reeb vectors in the cones of a steep chart point upwards. -/
theorem IsSteepChart.pos_of_mem_reebAt {c : ℝ} (hφ : IsSteepChart X l e c φ) (hx : x ∈ φ.source)
    {v : Space3} (hv : v ∈ reebAt l x) (hvc : v ∈ coneAt l e c x) :
    0 < differential (𝓡 3) (𝓡 3) φ x v 2 := by
  obtain ⟨u, hu⟩ : ∃ u : Space3, u = differential (𝓡 3) (𝓡 3) φ x v := ⟨_, rfl⟩
  obtain ⟨h0, h1⟩ := hφ.steep x hx v hvc u hu
  rw [← hu]
  refine lt_of_le_of_ne (by linarith [abs_nonneg (u 0)]) fun h2 => ?_
  rw [← h2] at h0 h1
  have h3 : u 0 = 0 := abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _))
  have h3' : u 1 = 0 := abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _))
  have h3 : u = 0 := by
    ext i
    fin_cases i <;> [exact h3; exact h3'; exact h2.symm]
  have h4 : φ.MDifferentiable (𝓡 3) (𝓡 3) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hφ.mem_maximalAtlas).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hφ.mem_maximalAtlas).mdifferentiableOn (by simp)⟩
  have h5 : v = 0 := h4.mfderiv_injective hx ((hu.symm.trans h3).trans (map_zero _).symm)
  have h6 := hv.1
  rw [h5] at h6
  exact h6.ne' ((l x).map_coord_zero 0 rfl)

/-- A contact form is made vertical on small balls near a given point. -/
theorem exists_vertical_ball_near [CompactSpace M] [T2Space M]
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M))
    (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e) (hei : Function.Injective e)
    (hed : ∀ x, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, E) e x))
    (hl : Manifold3.IsContactForm o l) (hlX : ∀ x, 0 < l x ![X x]) (hε : 0 < ε) (p : M) :
    ∃ W ∈ 𝓝 p, ∃ A > 0, ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, ∀ x ∈ W,
      ∃ l' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ, Manifold.IsSmoothForm (𝓡 3) l' ∧
        (∀ z, A * r < dist (e z) (e x) → ∀ᶠ y in 𝓝 z, l' y = l y) ∧
        (∀ z, dist (e z) (e x) < r → z ∈ verticalSet X l') ∧ ∀ z, IsNearAt o e ε X l l' z := by
  obtain ⟨c₀, hc₀, hcone⟩ := exists_coneAt_self he hX hl hlX
  obtain ⟨Y, -, hY, -⟩ := exists_reebField hX hl.1 hlX hl fun _ _ hv => hv.1
  obtain ⟨n, ψ, hψ, hcov⟩ := exists_isSteepChart he hed hX hl.1 hlX hc₀
  obtain ⟨i, hp, -⟩ := hcov p
  obtain ⟨φ, hφd⟩ : ∃ φ, φ = ψ i := ⟨_, rfl⟩
  have hφ := hψ i
  rw [← hφd] at hφ hp
  obtain ⟨k, hk, hkX⟩ := hφ.exists_vertical
  have hk2 : (EuclideanSpace.single 2 k : Space3) = k • unitFrame 2 := by
    ext i
    simp [unitFrame]
  -- the reading near the point
  obtain ⟨R₀, hR₀, hR₀φ⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (φ.open_target.mem_nhds (φ.map_source hp))
  obtain ⟨a, V, hV, h⟩ := exists_isReading hl.1 hφ.mem_maximalAtlas hk
    (fun x hx => (hkX x hx).trans hk2) (isCompact_closedBall (φ p) R₀) hR₀φ
  have hpos : ∀ y ∈ V, 0 < volumeOf a y * extDeriv a y ![unitFrame 0, unitFrame 1] := fun y hy => by
    have hx := φ.map_target (h.subset_target hy)
    have h1 := φ.right_inv (h.subset_target hy)
    have h2 := h.pos_of_mem_reebAt hl hx (h1.symm ▸ hy) (hY _)
      (hφ.pos_of_mem_reebAt hx (hY _) ((hcone _).2 (hY _)))
    rwa [h1] at h2
  -- distances in the chart
  have hps := φ.left_inv hp
  obtain ⟨c, hc, C, hC, R₁, hR₁, hdist⟩ := exists_forall_mul_dist_le
    ((h.contDiffOn_comp_symm he).contDiffAt (φ.open_target.mem_nhds (φ.map_source hp)))
    (h.injective_fderiv he hed (φ.map_source hp))
  obtain ⟨R, hR, hRR₀, hRR₁⟩ : ∃ R > 0, R ≤ R₀ ∧ R ≤ R₁ :=
    ⟨min R₀ R₁, lt_min hR₀ hR₁, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨η, hη, hloc⟩ := h.exists_pos_forall_isNearAt hl hlX he hed hε
    (B := (fun y => (y, y)) '' Metric.closedBall (φ p) R)
    ((isCompact_closedBall _ _).image (by fun_prop))
    (by
      rintro _ ⟨y, hy, rfl⟩
      exact hV (Metric.closedBall_subset_closedBall hRR₀ hy))
    (by
      rintro _ ⟨y, hy, rfl⟩
      exact hpos y (hV (Metric.closedBall_subset_closedBall hRR₀ hy)))
  obtain ⟨δ, hδ, hvert⟩ := exists_vertical_near_point h.contDiff h.hasCompactSupport hη
  obtain ⟨ρ, hρ, hρφ⟩ : ∃ ρ > 0, ∀ z, dist (e z) (e p) < ρ →
      z ∈ φ.source ∧ φ z ∈ Metric.ball (φ p) (R / 4) := by
    have h1 : φ.source ∩ φ ⁻¹' Metric.ball (φ p) (R / 4) ∈ 𝓝 p :=
      (φ.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
        ⟨hp, Metric.mem_ball_self (by positivity)⟩
    rw [(he.continuous.isClosedEmbedding hei).isInducing.nhds_eq_comap] at h1
    obtain ⟨s, hs, hs'⟩ := mem_comap.1 h1
    obtain ⟨ρ, hρ, h2⟩ := Metric.mem_nhds_iff.1 hs
    exact ⟨ρ, hρ, fun z hz => hs' (h2 hz)⟩
  -- the size of the ball in the chart
  obtain ⟨r₀, hr₀, hr₀ρ, hr₀σ⟩ : ∃ r₀ > 0, r₀ ≤ ρ / 2 ∧
      2 * r₀ / (c * δ) ≤ min δ (min (η / 2) (R / 4)) := by
    have hδ0 := hδ.1
    refine ⟨min (ρ / 2) (min δ (min (η / 2) (R / 4)) * (c * δ) / 2), by positivity,
      min_le_left _ _, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    linarith [min_le_right (ρ / 2) (min δ (min (η / 2) (R / 4)) * (c * δ) / 2)]
  refine ⟨{z | dist (e z) (e p) < ρ / 2}, (isOpen_lt (he.continuous.dist continuous_const)
    continuous_const).mem_nhds (by simpa using half_pos hρ), C * (2 / (c * δ)),
    by have := hδ.1; positivity, r₀, hr₀, fun r hr x hx => ?_⟩
  have hcδ : 0 < c * δ := mul_pos hc hδ.1
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = 2 * r / (c * δ) := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by
    have := hr.1
    rw [hσ]
    positivity
  have hσ1 : σ < min δ (min (η / 2) (R / 4)) := by
    refine lt_of_lt_of_le ?_ hr₀σ
    rw [hσ]
    exact div_lt_div_of_pos_right (by linarith [hr.2]) hcδ
  obtain ⟨hσδ, hσ2⟩ := lt_min_iff.1 hσ1
  obtain ⟨hση, hσR⟩ := lt_min_iff.1 hσ2
  obtain ⟨hxs, hxR⟩ := hρφ x (lt_trans hx (half_lt_self hρ))
  rw [Metric.mem_ball] at hxR
  have hball : ∀ y ∈ Metric.closedBall (φ x) σ, dist y (φ p) < R := fun y hy => by
    linarith [dist_triangle y (φ x) (φ p), Metric.mem_closedBall.1 hy]
  have hballV : Metric.closedBall (φ x) σ ⊆ V := fun y hy =>
    hV (Metric.mem_closedBall.2 ((hball y hy).le.trans hRR₀))
  obtain ⟨a', ha', ha'0, ha'1, ha'2⟩ := hvert σ ⟨hσ0, hσδ.le⟩ (φ x)
  obtain ⟨l', hl', hl0, hl1, hl2⟩ := hloc _ hballV (isCompact_closedBall _ _) a' ha'
    (fun y hy => ha'0 y (by
      rw [Metric.mem_closedBall, not_le, dist_eq_norm] at hy
      exact hy.le))
    fun y hy => by
      obtain ⟨u, hu⟩ := ha'2 y
      refine ⟨(φ x, φ x), mem_image_of_mem _ (Metric.mem_closedBall.2 (by linarith)), φ x, u, ?_,
        (Metric.mem_closedBall.1 hy).trans_lt (by linarith), hu⟩
      rwa [dist_self]
  refine ⟨l', hl', fun z hz => hl0 z fun hzK => ?_, fun z hz => ?_, hl2⟩
  · obtain ⟨y, hy, rfl⟩ := hzK
    have h1 := (hdist y (Metric.mem_ball.2 ((hball y hy).trans_le hRR₁)) (φ x)
      (Metric.mem_ball.2 (by linarith))).2
    rw [Function.comp_apply, Function.comp_apply, φ.left_inv hxs] at h1
    refine (hz.trans_le (h1.trans (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.1 hy)
      hC.le))).ne' ?_
    rw [hσ]
    ring
  · obtain ⟨hzs, hzR⟩ := hρφ z (by
      have : dist (e x) (e p) < ρ / 2 := hx
      linarith [dist_triangle (e z) (e x) (e p), hr.2])
    rw [Metric.mem_ball] at hzR
    have h1 := (hdist (φ z) (Metric.mem_ball.2 (by linarith)) (φ x)
      (Metric.mem_ball.2 (by linarith))).1
    rw [Function.comp_apply, Function.comp_apply, φ.left_inv hxs, φ.left_inv hzs] at h1
    refine hl1 z hzs (hV (Metric.mem_closedBall.2 (by linarith))) fun v => ha'1 _ ?_ v
    have h2 : c * (δ * σ) = 2 * r := by
      have := hδ.1.ne'
      rw [hσ]
      field_simp
    rw [← dist_eq_norm]
    refine lt_of_mul_lt_mul_left ?_ hc.le
    linarith [hr.1]

/-- A contact form is made vertical on small balls. -/
theorem exists_vertical_ball [CompactSpace M] [T2Space M]
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M))
    (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e) (hei : Function.Injective e)
    (hed : ∀ x, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, E) e x))
    (hl : Manifold3.IsContactForm o l) (hlX : ∀ x, 0 < l x ![X x]) (hε : 0 < ε) :
    ∃ A > 0, ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, ∀ x,
      ∃ l' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ, Manifold.IsSmoothForm (𝓡 3) l' ∧
        (∀ z, A * r < dist (e z) (e x) → ∀ᶠ y in 𝓝 z, l' y = l y) ∧
        (∀ z, dist (e z) (e x) < r → z ∈ verticalSet X l') ∧ ∀ z, IsNearAt o e ε X l l' z := by
  suffices h : ∃ A > 0, ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, ∀ x ∈ (univ : Set M),
      ∃ l' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ, Manifold.IsSmoothForm (𝓡 3) l' ∧
        (∀ z, A * r < dist (e z) (e x) → ∀ᶠ y in 𝓝 z, l' y = l y) ∧
        (∀ z, dist (e z) (e x) < r → z ∈ verticalSet X l') ∧ ∀ z, IsNearAt o e ε X l l' z by
    simpa using h
  refine isCompact_univ.induction_on (p := fun S : Set M => ∃ A > 0, ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀,
      ∀ x ∈ S, ∃ l' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ,
        Manifold.IsSmoothForm (𝓡 3) l' ∧
        (∀ z, A * r < dist (e z) (e x) → ∀ᶠ y in 𝓝 z, l' y = l y) ∧
        (∀ z, dist (e z) (e x) < r → z ∈ verticalSet X l') ∧ ∀ z, IsNearAt o e ε X l l' z)
    ⟨1, one_pos, 1, one_pos, by simp⟩
    (fun S T hST ⟨A, hA, r₀, hr₀, h⟩ => ⟨A, hA, r₀, hr₀, fun r hr x hx => h r hr x (hST hx)⟩)
    (fun S T ⟨A, hA, r₀, hr₀, h⟩ ⟨A', hA', r₀', hr₀', h'⟩ => ⟨max A A', lt_max_of_lt_left hA,
      min r₀ r₀', lt_min hr₀ hr₀', fun r hr x hx => ?_⟩) fun p _ => ?_
  · rcases hx with hx | hx
    · obtain ⟨l', h1, h2, h3⟩ := h r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩ x hx
      exact ⟨l', h1, fun z hz => h2 z (lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.1.le) hz), h3⟩
    · obtain ⟨l', h1, h2, h3⟩ := h' r ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩ x hx
      exact ⟨l', h1, fun z hz => h2 z (lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.1.le) hz), h3⟩
  · obtain ⟨W, hW, h⟩ := exists_vertical_ball_near hX he hei hed hl hlX hε p
    exact ⟨W, mem_nhdsWithin_of_mem_nhds hW, h⟩

/-- **A contact form made vertical on small sets** that are far from each other, without harm to the
closed sets near which it is vertical already. -/
theorem exists_vertical_discs [CompactSpace M] [T2Space M]
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M))
    (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e) (hei : Function.Injective e)
    (hed : ∀ x, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, E) e x))
    (hl : Manifold3.IsContactForm o l) (hlX : ∀ x, 0 < l x ![X x]) {K : Set M} (hK : IsClosed K)
    (hKl : K ⊆ interior (verticalSet X l)) {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L) :
    ∃ C > 0, ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, ∀ (N : ℕ) (S : Fin N → Set M),
      (∀ i, ∀ x ∈ S i, ∀ y ∈ S i, dist (e x) (e y) ≤ L * r) →
      (∀ i j, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, C * r ≤ dist (e x) (e y)) →
      ∃ l' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ, Manifold3.IsContactForm o l' ∧
        (∀ x, 0 < l' x ![X x]) ∧ IsNear e ε X l l' ∧ K ⊆ interior (verticalSet X l') ∧
          ∀ i, S i ⊆ interior (verticalSet X l') := by
  obtain ⟨A, hA, r₁, hr₁, hball⟩ := exists_vertical_ball hX he hei hed hl hlX hε
  -- the distance of `K` from the points where the form is not vertical
  obtain ⟨ρ, hρ, hρK⟩ : ∃ ρ > 0, ∀ y ∈ K, ∀ z, dist (e z) (e y) < ρ →
      z ∈ interior (verticalSet X l) := by
    obtain ⟨ρ, hρ, h⟩ := Disjoint.exists_thickenings (s := e '' K)
      (t := e '' (interior (verticalSet X l))ᶜ) ((disjoint_image_iff hei).2
        (disjoint_compl_right_iff_subset.2 hKl)) (hK.isCompact.image he.continuous)
        (isOpen_interior.isClosed_compl.isCompact.image he.continuous).isClosed
    refine ⟨ρ, hρ, fun y hy z hz => by_contra fun hzl => disjoint_left.1 h
      (Metric.mem_thickening_iff.2 ⟨e y, mem_image_of_mem e hy, hz⟩)
        (Metric.self_subset_thickening hρ _ (mem_image_of_mem e hzl))⟩
  refine ⟨6 * A * L, by positivity, min (r₁ / (2 * L)) (ρ / (2 * A * L)), by positivity,
    fun r hr N S hd hs => ?_⟩
  have hr0 := hr.1
  have h1 : 2 * L * r < r₁ := by
    have := hr.2.trans_le (min_le_left _ _)
    rwa [lt_div_iff₀' (by positivity)] at this
  have h2 : 2 * A * L * r < ρ := by
    have := hr.2.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀' (by positivity)] at this
  -- the sets that are not near `K`
  let ι := {i // ∃ x ∈ S i, ∀ y ∈ K, ρ ≤ dist (e x) (e y)}
  choose p hpS hpK using fun i : ι => i.2
  choose l' hl' hl0 hl1 hl2 using fun i : ι => hball (2 * L * r) ⟨by positivity, h1⟩ (p i)
  have hALr : 0 < A * L * r := by positivity
  obtain ⟨m, hm, hmX, hmn, hmi, hml⟩ := exists_isNear_of_changes (ι := ι)
    (T := fun i => {z | dist (e z) (e (p i)) ≤ A * (2 * L * r)}) hl hlX hε.le
    (fun i j hij => disjoint_left.2 fun z hz hz' => by
      have h3 := hs i j (fun h => hij (Subtype.ext h)) _ (hpS i) _ (hpS j)
      have h4 : dist (e z) (e (p i)) ≤ A * (2 * L * r) := hz
      have h5 : dist (e z) (e (p j)) ≤ A * (2 * L * r) := hz'
      linarith [dist_triangle_left (e (p i)) (e (p j)) (e z)]) hl'
    (fun i x hx => hl0 i x (not_le.1 hx)) hl2
  have hfar : ∀ j, ∀ x ∈ S j, ∀ i : ι, i.1 ≠ j → ¬ dist (e x) (e (p i)) ≤ A * (2 * L * r) :=
    fun j x hx i hij h3 => by
      have h4 := hs j i hij.symm x hx _ (hpS i)
      linarith
  refine ⟨m, hm, hmX, hmn, fun y hy => mem_interior_verticalSet (hKl hy)
    ((hml y fun i h3 => ?_).mono fun z hz => hz.symm), fun j x hx => ?_⟩
  · have h4 : dist (e y) (e (p i)) ≤ A * (2 * L * r) := h3
    have h5 := hpK i y hy
    rw [dist_comm] at h5
    linarith
  · by_cases hj : ∃ x ∈ S j, ∀ y ∈ K, ρ ≤ dist (e x) (e y)
    · refine mem_interior_verticalSet (l₁ := l' ⟨j, hj⟩) ?_ ((hmi ⟨j, hj⟩ x fun i hi =>
        hfar j x hx i fun h => hi (Subtype.ext h)).mono fun z hz => hz.symm)
      refine interior_maximal (hl1 ⟨j, hj⟩) (isOpen_lt (he.continuous.dist continuous_const)
        continuous_const) ?_
      have h3 := hd j x hx _ (hpS ⟨j, hj⟩)
      change dist (e x) (e (p ⟨j, hj⟩)) < 2 * L * r
      nlinarith
    · push Not at hj
      obtain ⟨y, hy, hxy⟩ := hj x hx
      exact mem_interior_verticalSet (hρK y hy x hxy) ((hml x fun i =>
        hfar j x hx i fun h => by
          obtain ⟨y, hy, h5⟩ := hj (p i) (h ▸ hpS i)
          exact (hpK i y hy).not_gt h5).mono fun z hz => hz.symm)

end FurtherProofs.TautFoliation
