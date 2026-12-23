/-
The orbits between saddles outside the rims have large integrals.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.OrbitIntegral
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.SaddleOrbits

/-!
# The integral of a form along the long orbits

A flow is changed near small discs across it.  A one-form that is large on the old field has a large
integral along every orbit between saddles that does not run in a rim, because such an orbit goes
far outside the boxes.

## Main results

* `exists_le_orbitIntegral`
-/

noncomputable section

open Set Filter Topology Complex
open Canon Canon.MorseDynamics
open FurtherProofs.TautFoliation.RimField
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The linear map into the chart does not stretch the model. -/
theorem norm_ofModel_le {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 2) (p : ℂ × ℝ) :
    ‖ofModel r δ p‖ ≤ ‖p.1‖ + |p.2| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 : ‖p.1‖ ^ 2 = p.1.re ^ 2 + p.1.im ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    ring
  have h2 : (r⁻¹) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hr)
  have h3 : (δ / 2) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
  have h4 : 0 ≤ ‖p.1‖ * |p.2| := by positivity
  have h5 := mul_le_mul_of_nonneg_right h2 (add_nonneg (sq_nonneg p.1.re) (sq_nonneg p.1.im))
  have h6 := mul_le_mul_of_nonneg_right h3 (sq_nonneg p.2)
  simp only [ofModel, Real.norm_eq_abs, sq_abs, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, Matrix.cons_val]
  nlinarith [sq_abs p.2]

variable {M : ClosedOrientedManifold 3}

/-- **The long orbits.**  An orbit between saddles runs in a rim or has a large integral. -/
theorem exists_le_orbitIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {e : M.carrier → E} (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e) {k K L : ℝ}
    (hk : 0 < k) (hK : 0 < K) (hL : 0 < L) :
    ∃ K₁ > 0, ∀ {N : ℕ} (B : FlowBoxes M.carrier N) (h : B.Settles) (h' : B.reverse.Settles)
      {r C : ℝ}, 0 < r → r ≤ 1 → B.halfHeight ≤ r → K₁ ≤ C →
      (∀ i, ∀ x ∈ (B.chart i).source, ∀ v : Space, ‖differential (𝓡 3) 𝓘(ℝ, E) e x v‖ ≤
        L * (r * ‖differential (𝓡 3) (𝓡 3) (B.chart i) x v‖ +
          |differential (𝓡 3) (𝓡 3) (B.chart i) x v 2|)) →
      (∀ i j, ∀ x ∈ (B.chart i).source, ∀ t ≥ 0, B.flow t x ∈ (B.chart j).source →
        i = j ∧ B.chart i (B.flow t x) = B.chart i x + t • EuclideanSpace.single 2 1 ∨
          ∃ s ∈ Icc 0 t, C * r ≤ dist (e (B.flow s x)) (e x)) →
      ∀ l : (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ, Manifold.IsSmoothForm (𝓡 3) l →
      (∀ x (v : Space), |l x ![v]| ≤ K * ‖differential (𝓡 3) 𝓘(ℝ, E) e x v‖) →
      (∀ x ∉ B.boxes, k * ‖differential (𝓡 3) 𝓘(ℝ, E) e x (B.field x)‖ ≤ l x ![B.field x]) →
      (∀ p ∈ B.newZeros, ∀ᶠ x in 𝓝 p, l x = 0) →
      ∀ x, ∀ p ∈ B.zerosOf 1, ∀ q ∈ B.zerosOf 2,
        Tendsto (fun t => (FlowBoxes.toLinearZeroFlow h h').flow t x) atBot (𝓝 p) →
        Tendsto (fun t => (FlowBoxes.toLinearZeroFlow h h').flow t x) atTop (𝓝 q) →
        (∃ i v, ‖v‖ = 1 ∧ B.turning i v ≠ 0 ∧ x = B.point i (v, 0)) ∨
          (k * C - K₁) * r ≤ orbitIntegral (FlowBoxes.toLinearZeroFlow h h') l x := by
  refine ⟨88 * K * L + 44 * K * L / k, by positivity, fun {N} B h h' {r C} hr hr1 hδr hC hchart hfar
    l hl hlK hlk hl0 x p hp q hq hpx hqx => ?_⟩
  set ψ := (FlowBoxes.toLinearZeroFlow h h').flow
  have hψ : IsFlowOf ψ B.newField := (FlowBoxes.toLinearZeroFlow h h').isFlow
  obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hp
  obtain ⟨j, w', hw', rfl⟩ := mem_iUnion.1 hq
  set G : M.carrier → ℝ := fun y => l y ![B.newField y]
  have hG : Continuous G := (hl.contMDiff_apply_vectorField B.contMDiff_newField).continuous
  -- the form in the boxes
  have hcost : ∀ i, ∀ p ∈ RimField.box B.thickness, |G (B.point i p)| ≤ 2 * K * L * r *
      (‖(spaceField B.thickness (2 / B.halfHeight) (B.turning i) p).1‖ +
        |(spaceField B.thickness (2 / B.halfHeight) (B.turning i) p).2|) := fun i p hp => by
    have h1 := hchart i _ (B.point_mem_source i hp) (B.newField (B.point i p))
    rw [B.differential_newField i (B.point_mem_source i hp), B.coord_point i hp] at h1
    set v := spaceField B.thickness (2 / B.halfHeight) (B.turning i) p
    have h2 := norm_ofModel_le B.isThreshold.one_lt.le B.halfHeight_pos.le (by linarith) v
    have h3 : |ofModel B.radius B.halfHeight v 2| ≤ r * (‖v.1‖ + |v.2|) := by
      have h4 : ofModel B.radius B.halfHeight v 2 = B.halfHeight / 2 * v.2 := rfl
      rw [h4, abs_mul, abs_of_pos (half_pos B.halfHeight_pos)]
      exact mul_le_mul (by linarith [B.halfHeight_pos]) (le_add_of_nonneg_left (norm_nonneg _))
        (abs_nonneg _) hr.le
    calc |G (B.point i p)| ≤ K * _ := hlK _ _
      _ ≤ K * (L * (r * (‖v.1‖ + |v.2|) + r * (‖v.1‖ + |v.2|))) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) hK.le
        gcongr
      _ = _ := by ring
  -- the integrals between the boxes
  have hgain : ∀ i z j p s, normSq z ≤ 1 + 2 * B.thickness → p.2 = -2 →
      normSq p.1 ≤ 1 + 2 * B.thickness → 0 ≤ s → B.flow s (B.point i (z, 2)) = B.point j p →
      (∀ σ ∈ Icc 0 s, B.flow σ (B.point i (z, 2)) ∉ B.core) →
      k * (C * r) ≤ ∫ τ in 0..s, G (ψ τ (B.point i (z, 2))) :=
    fun i z j p s hz hp2 hpn hs hsx hcore => by
    have hzb : (z, (2 : ℝ)) ∈ RimField.box B.thickness := ⟨hz, by norm_num⟩
    have hpb : p ∈ RimField.box B.thickness := ⟨hpn, by rw [hp2]; norm_num⟩
    rcases hfar i j _ (B.point_mem_source i hzb) s hs (hsx ▸ B.point_mem_source j hpb) with
      ⟨rfl, h1⟩ | ⟨t, ht, h1⟩
    · -- the orbit is not vertical
      have h2 := congrArg (fun y => (toModel B.radius B.halfHeight y).2) h1
      rw [hsx] at h2
      simp only [map_add, Prod.snd_add] at h2
      rw [show (toModel B.radius B.halfHeight (B.chart i (B.point i p))).2 = -2 from
          hp2 ▸ congrArg Prod.snd (B.coord_point i hpb),
        show (toModel B.radius B.halfHeight (B.chart i (B.point i (z, 2)))).2 = 2 from
          congrArg Prod.snd (B.coord_point i hzb)] at h2
      have h3 : (toModel B.radius B.halfHeight (s • EuclideanSpace.single 2 1)).2 =
          s * (2 / B.halfHeight) := by simp [toModel]
      have h4 := mul_nonneg hs B.speed_pos.le
      linarith
    · exact (mul_le_mul_of_nonneg_left h1 hk.le).trans
        (FlowBoxes.mul_dist_le_integral hψ he hl hk hlk hz hp2 hpn hs hsx hcore ht)
  have hk1 : 44 * K * L * r ≤ k * (C * r) := by
    have h1 : 44 * K * L / k ≤ C := le_trans (le_add_of_nonneg_left (by positivity)) hC
    rw [div_le_iff₀' hk] at h1
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 hr.le
  have hzero : ∀ {m : Fin N} {v : ℂ}, ‖v‖ = 1 → B.turning m v = 0 → B.point m (v, 0) ∈ B.newZeros :=
    fun {m v} hv h0 => mem_iUnion.2 ⟨m, _, .inr ⟨v, ⟨hv, h0⟩, rfl⟩, rfl⟩
  rcases FlowBoxes.exists_top_or_rim hψ hw.1 hw'.1 hpx hqx with ⟨v, hv, rfl⟩ | ⟨γ, b, hγ, hb2, hγb⟩
  · -- a saddle is not on an orbit between others
    refine .inl ⟨i, v, hv, fun h0 => ?_, rfl⟩
    have h1 : ∀ t, ψ t (B.point i (v, 0)) = B.point i (v, 0) :=
      hψ.eq_self_of_field_eq_zero B.contMDiff_newField
        (FlowBoxes.field_eq_zero_of_mem_newZeros (hzero hv h0))
    simp only [h1] at hpx hqx
    have h2 := (tendsto_const_nhds_iff.1 hpx).symm.trans (tendsto_const_nhds_iff.1 hqx)
    have h3 : B.point i (w, 0) ∈ (FlowBoxes.toLinearZeroFlow h h').zeros 1 :=
      (B.finite_zerosOf 1).mem_toFinset.2 hp
    exact LinearZeroFlow.notMem_zeros_of_le_one le_rfl le_rfl h3
      (h2 ▸ (B.finite_zerosOf 2).mem_toFinset.2 hq)
  right
  have hγb' : γ b = ((γ b).1, 2) := Prod.ext rfl hb2
  obtain ⟨b₀, hb₀⟩ := FlowBoxes.exists_le_integral h hψ hG (by positivity) (by linarith) hcost hgain
    hw'.1 (i := i) (j := j) (z := (γ b).1) (hγb b le_rfl).1.1 (by
      rw [← hγb', ← (hγb b le_rfl).2.2]
      exact (hqx.comp (tendsto_atTop_add_const_right atTop b tendsto_id)).congr fun t => by
        rw [Function.comp_apply, id, hψ.map_add])
  rw [← hγb', ← (hγb b le_rfl).2.2] at hb₀
  have hF : Continuous fun t => G (ψ t x) :=
    hG.comp (hψ.continuous.comp (continuous_id.prodMk continuous_const))
  have hvanish : ∀ {y : M.carrier}, l y = 0 → G y = 0 := fun {y} hy => by
    simp only [G, hy]
    rfl
  obtain ⟨a, ha⟩ := ((hpx.eventually (hl0 _ (hzero hw.1 (eq_zero_of_mem_rimZeros hw)))).and
    (eventually_le_atBot b)).exists_forall_of_atBot
  obtain ⟨c, hc⟩ := (hqx.eventually (hl0 _ (hzero hw'.1 (eq_zero_of_mem_rimZeros
    hw')))).exists_forall_of_atTop
  have h1 : ∫ t in a..max (b₀ + b) c, G (ψ t x) = ∫ t, G (ψ t x) :=
    intervalIntegral.integral_eq_integral_of_support_subset fun t ht =>
      ⟨not_le.1 fun h1 => ht (hvanish (ha t h1).1), not_lt.1 fun h1 =>
        ht (hvanish (hc t ((le_max_right _ _).trans h1.le)))⟩
  have h2 := FlowBoxes.integral_orbit_eq_add hψ hG x b (max (b₀ + b) c)
  have h3 := hb₀ (max (b₀ + b) c - b) (by linarith [le_max_left (b₀ + b) c])
  have h4 : -(22 * (2 * K * L * r)) ≤ ∫ t in a..b, G (ψ t x) := by
    have hab : a ≤ b := (ha a le_rfl).2
    refine (FlowBoxes.neg_le_integral_point (by positivity) (hcost i) hγ hab fun τ hτ =>
      ⟨(hγb τ hτ.2).1, (hγb τ hτ.2).2.1⟩).trans_eq
        (intervalIntegral.integral_congr fun τ hτ => ?_)
    rw [uIcc_of_le hab] at hτ
    exact congrArg G (hγb τ hτ.2).2.2.symm
  have h5 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hF.intervalIntegrable a 0) (hF.intervalIntegrable 0 b)
  have h6 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hF.intervalIntegrable a 0) (hF.intervalIntegrable 0 (max (b₀ + b) c))
  show _ ≤ ∫ t, G (ψ t x)
  have h7 : 0 ≤ 44 * K * L / k * r := by positivity
  rw [← h1]
  linarith

end FurtherProofs.TautFoliation

end
