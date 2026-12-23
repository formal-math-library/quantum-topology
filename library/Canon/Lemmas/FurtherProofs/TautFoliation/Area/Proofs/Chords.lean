/-
The orbits along which a one-form has the least integral.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.LongOrbits
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.RimPositive
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.RimPotential

/-!
# The orbits with the least integral

Let a one-form grow along a flow, vanish near its saddles and have integrals of one sign over the
rims of its boxes.  Among all ways to join the saddles of index one to those of index two by orbits,
the arcs of the rims which turn one way have the least integral, if all other orbits are long.

## Main results

* `FurtherProofs.TautFoliation.exists_add_le_sum_orbitIntegral`
-/

noncomputable section

open Set Filter Topology Complex
open Canon Canon.MorseDynamics
open FurtherProofs.TautFoliation.RimField
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {M : Canon.ClosedOrientedManifold 3} {N : ℕ}

/-- On an arc the turning function has one sign. -/
theorem mul_pos_of_mem_arc {c : ℂ → ℝ} (hc : Continuous c) {v w : ℂ} (h0 : c w ≠ 0)
    (h : v ∈ arc c w) : 0 < c v * c w := by
  have hconn : IsPreconnected (c '' arc c w) :=
    isPreconnected_connectedComponentIn.image c hc.continuousOn
  have hsub : arc c w ⊆ {v | ‖v‖ = 1 ∧ (c v = 0 ↔ c w = 0)} := connectedComponentIn_subset _ _
  have hw : w ∈ arc c w := by
    refine mem_connectedComponentIn ?_
    by_contra hn
    rw [arc, connectedComponentIn_eq_empty hn] at h
    exact h
  have h0' : (0 : ℝ) ∉ c '' arc c w := by
    rintro ⟨u, hu, hu0⟩
    exact h0 ((hsub hu).2.1 hu0)
  by_contra hn
  have hv0 : c v ≠ 0 := fun h1 => h0' ⟨v, h, h1⟩
  have hlt : c v * c w < 0 := lt_of_le_of_ne (not_lt.1 hn) (mul_ne_zero hv0 h0)
  rcases mul_neg_iff.1 hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h0' (hconn.Icc_subset ⟨w, hw, rfl⟩ ⟨v, h, rfl⟩ ⟨h2.le, h1.le⟩)
  · exact h0' (hconn.Icc_subset ⟨v, h, rfl⟩ ⟨w, hw, rfl⟩ ⟨h1.le, h2.le⟩)

/-- **A potential on the zeros**: no orbit on a rim has a smaller integral than the difference of
its values at the ends. -/
theorem exists_potential {B : FlowBoxes M.carrier N} (h : B.Settles) (h' : B.reverse.Settles)
    {l : (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hl : Manifold.IsSmoothForm (𝓡 3) l)
    (hz : ∀ p ∈ B.newZeros, ∀ᶠ x in 𝓝 p, l x = 0) {K₂ : ℝ} (hK₂ : 0 ≤ K₂)
    (hb : ∀ i, ∫ θ in 0..2 * Real.pi, |onRim B l i θ| ≤ K₂) {s : ℝ}
    (hs : ∀ i, 0 < s * ∫ θ in 0..2 * Real.pi, onRim B l i θ) {v₀ : Fin N → ℂ}
    (hv₀ : ∀ i, ‖v₀ i‖ = 1 ∧ 0 < s * B.turning i (v₀ i)) :
    ∃ F : M.carrier → ℝ, (∀ x, |F x| ≤ K₂) ∧ ∀ i (v : ℂ) (p q : M.carrier), ‖v‖ = 1 →
      B.turning i v ≠ 0 →
        Tendsto (fun t => (FlowBoxes.toLinearZeroFlow h h').flow t (B.point i (v, 0))) atBot (𝓝 p) →
        Tendsto (fun t => (FlowBoxes.toLinearZeroFlow h h').flow t (B.point i (v, 0))) atTop (𝓝 q) →
        F q - F p ≤ orbitIntegral (FlowBoxes.toLinearZeroFlow h h') l (B.point i (v, 0)) ∧
        (s * B.turning i v < 0 →
          orbitIntegral (FlowBoxes.toLinearZeroFlow h h') l (B.point i (v, 0)) = F q - F p) ∧
        (v = v₀ i → F q - F p + |∫ θ in 0..2 * Real.pi, onRim B l i θ| =
          orbitIntegral (FlowBoxes.toLinearZeroFlow h h') l (B.point i (v, 0))) := by
  have hne : ∀ i, B.turning i (v₀ i) ≠ 0 := fun i h0 => by
    have := (hv₀ i).2
    rw [h0, mul_zero] at this
    exact this.false
  choose f hf hsupp hval using fun i => exists_rimPotential h h' hl hz i (hv₀ i).1 (hne i)
  have hF : ∀ i, ∀ x ∈ (B.chart i).source, ∑ j, f j x = f i x := fun i x hx =>
    Finset.sum_eq_single i (fun j _ hj => hsupp j x fun hxj =>
      disjoint_left.1 (B.disjoint hj) hxj hx) fun hi => (hi (Finset.mem_univ i)).elim
  refine ⟨fun x => ∑ j, f j x, fun x => ?_, fun i v p q hv hcv hp hq => ?_⟩
  · by_cases hx : ∃ i, x ∈ (B.chart i).source
    · obtain ⟨i, hi⟩ := hx
      simp only [hF i x hi]
      exact (hf i x).trans (hb i)
    · push Not at hx
      simp [fun i => hsupp i x (hx i), hK₂]
  · obtain ⟨hp', hq', h1, h2⟩ := hval i v p q hv hcv hp hq
    simp only [hF i p hp', hF i q hq']
    have habs : SignType.sign (B.turning i (v₀ i)) * ∫ θ in 0..2 * Real.pi, onRim B l i θ =
        |∫ θ in 0..2 * Real.pi, onRim B l i θ| := by
      have h3 := mul_pos (hv₀ i).2 (hs i)
      rw [mul_mul_mul_comm] at h3
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos
        (pos_of_mul_pos_right h3 (mul_self_nonneg s)) with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · rw [sign_pos h4, abs_of_pos h5, SignType.coe_one, one_mul]
      · rw [sign_neg h4, abs_of_neg h5, SignType.coe_neg_one, neg_one_mul]
    by_cases hmem : v ∈ arc (B.turning i) (v₀ i)
    · have h3 := mul_pos_of_mem_arc (B.isTurning i).contDiff.continuous (hne i) hmem
      refine ⟨?_, fun h4 => ?_, fun _ => ?_⟩
      · rw [h2 hmem, habs]
        exact le_add_of_nonneg_right (abs_nonneg _)
      · have h5 := mul_neg_of_neg_of_pos h4 (hv₀ i).2
        rw [mul_mul_mul_comm] at h5
        exact (h5.not_ge (mul_nonneg (mul_self_nonneg s) h3.le)).elim
      · rw [h2 hmem, habs]
    · refine ⟨(h1 hmem).ge, fun _ => h1 hmem, fun h3 => (hmem ?_).elim⟩
      rw [h3]
      exact mem_connectedComponentIn ⟨(hv₀ i).1, Iff.rfl⟩

/-- Orbits on the rims from one saddle in one direction are the same. -/
theorem exists_flow_eq_of_rim {B : FlowBoxes M.carrier N} {ψ : ℝ → M.carrier → M.carrier}
    (hψ : IsFlowOf ψ B.newField) {i j : Fin N} {v v' : ℂ} (hv : ‖v‖ = 1) (hv' : ‖v'‖ = 1)
    {q : M.carrier} (h : Tendsto (fun t => ψ t (B.point i (v, 0))) atBot (𝓝 q))
    (h' : Tendsto (fun t => ψ t (B.point j (v', 0))) atBot (𝓝 q)) {s : ℝ}
    (hs : s * B.turning i v < 0) (hs' : s * B.turning j v' < 0) :
    ∃ t, ψ t (B.point i (v, 0)) = B.point j (v', 0) := by
  obtain ⟨u, w, w₁, hu, rfl⟩ := exists_isRimOrbit (B.isTurning i) hv (right_ne_zero_of_mul hs.ne)
  obtain ⟨u', w', w₁', hu', rfl⟩ :=
    exists_isRimOrbit (B.isTurning j) hv' (right_ne_zero_of_mul hs'.ne)
  have hlim : ∀ {i : Fin N} {u : ℝ → ℂ} {w w₁ : ℂ}, IsRimOrbit (B.turning i) u w w₁ →
      Tendsto (fun t => ψ t (B.point i (u 0, 0))) atBot (𝓝 (B.point i (w, 0))) :=
    fun {i u w w₁} hu => by
    refine ((B.continuousAt_point i (B.mem_box_rim hu.source_mem.1)).tendsto.comp
      (hu.tendsto_atBot.prodMk_nhds tendsto_const_nhds)).congr fun t => ?_
    exact (flow_rim hψ hu t).symm
  have hq := tendsto_nhds_unique h (hlim hu)
  have hq' := tendsto_nhds_unique h' (hlim hu')
  have hmem : ∀ {i : Fin N} {w : ℂ}, ‖w‖ = 1 → B.point i (w, 0) ∈ (B.chart i).source := fun hw =>
    B.point_mem_source _ (B.mem_box_rim hw)
  obtain rfl : i = j := by
    by_contra hne
    exact disjoint_left.1 (B.disjoint hne) (hq ▸ hmem hu.source_mem.1) (hq' ▸ hmem hu'.source_mem.1)
  obtain rfl : w = w' := by
    have h1 := congrArg (B.coord i) (hq.symm.trans hq')
    rw [B.coord_point i (B.mem_box_rim hu.source_mem.1),
      B.coord_point i (B.mem_box_rim hu'.source_mem.1)] at h1
    exact congrArg Prod.fst h1
  obtain ⟨a, ha⟩ := hu.exists_add (B.isTurning i) hu' (by
    have h1 := mul_pos_of_neg_of_neg hs hs'
    rw [mul_mul_mul_comm] at h1
    exact pos_of_mul_pos_right h1 (mul_self_nonneg s))
  refine ⟨a, ?_⟩
  rw [flow_rim hψ hu a, ha 0, zero_add]

/-- Every turning function has either sign somewhere on the unit circle. -/
theorem exists_mul_turning_pos {c : ℂ → ℝ} (hc : IsTurning c) {s : ℝ} (hs : s ≠ 0) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ 0 < s * c v := by
  obtain ⟨w, hw, h0⟩ := hc.nonempty
  obtain ⟨τ, hτ, h⟩ := hc.linear w hw h0
  have hsτ : s * τ ≠ 0 := mul_ne_zero hs (by rcases hτ with rfl | rfl <;> norm_num)
  obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨w * exp ((δ / 2 / |s * τ| * (s * τ) : ℝ) * I), ?_, ?_⟩
  · rw [norm_mul, hw, Complex.norm_exp_ofReal_mul_I, one_mul]
  · rw [H (by
      rw [Real.dist_eq, sub_zero, abs_mul, abs_div, abs_abs, div_mul_cancel₀ _ (abs_pos.2 hsτ).ne',
        abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ)]
    have h1 : 0 < (s * τ) * (s * τ) := mul_self_pos.2 hsτ
    have h2 : s * (τ * (δ / 2 / |s * τ| * (s * τ))) =
      δ / 2 / |s * τ| * ((s * τ) * (s * τ)) := by ring
    rw [h2]
    positivity

/-- AREA/chords -/
theorem exists_add_le_sum_orbitIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {e : M.carrier → E} (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e) {k K L : ℝ}
    (hk : 0 < k) (hK : 0 < K) (hL : 0 < L) :
    ∃ C₀ > 0, ∀ {N : ℕ} (B : FlowBoxes M.carrier N) (h : B.Settles) (h' : B.reverse.Settles)
      {r C : ℝ}, 0 < r → r ≤ 1 → B.halfHeight ≤ r → C₀ ≤ C →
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
      ∀ s : ℝ, (∀ i, 0 < s * ∫ θ in 0..2 * Real.pi, onRim B l i θ) →
      ∀ σ u, IsOrbitSystem (FlowBoxes.toLinearZeroFlow h h') σ u →
      (∀ q ∈ B.zerosOf 1, ∃ i v, ‖v‖ = 1 ∧ s * B.turning i v < 0 ∧ u q = B.point i (v, 0)) →
      ∃ δ > 0, ∀ τ y, IsOrbitSystem (FlowBoxes.toLinearZeroFlow h h') τ y →
        (∀ q ∈ (FlowBoxes.toLinearZeroFlow h h').zeros 1,
          ∃ t, (FlowBoxes.toLinearZeroFlow h h').flow t (y q) = u q) ∨
          (∑ q ∈ (FlowBoxes.toLinearZeroFlow h h').zeros 1,
            orbitIntegral (FlowBoxes.toLinearZeroFlow h h') l (u q)) + δ ≤
          ∑ q ∈ (FlowBoxes.toLinearZeroFlow h h').zeros 1,
            orbitIntegral (FlowBoxes.toLinearZeroFlow h h') l (y q) := by
  obtain ⟨K₁, hK₁, hlong⟩ := exists_le_orbitIntegral he hk hK hL
  set K₂ : ℝ := K * L * (2 * Real.pi)
  have hK₂ : 0 < K₂ := by positivity
  refine ⟨max K₁ ((K₁ + 2 * K₂ + 1) / k), lt_max_of_lt_left hK₁,
    fun {N} B h h' {r C} hr hr1 hh hC hB hret l hl hlK hlk hlz s hs => ?_⟩
  specialize hlong B h h' hr hr1 hh ((le_max_left _ _).trans hC) hB hret l hl hlK hlk hlz
  have hflow : IsFlowOf (FlowBoxes.toLinearZeroFlow h h').flow B.newField :=
    (FlowBoxes.toLinearZeroFlow h h').isFlow
  have hzeros : ∀ k, ((FlowBoxes.toLinearZeroFlow h h').zeros k : Set M.carrier) = B.zerosOf k :=
    fun k => (B.finite_zerosOf k).coe_toFinset
  have hpot := fun v₀ K₂ => exists_potential h h' hl hlz (s := s) (v₀ := v₀) (K₂ := K₂)
  generalize FlowBoxes.toLinearZeroFlow h h' = H at *
  simp only [← hzeros, Finset.mem_coe] at hlong ⊢
  intro σ u hu hus
  have hgap : 2 * K₂ * r + r ≤ (k * C - K₁) * r := by
    have h1 : K₁ + 2 * K₂ + 1 ≤ k * C := by
      have h2 := (le_max_right _ _).trans hC
      rw [div_le_iff₀ hk] at h2
      linarith
    nlinarith
  have hb : ∀ i, ∫ θ in 0..2 * Real.pi, |onRim B l i θ| ≤ K₂ * r := fun i => by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
      (f := fun θ => |onRim B l i θ|) (C := K * (L * r)) fun θ _ => by
        rw [Real.norm_eq_abs, abs_abs]
        exact abs_onRim_le hK.le hL.le hr.le hB hlK i θ
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at h1
    refine (le_abs_self _).trans (h1.trans_eq ?_)
    simp only [K₂]
    ring
  -- a gap on every rim
  obtain ⟨δ, ⟨hδr, hδ⟩, hδ0⟩ : ∃ δ : ℝ, (δ ≤ r ∧ ∀ i, δ ≤ |∫ θ in 0..2 * Real.pi, onRim B l i θ|) ∧
      0 < δ :=
    ((((eventually_le_nhds hr).and (eventually_all.2 fun i => eventually_le_nhds (abs_pos.2
      (right_ne_zero_of_mul (hs i).ne')))).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  refine ⟨δ, hδ0, fun τ y hy => or_iff_not_imp_left.2 fun hne => ?_⟩
  push Not at hne
  obtain ⟨q₀, hq₀, hne⟩ := hne
  -- the cuts
  obtain ⟨v₀, hv₀, hcut⟩ : ∃ v₀ : Fin N → ℂ, (∀ i, ‖v₀ i‖ = 1 ∧ 0 < s * B.turning i (v₀ i)) ∧
      ∀ i v, ‖v‖ = 1 → B.turning i v ≠ 0 → y q₀ = B.point i (v, 0) → v = v₀ i := by
    choose a ha using fun i =>
      exists_mul_turning_pos (B.isTurning i) (left_ne_zero_of_mul (hs i).ne')
    by_cases hex : ∃ i v, ‖v‖ = 1 ∧ B.turning i v ≠ 0 ∧ y q₀ = B.point i (v, 0)
    · obtain ⟨i, v, hv, hcv, he⟩ := hex
      have hpos : 0 < s * B.turning i v := by
        refine (mul_ne_zero (left_ne_zero_of_mul (hs i).ne') hcv).lt_or_gt.resolve_left
          fun hneg => ?_
        obtain ⟨j, v', hv', hsv', he'⟩ := hus q₀ hq₀
        obtain ⟨t, ht⟩ := exists_flow_eq_of_rim hflow hv hv' (he ▸ hy.tendsto_atBot q₀ hq₀)
          (he' ▸ hu.tendsto_atBot q₀ hq₀) hneg hsv'
        exact hne t (by rw [he, he', ht])
      refine ⟨Function.update a i v, fun j => ?_, fun j v' hv' _ he' => ?_⟩
      · by_cases hj : j = i
        · subst hj
          rw [Function.update_self]
          exact ⟨hv, hpos⟩
        · rw [Function.update_of_ne hj]
          exact ha j
      · rw [he] at he'
        have hmem : ∀ {i : Fin N} {w : ℂ}, ‖w‖ = 1 → B.point i (w, 0) ∈ (B.chart i).source :=
          fun hw => B.point_mem_source _ (B.mem_box_rim hw)
        obtain rfl : i = j := by
          by_contra hne
          exact disjoint_left.1 (B.disjoint hne) (hmem hv) (he' ▸ hmem hv')
        have h1 := congrArg (B.coord i) he'
        rw [B.coord_point i (B.mem_box_rim hv), B.coord_point i (B.mem_box_rim hv')] at h1
        rw [Function.update_self]
        exact (congrArg Prod.fst h1).symm
    · exact ⟨a, ha, fun i v hv hcv he => (hex ⟨i, v, hv, hcv, he⟩).elim⟩
  obtain ⟨F, hF, hFI⟩ := hpot v₀ _ (mul_pos hK₂ hr).le hb hs hv₀
  have hF2 : ∀ p q, F p - F q ≤ 2 * K₂ * r := fun p q => by
    linarith [(abs_le.1 (hF p)).2, (abs_le.1 (hF q)).1]
  have hle : ∀ q ∈ H.zeros 1, F (τ q) - F q ≤ orbitIntegral H l (y q) := fun q hq => by
    rcases hlong (y q) q hq (τ q) (hy.bijOn.mapsTo hq) (hy.tendsto_atBot q hq)
      (hy.tendsto_atTop q hq) with ⟨i, v, hv, hcv, he⟩ | h1
    · rw [he]
      exact (hFI i v q (τ q) hv hcv (he ▸ hy.tendsto_atBot q hq) (he ▸ hy.tendsto_atTop q hq)).1
    · linarith [hF2 (τ q) q]
  have hlt : F (τ q₀) - F q₀ + δ ≤ orbitIntegral H l (y q₀) := by
    rcases hlong (y q₀) q₀ hq₀ (τ q₀) (hy.bijOn.mapsTo hq₀) (hy.tendsto_atBot q₀ hq₀)
      (hy.tendsto_atTop q₀ hq₀) with ⟨i, v, hv, hcv, he⟩ | h1
    · rw [he, ← (hFI i v q₀ (τ q₀) hv hcv (he ▸ hy.tendsto_atBot q₀ hq₀)
        (he ▸ hy.tendsto_atTop q₀ hq₀)).2.2 (hcut i v hv hcv he)]
      linarith [hδ i]
    · linarith [hF2 (τ q₀) q₀]
  have hueq : ∀ q ∈ H.zeros 1, orbitIntegral H l (u q) = F (σ q) - F q := fun q hq => by
    obtain ⟨i, v, hv, hsv, he⟩ := hus q hq
    have h1 := hu.tendsto_atBot q hq
    have h2 := hu.tendsto_atTop q hq
    rw [he] at h1 h2 ⊢
    exact (hFI i v _ _ hv (right_ne_zero_of_mul hsv.ne) h1 h2).2.1 hsv
  have hsum : ∀ {τ : M.carrier → M.carrier}, BijOn τ (H.zeros 1) (H.zeros 2) →
      ∑ q ∈ H.zeros 1, F (τ q) = ∑ q ∈ H.zeros 2, F q := fun {τ} hτ =>
    Finset.sum_nbij τ hτ.mapsTo hτ.injOn hτ.surjOn fun _ _ => rfl
  rw [Finset.sum_congr rfl hueq, Finset.sum_sub_distrib, hsum hu.bijOn, ← hsum hy.bijOn,
    ← Finset.sum_sub_distrib]
  have h1 := Finset.single_le_sum (f := fun q => orbitIntegral H l (y q) - (F (τ q) - F q))
    (fun q hq => sub_nonneg.2 (hle q hq)) hq₀
  rw [Finset.sum_sub_distrib] at h1
  linarith

end FurtherProofs.TautFoliation
