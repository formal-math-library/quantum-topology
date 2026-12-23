/-
Bigons of local geodesics between unit points.
-/
import Canon.Lemmas.Geometry.CATZero.AngleCurves
import Canon.Lemmas.Geometry.CATZero.Continuation
import Mathlib.Topology.Order.Compact

/-!
# Bigons with a shortest longer side

In a proper space with a radial structure that is locally CAT(0) away from the origin, a local
geodesic between unit points of speed less than `2` keeps away from the origin. So if two different
such curves with the same ends exist, a pair exists whose greater speed is least.

## Main results

* `Metric.RadialStructure.isLocalGeodesicOn_rescale`: a local geodesic with scaled ends.
* `Metric.RadialStructure.exists_min_bigon`: a shortest bigon.
-/

open Set Filter Topology

namespace Metric

variable {X : Type*} [PseudoMetricSpace X]

namespace RadialStructure

variable (R : RadialStructure X)

/-- A local geodesic scaled to other ends. -/
noncomputable def rescale (γ : ℝ → X) (α β : ℝ) (τ : ℝ) : X :=
  R.scale ((1 - τ) * α + τ * β) (γ (τ * β / ((1 - τ) * α + τ * β)))

/-- The speed of a scaled local geodesic. -/
noncomputable def rescaleSpeed (γ : ℝ → X) (L α β : ℝ) : ℝ :=
  √(α ^ 2 * dist R.origin (γ 0) ^ 2 + β ^ 2 * dist R.origin (γ 1) ^ 2 -
    α * β * (dist R.origin (γ 0) ^ 2 + dist R.origin (γ 1) ^ 2 - L ^ 2))

variable {R}

/-- **A local geodesic scales to one between scaled ends.** -/
theorem isLocalGeodesicOn_rescale (hG : HasGeodesics X) {γ : ℝ → X} {L α β : ℝ}
    (hγ : IsLocalGeodesicOn γ L (Icc 0 1)) (hα : 0 < α) (hβ : 0 < β) :
    IsLocalGeodesicOn (R.rescale γ α β) (R.rescaleSpeed γ L α β) (Icc 0 1) ∧
      R.rescale γ α β 0 = R.scale α (γ 0) ∧ R.rescale γ α β 1 = R.scale β (γ 1) := by
  refine ⟨fun τ hτ => ?_, by simp [rescale], by simp [rescale, hβ.ne']⟩
  have hL := hγ.speed_nonneg zero_lt_one
  set E : ℝ → ℝ := fun τ => (1 - τ) * α + τ * β
  have hE : ∀ τ ∈ Icc (0 : ℝ) 1, 0 < E τ := fun τ hτ => by
    rcases hτ.2.eq_or_lt with rfl | h
    · simpa [E] using hβ
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) hα) (mul_nonneg hτ.1 hβ.le)
  set s : ℝ → ℝ := fun τ => τ * β / E τ
  have hs : ∀ τ ∈ Icc (0 : ℝ) 1, s τ ∈ Icc (0 : ℝ) 1 := fun τ hτ => by
    refine ⟨div_nonneg (mul_nonneg hτ.1 hβ.le) (hE τ hτ).le, (div_le_one (hE τ hτ)).2 ?_⟩
    linarith [mul_nonneg (sub_nonneg.2 hτ.2) hα.le]
  obtain ⟨δ, hδ, hd⟩ := hγ (s τ) (hs τ hτ)
  have hc : ContinuousWithinAt s (Icc 0 1) τ :=
    (ContinuousAt.div (by fun_prop) (by fun_prop) (hE τ hτ).ne').continuousWithinAt
  obtain ⟨η, hη, hη'⟩ := Metric.continuousWithinAt_iff.1 hc δ hδ
  refine ⟨η, hη, fun u hu w hw => ?_⟩
  have e := hd _ ⟨hs u hu.1, hη' hu.1 (mem_ball.1 hu.2)⟩ _ ⟨hs w hw.1, hη' hw.1 (mem_ball.1 hw.2)⟩
  have hEu := hE u hu.1
  have hEw := hE w hw.1
  set K := α ^ 2 * dist R.origin (γ 0) ^ 2 + β ^ 2 * dist R.origin (γ 1) ^ 2 -
    α * β * (dist R.origin (γ 0) ^ 2 + dist R.origin (γ 1) ^ 2 - L ^ 2)
  have e' : dist (R.rescale γ α β u) (R.rescale γ α β w) ^ 2 = (u - w) ^ 2 * K := by
    simp only [rescale]
    rw [R.sq_dist_scale hG hEu.le hEw.le, inner, e, mul_pow, sq_abs,
      R.sq_norm_localGeodesic hL hγ (hs u hu.1), R.sq_norm_localGeodesic hL hγ (hs w hw.1)]
    simp only [K, s]
    field_simp
    simp only [E]
    ring
  rw [← Real.sqrt_sq (dist_nonneg (x := R.rescale γ α β u)), e', Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs, mul_comm]
  rfl

/-- Scaling by a positive factor is injective. -/
theorem eq_of_scale_eq {c : ℝ} (hc : 0 < c) {p q : X} (h : R.scale c p = R.scale c q) : p = q := by
  have := congrArg (R.scale c⁻¹) h
  rwa [R.scale_mul (inv_nonneg.2 hc.le) hc.le, R.scale_mul (inv_nonneg.2 hc.le) hc.le,
    inv_mul_cancel₀ hc.ne', R.scale_one, R.scale_one] at this

/-- Scaled local geodesics that agree come from ones that agree. -/
theorem eqOn_of_rescale_eqOn {γ γ' : ℝ → X} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (h : EqOn (R.rescale γ α β) (R.rescale γ' α β) (Icc 0 1)) : EqOn γ γ' (Icc 0 1) := by
  intro t ht
  have hD : 0 < (1 - t) * β + t * α := by
    rcases ht.2.eq_or_lt with rfl | h'
    · simpa using hα
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h') hβ) (mul_nonneg ht.1 hα.le)
  set τ := t * α / ((1 - t) * β + t * α) with hτdef
  have hτ : τ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (mul_nonneg ht.1 hα.le) hD.le,
    (div_le_one hD).2 (by linarith [mul_nonneg (sub_nonneg.2 ht.2) hβ.le])⟩
  have hE : (1 - τ) * α + τ * β = α * β / ((1 - t) * β + t * α) := by
    rw [hτdef]
    field_simp
    ring
  have hs : τ * β / ((1 - τ) * α + τ * β) = t := by
    rw [hE, hτdef]
    field_simp
  have := h hτ
  simp only [rescale, hs] at this
  exact eq_of_scale_eq (by rw [hE]; positivity) this

/-- A local geodesic between unit points keeps away from the origin by its speed. -/
theorem le_sq_dist_origin {γ : ℝ → X} {v : ℝ} (hγ : IsLocalGeodesicOn γ v (Icc 0 1))
    (h0 : dist R.origin (γ 0) = 1) (h1 : dist R.origin (γ 1) = 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    1 - v ^ 2 / 4 ≤ dist R.origin (γ t) ^ 2 ∧ dist R.origin (γ t) ≤ 1 := by
  have e := R.sq_norm_localGeodesic (hγ.speed_nonneg zero_lt_one) hγ ht
  rw [h0, h1] at e
  have h₁ : 0 ≤ t * (1 - t) * v ^ 2 :=
    mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg v)
  refine ⟨by nlinarith [mul_nonneg (sq_nonneg (2 * t - 1)) (sq_nonneg v)], ?_⟩
  exact (sq_le_one_iff₀ dist_nonneg).1 (by linarith)

variable [ProperSpace X]

/-- Closed balls of one radius about the points that short local geodesics between unit points
pass have the midpoint inequality. -/
theorem exists_radius (hloc : ∀ y, 0 < dist R.origin y → ∃ r > 0, IsCATZeroSet (ball y r))
    {V : ℝ} (hV : 0 ≤ V) (hV' : V < 2) :
    ∃ ρ > 0, ∀ p, 1 - V ^ 2 / 4 ≤ dist R.origin p ^ 2 → dist R.origin p ≤ 1 →
      IsCATZeroSet (closedBall p ρ) := by
  have hm : 0 < 1 - V ^ 2 / 4 := by nlinarith
  set K := closedBall R.origin 1 ∩ {p | 1 - V ^ 2 / 4 ≤ dist R.origin p ^ 2}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const ((continuous_const.dist continuous_id).pow 2))
  obtain ⟨ρ, hρ, h⟩ := exists_uniform_isCATZeroSet (fun p hp => hloc p (by
    rcases (dist_nonneg (x := R.origin) (y := p)).eq_or_lt with e | h
    · have := hp.2
      rw [mem_ofPred_eq, ← e] at this
      linarith
    · exact h)) hK
  exact ⟨ρ, hρ, fun p h₁ h₂ => h p ⟨by rwa [mem_closedBall, dist_comm], h₁⟩⟩

variable (R) in
/-- Two local geodesics of speeds `v`, `v'` between the same two unit points that differ
somewhere. -/
structure IsBigon (γ γ' : ℝ → X) (v v' : ℝ) : Prop where
  geodesic : IsLocalGeodesicOn γ v (Icc 0 1)
  geodesic' : IsLocalGeodesicOn γ' v' (Icc 0 1)
  start_eq : γ 0 = γ' 0
  end_eq : γ 1 = γ' 1
  start_norm : dist R.origin (γ 0) = 1
  end_norm : dist R.origin (γ 1) = 1
  ne : ∃ t ∈ Icc (0 : ℝ) 1, 0 < dist (γ t) (γ' t)

omit [ProperSpace X] in
/-- Bigons are symmetric in their sides. -/
theorem IsBigon.symm {γ γ' : ℝ → X} {v v' : ℝ} (h : R.IsBigon γ γ' v v') :
    R.IsBigon γ' γ v' v := by
  obtain ⟨t, ht, hne⟩ := h.ne
  exact ⟨h.geodesic', h.geodesic, h.start_eq.symm, h.end_eq.symm, h.start_eq ▸ h.start_norm,
    h.end_eq ▸ h.end_norm, t, ht, by rwa [dist_comm]⟩

/-- **Among the bigons of speeds below `2` one has the least greater speed.** -/
theorem exists_min_bigon (hdist : ∀ x y : X, dist x y = 0 → x = y)
    (hloc : ∀ y, 0 < dist R.origin y → ∃ r > 0, IsCATZeroSet (ball y r))
    {γ γ' : ℝ → X} {v v' : ℝ} (h : R.IsBigon γ γ' v v') (hv : v < 2) (hv' : v' < 2) :
    ∃ c c' w w', R.IsBigon c c' w w' ∧ w < 2 ∧ w' < 2 ∧
      ∀ d d' u u', R.IsBigon d d' u u' → max w w' ≤ max u u' := by
  set V := max v v'
  have hv0 := h.geodesic.speed_nonneg zero_lt_one
  have hV0 : 0 ≤ V := hv0.trans (le_max_left _ _)
  obtain ⟨ρ, hρ, hball⟩ := exists_radius hloc hV0 (max_lt hv hv')
  -- bigons of speeds at most `V` are recognised by their values at finitely many times
  obtain ⟨M, hM0, hVM⟩ : ∃ M : ℕ, 1 ≤ M ∧ V / M ≤ ρ / 8 := by
    refine ⟨max 1 ⌈V / (ρ / 8)⌉₊, le_max_left _ _, ?_⟩
    rw [div_le_iff₀ (by positivity), ← div_le_iff₀' (by positivity)]
    exact (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 hM0
  set g : ℕ → ℝ := fun i => min ((i : ℝ) / M) 1
  have hg : ∀ i, g i ∈ Icc (0 : ℝ) 1 := fun i =>
    ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have hgeo : ∀ {c : ℝ → X} {w : ℝ}, IsLocalGeodesicOn c w (Icc 0 1) → w ≤ V →
      dist R.origin (c 0) = 1 → dist R.origin (c 1) = 1 → ∀ a ∈ Icc (0 : ℝ) 1,
        ∀ b ∈ Icc (0 : ℝ) 1, |a - b| ≤ 1 / M → dist (c a) (c b) = w * |a - b| := by
    intro c w hc hwV c0 c1 a ha b hb hab
    obtain ⟨e₁, e₂⟩ := le_sq_dist_origin hc c0 c1 ha
    have hw := hc.speed_nonneg zero_lt_one
    refine (hball (c a) (le_trans ?_ e₁) e₂).dist_eq_of_isLocalGeodesicOn (a := min a b)
      (b := max a b) (hc.mono (Icc_subset_Icc (le_min ha.1 hb.1) (max_le ha.2 hb.2)))
      (fun τ hτ => ?_) ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
    · linarith [pow_le_pow_left₀ hw hwV 2]
    · rw [mem_closedBall]
      have hτI : τ ∈ Icc (0 : ℝ) 1 :=
        ⟨(le_min ha.1 hb.1).trans hτ.1, hτ.2.trans (max_le ha.2 hb.2)⟩
      refine (hc.dist_le hτI ha).trans ?_
      have : |τ - a| ≤ |a - b| := by
        rw [abs_le]
        rcases le_total a b with hle | hle
        · rw [min_eq_left hle, max_eq_right hle] at hτ
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
          constructor <;> linarith [hτ.1, hτ.2]
        · rw [min_eq_right hle, max_eq_left hle] at hτ
          rw [abs_of_nonneg (sub_nonneg.2 hle)]
          constructor <;> linarith [hτ.1, hτ.2]
      calc w * |τ - a| ≤ V * (1 / M) := by gcongr; exact this.trans hab
        _ ≤ ρ := by rw [← div_eq_mul_one_div]; linarith
  have hsep : ∀ {d d' : ℝ → X} {u u' : ℝ}, R.IsBigon d d' u u' → u ≤ V → u' ≤ V →
      ∃ i ≤ M, ρ / 8 ≤ dist (d (g i)) (d' (g i)) := by
    intro d d' u u' hb hu hu'
    by_contra hcon
    push Not at hcon
    obtain ⟨t, ht, hne⟩ := hb.ne
    have hclose : ∀ τ ∈ Icc (0 : ℝ) 1, dist (d' τ) (d τ) ≤ 3 * ρ / 8 := fun τ hτ => by
      set i := ⌊(M : ℝ) * τ⌋₊
      have hiM : i ≤ M := Nat.floor_le_of_le (by nlinarith [hτ.2])
      have h₁ : (i : ℝ) ≤ M * τ := Nat.floor_le (by positivity [hτ.1])
      have h₂ : (M : ℝ) * τ < i + 1 := Nat.lt_floor_add_one _
      have hgi : g i = i / M := min_eq_left ((div_le_one hM).2 (Nat.cast_le.2 hiM))
      have hd : |τ - g i| ≤ 1 / M := by
        rw [hgi, show τ - (i : ℝ) / M = (M * τ - i) / M by field_simp, abs_div, Nat.abs_cast,
          abs_of_nonneg (by linarith)]
        gcongr
        linarith
      have k₁ := (hb.geodesic.dist_le hτ (hg i)).trans (mul_le_mul hu hd (abs_nonneg _) hV0)
      have k₂ := (hb.geodesic'.dist_le hτ (hg i)).trans (mul_le_mul hu' hd (abs_nonneg _) hV0)
      rw [← div_eq_mul_one_div] at k₁ k₂
      linarith [dist_triangle4 (d' τ) (d' (g i)) (d (g i)) (d τ), hcon i hiM,
        dist_comm (d' (g i)) (d (g i)), dist_comm (d (g i)) (d τ)]
    have hle := hb.geodesic.dist_le_chord hb.geodesic' (fun τ hτ => ?_) ht
    · rw [hb.start_eq, hb.end_eq, dist_self, dist_self] at hle
      linarith
    · obtain ⟨e₁, e₂⟩ := le_sq_dist_origin hb.geodesic hb.start_norm hb.end_norm
        (Ioo_subset_Icc_self hτ)
      refine ⟨closedBall (d τ) ρ, hball _ ?_ e₂, ?_⟩
      · linarith [pow_le_pow_left₀ (hb.geodesic.speed_nonneg zero_lt_one) hu 2]
      · have hlim := tendsto_iff_dist_tendsto_zero.1
          (hb.geodesic.continuousOn.continuousAt (Icc_mem_nhds hτ.1 hτ.2))
        filter_upwards [hlim.eventually (ge_mem_nhds (show (0 : ℝ) < ρ / 8 by positivity)),
          Icc_mem_nhds hτ.1 hτ.2] with σ hσ hσI
        exact ⟨mem_closedBall.2 (by linarith),
          mem_closedBall.2 (by linarith [dist_triangle (d' σ) (d σ) (d τ), hclose σ hσI])⟩
  -- the compact set of such data
  set B : Set (ℝ → X) := univ.pi fun _ => closedBall R.origin 1
  set cond : Set (((ℝ → X) × (ℝ → X)) × (ℝ × ℝ)) :=
    {p | ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, |a - b| ≤ 1 / M →
      dist (p.1.1 a) (p.1.1 b) = p.2.1 * |a - b| ∧ dist (p.1.2 a) (p.1.2 b) = p.2.2 * |a - b|} ∩
    ({p | dist (p.1.1 0) (p.1.2 0) = 0 ∧ dist (p.1.1 1) (p.1.2 1) = 0 ∧
        dist R.origin (p.1.1 0) = 1 ∧ dist R.origin (p.1.1 1) = 1} ∩
      ⋃ i ∈ {i | i ≤ M}, {p | ρ / 8 ≤ dist (p.1.1 (g i)) (p.1.2 (g i))})
  have hcond : IsClosed cond := by
    refine IsClosed.inter ?_ (IsClosed.inter ?_
      ((finite_le_nat M).isClosed_biUnion fun i _ => isClosed_le continuous_const (by fun_prop)))
    · simp only [ofPred_forall, ofPred_and]
      exact isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_iInter fun b =>
        isClosed_iInter fun _ => isClosed_iInter fun _ =>
          (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))
    · simp only [ofPred_and]
      refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)) <;>
        exact isClosed_eq (by fun_prop) continuous_const
  set F := ((B ×ˢ B) ×ˢ (Icc (0 : ℝ) V ×ˢ Icc (0 : ℝ) V)) ∩ cond
  have hF : IsCompact F := by
    refine IsCompact.inter_right ?_ hcond
    exact ((isCompact_univ_pi fun _ => isCompact_closedBall _ _).prod
      (isCompact_univ_pi fun _ => isCompact_closedBall _ _)).prod
        (isCompact_Icc.prod isCompact_Icc)
  have hclamp : ∀ {c : ℝ → X} (t : ℝ), t ∈ Icc (0 : ℝ) 1 → c (max 0 (min t 1)) = c t :=
    fun {c} t ht => by rw [min_eq_left ht.2, max_eq_right ht.1]
  have hmem : ∀ {d d' : ℝ → X} {u u' : ℝ}, R.IsBigon d d' u u' → u ≤ V → u' ≤ V →
      ((fun t => d (max 0 (min t 1)), fun t => d' (max 0 (min t 1))), (u, u')) ∈ F := by
    intro d d' u u' hb hu hu'
    have hI : ∀ t : ℝ, max 0 (min t 1) ∈ Icc (0 : ℝ) 1 := fun t =>
      ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
    have hB' := hb.symm
    refine ⟨⟨⟨fun t _ => ?_, fun t _ => ?_⟩, ⟨hb.geodesic.speed_nonneg zero_lt_one, hu⟩,
      hb.geodesic'.speed_nonneg zero_lt_one, hu'⟩, fun a ha b hb₂ hab => ?_, ?_, ?_⟩
    · rw [mem_closedBall, dist_comm]
      exact (le_sq_dist_origin hb.geodesic hb.start_norm hb.end_norm (hI t)).2
    · rw [mem_closedBall, dist_comm]
      exact (le_sq_dist_origin hB'.geodesic hB'.start_norm hB'.end_norm (hI t)).2
    · simp only [hclamp a ha, hclamp b hb₂]
      exact ⟨hgeo hb.geodesic hu hb.start_norm hb.end_norm a ha b hb₂ hab,
        hgeo hB'.geodesic hu' hB'.start_norm hB'.end_norm a ha b hb₂ hab⟩
    · simp only [mem_ofPred_eq, hclamp 0 (left_mem_Icc.2 zero_le_one),
        hclamp 1 (right_mem_Icc.2 zero_le_one), hb.start_eq, hb.end_eq, dist_self, true_and]
      exact ⟨hb.start_eq ▸ hb.start_norm, hb.end_eq ▸ hb.end_norm⟩
    · obtain ⟨i, hi, hd⟩ := hsep hb hu hu'
      refine mem_biUnion (show i ∈ {i | i ≤ M} from hi) ?_
      simpa only [mem_ofPred_eq, hclamp _ (hg i)] using hd
  obtain ⟨⟨⟨c, c'⟩, ⟨w, w'⟩⟩, ⟨⟨-, hw, hw'⟩, hgd, hends, hneq⟩, hmin⟩ := hF.exists_isMinOn
    ⟨_, hmem h (le_max_left _ _) (le_max_right _ _)⟩
    (f := fun p => max p.2.1 p.2.2) (by fun_prop)
  have hball' : ∀ t a, a ∈ Icc (0 : ℝ) 1 ∩ ball t (1 / (2 * M)) → ∀ b,
      b ∈ Icc (0 : ℝ) 1 ∩ ball t (1 / (2 * M)) → |a - b| ≤ 1 / M := fun t a ha b hb => by
    have h₁ := mem_ball.1 ha.2
    have h₂ := mem_ball.1 hb.2
    rw [Real.dist_eq] at h₁ h₂
    rw [show (1 : ℝ) / M = 1 / (2 * M) + 1 / (2 * M) by field_simp; ring]
    linarith [abs_sub_le a t b, abs_sub_comm b t]
  obtain ⟨e0, e1, n0, n1⟩ := hends
  have he : ∀ {p q : X}, dist p q = 0 → dist R.origin p = dist R.origin q := fun {p q} hpq => by
    have := abs_dist_sub_le p q R.origin
    rw [hpq, abs_nonpos_iff, sub_eq_zero, dist_comm p, dist_comm q] at this
    exact this
  refine ⟨c, c', w, w', ⟨fun t _ => ⟨1 / (2 * M), by positivity, fun a ha b hb =>
      (hgd a ha.1 b hb.1 (hball' t a ha b hb)).1⟩, fun t _ => ⟨1 / (2 * M), by positivity,
      fun a ha b hb => (hgd a ha.1 b hb.1 (hball' t a ha b hb)).2⟩, ?_, ?_, n0, n1, ?_⟩,
    hw.2.trans_lt (max_lt hv hv'), hw'.2.trans_lt (max_lt hv hv'), fun d d' u u' hb => ?_⟩
  · exact hdist _ _ e0
  · exact hdist _ _ e1
  · obtain ⟨i, -, hd⟩ := mem_iUnion₂.1 hneq
    exact ⟨g i, hg i, lt_of_lt_of_le (by positivity) hd⟩
  · by_cases hle : max u u' ≤ V
    · exact hmin (hmem hb ((le_max_left _ _).trans hle) ((le_max_right _ _).trans hle))
    · exact (max_le (hw.2) hw'.2).trans (le_of_not_ge hle)

end RadialStructure

end Metric
