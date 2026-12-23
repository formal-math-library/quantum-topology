/-
Existence and uniqueness of segments in simply connected spaces with hyperbolically convex balls.
-/
import Canon.Lemmas.Geometry.Metric.HypConvex.GeodesicLifts
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# The metric theorem of Cartan and Hadamard

In a complete simply connected space with hyperbolically convex balls there is exactly one local
geodesic between two points; if moreover distances are approximated by lengths of paths, it is a
segment.

## Main results

* `HypConvex.GeoFrom.endPt_bijective`.
* `HypConvex.exists_isSegment`.
-/

open Real Set Metric Filter
open scoped Topology unitInterval

namespace HypConvex

variable {X : Type*} [MetricSpace X]

/-- Distances are approximated by lengths of paths. -/
def IsLengthMetric (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ p q : X, ∀ ε > 0, ∃ γ : ℝ → X, ContinuousOn γ (Icc 0 1) ∧ γ 0 = p ∧ γ 1 = q ∧
    eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (dist p q + ε)

/-- A constant curve is a local geodesic. -/
theorem isGeoOn_const (p : X) : IsGeoOn (fun _ : ℝ => p) 0 1 :=
  ⟨0, le_rfl, fun _ _ => ⟨1, one_pos, fun _ _ _ _ _ _ => by simp⟩⟩

namespace GeoFrom

variable {p : X}

/-- The part of a local geodesic up to the fraction `s`. -/
noncomputable def scale (c : GeoFrom p) (s : I) : GeoFrom p :=
  mk (fun t => c.toFun (s * t)) (by
    obtain ⟨L, hL, hc⟩ := c.isGeoOn
    refine ⟨L * s, mul_nonneg hL s.2.1, fun t ht => ?_⟩
    obtain ⟨δ, hδ, hd⟩ := hc (s * t) (unitInterval.mul_mem s.2 ht)
    refine ⟨δ, hδ, fun u hu u' hu' h1 h2 => ?_⟩
    have hle : ∀ w, |w - t| < δ → |(s : ℝ) * w - s * t| < δ := fun w hw => by
      rw [← mul_sub, abs_mul, abs_of_nonneg s.2.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) s.2.2).trans_lt hw
    rw [hd _ (unitInterval.mul_mem s.2 hu) _ (unitInterval.mul_mem s.2 hu') (hle u h1) (hle u' h2),
      ← mul_sub, abs_mul, abs_of_nonneg s.2.1, mul_assoc])
    (by rw [mul_zero]; exact c.toFun_zero)

theorem continuous_scale (c : GeoFrom p) : Continuous c.scale := by
  refine continuous_induced_rng.2 ?_
  exact ContinuousMap.continuous_of_continuous_uncurry _
    (c.1.continuous.Icc_extend'.comp (by fun_prop : Continuous fun q : I × I => (q.1 : ℝ) * q.2))

theorem endPt_scale (c : GeoFrom p) (s : I) : (c.scale s).endPt = c.1 s := by
  show c.toFun (s * (1 : I)) = _
  rw [Icc.coe_one, mul_one, toFun_coe]

variable (hloc : ∀ x : X, ∃ r, IsHypBall x r) [CompleteSpace X] [SimplyConnectedSpace X]
include hloc

/-- **Cartan–Hadamard**: between two points there is exactly one local geodesic. -/
theorem endPt_bijective : Function.Bijective (endPt (p := p)) := by
  set e₀ : GeoFrom p := mk _ (isGeoOn_const p) rfl
  have hstart : ∀ c : GeoFrom p, c.scale 0 = e₀ := fun c => by
    refine Subtype.ext (ContinuousMap.ext fun t => ?_)
    show c.toFun ((0 : I) * t) = p
    rw [Icc.coe_zero, zero_mul, toFun_zero]
  refine ⟨fun c c' he => ?_, fun q => ?_⟩
  · let γ : Path p c.endPt := ⟨c.1, c.2.2, rfl⟩
    let γ' : Path p c.endPt := ⟨c'.1, c'.2.2, he.symm⟩
    obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic γ γ'
    choose Γ hΓ0 hΓ using fun t : I => exists_lift_path hloc
      ⟨fun s => H (t, s), H.continuous.comp (Continuous.prodMk_right t)⟩ e₀ (by
        show p = H (t, 0)
        rw [H.eq_fst t (by simp)]
        exact c.2.2.symm)
    have hsep := T2Space.isSeparatedMap (endPt (p := p))
    have hl := isLocalHomeomorph_endPt (p := p) hloc
    have hm := hl.monodromy_theorem hsep H Γ (fun t s => congr_fun (hΓ t) s)
      (fun t => (hΓ0 t).trans (hΓ0 0).symm) 1
    have key : ∀ (c : GeoFrom p) (t : I), (∀ s, H (t, s) = c.1 s) → Γ t 1 = c.scale 1 :=
      fun c t h => congr_fun (hsep.eq_of_comp_eq hl.isLocallyInjective (Γ t).continuous
        c.continuous_scale (funext fun s => ((congr_fun (hΓ t) s).trans (h s)).trans
          (c.endPt_scale s).symm) 0 ((hΓ0 t).trans (hstart c).symm)) 1
    have hscale : ∀ c : GeoFrom p, c.scale 1 = c := fun c => by
      refine Subtype.ext (ContinuousMap.ext fun t => ?_)
      show c.toFun ((1 : I) * t) = _
      rw [Icc.coe_one, one_mul, toFun_coe]
    rw [← hscale c, ← hscale c', ← key c 0 fun s => H.apply_zero s,
      ← key c' 1 fun s => H.apply_one s, hm]
  · let γ := PathConnectedSpace.somePath p q
    obtain ⟨Γ, -, hΓ⟩ := exists_lift_path hloc ⟨γ, γ.continuous⟩ e₀ γ.source.symm
    exact ⟨Γ 1, (congr_fun hΓ 1).trans γ.target⟩

/-- The local geodesic from `p` to a point. -/
noncomputable def toEnd (q : X) : GeoFrom p :=
  ((endPt_bijective hloc).surjective q).choose

theorem endPt_toEnd (q : X) : (toEnd (p := p) hloc q).endPt = q :=
  ((endPt_bijective hloc).surjective q).choose_spec

/-- Near each point the local geodesic to it moves isometrically, and at the fraction `t` at most
`t` times as much. -/
theorem exists_toEnd_isometric (q : X) :
    ∃ ρ > 0, ∀ q' ∈ ball q ρ, ∀ q'' ∈ ball q ρ,
      dist (toEnd (p := p) hloc q') (toEnd hloc q'') = dist q' q'' ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        dist ((toEnd (p := p) hloc q').toFun t) ((toEnd (p := p) hloc q'').toFun t) ≤
          t * dist q' q'' := by
  obtain ⟨ρ, hρ, hiso, hsurj⟩ := exists_chart hloc (toEnd (p := p) hloc q)
  rw [endPt_toEnd] at hsurj
  refine ⟨ρ, hρ, fun q' hq' q'' hq'' => ?_⟩
  have hmem : ∀ x ∈ ball q ρ, toEnd (p := p) hloc x ∈ ball (toEnd hloc q) ρ := fun x hx => by
    obtain ⟨c, hc, hce⟩ := hsurj x hx
    rwa [(endPt_bijective hloc).injective ((endPt_toEnd hloc x).trans hce.symm)]
  have := hiso _ (hmem q' hq') _ (hmem q'' hq'')
  rwa [endPt_toEnd, endPt_toEnd] at this

end GeoFrom

variable {p q : X}

/-- The speed of a local geodesic is unique. -/
theorem HasSpeedOn.unique {c : ℝ → X} {L L' : ℝ} (h : HasSpeedOn c L 0 1)
    (h' : HasSpeedOn c L' 0 1) : L = L' := by
  obtain ⟨δ, hδ, hd⟩ := h 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨δ', hδ', hd'⟩ := h' 0 ⟨le_rfl, zero_le_one⟩
  set η := min 1 (min δ δ' / 2) with hη
  have h0 : 0 < η := lt_min one_pos (half_pos (lt_min hδ hδ'))
  have h1 : η ≤ min δ δ' / 2 := min_le_right _ _
  have e := hd η ⟨h0.le, min_le_left _ _⟩ 0 ⟨le_rfl, zero_le_one⟩
    (by rw [sub_zero, abs_of_pos h0]; linarith [min_le_left δ δ']) (by simpa using hδ)
  have e' := hd' η ⟨h0.le, min_le_left _ _⟩ 0 ⟨le_rfl, zero_le_one⟩
    (by rw [sub_zero, abs_of_pos h0]; linarith [min_le_right δ δ']) (by simpa using hδ')
  rw [sub_zero, abs_of_pos h0] at e e'
  exact mul_right_cancel₀ h0.ne' (e.symm.trans e')

variable (hloc : ∀ x : X, ∃ r, IsHypBall x r) (hlen : IsLengthMetric X) [CompleteSpace X]
  [SimplyConnectedSpace X]
include hloc hlen

/-- The speed of a local geodesic is the distance of its ends. -/
theorem speed_eq_dist (c : GeoFrom p) {L : ℝ} (hc : HasSpeedOn c.toFun L 0 1) :
    L = dist p c.endPt := by
  refine le_antisymm ?_ ?_
  · choose ℓ hℓ0 hℓ using fun x => (GeoFrom.toEnd (p := p) hloc x).isGeoOn
    have hlip : ∀ x, ∃ ρ > 0, ∀ y ∈ ball x ρ, ∀ z ∈ ball x ρ, ℓ y - ℓ z ≤ dist y z := fun x => by
      obtain ⟨ρ, hρ, h⟩ := GeoFrom.exists_toEnd_isometric (p := p) hloc x
      refine ⟨ρ, hρ, fun y hy z hz => ?_⟩
      obtain ⟨δ, hδ, hd⟩ := hℓ y 0 ⟨le_rfl, zero_le_one⟩
      obtain ⟨δ', hδ', hd'⟩ := hℓ z 0 ⟨le_rfl, zero_le_one⟩
      set η := min 1 (min δ δ' / 2) with hη
      have h0 : 0 < η := lt_min one_pos (half_pos (lt_min hδ hδ'))
      have h1 : η ≤ min δ δ' / 2 := min_le_right _ _
      have hm : η ∈ Icc (0 : ℝ) 1 := ⟨h0.le, min_le_left _ _⟩
      have e := hd η hm 0 ⟨le_rfl, zero_le_one⟩
        (by rw [sub_zero, abs_of_pos h0]; linarith [min_le_left δ δ']) (by simpa using hδ)
      have e' := hd' η hm 0 ⟨le_rfl, zero_le_one⟩
        (by rw [sub_zero, abs_of_pos h0]; linarith [min_le_right δ δ']) (by simpa using hδ')
      rw [sub_zero, abs_of_pos h0, GeoFrom.toFun_zero, dist_comm] at e e'
      have := ((dist_triangle p _ _).trans (add_le_add le_rfl
        ((dist_comm _ _).trans_le ((h y hy z hz).2 η hm))))
      rw [e, e'] at this
      exact le_of_mul_le_mul_right (by linarith) h0
    choose ρ hρ hρℓ using hlip
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨γ, hγc, hγ0, hγ1, hγv⟩ := hlen p c.endPt ε hε
    obtain ⟨t, t0, tmono, ⟨N, hN⟩, tsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
      (fun x => isOpen_ball.preimage (continuousOn_iff_continuous_domRestrict.1 hγc)
        (t := ball x (ρ x))) fun s _ => mem_iUnion.2 ⟨γ s, mem_ball_self (hρ _)⟩
    have hsum : ∀ n, ℓ (γ (t n)) ≤ ℓ (γ (t 0)) +
        ∑ i ∈ Finset.range n, dist (γ (t (i + 1))) (γ (t i)) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        obtain ⟨x, hx⟩ := tsub n
        have := hρℓ x (γ (t (n + 1))) (hx ⟨tmono n.le_succ, le_rfl⟩) (γ (t n))
          (hx ⟨le_rfl, tmono n.le_succ⟩)
        rw [Finset.sum_range_succ]
        linarith
    have h0 : ℓ p = 0 := by
      refine (hℓ p).unique ?_
      have : GeoFrom.toEnd (p := p) hloc p =
          GeoFrom.mk (fun _ : ℝ => p) (isGeoOn_const p) rfl :=
        (GeoFrom.endPt_bijective hloc).injective (GeoFrom.endPt_toEnd hloc p)
      rw [this]
      exact fun _ _ => ⟨1, one_pos, fun s hs s' hs' _ _ => by
        rw [GeoFrom.mk_toFun (isGeoOn_const p) rfl hs,
          GeoFrom.mk_toFun (isGeoOn_const p) rfl hs']
        simp⟩
    have hLℓ : L = ℓ c.endPt := by
      refine hc.unique ?_
      have := hℓ c.endPt
      rwa [(GeoFrom.endPt_bijective hloc).injective (GeoFrom.endPt_toEnd hloc c.endPt)] at this
    have h := hsum N
    rw [hN N le_rfl, t0] at h
    simp only [Icc.coe_one, Icc.coe_zero, hγ0, hγ1, h0, zero_add] at h
    have hv : ENNReal.ofReal (∑ i ∈ Finset.range N, dist (γ (t (i + 1))) (γ (t i))) ≤
        ENNReal.ofReal (dist p c.endPt + ε) := by
      refine le_trans ?_ hγv
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ => dist_nonneg]
      simp only [← edist_dist]
      exact eVariationOn.sum_le (u := fun i => (t i : ℝ)) (fun i j h => tmono h) fun i => (t i).2
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hv
    linarith
  · have hS : IsClosed ({t | dist p (c.toFun t) ≤ L * t} ∩ Icc 0 1) := by
      have := (isClosed_Icc (a := (0 : ℝ)) (b := 1)).isClosed_le
        (continuous_dist.comp_continuousOn (continuousOn_const (c := p).prodMk c.isGeoOn.continuousOn))
        (Continuous.continuousOn (by fun_prop : Continuous fun t : ℝ => L * t))
      convert this using 1
      ext
      simp [and_comm]
    have h := hS.Icc_subset_of_forall_mem_nhdsWithin (by simp [c.toFun_zero]) (fun t ht => ?_)
      (right_mem_Icc.2 zero_le_one)
    · simpa [c.toFun_one] using h
    obtain ⟨δ, hδ, hd⟩ := hc t ⟨ht.2.1, ht.2.2.le⟩
    refine mem_of_superset (Ioo_mem_nhdsGT (lt_min (lt_add_of_pos_right t hδ) ht.2.2))
      fun s hs => ?_
    have hs1 : s < t + δ := hs.2.trans_le (min_le_left _ _)
    have hst : 0 < s - t := sub_pos.2 hs.1
    have e := hd t ⟨ht.2.1, ht.2.2.le⟩ s ⟨ht.2.1.trans hs.1.le, hs.2.le.trans (min_le_right _ _)⟩
      (by simpa using hδ) (by rw [abs_of_pos hst]; linarith)
    rw [abs_sub_comm, abs_of_pos hst] at e
    show dist p (c.toFun s) ≤ L * s
    have h1 : dist p (c.toFun t) ≤ L * t := ht.1
    linarith [dist_triangle p (c.toFun t) (c.toFun s)]

/-- Every local geodesic is a segment. -/
theorem IsGeoOn.isSegment_global {c : ℝ → X} (h : IsGeoOn c 0 1) (h0 : c 0 = p) (h1 : c 1 = q) :
    IsSegment c p q := by
  obtain ⟨L, hL, hc⟩ := h
  -- every part of `c` is a local geodesic whose speed is the distance of its ends
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t →
      dist (c s) (c t) = L * (t - s) := fun s hs t ht hst => by
    have hsp : HasSpeedOn (fun u => c (s + u * (t - s))) (L * (t - s)) 0 1 := fun u hu => by
      have hm : ∀ v ∈ Icc (0 : ℝ) 1, s + v * (t - s) ∈ Icc (0 : ℝ) 1 := fun v hv =>
        Icc_subset_Icc hs.1 ht.2 (affine_mem hst hv)
      obtain ⟨δ, hδ, hd⟩ := hc _ (hm u hu)
      refine ⟨δ, hδ, fun v hv v' hv' h1 h2 => ?_⟩
      have hle : ∀ w, |w - u| < δ → |s + w * (t - s) - (s + u * (t - s))| < δ := fun w hw => by
        rw [add_sub_add_left_eq_sub, ← sub_mul, abs_mul]
        refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans_lt hw
        rw [abs_of_nonneg (sub_nonneg.2 hst)]
        linarith [hs.1, ht.2]
      rw [hd _ (hm v hv) _ (hm v' hv') (hle v h1) (hle v' h2), add_sub_add_left_eq_sub, ← sub_mul,
        abs_mul, abs_of_nonneg (sub_nonneg.2 hst)]
      ring
    have hg : IsGeoOn (fun u => c (s + u * (t - s))) 0 1 :=
      ⟨_, mul_nonneg hL (sub_nonneg.2 hst), hsp⟩
    have e := speed_eq_dist hloc hlen (GeoFrom.mk _ hg (by simp : _ = c s))
      (hsp.congr fun u hu => (GeoFrom.mk_toFun hg _ hu).symm)
    rw [← GeoFrom.toFun_one, GeoFrom.mk_toFun hg _ (right_mem_Icc.2 zero_le_one)] at e
    simpa using e.symm
  have hLd : dist p q = L := by
    simpa [h0, h1] using key 0 (left_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one)
      zero_le_one
  refine ⟨h0, h1, fun s hs t ht => ?_⟩
  rcases le_total s t with hst | hst
  · rw [key s hs t ht hst, hLd, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst), mul_comm]
  · rw [dist_comm, key t ht s hs hst, hLd, abs_of_nonneg (sub_nonneg.2 hst), mul_comm]

/-- Any two points are joined by a segment. -/
theorem exists_isSegment (p q : X) : ∃ c : ℝ → X, IsSegment c p q :=
  ⟨(GeoFrom.toEnd (p := p) hloc q).toFun, (GeoFrom.toEnd (p := p) hloc q).isGeoOn.isSegment_global
    hloc hlen (GeoFrom.toFun_zero _) ((GeoFrom.toFun_one _).trans (GeoFrom.endPt_toEnd hloc q))⟩

end HypConvex
