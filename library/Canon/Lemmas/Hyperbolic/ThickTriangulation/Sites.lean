/-
The system of sites of the net and the horoballs of a structure of finite volume.
-/
import Canon.Lemmas.Hyperbolic.ThickTriangulation.Minimisers

/-!
# The sites of a thick net

In finite volume the points of the net and the vectors of the horoballs form a system of sites on
which the group acts with compact core: where two sites are nearest one of them is a point, and
the points have finitely many orbits.

## Main results

* `Hyperbolic.ThickTriangulation.ThickNet.sites`, `ThickNet.action`: the system and the action.
-/

noncomputable section

open Matrix MatrixGroups Set Metric

namespace Hyperbolic.ThickTriangulation.ThickNet

open SiteCells

variable {X : Type*} [TopologicalSpace X] {K : Scale} {S : CompleteStructure X}
  (Nt : ThickNet K S) (hΓ : S.Γ ≤ orientationPreserving)

omit Nt in
/-- The vector of a horoball is a nonzero null vector of the closed cone. -/
theorem cuspVector_mem (hH : IsLift S.matrixGroup) {P : SL(2, ℂ)}
    (hP : (transPart S.matrixGroup P).Nonempty) :
    K.cuspVector S.matrixGroup P ∈ causal ∧ K.cuspVector S.matrixGroup P ≠ 0 ∧
      quad (K.cuspVector S.matrixGroup P) = 0 := by
  have := hH.discrete
  obtain ⟨h1, h2, h3⟩ := horoballVector_mem P⁻¹
  have hc : 0 < 2 * Real.cosh K.δ / √(2 * K.E) * cuspWidth S.matrixGroup P := by
    have := cuspWidth_pos hP
    have := K.E_pos
    positivity
  rw [Scale.cuspVector, smul_smul]
  refine ⟨smul_mem_causal hc.le h1, smul_ne_zero hc.ne' h2, ?_⟩
  show quad (_ • horoballVector P⁻¹) = 0
  rw [quad_smul, h3, mul_zero]

include hΓ in
/-- Each site vector is a nonzero vector of the closed cone. -/
theorem siteVectors_subset {v : Space} (hv : v ∈ Nt.siteVectors) : v ∈ causal ∧ v ≠ 0 := by
  rcases hv with ⟨q, -, rfl⟩ | ⟨P, hP, rfl⟩
  · exact ⟨future_subset_causal (ofPoint_mem_future q),
      fun h => zero_notMem_future (h ▸ ofPoint_mem_future q)⟩
  · obtain ⟨h1, h2, -⟩ := cuspVector_mem (CompleteStructure.isLift_matrixGroup hΓ) hP
    exact ⟨h1, h2⟩

omit Nt in
/-- Two horoballs with proportional vectors are one. -/
theorem cuspVector_eq_of_smul (hH : IsLift S.matrixGroup) {P Q : SL(2, ℂ)}
    (hP : (transPart S.matrixGroup P).Nonempty) (hQ : (transPart S.matrixGroup Q).Nonempty) {c : ℝ}
    (hc : c • K.cuspVector S.matrixGroup P = K.cuspVector S.matrixGroup Q) :
    K.cuspVector S.matrixGroup Q = K.cuspVector S.matrixGroup P := by
  have := hH.discrete
  have hw := cuspWidth_pos hP
  have hr : 0 < √(2 * K.E) := Real.sqrt_pos.2 (by linarith [K.E_pos])
  set T := (cuspWidth S.matrixGroup P / √(2 * K.E)) * (|c| + 2) with hT
  have hT0 : 0 < T := by positivity
  set p := P⁻¹ • UpperHalfSpace.mk 0 T hT0
  have hval : polar (K.cuspVector S.matrixGroup P) (ofPoint p) = 2 * Real.cosh K.δ * (1 / (|c| + 2)) := by
    rw [Scale.polar_cuspVector, smul_inv_smul, UpperHalfSpace.mk_t, hT]
    congr 1
    field_simp
  have hlt : ∀ x : ℝ, x < |c| + 2 → x * (1 / (|c| + 2)) < 1 := fun x hx => by
    rw [mul_one_div, div_lt_one (by positivity)]
    exact hx
  have hpos : 0 < 2 * Real.cosh K.δ := by positivity
  refine K.cuspVector_eq_of_near hH (p := p) (q := p) ?_ ?_ (by simp)
  · rw [K.inHoroball_iff hP, hval]
    exact mul_lt_of_lt_one_right hpos (by simpa using hlt 1 (by linarith [abs_nonneg c]))
  · rw [K.inHoroball_iff hQ, ← hc, map_smul, LinearMap.smul_apply, hval, smul_eq_mul,
      mul_left_comm]
    exact mul_lt_of_lt_one_right hpos (hlt c (by linarith [le_abs_self c]))

include hΓ in
/-- Each site is nearer to itself than to another. -/
theorem polar_lt_of_ne {a b : Nt.Site hΓ} (hne : a ≠ b) :
    polar a.vec a.vec < polar a.vec b.vec := by
  have hH := CompleteStructure.isLift_matrixGroup hΓ
  have hne' : a.vec ≠ b.vec := fun h => hne (Orbit.vec_injective h)
  rcases Nt.vec_mem_siteVectors hΓ a with ⟨q, hq, hv⟩ | ⟨P, hP, hv⟩
  · rw [← hv]
    rcases Nt.vec_mem_siteVectors hΓ b with ⟨r, hr, hw⟩ | ⟨Q, hQ, hw⟩
    · rw [← hw, polar_ofPoint, polar_ofPoint, dist_self, Real.cosh_zero]
      have := Real.one_lt_cosh.2 (dist_ne_zero.2 fun h : q = r => hne' (by rw [← hv, ← hw, h]))
      linarith
    · rw [hw, polar_ofPoint, dist_self, Real.cosh_zero, polar_comm]
      have h := not_lt.1 (mt (K.inHoroball_iff hQ).2 (Nt.notInHoroball hH hq Q))
      linarith [Real.one_lt_cosh.2 K.δ_pos.ne']
  · obtain ⟨h1, h2, h3⟩ := cuspVector_mem hH hP
    obtain ⟨k1, k2⟩ := Nt.siteVectors_subset hΓ (Nt.vec_mem_siteVectors hΓ b)
    rw [hv, polar_self, h3, mul_zero]
    refine lt_of_le_of_ne (polar_nonneg h1 k1) fun h0 => ?_
    rcases Nt.vec_mem_siteVectors hΓ b with ⟨r, -, hw⟩ | ⟨Q, hQ, hw⟩
    · rw [← hw, polar_comm] at h0
      exact (polar_pos (ofPoint_mem_future r) h1 h2).ne h0
    · rw [hw] at h0
      obtain ⟨c, hc⟩ := exists_smul_eq_of_polar_eq_zero (cuspVector_mem hH hQ).1 h1 h2 h0.symm
      exact hne' (by rw [hv, hw, cuspVector_eq_of_smul hH hP hQ hc])

variable (hS : S.volume < ⊤)

/-- A bound on the depths of the tubes. -/
def depthBound : ℝ := (Nt.exists_depth_bound hΓ hS).choose

include hΓ hS in
/-- The bound is at least one and bounds the depths. -/
theorem depthBound_spec :
    1 ≤ Nt.depthBound hΓ hS ∧
      ∀ P, IsTube S.matrixGroup K.E P → tubeDepth S.matrixGroup K.E P ≤ Nt.depthBound hΓ hS :=
  (Nt.exists_depth_bound hΓ hS).choose_spec

include hΓ hS in
/-- Every point has a site with value below the bound. -/
theorem exists_value_lt (p : UpperHalfSpace) :
    ∃ a : Nt.Site hΓ, polar a.vec (ofPoint p) < 2 * Real.cosh (Nt.depthBound hΓ hS) := by
  obtain ⟨h1, hD⟩ := Nt.depthBound_spec hΓ hS
  have hδ := K.δ_le
  have hδ0 := K.δ_pos
  have key : ∀ q ∈ Nt.carrier, dist p q < Nt.depthBound hΓ hS →
      ∃ a : Nt.Site hΓ, polar a.vec (ofPoint p) < 2 * Real.cosh (Nt.depthBound hΓ hS) := by
    intro q hq hd
    obtain ⟨a, ha⟩ := Nt.exists_vec_eq hΓ (.inl ⟨q, hq, rfl⟩)
    refine ⟨a, ?_⟩
    rw [ha, polar_ofPoint, dist_comm]
    have := Real.cosh_lt_cosh.2 (show |dist p q| < |Nt.depthBound hΓ hS| by
      rwa [abs_of_nonneg dist_nonneg, abs_of_pos (by linarith)])
    linarith
  by_cases hout : OutsideTubes S.matrixGroup K.E p
  · rcases Nt.exists_near_outside hout with ⟨P, hP⟩ | ⟨q, hq, hd⟩
    · obtain ⟨a, ha⟩ := Nt.exists_vec_eq hΓ (.inr ⟨P, hP.1, rfl⟩)
      refine ⟨a, (ha ▸ (K.inHoroball_iff hP.1).1 hP).trans ?_⟩
      have := Real.cosh_lt_cosh.2 (show |K.δ| < |Nt.depthBound hΓ hS| by
        rw [abs_of_pos hδ0, abs_of_pos (by linarith)]; linarith)
      linarith
    · exact key q hq (by linarith)
  · simp only [OutsideTubes, not_forall, not_not] at hout
    obtain ⟨P, hP, hp⟩ := hout
    have := hD P hP
    rcases le_or_gt (axisDist (P • p)) (tubeDepth S.matrixGroup K.E P - 4 * K.δ) with h | h
    · obtain ⟨q, hq, -, hd⟩ := Nt.exists_band_near hΓ hP (p := p) (by linarith)
      exact key q hq (by linarith [axisDist_nonneg (P • p)])
    · obtain ⟨q, hq, hd, -⟩ := Nt.exists_near_layer hP hp h.le
      exact key q hq (by linarith)

include hΓ in
/-- The horoballs with a bounded value near a compact set are finitely many. -/
theorem finite_cuspVector_near {D : Set UpperHalfSpace} (hD : IsCompact D) (r : ℝ) :
    {v | ∃ P, (transPart S.matrixGroup P).Nonempty ∧ v = K.cuspVector S.matrixGroup P ∧
      ∃ p ∈ D, polar v (ofPoint p) ≤ r}.Finite := by
  set s := max 0 r
  obtain ⟨c₀, R, hR⟩ : ∃ c₀ R, D ⊆ closedBall c₀ R :=
    ⟨UpperHalfSpace.mk 0 1 one_pos, hD.isBounded.subset_closedBall _⟩
  obtain ⟨t, htf, ht⟩ := totallyBounded_iff.1
    (isCompact_closedBall c₀ (R + (s + 1))).totallyBounded (1 / 2) (by norm_num)
  have key : ∀ v ∈ {v | ∃ P, (transPart S.matrixGroup P).Nonempty ∧ v = K.cuspVector S.matrixGroup P ∧
      ∃ p ∈ D, polar v (ofPoint p) ≤ r}, ∃ c ∈ t, ∃ P q, v = K.cuspVector S.matrixGroup P ∧
      InHoroball S.matrixGroup K.E P q ∧ dist q c < 1 / 2 := by
    rintro v ⟨P, hP, hvP, p, hp, hpr⟩
    obtain ⟨q, hq, hd⟩ := K.exists_inHoroball_near hP (p := p) (s := s) (le_max_left _ _) one_pos
      (by
        rw [← hvP]
        refine hpr.trans ?_
        have := Real.add_one_le_exp s
        nlinarith [le_max_right 0 r, le_max_left 0 r, Real.one_le_cosh K.δ, Real.exp_pos s])
    obtain ⟨c, hc, hqc⟩ := mem_iUnion₂.1 (ht (show q ∈ closedBall c₀ (R + (s + 1)) by
      rw [mem_closedBall]
      linarith [dist_triangle q p c₀, mem_closedBall.1 (hR hp), dist_comm p q]))
    exact ⟨c, hc, P, q, hvP, hq, hqc⟩
  choose! c hc P q hvP hq hd using key
  refine Set.Finite.of_finite_image (f := c) (htf.subset (image_subset_iff.2 hc))
    fun v hv w hw hvw => ?_
  rw [hvP v hv, hvP w hw]
  refine (K.cuspVector_eq_of_near (CompleteStructure.isLift_matrixGroup hΓ) (hq w hw) (hq v hv) ?_)
  have := hd v hv
  rw [hvw] at this
  linarith [dist_triangle_right (q w) (q v) (c w), hd w hw]

/-- The points of the net with a bounded value near a compact set are finitely many. -/
theorem finite_net_near {D : Set UpperHalfSpace} (hD : IsCompact D) (r : ℝ) :
    {q | q ∈ Nt.carrier ∧ ∃ p ∈ D, polar (ofPoint q) (ofPoint p) ≤ r}.Finite := by
  obtain ⟨c₀, R, hR⟩ : ∃ c₀ R, D ⊆ closedBall c₀ R :=
    ⟨UpperHalfSpace.mk 0 1 one_pos, hD.isBounded.subset_closedBall _⟩
  obtain ⟨n, hn⟩ := exists_card_le_near K.δ_pos (|r| + R)
  refine (hn Nt.carrier Nt.separated c₀).1.subset ?_
  rintro q ⟨hq, p, hp, hpr⟩
  refine ⟨hq, ?_⟩
  rw [polar_ofPoint] at hpr
  have hd := dist_nonneg (x := q) (y := p)
  have : dist q p ≤ |r| := by
    nlinarith [Real.self_le_sinh_iff.2 hd, Real.sinh_lt_cosh (dist q p),
      Real.cosh_pos (dist q p), le_abs_self r]
  rw [mem_closedBall]
  linarith [dist_triangle q p c₀, mem_closedBall.1 (hR hp)]

/-- **The sites of the net and the horoballs.** -/
def sites : Sites (Nt.Site hΓ) where
  site a := a.vec
  site_mem a := (Nt.siteVectors_subset hΓ (Nt.vec_mem_siteVectors hΓ a)).1
  site_ne a := (Nt.siteVectors_subset hΓ (Nt.vec_mem_siteVectors hΓ a)).2
  polar_lt _ _ h := Nt.polar_lt_of_ne hΓ h
  bound := 2 * Real.cosh (Nt.depthBound hΓ hS)
  exists_le x hx := by
    obtain ⟨a, ha⟩ := Nt.exists_value_lt hΓ hS (rayPoint x hx)
    refine ⟨a, ?_⟩
    conv_lhs => rw [← smul_ofPoint_rayPoint hx]
    rw [map_smul, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ha.le (Real.sqrt_nonneg _)
  finite_le D hD hDf r := by
    have := isCompact_iff_compactSpace.1 hD
    have hcont : Continuous fun x : D => rayPoint x.1 (hDf x.2) :=
      continuous_rayPoint.comp (Continuous.subtype_mk continuous_subtype_val fun x => hDf x.2)
    obtain ⟨c, hc, hle⟩ := hD.exists_forall_le' (f := fun x => √(quad x))
      (Real.continuous_sqrt.comp continuous_quad).continuousOn
      fun x hx => Real.sqrt_pos.2 (hDf hx).2
    have hDc := isCompact_range hcont
    refine ((((Nt.finite_net_near hDc (|r| / c)).image ofPoint).union
      (finite_cuspVector_near hΓ (K := K) hDc (|r| / c))).preimage
        (f := (Orbit.vec : Nt.Site hΓ → Space)) Orbit.vec_injective.injOn).subset ?_
    rintro a ⟨x, hx, hxr⟩
    have hval : polar a.vec (ofPoint (rayPoint x (hDf hx))) ≤ |r| / c := by
      rw [le_div_iff₀ hc]
      have hp := polar_nonneg (Nt.siteVectors_subset hΓ (Nt.vec_mem_siteVectors hΓ a)).1
        (future_subset_causal (ofPoint_mem_future (rayPoint x (hDf hx))))
      calc polar a.vec (ofPoint (rayPoint x (hDf hx))) * c
          ≤ polar a.vec (ofPoint (rayPoint x (hDf hx))) * √(quad x) :=
            mul_le_mul_of_nonneg_left (hle x hx) hp
        _ = polar a.vec x := by
            conv_rhs => rw [← smul_ofPoint_rayPoint (hDf hx)]
            rw [map_smul, smul_eq_mul, mul_comm]
        _ ≤ |r| := hxr.trans (le_abs_self r)
    rcases Nt.vec_mem_siteVectors hΓ a with ⟨q, hq, hv⟩ | ⟨P, hP, hv⟩
    · exact .inl ⟨q, ⟨hq, _, ⟨⟨x, hx⟩, rfl⟩, by rwa [hv]⟩, hv⟩
    · exact .inr ⟨P, hP, hv, _, ⟨⟨x, hx⟩, rfl⟩, hval⟩

/-- The vectors of the sites. -/
@[simp]
theorem site_sites (a : Nt.Site hΓ) : (Nt.sites hΓ hS).site a = a.vec := rfl

/-- A minimiser at a vector is nearest at the point of its ray. -/
theorem isLeast_of_isMin {x : Space} (hx : x ∈ future) {a : Nt.Site hΓ}
    (ha : (Nt.sites hΓ hS).IsMin x a) : Nt.IsLeast hΓ (rayPoint x hx) a := fun b => by
  have h : polar a.vec x ≤ polar b.vec x := ha b
  rw [← smul_ofPoint_rayPoint hx, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  exact le_of_mul_le_mul_left h (Real.sqrt_pos.2 hx.2)

/-- Where two sites are nearest, one of them is a point. -/
theorem exists_point_minimiser {x : Space} (hx : x ∈ future) {A : Finset (Nt.Site hΓ)}
    (hA : ∀ a ∈ A, (Nt.sites hΓ hS).IsMin x a) (h1 : 1 < A.card) :
    ∃ a ∈ A, ∃ q ∈ Nt.carrier, a.vec = ofPoint q := by
  obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.1 h1
  rcases Nt.vec_mem_siteVectors hΓ a with ⟨q, hq, hv⟩ | ⟨P, hP, hv⟩
  · exact ⟨a, ha, q, hq, hv.symm⟩
  rcases Nt.vec_mem_siteVectors hΓ b with ⟨q, hq, hw⟩ | ⟨Q, hQ, hw⟩
  · exact ⟨b, hb, q, hq, hw.symm⟩
  have hH := CompleteStructure.isLift_matrixGroup hΓ
  have h1 := (Nt.inHoroball_of_isLeast hΓ (Nt.isLeast_of_isMin hΓ hS hx (hA a ha)) hP hv).1
  have h2 := (Nt.inHoroball_of_isLeast hΓ (Nt.isLeast_of_isMin hΓ hS hx (hA b hb)) hQ hw).1
  exact absurd (Orbit.vec_injective (by rw [hv, hw, K.cuspVector_eq_of_near hH h2 h1 (by simp)]))
    hne

/-- Representatives of the orbits of the points of the net. -/
def representatives : Finset UpperHalfSpace :=
  (exists_orbit_representatives S hS K.δ_pos Nt.invariant Nt.separated Nt.far).choose

/-- The representatives are points of the net, meet every orbit, and are few. -/
theorem representatives_spec :
    ↑(Nt.representatives hS) ⊆ Nt.carrier ∧
      (∀ p ∈ Nt.carrier, ∃ g ∈ S.Γ, g p ∈ Nt.representatives hS) ∧
      ((Nt.representatives hS).card : ℝ) ≤
        S.volume.toReal / (ballVolume (K.δ / 2)).toReal :=
  (exists_orbit_representatives S hS K.δ_pos Nt.invariant Nt.separated Nt.far).choose_spec

/-- **The group acts on the sites with compact core.** -/
def action : (Nt.sites hΓ hS).Action S.Γ :=
  S.siteAction hΓ _ (fun _ => rfl)
    ((Nt.representatives hS).finite_toSet.isCompact_biUnion fun r _ =>
      isCompact_closedBall r (Nt.depthBound hΓ hS))
    fun p h1 => by
      obtain ⟨a, ha, q, hq, hv⟩ := Nt.exists_point_minimiser hΓ hS (ofPoint_mem_future p)
        (fun a ha => ((Nt.sites hΓ hS).mem_minimisers (ofPoint_mem_future p)).1 ha) h1
      obtain ⟨g, hg, hgR⟩ := (Nt.representatives_spec hS).2.1 q hq
      refine ⟨g, hg, mem_iUnion₂.2 ⟨g q, hgR, ?_⟩⟩
      obtain ⟨b, hb⟩ := Nt.exists_value_lt hΓ hS p
      have hmin : polar a.vec (ofPoint p) ≤ polar b.vec (ofPoint p) :=
        ((Nt.sites hΓ hS).mem_minimisers (ofPoint_mem_future p)).1 ha b
      rw [mem_closedBall, g.dist_eq]
      exact (dist_lt_of_value_lt hv (by linarith [(Nt.depthBound_spec hΓ hS).1])
        (hmin.trans_lt hb)).le

end Hyperbolic.ThickTriangulation.ThickNet
