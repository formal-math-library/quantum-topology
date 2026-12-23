/-
The systems of sites of a cusped and of a compact complete hyperbolic structure.
-/
import Canon.Lemmas.Hyperbolic.CuspRegion
import Canon.Lemmas.Hyperbolic.SiteCells.GroupRep

/-!
# The systems of sites of a hyperbolic structure

The null vectors of the translates of the horoballs of a cusp basis form a system of sites, on
which the group acts with compact core: a point with two nearest horoballs is in none. For a
compact structure the orbit of a point is one.

## Main results

* `Hyperbolic.CompleteStructure.cuspSites`, `cuspSiteAction`
* `Hyperbolic.CompleteStructure.pointSites`, `pointSiteAction`
-/

noncomputable section

open Set Matrix Filter
open scoped Topology
open scoped MatrixGroups

namespace Hyperbolic

namespace SiteCells

/-- A vector is determined by its values at all points. -/
theorem eq_of_forall_polar_ofPoint_eq {x y : Space}
    (h : ∀ p, polar x (ofPoint p) = polar y (ofPoint p)) : x = y := by
  have h1 := h (UpperHalfSpace.mk 0 1 one_pos)
  have h2 := h (UpperHalfSpace.mk 0 2 two_pos)
  have h3 := h (UpperHalfSpace.mk 1 1 one_pos)
  have h4 := h (UpperHalfSpace.mk Complex.I 1 one_pos)
  simp [polar_apply, ofPoint] at h1 h2 h3 h4
  exact Prod.ext (by linarith) (Prod.ext (by linarith) (Complex.ext (by linarith) (by linarith)))

/-- The null vector of the horoball with coordinate `g`. -/
def horoballVector (g : SL(2, ℂ)) : Space := congruence g ((1, 0, 0) : Space)

/-- The value of the vector of a horoball at a point is the reciprocal of its height in the
coordinate. -/
theorem polar_horoballVector (g : SL(2, ℂ)) (q : UpperHalfSpace) :
    polar (horoballVector g) (ofPoint (g • q)) = 1 / q.t :=
  polar_congruence_infty_ofPoint g q

/-- The points of a horoball are those at which the value of its vector is below one. -/
theorem polar_horoballVector_lt_iff (g : SL(2, ℂ)) (p : UpperHalfSpace) :
    polar (horoballVector g) (ofPoint p) < 1 ↔ p ∈ horoball g := by
  obtain ⟨q, rfl⟩ : ∃ q, g • q = p := ⟨g⁻¹ • p, smul_inv_smul g p⟩
  rw [polar_horoballVector, div_lt_one q.t_pos]
  exact ⟨fun h => ⟨q, h, rfl⟩, fun ⟨q', h, he⟩ => smul_left_cancel g he ▸ h⟩

/-- The vector of a horoball is a nonzero null vector of the closed cone. -/
theorem horoballVector_mem (g : SL(2, ℂ)) :
    horoballVector g ∈ causal ∧ horoballVector g ≠ 0 ∧ quad (horoballVector g) = 0 := by
  have hq : quad (horoballVector g) = 0 := by
    rw [horoballVector, quad_congruence]
    simp [quad]
  refine ⟨?_, fun h0 => ?_, hq⟩
  · refine isClosed_causal.mem_of_tendsto (b := 𝓝[>] (0 : ℝ))
      (f := fun ε => congruence g ((1, 0, 0) + ε • ((1, 1, 0) : Space))) ?_ ?_
    · have hc : Continuous fun ε : ℝ => congruence g ((1, 0, 0) + ε • ((1, 1, 0) : Space)) :=
        (LinearMap.continuous_of_finiteDimensional (congruence g)).comp (by fun_prop)
      simpa [horoballVector] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      refine future_subset_causal (congruence_mem_future g ⟨?_, ?_⟩)
      · simp; linarith
      · simp [quad]; positivity
  · have h := polar_horoballVector g (UpperHalfSpace.mk 0 1 one_pos)
    simp [h0] at h

end SiteCells

namespace CompleteStructure

open SiteCells

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  (hΓ : S.Γ ≤ orientationPreserving) {k : ℕ} {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)}
  {a b : Fin k → ℂ}

/-- The orbit of the vectors of the horoballs of the cusps. -/
abbrev CuspSite (g : Fin k → SL(2, ℂ)) : Type :=
  Orbit (S.linearAction hΓ) fun i => horoballVector (g i)

variable {hΓ}

/-- A vector of the orbit is a nonzero null vector of the closed cone. -/
theorem vec_cuspSite_mem (v : CuspSite hΓ g) : v.vec ∈ causal ∧ v.vec ≠ 0 ∧ quad v.vec = 0 := by
  obtain ⟨γ, i, rfl⟩ := v.exists_of_eq
  have e : (Orbit.of γ i : CuspSite hΓ g).vec =
      horoballVector ((MonoidHom.mem_range.1 (hΓ γ.2)).choose * g i) := by
    show congruence _ (congruence (g i) _) = _
    rw [horoballVector, map_mul, Module.End.mul_apply]
  rw [e]
  exact horoballVector_mem _

variable (h : S.IsCuspCoordinates m l g a b)

include h in
/-- An element of the group of a cusp fixes the vector of its horoball. -/
theorem linearAction_horoballVector_eq {γ : S.Γ} {i : Fin k}
    (hγ : (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ Subgroup.closure
      {(m i : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace)}) :
    S.linearAction hΓ γ (horoballVector (g i)) = horoballVector (g i) := by
  obtain ⟨w, hw⟩ := exists_shift_of_mem_closure (h.shift_meridian i) (h.shift_longitude i) hγ
  refine eq_of_forall_polar_ofPoint_eq fun p => ?_
  obtain ⟨q, rfl⟩ : ∃ q, g i • UpperHalfSpace.shift w q = p :=
    ⟨UpperHalfSpace.shift (-w) ((g i)⁻¹ • p), by
      rw [show UpperHalfSpace.shift w (UpperHalfSpace.shift (-w) ((g i)⁻¹ • p)) = (g i)⁻¹ • p from
        UpperHalfSpace.ext (neg_add_cancel_right _ _) rfl, smul_inv_smul]⟩
  rw [polar_horoballVector, ← hw q, S.polar_linearAction_ofPoint, polar_horoballVector]
  rfl

include h in
/-- Two vectors of the orbit below one at the same point are equal. -/
theorem eq_of_polar_lt_one {v v' : CuspSite hΓ g} {p : UpperHalfSpace}
    (hv : polar v.vec (ofPoint p) < 1) (hv' : polar v'.vec (ofPoint p) < 1) : v = v' := by
  obtain ⟨γ, i, rfl⟩ := v.exists_of_eq
  obtain ⟨δ, j, rfl⟩ := v'.exists_of_eq
  have key : ∀ (ε : S.Γ) (n : Fin k), polar (Orbit.of ε n : CuspSite hΓ g).vec (ofPoint p) < 1 →
      (ε : UpperHalfSpace ≃ᵢ UpperHalfSpace).symm p ∈ horoball (g n) := fun ε n hn => by
    rw [← (ε : UpperHalfSpace ≃ᵢ UpperHalfSpace).apply_symm_apply p] at hn
    rw [← polar_horoballVector_lt_iff, ← S.polar_linearAction_ofPoint hΓ ε]
    exact hn
  obtain ⟨rfl, hmem⟩ := h.eq_of_nonempty i j _ (δ⁻¹ * γ).2
    ⟨_, ⟨_, key γ i hv, by
      show (δ : UpperHalfSpace ≃ᵢ UpperHalfSpace).symm
        ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) _) = _
      rw [(γ : UpperHalfSpace ≃ᵢ UpperHalfSpace).apply_symm_apply]⟩, key δ j hv'⟩
  refine Orbit.vec_injective ?_
  show S.linearAction hΓ γ _ = S.linearAction hΓ δ _
  rw [← mul_inv_cancel_left δ γ, map_mul, Module.End.mul_apply,
    linearAction_horoballVector_eq h hmem]

include h in
/-- The vectors below a bound at the points of a compact set form a finite set. -/
theorem finite_cuspSite_le {D : Set UpperHalfSpace} (hD : IsCompact D) (r : ℝ) :
    {v : CuspSite hΓ g | ∃ p ∈ D, polar v.vec (ofPoint p) ≤ r}.Finite := by
  choose T hT1 hT using fun i =>
    S.exists_forall_lt_t_apply_notMem (by simpa using (h.linearIndependent i).ne_zero 0)
      (h.shift_meridian i) hD
  set c : ℝ := 1 / (|r| + 1)
  have hc : 0 < c := by positivity
  let box : Fin k → Set UpperHalfSpace := fun i =>
    moebius (g i) '' {q | ‖q.z‖ ≤ ‖a i‖ + ‖b i‖ ∧ q.t ∈ Icc c (T i)}
  have hbox : ∀ i, IsCompact (box i) := fun i =>
    (isCompact_setOf_norm_z_le_and_t_mem_Icc _ hc _).image (moebius (g i)).continuous
  obtain ⟨c₀, R, hR⟩ : ∃ c₀ R, D ∪ ⋃ i, box i ⊆ Metric.closedBall c₀ R :=
    ⟨UpperHalfSpace.mk 0 1 one_pos,
      (hD.union (isCompact_iUnion hbox)).isBounded.subset_closedBall _⟩
  refine ((S.properlyDiscontinuous c₀ R).preimage
    (f := (Subtype.val : S.Γ → _)) Subtype.val_injective.injOn |>.prod finite_univ).image
    (fun x : S.Γ × Fin k => (Orbit.of x.1 x.2 : CuspSite hΓ g)) |>.subset ?_
  rintro v ⟨p, hp, hpr⟩
  obtain ⟨γ, i, rfl⟩ := v.exists_of_eq
  set q := (g i)⁻¹ • (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace).symm p
  have hgq : (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • q) = p := by
    rw [smul_inv_smul, IsometryEquiv.apply_symm_apply]
  have hqT : q.t ≤ T i := not_lt.1 fun hlt => hT i q hlt γ γ.2 (hgq ▸ hp)
  have hqc : c ≤ q.t := by
    have e : 1 / q.t ≤ r := by
      rw [← polar_horoballVector (g i) q, ← S.polar_linearAction_ofPoint hΓ γ, hgq]
      exact hpr
    exact (one_div_le q.t_pos (by positivity)).1 (e.trans (by linarith [le_abs_self r]))
  obtain ⟨x, y, hxy⟩ := exists_int_norm_sub_le (h.linearIndependent i) q.z
  refine ⟨(γ * (m i ^ x * l i ^ y), i), ⟨⟨(γ * (m i ^ x * l i ^ y)).2, p, ?_,
    hR (Or.inl hp)⟩, mem_univ _⟩, Orbit.vec_injective ?_⟩
  · refine ⟨g i • UpperHalfSpace.shift (-(x * a i + y * b i)) q,
      hR (Or.inr (mem_iUnion.2 ⟨i, UpperHalfSpace.shift (-(x * a i + y * b i)) q, ⟨?_, hqc, hqT⟩,
        rfl⟩)), ?_⟩
    · show ‖q.z + -(x * a i + y * b i)‖ ≤ _
      rwa [← sub_eq_add_neg]
    · show (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (((m i : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ x *
        (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ y) _) = p
      rw [zpow_mul_zpow_apply_smul (h.shift_meridian i) (h.shift_longitude i)]
      conv_rhs => rw [← hgq]
      congr 2
      exact UpperHalfSpace.ext (neg_add_cancel_right _ _) rfl
  · show S.linearAction hΓ (γ * (m i ^ x * l i ^ y)) (horoballVector (g i)) = S.linearAction hΓ γ _
    rw [map_mul, Module.End.mul_apply, linearAction_horoballVector_eq h (i := i)]
    rw [Subgroup.coe_mul, Subgroup.coe_zpow, Subgroup.coe_zpow]
    exact Subgroup.mul_mem _
      (Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_insert _ _)) _)
      (Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        _)

/-- A constant bounding the value of the first vector on a compact set covering, with the
horoballs, all orbits. -/
theorem exists_cover_bound (hk : 0 < k) (h : S.IsCuspCoordinates m l g a b) :
    ∃ C : ℝ, ∀ p, ∃ v : CuspSite hΓ g, polar v.vec (ofPoint p) ≤ C := by
  obtain ⟨K, hK, hcov⟩ := h.exists_cover
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    ((continuous_polar (horoballVector (g ⟨0, hk⟩))).comp continuous_ofPoint).continuousOn
  refine ⟨max 1 C, fun p => ?_⟩
  obtain ⟨γ, hγ, hp⟩ := hcov p
  have hback : ∀ n : Fin k, polar (Orbit.of (⟨γ, hγ⟩ : S.Γ)⁻¹ n : CuspSite hΓ g).vec (ofPoint p) =
      polar (horoballVector (g n)) (ofPoint (γ p)) := fun n => by
    have := S.polar_linearAction_ofPoint hΓ (⟨γ, hγ⟩ : S.Γ)⁻¹ (horoballVector (g n)) (γ p)
    simpa [Orbit.of, Orbit.vec] using this
  rcases hp with hp | hp
  · exact ⟨Orbit.of (⟨γ, hγ⟩ : S.Γ)⁻¹ ⟨0, hk⟩,
      (hback _).trans_le (((le_abs_self _).trans (hC _ hp)).trans (le_max_right _ _))⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    exact ⟨Orbit.of (⟨γ, hγ⟩ : S.Γ)⁻¹ i,
      (hback i).trans_le (((polar_horoballVector_lt_iff _ _).2 hi).le.trans (le_max_left _ _))⟩

/-- **The sites of a cusped structure**: the null vectors of its horoballs. -/
def cuspSites (hk : 0 < k) (h : S.IsCuspCoordinates m l g a b) : Sites (CuspSite hΓ g) where
  site v := v.vec
  site_mem v := (vec_cuspSite_mem v).1
  site_ne v := (vec_cuspSite_mem v).2.1
  polar_lt v v' hne := by
    rw [polar_self, (vec_cuspSite_mem v).2.2, mul_zero]
    refine lt_of_le_of_ne (polar_nonneg (vec_cuspSite_mem v).1 (vec_cuspSite_mem v').1) fun h0 => ?_
    obtain ⟨c, hc⟩ := exists_smul_eq_of_polar_eq_zero (vec_cuspSite_mem v').1
      (vec_cuspSite_mem v).1 (vec_cuspSite_mem v).2.1 h0.symm
    obtain ⟨γ, i, rfl⟩ := v.exists_of_eq
    set T : ℝ := |c| + 2 with hT
    have hT0 : 0 < T := by positivity
    set p := (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • UpperHalfSpace.mk 0 T hT0)
    have hval : polar (Orbit.of γ i : CuspSite hΓ g).vec (ofPoint p) = 1 / T :=
      (S.polar_linearAction_ofPoint hΓ γ _ _).trans (polar_horoballVector _ _)
    have h1 : 1 < T := by linarith [abs_nonneg c]
    refine hne (eq_of_polar_lt_one h (p := p) (by rwa [hval, div_lt_one hT0]) ?_)
    rw [← hc, map_smul, LinearMap.smul_apply, hval, smul_eq_mul, mul_one_div, div_lt_one hT0]
    linarith [le_abs_self c]
  bound := (exists_cover_bound (hΓ := hΓ) hk h).choose
  exists_le x hx := by
    obtain ⟨v, hv⟩ := (exists_cover_bound (hΓ := hΓ) hk h).choose_spec (rayPoint x hx)
    refine ⟨v, ?_⟩
    conv_lhs => rw [← smul_ofPoint_rayPoint hx]
    rw [map_smul, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hv (Real.sqrt_nonneg _)
  finite_le D hD hDf r := by
    have := isCompact_iff_compactSpace.1 hD
    have hcont : Continuous fun x : D => rayPoint x.1 (hDf x.2) :=
      continuous_rayPoint.comp (Continuous.subtype_mk continuous_subtype_val fun x => hDf x.2)
    obtain ⟨c, hc, hle⟩ := hD.exists_forall_le' (f := fun x => √(quad x))
      (Real.continuous_sqrt.comp continuous_quad).continuousOn
      fun x hx => Real.sqrt_pos.2 (hDf hx).2
    refine (finite_cuspSite_le h (isCompact_range hcont) (|r| / c)).subset ?_
    rintro v ⟨x, hx, hxr⟩
    refine ⟨_, ⟨⟨x, hx⟩, rfl⟩, ?_⟩
    rw [le_div_iff₀ hc]
    have hp := polar_nonneg (vec_cuspSite_mem v).1
      (future_subset_causal (ofPoint_mem_future (rayPoint x (hDf hx))))
    calc polar v.vec (ofPoint (rayPoint x (hDf hx))) * c
        ≤ polar v.vec (ofPoint (rayPoint x (hDf hx))) * √(quad x) :=
          mul_le_mul_of_nonneg_left (hle x hx) hp
      _ = polar v.vec x := by
          conv_rhs => rw [← smul_ofPoint_rayPoint (hDf hx)]
          rw [map_smul, smul_eq_mul, mul_comm]
      _ ≤ |r| := hxr.trans (le_abs_self r)

/-- The vectors of the sites. -/
@[simp]
theorem site_cuspSites (hk : 0 < k) (v : CuspSite hΓ g) :
    (cuspSites hk h).site v = v.vec := rfl

/-- **The group acts on the sites of a cusped structure.** -/
def cuspSiteAction (hk : 0 < k) (h : S.IsCuspCoordinates m l g a b) :
    (cuspSites (hΓ := hΓ) hk h).Action S.Γ :=
  S.siteAction hΓ _ (fun _ => rfl) h.exists_cover.choose_spec.1 fun p h1 => by
    obtain ⟨γ, hγ, hp⟩ := h.exists_cover.choose_spec.2 p
    refine ⟨γ, hγ, hp.resolve_right fun hi => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hi
    obtain ⟨v, hv, v', hv', hne⟩ := Finset.one_lt_card.1 h1
    have hsmall : polar (Orbit.of (⟨γ, hγ⟩ : S.Γ)⁻¹ i : CuspSite hΓ g).vec (ofPoint p) < 1 := by
      have := S.polar_linearAction_ofPoint hΓ (⟨γ, hγ⟩ : S.Γ)⁻¹ (horoballVector (g i)) (γ p)
      rw [← polar_horoballVector_lt_iff, ← this] at hi
      simpa [Orbit.of, Orbit.vec] using hi
    have key : ∀ u ∈ (cuspSites (hΓ := hΓ) hk h).minimisers (ofPoint p),
        polar u.vec (ofPoint p) < 1 := fun u hu =>
      (((cuspSites (hΓ := hΓ) hk h).mem_minimisers (ofPoint_mem_future p)).1 hu
        (Orbit.of (⟨γ, hγ⟩ : S.Γ)⁻¹ i)).trans_lt hsmall
    exact hne (eq_of_polar_lt_one h (key v hv) (key v' hv'))

/-- The sites of a cusped structure are null. -/
theorem quad_site_cuspSites (hk : 0 < k) (v : CuspSite hΓ g) :
    quad ((cuspSites hk h).site v) = 0 :=
  (vec_cuspSite_mem v).2.2

variable (hΓ)

/-- The orbit of the vector of a point. -/
abbrev PointSite (p₀ : UpperHalfSpace) : Type :=
  Orbit (S.linearAction hΓ) fun _ : Unit => ofPoint p₀

variable {hΓ}

/-- A vector of the orbit of a point is the vector of a translate. -/
theorem exists_vec_pointSite_eq {p₀ : UpperHalfSpace} (v : PointSite hΓ p₀) :
    ∃ γ : S.Γ, v.vec = ofPoint ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p₀) :=
  let ⟨γ, _, hv⟩ := v.2
  ⟨γ, hv.symm.trans (S.linearAction_ofPoint hΓ γ p₀)⟩

/-- The values of the orbit of a point are bounded on a compact set covering all orbits. -/
theorem exists_pointSite_bound (p₀ : UpperHalfSpace) {K : Set UpperHalfSpace} (hK : IsCompact K)
    (hcov : ∀ p, ∃ γ ∈ S.Γ, γ p ∈ K) :
    ∃ C : ℝ, ∀ p, ∃ v : PointSite hΓ p₀, polar v.vec (ofPoint p) ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    ((continuous_polar (ofPoint p₀)).comp continuous_ofPoint).continuousOn
  refine ⟨C, fun p => ?_⟩
  obtain ⟨γ, hγ, hp⟩ := hcov p
  refine ⟨Orbit.of (⟨γ, hγ⟩ : S.Γ)⁻¹ (), ?_⟩
  have := S.polar_linearAction_ofPoint hΓ (⟨γ, hγ⟩ : S.Γ)⁻¹ (ofPoint p₀) (γ p)
  exact ((by simpa [Orbit.of, Orbit.vec] using this :
    polar (Orbit.of (⟨γ, hγ⟩ : S.Γ)⁻¹ () : PointSite hΓ p₀).vec (ofPoint p) = _)).trans_le
      ((le_abs_self _).trans (hC _ hp))

/-- **The sites of a compact structure**: the orbit of a point. -/
def pointSites (p₀ : UpperHalfSpace) {K : Set UpperHalfSpace} (hK : IsCompact K)
    (hcov : ∀ p, ∃ γ ∈ S.Γ, γ p ∈ K) : Sites (PointSite hΓ p₀) where
  site v := v.vec
  site_mem v := by
    obtain ⟨γ, e⟩ := exists_vec_pointSite_eq v
    exact e ▸ future_subset_causal (ofPoint_mem_future _)
  site_ne v := by
    obtain ⟨γ, e⟩ := exists_vec_pointSite_eq v
    exact fun h0 => zero_notMem_future (h0 ▸ e ▸ ofPoint_mem_future _)
  polar_lt v v' hne := by
    obtain ⟨γ, e⟩ := exists_vec_pointSite_eq v
    obtain ⟨δ, e'⟩ := exists_vec_pointSite_eq v'
    rw [e, e', polar_ofPoint, polar_ofPoint, dist_self, Real.cosh_zero]
    have : 0 < dist ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p₀)
        ((δ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p₀) :=
      dist_pos.2 fun he => hne (Orbit.vec_injective (by rw [e, e', he]))
    have := Real.one_lt_cosh.2 this.ne'
    linarith
  bound := (exists_pointSite_bound (hΓ := hΓ) p₀ hK hcov).choose
  exists_le x hx := by
    obtain ⟨v, hv⟩ := (exists_pointSite_bound (hΓ := hΓ) p₀ hK hcov).choose_spec (rayPoint x hx)
    refine ⟨v, ?_⟩
    conv_lhs => rw [← smul_ofPoint_rayPoint hx]
    rw [map_smul, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hv (Real.sqrt_nonneg _)
  finite_le D hD hDf r := by
    have := isCompact_iff_compactSpace.1 hD
    have hcont : Continuous fun x : D => rayPoint x.1 (hDf x.2) :=
      continuous_rayPoint.comp (Continuous.subtype_mk continuous_subtype_val fun x => hDf x.2)
    obtain ⟨R, hR⟩ := (isCompact_range hcont).isBounded.subset_closedBall p₀
    obtain ⟨c, hc, hle⟩ := hD.exists_forall_le' (f := fun x => √(quad x))
      (Real.continuous_sqrt.comp continuous_quad).continuousOn
      fun x hx => Real.sqrt_pos.2 (hDf hx).2
    refine ((S.finite_setOf_mem_dist_le p₀ p₀ (|r| / c + R)).preimage
      (f := (Subtype.val : S.Γ → _)) Subtype.val_injective.injOn |>.image
      (fun γ => (Orbit.of γ () : PointSite hΓ p₀))).subset ?_
    rintro v ⟨x, hx, hxr⟩
    obtain ⟨γ, e⟩ := exists_vec_pointSite_eq v
    refine ⟨γ, ⟨γ.2, ?_⟩, Orbit.vec_injective ((S.linearAction_ofPoint hΓ γ p₀).trans e.symm)⟩
    have hval : v.vec ∈ causal := e ▸ future_subset_causal (ofPoint_mem_future _)
    set p := rayPoint x (hDf hx)
    have h2 : polar v.vec (ofPoint p) * c ≤ |r| := by
      calc polar v.vec (ofPoint p) * c ≤ polar v.vec (ofPoint p) * √(quad x) :=
            mul_le_mul_of_nonneg_left (hle x hx)
              (polar_nonneg hval (future_subset_causal (ofPoint_mem_future p)))
        _ = polar v.vec x := by
            conv_rhs => rw [← smul_ofPoint_rayPoint (hDf hx)]
            rw [map_smul, smul_eq_mul, mul_comm]
        _ ≤ |r| := hxr.trans (le_abs_self r)
    rw [← le_div_iff₀ hc, e, polar_ofPoint] at h2
    have h3 : dist ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p₀) p ≤ |r| / c := by
      set d := dist ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p₀) p
      have hd : 0 ≤ d := dist_nonneg
      have : d ≤ 2 * Real.cosh d := by
        nlinarith [Real.self_le_sinh_iff.2 hd, Real.sinh_lt_cosh d, Real.cosh_pos d]
      linarith
    calc dist p₀ ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p₀)
        ≤ dist p₀ p + dist p ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p₀) := dist_triangle _ _ _
      _ ≤ R + |r| / c := add_le_add (by simpa [dist_comm] using hR ⟨⟨x, hx⟩, rfl⟩)
          (by rwa [dist_comm])
      _ = |r| / c + R := add_comm _ _

/-- **The group acts on the sites of a compact structure.** -/
def pointSiteAction (p₀ : UpperHalfSpace) {K : Set UpperHalfSpace} (hK : IsCompact K)
    (hcov : ∀ p, ∃ γ ∈ S.Γ, γ p ∈ K) : (pointSites (hΓ := hΓ) p₀ hK hcov).Action S.Γ :=
  S.siteAction hΓ _ (fun _ => rfl) hK fun p _ => hcov p

/-- The sites of a compact structure are not null. -/
theorem quad_site_pointSites_ne_zero (p₀ : UpperHalfSpace) {K : Set UpperHalfSpace}
    (hK : IsCompact K) (hcov : ∀ p, ∃ γ ∈ S.Γ, γ p ∈ K) (v : PointSite hΓ p₀) :
    quad ((pointSites p₀ hK hcov).site v) ≠ 0 := by
  obtain ⟨γ, e⟩ := exists_vec_pointSite_eq v
  show quad v.vec ≠ 0
  rw [e, quad_ofPoint]
  exact one_ne_zero

end CompleteStructure

end Hyperbolic
