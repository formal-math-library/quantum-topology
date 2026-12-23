/-
The orbits in a flow space of a word-hyperbolic group.
-/
import Canon.Lemmas.FurtherNotions.FlowSpace.BoundaryRays
import Canon.Lemmas.FurtherNotions.FlowSpace.FlowSpeed
import Canon.Lemmas.FurtherNotions.FlowSpace.GromovProjection
import Canon.Lemmas.FurtherNotions.FlowSpace.LineEnds
import Canon.Lemmas.FurtherNotions.FlowSpace.WordMetric
import Canon.FurtherNotions.AnosovFlow.FlowSpace

/-!
# The orbits in a flow space

The orbits of a flow space of a word-hyperbolic group follow quasi-geodesic lines of the group, and
for every element of the group there is an orbit that passes near it.

## Main results

* `FurtherNotions.FlowSpace.exists_cocompactFlow`
* `FurtherNotions.FlowSpace.tendsto_coding`: the ends of an orbit.
* `FurtherNotions.FlowSpace.exists_orbits`
-/

open Filter Topology Metric.FourPoint

namespace FurtherNotions.FlowSpace

variable {G : Type*} [Group G] {S : Set G} (U : FurtherNotions.FlowSpace S)

/-- A flow space has a compact set whose translates cover it. -/
theorem exists_cocompactFlow : ∃ D : Anosov.CocompactFlow G U.Point, D.flow = U.flow ∧
    ∀ (g : G) u, D.hol g u = g • u := by
  let q : U.Point → MulAction.orbitRel.Quotient G U.Point := Quotient.mk''
  have hq : IsOpenMap q := isOpenMap_quotient_mk'_mul
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun u => q '' Metric.ball u 1)
    (fun u => hq _ Metric.isOpen_ball) fun z _ => by
      induction z using Quotient.inductionOn' with
      | h u => exact Set.mem_iUnion.2 ⟨u, u, Metric.mem_ball_self one_pos, rfl⟩
  let K : Set U.Point := ⋃ u ∈ s, Metric.closedBall u 1
  have hK : IsCompact K := s.finite_toSet.isCompact_biUnion fun u _ => isCompact_closedBall u 1
  let hol : G →* U.Point ≃ₜ U.Point :=
    { toFun := Homeomorph.smul
      map_one' := by ext u; exact one_smul G u
      map_mul' := fun g h => by ext u; exact mul_smul g h u }
  refine ⟨⟨hol, U.flow, K, fun t g u => U.flow_smul t g u, hK, fun u => ?_, ?_⟩, rfl,
    fun g u => rfl⟩
  · obtain ⟨v, hv, w, hw, hwu⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ (q u)))
    obtain ⟨g, rfl⟩ := Quotient.exact' hwu
    have h1 : Metric.ball v 1 ⊆ interior K := interior_maximal (Metric.ball_subset_closedBall.trans
      (Set.subset_biUnion_of_mem (u := fun v => Metric.closedBall v 1) hv)) Metric.isOpen_ball
    refine ⟨g⁻¹, h1 ?_⟩
    show g⁻¹⁻¹ • u ∈ _
    rwa [inv_inv]
  · refine (ProperlyDiscontinuousSMul.finite_disjoint_inter_image hK hK).subset ?_
    rintro g ⟨u, hu, hgu⟩
    exact ⟨u, ⟨_, hgu, (hol g).apply_symm_apply u⟩, hu⟩

/-- Sequences with different limits have bounded products. -/
theorem IsTwinCompactification.exists_product_le [PseudoMetricSpace G] {Z : Type*} [MetricSpace Z]
    [MulAction G Z] {ι κ : G → Z} (hZ : IsTwinCompactification ι κ) {x y : ℕ → G} {z w : Z}
    (hx : Tendsto (ι ∘ x) atTop (𝓝 z)) (hy : Tendsto (κ ∘ y) atTop (𝓝 w)) (hzw : z ≠ w) :
    ∃ M, ∀ m n, product 1 (x m) (y n) ≤ M := by
  obtain ⟨ρ, hρ⟩ := hZ.exists_dist_le (α := ℕ) (β := ℕ) (half_pos (dist_pos.2 hzw))
  have h1 := not_frequently.1 fun h =>
    (half_lt_self (dist_pos.2 hzw)).not_ge (hρ z w atTop atTop x y hx hy h)
  obtain ⟨⟨M, N⟩, hMN⟩ := eventually_atTop.1 (prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸ h1)
  obtain ⟨A, hA⟩ := ((Set.finite_Iio M).image fun m => dist 1 (x m)).bddAbove
  obtain ⟨B, hB⟩ := ((Set.finite_Iio N).image fun n => dist 1 (y n)).bddAbove
  refine ⟨max ρ (max A B), fun m n => ?_⟩
  rcases lt_or_ge m M with hm | hm
  · exact (product_le_dist _ _ _).trans ((hA ⟨m, hm, rfl⟩).trans (by simp))
  rcases lt_or_ge n N with hn | hn
  · rw [product_comm]
    exact (product_le_dist _ _ _).trans ((hB ⟨n, hn, rfl⟩).trans (by simp))
  · exact (not_le.1 (hMN (m, n) ⟨hm, hn⟩)).le.trans (le_max_left _ _)

variable {U} {D : Anosov.CocompactFlow G U.Point}

theorem symm_hol (hhol : ∀ (g : G) u, D.hol g u = g • u) (g : G) (u : U.Point) :
    (D.hol g).symm u = g⁻¹ • u :=
  (D.hol g).symm_apply_eq.2 (by rw [hhol, smul_inv_smul])

section Metric

variable [PseudoMetricSpace G] {δ : ℝ}

/-- Elements that go to infinity near a sequence have its limit. -/
theorem IsTwinCompactification.tendsto_of_dist_le {Z : Type*} [MetricSpace Z] [MulAction G Z]
    {ι κ : G → Z} (hZ : IsTwinCompactification ι κ) {r c : ℕ → G} {z : Z} {E : ℝ}
    (hr : Tendsto (κ ∘ r) atTop (𝓝 z)) (hc : Tendsto (fun k => dist 1 (c k)) atTop atTop)
    (h : ∀ k, ∃ n, dist (c k) (r n) ≤ E) : Tendsto (ι ∘ c) atTop (𝓝 z) := by
  choose n hn using h
  have h1 : Tendsto n atTop atTop := tendsto_atTop.2 fun N => by
    obtain ⟨B, hB⟩ := ((Set.finite_Iio N).image fun i => dist 1 (r i)).bddAbove
    filter_upwards [hc.eventually_gt_atTop (B + E)] with k hk
    by_contra! h2
    linarith [hB ⟨n k, h2, rfl⟩, hn k, dist_triangle_right 1 (c k) (r (n k))]
  refine (hr.comp h1).congr_dist (Metric.tendsto_nhds.2 fun ε hε => ?_)
  obtain ⟨ρ, hρ⟩ := hZ.dist_lt ε hε
  filter_upwards [hc.eventually_ge_atTop (ρ + E)] with k hk
  rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, dist_comm]
  refine hρ _ _ ?_
  rw [product]
  linarith [hn k, dist_triangle_right 1 (c k) (r (n k))]

/-- The points near the orbit of `u` under the group are in translates near the elements. -/
theorem exists_dist_le_of_mem_tile (hhol : ∀ (g : G) u, D.hol g u = g • u)
    (hG : IsHyperbolicMetric G δ) (u : U.Point) (B : ℝ) :
    ∃ E, ∀ g h v, v ∈ D.tile g → dist v (h • u) ≤ B → dist g h ≤ E := by
  obtain ⟨E, hE⟩ := ((D.finite_setOf_mem (isCompact_singleton (x := u))
    (D.isCompact_core.cthickening (r := B))).image fun γ => dist 1 γ).bddAbove
  refine ⟨E, fun g h v hv hvu => ?_⟩
  have h1 := hE ⟨h⁻¹ * g,
    ⟨u, rfl, Metric.mem_cthickening_of_dist_le _ ((D.hol g).symm v) _ _ hv ?_⟩, rfl⟩
  · beta_reduce at h1
    rwa [← hG.dist_mul h 1, mul_one, mul_inv_cancel_left, dist_comm] at h1
  · rwa [symm_hol hhol, symm_hol hhol, mul_inv_rev, inv_inv, mul_smul, dist_smul, dist_comm]

/-- An orbit leaves the translates near `1`. -/
theorem exists_le_dist_coding (hflow : D.flow = U.flow) (hG : IsHyperbolicMetric G δ) {u : U.Point}
    {c : ℤ → G} (hc : ∀ k : ℤ, D.flow k u ∈ D.tile (c k)) (R : ℝ) :
    ∃ T, ∀ k : ℤ, T ≤ |k| → R ≤ dist 1 (c k) := by
  obtain ⟨L, C, h⟩ := U.isQuasiIsometricEmbedding_flow u
  obtain ⟨B, hB⟩ := ((hG.finite R).isCompact_biUnion fun γ _ =>
    (D.hol γ).symm.isCompact_preimage.2 D.isCompact_core).isBounded.subset_closedBall u
  refine ⟨⌈L * (B + C)⌉ + 1, fun k hk => ?_⟩
  by_contra! h1
  have h2 := hB (Set.mem_biUnion h1.le (hc k))
  have h3 := h.le_dist 0 k
  have hL := zero_lt_one.trans_le h.one_le
  rw [U.flow.map_zero_apply, ← hflow, dist_comm u, Real.dist_eq, zero_sub, abs_neg] at h3
  have h4 : L⁻¹ * |(k : ℝ)| ≤ B + C := by linarith [Metric.mem_closedBall.1 h2]
  rw [inv_mul_le_iff₀ hL] at h4
  have h5 : ((⌈L * (B + C)⌉ + 1 : ℤ) : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast hk
  push_cast at h5
  linarith [Int.le_ceil (L * (B + C))]

variable {Z : Type*} [MetricSpace Z] [MulAction G Z] {ι κ : G → Z}

/-- **The ends of an orbit** are the limits of the translates that the orbit passes. -/
theorem tendsto_coding (hflow : D.flow = U.flow) (hhol : ∀ (g : G) u, D.hol g u = g • u)
    (hG : IsHyperbolicMetric G δ) (hZ : IsTwinCompactification ι κ) {Φ : GromovBoundary S → Z}
    (hΦ : ∀ r : GeodesicRay S, Tendsto (κ ∘ r.1) atTop (𝓝 (Φ (Quot.mk _ r)))) {u : U.Point}
    {c : ℤ → G} (hc : ∀ k : ℤ, D.flow k u ∈ D.tile (c k)) :
    Tendsto (fun k : ℕ => ι (c k)) atTop (𝓝 (Φ (U.ends u).1.1)) ∧
      Tendsto (fun k : ℕ => ι (c (-k))) atTop (𝓝 (Φ (U.ends u).1.2)) := by
  have h1 := exists_le_dist_coding hflow hG hc
  obtain ⟨r, hr⟩ := Quot.exists_rep (U.ends u).1.1
  obtain ⟨s, hs⟩ := Quot.exists_rep (U.ends u).1.2
  obtain ⟨A, hA⟩ := U.exists_dist_le_of_nonneg u r hr
  obtain ⟨B, hB⟩ := U.exists_dist_le_of_nonpos u s hs
  obtain ⟨E, hE⟩ := exists_dist_le_of_mem_tile hhol hG u (max A B)
  rw [← hr, ← hs]
  refine ⟨hZ.tendsto_of_dist_le (c := fun k => c k) (E := E) (hΦ r) ?_ fun k => ?_,
    hZ.tendsto_of_dist_le (c := fun k => c (-k)) (E := E) (hΦ s) ?_ fun k => ?_⟩
  · refine tendsto_atTop.2 fun R => ?_
    obtain ⟨T, hT⟩ := h1 R
    filter_upwards [eventually_ge_atTop T.toNat] with k hk
    exact hT k (by rw [Nat.abs_cast]; omega)
  · obtain ⟨n, hn⟩ := hA k (Nat.cast_nonneg k)
    exact ⟨n, hE _ _ _ (hc k) (by rw [hflow]; exact hn.trans (le_max_left A B))⟩
  · refine tendsto_atTop.2 fun R => ?_
    obtain ⟨T, hT⟩ := h1 R
    filter_upwards [eventually_ge_atTop T.toNat] with k hk
    exact hT (-k) (by rw [abs_neg, Nat.abs_cast]; omega)
  · obtain ⟨n, hn⟩ := hB (-k) (by simp)
    exact ⟨n, hE _ _ _ (hc (-k)) (by
      rw [hflow, Int.cast_neg, Int.cast_natCast]
      exact hn.trans (le_max_right A B))⟩

/-- The translates that an orbit passes before and after a time are in different directions. -/
theorem exists_product_coding_le (hflow : D.flow = U.flow) (hhol : ∀ (g : G) u, D.hol g u = g • u)
    (hG : IsHyperbolicMetric G δ) (hZ : IsTwinCompactification ι κ)
    {Φ : GromovBoundary S → boundary ι κ} (hinj : Function.Injective Φ)
    (hΦ : ∀ r : GeodesicRay S, Tendsto (κ ∘ r.1) atTop (𝓝 (Φ (Quot.mk _ r)))) {c : ℤ → G}
    (hc : c ∈ codings D) : ∃ M, ∀ i k, i ≤ 0 → 0 ≤ k → product (c 0) (c i) (c k) ≤ M := by
  obtain ⟨u, hc⟩ := hc
  obtain ⟨h1, h2⟩ := tendsto_coding hflow hhol hG hZ (Φ := fun x => (Φ x : Z)) hΦ hc
  obtain ⟨M, hM⟩ := hZ.exists_product_le h1 ((hZ.tendsto_left_iff (Φ _).2).1 h2) fun h =>
    (U.ends u).2 (hinj (Subtype.ext h))
  refine ⟨M + dist (c 0) 1, fun i k hi hk => (product_le_add_dist _ 1 _ _).trans ?_⟩
  have h3 := hM k.toNat (-i).toNat
  rw [Int.toNat_of_nonneg hk, Int.toNat_of_nonneg (by omega), neg_neg, product_comm] at h3
  linarith

/-- A quasi-geodesic has a limit. -/
theorem IsTwinCompactification.exists_tendsto_of_abs_sub_le [CompactSpace Z]
    (hZ : IsTwinCompactification ι κ) {x : ℕ → G} {R : ℝ}
    (h : ∀ i j : ℕ, dist (x i) (x j) ≤ |(i : ℝ) - j|)
    (h' : ∀ i j : ℕ, |(i : ℝ) - j| ≤ dist (x i) (x j) + R) :
    ∃ z ∈ boundary ι κ, Tendsto (ι ∘ x) atTop (𝓝 z) ∧ Tendsto (κ ∘ x) atTop (𝓝 z) := by
  refine hZ.exists_tendsto (tendsto_atTop.2 fun a => ?_)
  obtain ⟨N, hN⟩ := exists_nat_ge (a + R + dist 1 (x 0))
  filter_upwards [prod_mem_prod (Ici_mem_atTop N) (Ici_mem_atTop N)] with p hp
  have h1 := h' 0 p.1
  have h2 := h' 0 p.2
  have h3 := h p.1 p.2
  have h4 := dist_triangle_left (x 0) (x p.1) 1
  have h5 := dist_triangle_left (x 0) (x p.2) 1
  have hp1 : (N : ℝ) ≤ p.1 := Nat.cast_le.2 hp.1
  have hp2 : (N : ℝ) ≤ p.2 := Nat.cast_le.2 hp.2
  rw [Nat.cast_zero, zero_sub, abs_neg, Nat.abs_cast] at h1 h2
  rw [product]
  rcases abs_cases ((p.1 : ℝ) - p.2) with h6 | h6 <;> linarith

/-- Each quasi-geodesic line of the group has the ends of an orbit. -/
theorem exists_orbit_of_line [CompactSpace Z] (hflow : D.flow = U.flow)
    (hhol : ∀ (g : G) u, D.hol g u = g • u) (hG : IsHyperbolicMetric G δ)
    (hZ : IsTwinCompactification ι κ) (Φ : GromovBoundary S ≃ boundary ι κ)
    (hΦ : ∀ r : GeodesicRay S, Tendsto (κ ∘ r.1) atTop (𝓝 (Φ (Quot.mk _ r)))) {c : ℤ → G} {R : ℝ}
    (h : ∀ i j : ℤ, dist (c i) (c j) ≤ |(i : ℝ) - j|)
    (h' : ∀ i j : ℤ, |(i : ℝ) - j| ≤ dist (c i) (c j) + R) :
    ∃ u, ∀ γ : ℤ → G, (∀ k : ℤ, D.flow k u ∈ D.tile (γ k)) →
      Tendsto (fun p : ℕ × ℕ => product 1 (c p.1) (γ p.2)) (atTop ×ˢ atTop) atTop ∧
        Tendsto (fun p : ℕ × ℕ => product 1 (c (-p.1)) (γ (-p.2))) (atTop ×ˢ atTop) atTop := by
  have hneg (i j : ℕ) : |((-i : ℤ) : ℝ) - (-j : ℤ)| = |(i : ℝ) - j| := by
    push_cast
    rw [neg_sub_neg, abs_sub_comm]
  obtain ⟨z, hz, hz1, -⟩ := hZ.exists_tendsto_of_abs_sub_le (x := fun n => c n)
    (fun i j => h i j) fun i j => h' i j
  obtain ⟨w, hw, hw1, hw2⟩ := hZ.exists_tendsto_of_abs_sub_le (x := fun n => c (-n))
    (fun i j => (h (-i) (-j)).trans_eq (hneg i j)) fun i j =>
      (hneg i j).symm.trans_le (h' (-i) (-j))
  have hzw : z ≠ w := by
    rintro rfl
    obtain ⟨⟨m, n⟩, h0⟩ :=
      ((hZ.tendsto_product hz1 hw2).eventually_ge_atTop (dist 1 (c 0) + |R| + 1)).exists
    have h1 := h 0 m
    have h2 := h 0 (-n)
    have h3 := h' m (-n)
    have h4 := dist_triangle 1 (c 0) (c m)
    have h5 := dist_triangle 1 (c 0) (c (-n))
    push_cast at h1 h2 h3
    rw [zero_sub, abs_neg, Nat.abs_cast] at h1
    rw [zero_sub, neg_neg, Nat.abs_cast] at h2
    rw [sub_neg_eq_add, abs_of_nonneg (by positivity)] at h3
    rw [product] at h0
    linarith [le_abs_self R, abs_nonneg R]
  obtain ⟨u, hu⟩ := U.isQuotientMap_ends.surjective
    ⟨(Φ.symm ⟨z, hz⟩, Φ.symm ⟨w, hw⟩), fun h => hzw (congrArg Subtype.val (Φ.symm.injective h))⟩
  refine ⟨u, fun γ hγ => ?_⟩
  obtain ⟨h1, h2⟩ := tendsto_coding hflow hhol hG hZ (Φ := fun x => (Φ x : Z)) hΦ hγ
  simp only [hu, Φ.apply_symm_apply] at h1 h2
  have h3 := (hZ.tendsto_left_iff (f := fun k : ℕ => γ k) hz).1 h1
  have h4 := (hZ.tendsto_left_iff (f := fun k : ℕ => γ (-k)) hw).1 h2
  exact ⟨hZ.tendsto_product (x := fun n : ℕ => c n) (y := fun k : ℕ => γ k) hz1 h3,
    hZ.tendsto_product (x := fun n : ℕ => c (-n)) (y := fun k : ℕ => γ (-k)) hw1 h4⟩

end Metric

open SimpleGraph (mulCayley)
open DehnFilling (wordMetric)
open FockGoncharov (wordLength)

/-- The word length is the distance from `1` in the word metric. -/
theorem dist_wordMetric (hS : Subgroup.closure S = ⊤) (g h : G) :
    @dist G (wordMetric hS).toDist g h = wordLength S (g⁻¹ * h) := by
  show (((mulCayley S).dist g h : ℕ) : ℝ) = _
  rw [← dist_one_eq_wordLength hS, ← SimpleGraph.dist_mulCayley_mul_left hS g 1, mul_one,
    mul_inv_cancel_left]

/-- An orbit follows the rays of its ends, forwards and backwards. -/
theorem exists_dist_ray_le (hG : Group.IsWordHyperbolic G) (hfin : S.Finite)
    (hS : Subgroup.closure S = ⊤) (hflow : D.flow = U.flow) (hhol : ∀ (g : G) u, D.hol g u = g • u)
    (u : U.Point) (r : GeodesicRay S) :
    (Quot.mk _ r = (U.ends u).1.1 → ∃ K : ℕ, ∀ t, 0 ≤ t → ∀ g, D.flow t u ∈ D.tile g →
      ∃ n, (mulCayley S).dist g (r.1 n) ≤ K) ∧
    (Quot.mk _ r = (U.ends u).1.2 → ∃ K : ℕ, ∀ t, 0 ≤ t → ∀ g, D.rev.flow t u ∈ D.rev.tile g →
      ∃ n, (mulCayley S).dist g (r.1 n) ≤ K) := by
  let _ := wordMetric hS
  obtain ⟨δ, hδ⟩ := exists_isHyperbolicMetric hG hfin hS
  have key (B : ℝ) : ∃ K : ℕ, ∀ g h v, v ∈ D.tile g → dist v (h • u) ≤ B →
      (mulCayley S).dist g h ≤ K := by
    obtain ⟨E, hE⟩ := exists_dist_le_of_mem_tile hhol hδ u B
    exact ⟨⌊E⌋₊, fun g h v hv hB => Nat.le_floor (hE g h v hv hB)⟩
  refine ⟨fun hr => ?_, fun hr => ?_⟩
  · obtain ⟨B, hB⟩ := U.exists_dist_le_of_nonneg u r hr
    obtain ⟨K, hK⟩ := key B
    exact ⟨K, fun t ht g hg => (hB t ht).imp fun n hn => hK _ _ _ hg (by rwa [hflow])⟩
  · obtain ⟨B, hB⟩ := U.exists_dist_le_of_nonpos u r hr
    obtain ⟨K, hK⟩ := key B
    exact ⟨K, fun t ht g hg => (hB (-t) (neg_nonpos.2 ht)).imp fun n hn =>
      hK g _ (D.flow (-t) u) hg (by rwa [hflow])⟩

/-- **The orbits of a flow space**: the time between two translates that an orbit passes is
comparable with their distance in the group, and if the group is infinite, then for each element
there is an orbit that passes near `1` and later near the element. -/
theorem exists_orbits (hG : Group.IsWordHyperbolic G) (hfin : S.Finite)
    (hS : Subgroup.closure S = ⊤) (hflow : D.flow = U.flow)
    (hhol : ∀ (g : G) u, D.hol g u = g • u) :
    (∃ a, 0 ≤ a ∧ ∀ x ∈ D.core, ∀ t γ, 0 ≤ t → D.flow t x ∈ D.tile γ →
      wordLength S γ ≤ a * (t + 1) ∧ t ≤ a * (wordLength S γ + 1)) ∧
    (Infinite G → ∃ F : Set G, F.Finite ∧ ∀ g, ∃ h ∈ F, ∃ h' ∈ F, ∃ x ∈ D.core, ∃ t, 0 ≤ t ∧
      D.flow t x ∈ D.tile (h * g * h')) := by
  let _ := wordMetric hS
  obtain ⟨δ, hδ⟩ := exists_isHyperbolicMetric hG hfin hS
  have hd1 (g : G) : dist 1 g = wordLength S g := congrArg Nat.cast (dist_one_eq_wordLength hS g)
  obtain ⟨Z, _, _, _, _, ι, κ, hZ⟩ := hδ.exists_twinCompactification
  obtain ⟨Φ, -, hΦ⟩ := hZ.exists_homeomorph hδ (dist_wordMetric hS)
  have hprod := fun c (hc : c ∈ codings D) =>
    exists_product_coding_le hflow hhol hδ hZ Φ.injective (fun r => (hΦ r).2) hc
  have hfar : ∀ c ∈ codings D, ∀ R, ∃ T, ∀ k : ℤ, T ≤ |k| → R ≤ dist (c 0) (c k) :=
    fun c ⟨u, hc⟩ R => by
      obtain ⟨T, hT⟩ := exists_le_dist_coding hflow hδ hc (R + dist 1 (c 0))
      exact ⟨T, fun k hk => by linarith [hT k hk, dist_triangle 1 (c 0) (c k)]⟩
  constructor
  · obtain ⟨a, ha, h1⟩ := exists_dist_le_time (F := D) hδ
    obtain ⟨b, hb, h2⟩ := exists_time_le_dist hδ hprod hfar
    refine ⟨max a b, le_max_of_le_left ha, fun x hx t γ ht hγ => ?_⟩
    rw [← D.mem_tile_one] at hx
    rw [← hd1]
    exact ⟨(h1 x t ht 1 γ hx hγ).trans (by gcongr; exact le_max_left a b),
      (h2 x t ht 1 γ hx hγ).trans (by gcongr; exact le_max_right a b)⟩
  intro _
  obtain ⟨T, hT⟩ := isLineFamily_codings hδ hprod hfar
  obtain ⟨a, ha, hlow⟩ := hT.exists_abs_sub_le hδ.fourPoint
  obtain ⟨R, hR⟩ := exists_ends_near hG hfin hS T ha a
  refine ⟨{h | dist 1 h ≤ R}, hδ.finite R, fun g => ?_⟩
  obtain ⟨c, hc, hγ⟩ := hR g
  have habs (i j : ℤ) : (((i - j).natAbs : ℕ) : ℝ) = |(i : ℝ) - j| := by
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
  obtain ⟨u, hu⟩ := exists_orbit_of_line hflow hhol hδ hZ Φ.toEquiv (fun r => (hΦ r).2) (c := c)
    (R := R) (fun i j => (Nat.cast_le.2 (hc i j).1).trans_eq (habs i j)) fun i j =>
      (habs i j).symm.trans_le ((Nat.cast_le.2 (hc i j).2).trans_eq (Nat.cast_add _ _))
  choose γ hγu using fun k : ℤ => D.exists_mem_tile (D.flow k u)
  obtain ⟨h1, h2⟩ := hu γ hγu
  have key {x y : ℕ → G} (h : Tendsto (fun p : ℕ × ℕ => product 1 (x p.1) (y p.2))
      (atTop ×ˢ atTop) atTop) (N : ℕ) : ∃ n k, N ≤ n ∧ N ≤ k ∧
        2 * N + (mulCayley S).dist (x n) (y k) ≤
          (mulCayley S).dist 1 (x n) + (mulCayley S).dist 1 (y k) := by
    obtain ⟨⟨n, k⟩, h3, h4⟩ := ((h.eventually_ge_atTop (N : ℝ)).and
      (prod_mem_prod (Ici_mem_atTop N) (Ici_mem_atTop N))).exists
    refine ⟨n, k, h4.1, h4.2, ?_⟩
    have h5 : 2 * (N : ℝ) + dist (x n) (y k) ≤ dist 1 (x n) + dist 1 (y k) := by
      rw [product] at h3
      linarith
    change 2 * (N : ℝ) + ((mulCayley S).dist (x n) (y k) : ℝ) ≤
      ((mulCayley S).dist 1 (x n) : ℝ) + ((mulCayley S).dist 1 (y k) : ℝ) at h5
    exact_mod_cast h5
  obtain ⟨i, j, hij, hi, hj⟩ := hγ γ (hT.dist_succ_le γ ⟨u, hγu⟩) (fun i j hij => by
      have h3 := hlow γ ⟨u, hγu⟩ i j
      rw [abs_sub_comm] at h3
      push_cast
      exact ((le_abs_self _).trans h3).trans_eq (mul_add_one a _))
    (key (x := fun n => c n) (y := fun n => γ n) h1)
    (key (x := fun n => c (-n)) (y := fun n => γ (-n)) h2)
  refine ⟨(γ i)⁻¹, ?_, g⁻¹ * γ j, ?_, (D.hol (γ i)).symm (D.flow i u), hγu i, j - i,
    sub_nonneg.2 (Int.cast_le.2 hij), ?_⟩
  · show dist 1 (γ i)⁻¹ ≤ R
    rw [← hδ.dist_mul (γ i), mul_one, mul_inv_cancel, dist_comm]
    exact Nat.cast_le.2 hi
  · show dist 1 (g⁻¹ * γ j) ≤ R
    rw [← hδ.dist_mul g 1, mul_one, mul_inv_cancel_left]
    exact Nat.cast_le.2 hj
  · rw [mul_assoc, mul_inv_cancel_left, ← D.symm_flow, D.symm_mem_tile, ← D.flow.map_add,
      sub_add_cancel]
    exact hγu j

end FurtherNotions.FlowSpace
