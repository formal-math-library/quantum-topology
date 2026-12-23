/-
Operations on quasiconvex subgroups.
-/
import Canon.Lemmas.GroupTheory.Quasiconvex.Walks
import Canon.Lemmas.GroupTheory.WordHyperbolicAction.Quasiconvex
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Index

/-!
# Operations on quasiconvex subgroups

* Near two subgroups is near their intersection, so quasiconvexity passes to intersections.
* Quasiconvexity passes to subgroups of finite index and, in a hyperbolic group, to conjugates.
* A quasiconvex subgroup is finitely generated with word metric comparable to that of the group;
  in a hyperbolic group it is word-hyperbolic, and quasiconvexity passes to it.
-/

namespace Subgroup

open SimpleGraph
open scoped Pointwise

variable {G : Type*} [Group G] {S : Set G} {H K : Subgroup G}

/-- An element that is near two subgroups is near their intersection. -/
theorem exists_near_inf (hS : closure S = ⊤) (hfin : S.Finite) (H K : Subgroup G) (r : ℕ) :
    ∃ R : ℕ, ∀ v : G, (∃ x ∈ H, (mulCayley S).dist v x ≤ r) →
      (∃ y ∈ K, (mulCayley S).dist v y ≤ r) → ∃ z ∈ H ⊓ K, (mulCayley S).dist v z ≤ R := by
  classical
  set B := {g : G | (mulCayley S).dist 1 g ≤ r} with hB
  have hBfin : B.Finite := finite_setOf_dist_mulCayley_le hS hfin 1 r
  let good : G × G → G → Prop := fun c v => v * c.1 ∈ H ∧ v * c.2 ∈ K
  let v₀ : G × G → G := fun c => if h : ∃ v, good c v then h.choose else 1
  obtain ⟨R, hR⟩ := ((hBfin.prod hBfin).image fun c => (mulCayley S).dist (v₀ c) 1).bddAbove
  refine ⟨R, fun v ⟨x, hx, hvx⟩ ⟨y, hy, hvy⟩ => ?_⟩
  have hgood : good (v⁻¹ * x, v⁻¹ * y) v := ⟨by simpa using hx, by simpa using hy⟩
  have hex : ∃ w, good (v⁻¹ * x, v⁻¹ * y) w := ⟨v, hgood⟩
  have hv₀ : good (v⁻¹ * x, v⁻¹ * y) (v₀ (v⁻¹ * x, v⁻¹ * y)) := by
    simp only [v₀, dif_pos hex]
    exact hex.choose_spec
  set c := (v⁻¹ * x, v⁻¹ * y) with hc
  refine ⟨v * (v₀ c)⁻¹, ⟨?_, ?_⟩, ?_⟩
  · simpa [mul_assoc] using H.mul_mem hgood.1 (H.inv_mem hv₀.1)
  · simpa [mul_assoc] using K.mul_mem hgood.2 (K.inv_mem hv₀.2)
  · refine le_of_eq_of_le ?_ (hR ⟨c, ⟨?_, ?_⟩, rfl⟩)
    · simp only
      rw [dist_mulCayley_eq_dist_one hS v, inv_mul_cancel_left,
        dist_mulCayley_eq_dist_one hS (v₀ c) 1, mul_one]
    · simp only [hB, hc, Set.mem_ofPred_eq]
      rwa [← dist_mulCayley_eq_dist_one hS]
    · simp only [hB, hc, Set.mem_ofPred_eq]
      rwa [← dist_mulCayley_eq_dist_one hS]

/-- The intersection of two quasiconvex subgroups is quasiconvex. -/
theorem IsQuasiconvex.inf {k : ℝ} (hS : closure S = ⊤) (hfin : S.Finite)
    (hk : (mulCayley S).IsCentredHyperbolic k) (hH : H.IsQuasiconvex S) (hK : K.IsQuasiconvex S) :
    (H ⊓ K).IsQuasiconvex S := by
  obtain ⟨κ, hκ⟩ := hH.exists_walk_bound hS
  obtain ⟨μ, hμ⟩ := hK.exists_walk_bound hS
  obtain ⟨R, hR⟩ := exists_near_inf hS hfin H K (κ + μ)
  refine isQuasiconvex_of_walk_bound hk R fun a ha b hb => ?_
  obtain ⟨p, hp⟩ := hk.1.exists_walk_length_eq_dist a b
  refine ⟨p, hp, fun v hv => hR v ?_ ?_⟩
  · obtain ⟨x, hx, h⟩ := hκ a ha.1 b hb.1 p hp v hv
    exact ⟨x, hx, h.trans (Nat.le_add_right _ _)⟩
  · obtain ⟨x, hx, h⟩ := hμ a ha.2 b hb.2 p hp v hv
    exact ⟨x, hx, h.trans (Nat.le_add_left _ _)⟩

/-- A subgroup is near each of its subgroups of finite index. -/
theorem exists_near_of_relIndex_ne_zero (hS : closure S = ⊤) {L : Subgroup G}
    (hidx : L.relIndex H ≠ 0) :
    ∃ R : ℕ, ∀ x ∈ H, ∃ y ∈ L, (mulCayley S).dist x y ≤ R := by
  have : (L.subgroupOf H).FiniteIndex := ⟨hidx⟩
  have : Finite (H ⧸ L.subgroupOf H) := finite_quotient_of_finiteIndex
  obtain ⟨R, hR⟩ :=
    (Set.finite_range fun c : H ⧸ L.subgroupOf H => (mulCayley S).dist 1 (c.out : G)).bddAbove
  refine ⟨R, fun x hx => ⟨x * (⟦(⟨x, hx⟩⁻¹ : H)⟧ : H ⧸ L.subgroupOf H).out, ?_, ?_⟩⟩
  · obtain ⟨l, hl⟩ := QuotientGroup.mk_out_eq_mul (L.subgroupOf H) (⟨x, hx⟩⁻¹ : H)
    change x * ((QuotientGroup.mk (⟨x, hx⟩⁻¹ : H) : H ⧸ L.subgroupOf H).out : G) ∈ L
    rw [hl]
    simpa using mem_subgroupOf.1 l.2
  · rw [dist_mulCayley_eq_dist_one hS, inv_mul_cancel_left]
    exact hR ⟨_, rfl⟩

/-- A subgroup of finite index of a quasiconvex subgroup is quasiconvex. -/
theorem IsQuasiconvex.of_relIndex_ne_zero {k : ℝ} (hS : closure S = ⊤)
    (hk : (mulCayley S).IsCentredHyperbolic k) (hH : H.IsQuasiconvex S) {L : Subgroup G}
    (hle : L ≤ H) (hidx : L.relIndex H ≠ 0) : L.IsQuasiconvex S := by
  obtain ⟨κ, hκ⟩ := hH.exists_walk_bound hS
  obtain ⟨R, hR⟩ := exists_near_of_relIndex_ne_zero hS hidx
  refine isQuasiconvex_of_walk_bound hk (κ + R) fun a ha b hb => ?_
  obtain ⟨p, hp⟩ := hk.1.exists_walk_length_eq_dist a b
  refine ⟨p, hp, fun v hv => ?_⟩
  obtain ⟨x, hx, hvx⟩ := hκ a (hle ha) b (hle hb) p hp v hv
  obtain ⟨y, hy, hxy⟩ := hR x hx
  exact ⟨y, hy, hk.1.dist_triangle.trans (Nat.add_le_add hvx hxy)⟩

/-- In a hyperbolic group the conjugates of a quasiconvex subgroup are quasiconvex. -/
theorem IsQuasiconvex.smul_conjAct {k : ℝ} (hS : closure S = ⊤)
    (hk : (mulCayley S).IsCentredHyperbolic k) (hH : H.IsQuasiconvex S) (g : G) :
    (ConjAct.toConjAct g • H).IsQuasiconvex S := by
  classical
  have hmem : ∀ x : G, x ∈ ConjAct.toConjAct g • H ↔ g⁻¹ * x * g ∈ H := fun x => by
    rw [mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv, ConjAct.toConjAct_smul,
      inv_inv]
  obtain ⟨κ, hκ⟩ := hH.exists_walk_bound hS
  refine isQuasiconvex_of_walk_bound hk (14 * ⌊k⌋₊ + κ + (mulCayley S).dist g 1)
    fun a ha b hb => ?_
  rw [hmem] at ha hb
  obtain ⟨p, hp⟩ := hk.1.exists_walk_length_eq_dist a b
  obtain ⟨q, hq⟩ := hk.1.exists_walk_length_eq_dist (g⁻¹ * a * g) (g⁻¹ * b * g)
  refine ⟨p, hp, fun v hv => ?_⟩
  obtain ⟨l, hl⟩ := hk.1.exists_walk_length_eq_dist a (mulCayleyTranslate S g (g⁻¹ * a * g))
  obtain ⟨r, hr⟩ := hk.1.exists_walk_length_eq_dist b (mulCayleyTranslate S g (g⁻¹ * b * g))
  have hshift : ∀ c : G,
      (mulCayley S).dist c (mulCayleyTranslate S g (g⁻¹ * c * g)) = (mulCayley S).dist g 1 :=
    fun c => by
      change (mulCayley S).dist c (g * (g⁻¹ * c * g)) = _
      rw [show g * (g⁻¹ * c * g) = c * g by group, dist_mulCayley_eq_dist_one hS,
        inv_mul_cancel_left, SimpleGraph.dist_comm]
  obtain ⟨w, hw, hvw⟩ := hk.exists_near_quadrilateral p l (q.map (mulCayleyTranslate S g).toHom) r
    hp hl (by rw [Walk.length_map, hq]; exact (Iso.dist_apply _ hk.1 _ _).symm) hr hv
  rcases hw with hw | hw | hw
  · refine ⟨a, (hmem a).2 ha, ?_⟩
    have h1 := (dist_le (l.takeUntil w hw)).trans (l.length_takeUntil_le_length hw)
    rw [hl, hshift] at h1
    have h2 := hk.1.dist_triangle (u := v) (v := w) (w := a)
    rw [(mulCayley S).dist_comm (u := w)] at h2
    omega
  · rw [Walk.support_map, List.mem_map] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    obtain ⟨x, hx, hux⟩ := hκ _ ha _ hb q hq u hu
    refine ⟨g * x * g⁻¹, (hmem _).2 (by simpa [mul_assoc] using hx), ?_⟩
    refine (hk.1.dist_triangle (v := g * u)).trans ?_
    refine le_trans (Nat.add_le_add hvw (hk.1.dist_triangle (v := g * x))) ?_
    rw [dist_mulCayley_mul_left hS, dist_mulCayley_eq_dist_one hS (g * x),
      inv_mul_cancel_left, dist_mulCayley_eq_dist_one hS g 1, mul_one]
    omega
  · refine ⟨b, (hmem b).2 hb, ?_⟩
    have h1 := (dist_le (r.takeUntil w hw)).trans (r.length_takeUntil_le_length hw)
    rw [hr, hshift] at h1
    have h2 := hk.1.dist_triangle (u := v) (v := w) (w := b)
    rw [(mulCayley S).dist_comm (u := w)] at h2
    omega

/-- A quasiconvex subgroup has a finite generating set whose word metric is comparable to that of
the group. -/
theorem IsQuasiconvex.exists_comparison (hS : closure S = ⊤) (hfin : S.Finite)
    (hH : H.IsQuasiconvex S) :
    ∃ T : Set H, T.Finite ∧ closure T = ⊤ ∧ ∃ L : ℕ, ∀ a b : H,
      (mulCayley S).dist (a : G) b ≤ L * (mulCayley T).dist a b ∧
        (mulCayley T).dist a b ≤ L * (mulCayley S).dist (a : G) b := by
  obtain ⟨κ, hκ⟩ := hH.exists_walk_bound hS
  have hc := connected_mulCayley hS
  set T : Set H := {x | (mulCayley S).dist 1 (x : G) ≤ 2 * κ + 1} with hT
  -- a geodesic of length `n` gives `n + 1` elements of `H`, each a short step from the last
  have hchain : ∀ a b : H, ∃ c : ℕ → H, c 0 = a ∧ c ((mulCayley S).dist (a : G) b + 1) = b ∧
      ∀ i < (mulCayley S).dist (a : G) b + 1, (c i)⁻¹ * c (i + 1) ∈ T := by
    intro a b
    classical
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist (a : G) b
    rw [← hp]
    choose e heH he using fun i => hκ a a.2 b b.2 p hp _ (p.getVert_mem_support i)
    let c : ℕ → H := fun i => if i = 0 then a else if p.length < i then b else ⟨e i, heH i⟩
    have hcd : ∀ i, (mulCayley S).dist (p.getVert i) (c i : G) ≤ κ := fun i => by
      simp only [c]
      split_ifs with h1 h2
      · simp [h1]
      · simp [p.getVert_of_length_le h2.le]
      · exact he i
    refine ⟨c, if_pos rfl, by simp [c], fun i hi => ?_⟩
    simp only [hT, Set.mem_ofPred_eq, Subgroup.coe_mul, InvMemClass.coe_inv]
    rw [← dist_mulCayley_eq_dist_one hS]
    have h1 := hc.dist_triangle (u := (c i : G)) (v := p.getVert i) (w := c (i + 1))
    have h2 := hc.dist_triangle (u := p.getVert i) (v := p.getVert (i + 1)) (w := c (i + 1))
    have h3 : (mulCayley S).dist (p.getVert i) (p.getVert (i + 1)) ≤ 1 := by
      rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with h | h
      · exact (dist_eq_one_iff_adj.2 (p.adj_getVert_succ h)).le
      · simp [p.getVert_of_length_le (le_of_eq h.symm),
          p.getVert_of_length_le (show p.length ≤ i + 1 by omega)]
    have h4 := hcd i
    have h5 := hcd (i + 1)
    rw [(mulCayley S).dist_comm (u := (c i : G)) (v := p.getVert i)] at h1
    omega
  have hTfin : T.Finite := (finite_setOf_dist_mulCayley_le hS hfin 1 (2 * κ + 1)).preimage
    Subtype.val_injective.injOn
  have hgen : closure T = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨c, h0, hn, hstep⟩ := hchain 1 x
    suffices ∀ i ≤ (mulCayley S).dist ((1 : H) : G) x + 1, c i ∈ closure T by
      have := this _ le_rfl
      rwa [hn] at this
    intro i hi
    induction i with
    | zero => rw [h0]; exact one_mem _
    | succ i ih =>
      simpa using mul_mem (ih (by omega)) (subset_closure (hstep i (by omega)))
  refine ⟨T, hTfin, hgen, 2 * κ + 2, fun a b => ⟨?_, ?_⟩⟩
  · refine (SimpleGraph.Connected.dist_map_le (connected_mulCayley hgen) hc Subtype.val
      (B := 2 * κ + 2) (fun x y hxy => ?_) a b)
    rcases ((mulCayley_adj T x y).1 hxy).2 with h | h <;>
      simp only [hT, Set.mem_ofPred_eq, Subgroup.coe_mul, InvMemClass.coe_inv] at h
    · rw [dist_mulCayley_eq_dist_one hS]; omega
    · rw [SimpleGraph.dist_comm, dist_mulCayley_eq_dist_one hS]; omega
  · obtain ⟨c, h0, hn, hstep⟩ := hchain a b
    have hle : ∀ i ≤ (mulCayley S).dist (a : G) b + 1, (mulCayley T).dist a (c i) ≤ i := by
      intro i hi
      induction i with
      | zero => simp [h0]
      | succ i ih =>
        refine (connected_mulCayley hgen).dist_triangle.trans
          (Nat.add_le_add (ih (by omega)) ?_)
        by_cases h : c i = c (i + 1)
        · simp [h]
        · exact (dist_eq_one_iff_adj.2 ((mulCayley_adj T _ _).2
            ⟨h, Or.inl (hstep i (by omega))⟩)).le
    have := hle _ le_rfl
    rw [hn] at this
    rcases Nat.eq_zero_or_pos ((mulCayley S).dist (a : G) b) with h | h
    · obtain rfl : a = b := Subtype.ext (hc.dist_eq_zero_iff.1 h)
      simp
    · refine this.trans ?_
      calc (mulCayley S).dist (a : G) b + 1 ≤ 2 * (mulCayley S).dist (a : G) b := by omega
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/-- A quasiconvex subgroup of a word-hyperbolic group is word-hyperbolic. -/
theorem IsQuasiconvex.isWordHyperbolic (hG : Group.IsWordHyperbolic G) (hS : closure S = ⊤)
    (hfin : S.Finite) (hH : H.IsQuasiconvex S) : Group.IsWordHyperbolic H := by
  obtain ⟨T, hTfin, hgen, L, hL⟩ := hH.exists_comparison hS hfin
  have hc := connected_mulCayley hS
  let _ := PseudoEMetricSpace.toPseudoMetricSpace (MetricGraph.edist_ne_top hc)
  obtain ⟨δ, hδ⟩ := hG.exists_isSlimHyperbolic hfin hS
  obtain ⟨η, hη0, hη⟩ := EMetric.IsSlimHyperbolic.exists_fourPoint hδ
  have hd : ∀ a b : G, Dist.dist (MetricGraph.ofVertex a : MetricGraph (mulCayley S))
      (MetricGraph.ofVertex b) = ((mulCayley S).dist a b : ℝ) := fun a b => by
    rw [dist_edist, MetricGraph.edist_ofVertex hc, ENNReal.toReal_natCast]
  obtain ⟨k, hk⟩ := Metric.FourPoint.exists_isCentredHyperbolic_of_comparison
    (G := mulCayley T) (f := fun h : H => (MetricGraph.ofVertex (h : G) : MetricGraph (mulCayley S)))
    (L := (L : ℝ)) (C := 0) hη hη0 (EMetric.IsSlimHyperbolic.exists_segment hδ)
    (connected_mulCayley hgen) L.cast_nonneg
    (fun a b => by rw [hd, add_zero]; exact_mod_cast (hL a b).1)
    (fun a b => by rw [hd, add_zero]; exact_mod_cast (hL a b).2)
  exact (Group.isWordHyperbolic_iff_exists_isCentredHyperbolic H).2 ⟨T, hTfin, hgen, k, hk⟩

/-- For quasiconvex subgroups `H ≤ K` of a word-hyperbolic group, `H` is quasiconvex in `K`. -/
theorem IsQuasiconvex.subgroupOf (hG : Group.IsWordHyperbolic G) (hS : closure S = ⊤)
    (hfin : S.Finite) (hH : H.IsQuasiconvex S) (hK : K.IsQuasiconvex S) (hle : H ≤ K)
    {T : Set K} (hT : T.Finite) (hTg : closure T = ⊤) : (H.subgroupOf K).IsQuasiconvex T := by
  obtain ⟨T', hT', hTg', L, hL⟩ := hK.exists_comparison hS hfin
  have hGK := hK.isWordHyperbolic hG hS hfin
  obtain ⟨κ, hκ⟩ := hK.exists_walk_bound hS
  obtain ⟨μ, hμ⟩ := hH.exists_walk_bound hS
  refine IsQuasiconvex.of_generators ?_ hGK hT' hTg' hT hTg
  refine IsQuasiconvex.of_near_image hGK hT' hTg' (connected_mulCayley hS) Subtype.val
    (L := L) (C := 0) (D := κ) (fun a b => (hL a b).1) (fun a b => (hL a b).2)
    (fun a b p hp v hv => ?_) (κ := μ) fun a ha b hb => ?_
  · obtain ⟨x, hx, h⟩ := hκ a a.2 b b.2 p hp v hv
    exact ⟨⟨x, hx⟩, h⟩
  · obtain ⟨p, hp⟩ := (connected_mulCayley hS).exists_walk_length_eq_dist (a : G) b
    refine ⟨p, hp, fun v hv => ?_⟩
    obtain ⟨x, hx, h⟩ := hμ a (mem_subgroupOf.1 ha) b (mem_subgroupOf.1 hb) p hp v hv
    exact ⟨⟨x, hle hx⟩, mem_subgroupOf.2 hx, h⟩

end Subgroup
