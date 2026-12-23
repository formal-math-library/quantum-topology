/-
Lifts of circle-valued maps keep to one period next to a connected surface with edge.
-/
import Canon.Lemmas.Knot.OrientedSpanComponent
import Canon.Lemmas.Knot.SeifertNormal
import Canon.Lemmas.Knot.SurfaceLocal

/-!
# One period next to a surface

Let a continuous real function on the complement of a connected surface with edge in `ℝ³` take,
near the surface, no value that is a multiple of `T`.  Then near the surface all its values lie
between two consecutive multiples: next to the edge the complement is connected, next to an
interior point it has two sides, and the two sides of a point agree as soon as those of a
neighbouring point do.

## Main results

* `exists_forall_mem_Ioo_period`: on a preconnected set the values lie in one period.
* `Knot.exists_nhds_forall_mem_Ioo`: near the surface they do.
-/

open Set Filter
open scoped Topology Manifold

/-- A continuous function on a preconnected set that takes no value in `T ℤ` has all its values
between two consecutive multiples of `T`. -/
theorem exists_forall_mem_Ioo_period {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {θ : X → ℝ} (hθ : ContinuousOn θ s) {T : ℝ} (hT : 0 < T)
    (hne : ∀ x ∈ s, ∀ m : ℤ, θ x ≠ m * T) :
    ∃ k : ℤ, ∀ x ∈ s, θ x ∈ Ioo ((k : ℝ) * T) ((k + 1) * T) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, fun x hx => absurd hx (notMem_empty x)⟩
  obtain ⟨k, hk₁, hk₂⟩ : ∃ k : ℤ, (k : ℝ) * T < θ x₀ ∧ θ x₀ < (k + 1) * T := by
    refine ⟨⌊θ x₀ / T⌋, lt_of_le_of_ne ?_ fun h => hne x₀ hx₀ _ h.symm, ?_⟩
    · rw [← le_div_iff₀ hT]; exact Int.floor_le _
    · rw [← div_lt_iff₀ hT]; exact Int.lt_floor_add_one _
  have hord := (hs.image θ hθ).ordConnected
  refine ⟨k, fun x hx => ⟨lt_of_not_ge fun h => ?_, lt_of_not_ge fun h => ?_⟩⟩
  · obtain ⟨z, hz, hzk⟩ := hord.out ⟨x, hx, rfl⟩ ⟨x₀, hx₀, rfl⟩ ⟨h, hk₁.le⟩
    exact hne z hz k hzk
  · obtain ⟨z, hz, hzk⟩ := hord.out ⟨x₀, hx₀, rfl⟩ ⟨x, hx, rfl⟩ ⟨hk₂.le, h⟩
    exact hne z hz (k + 1) (by rw [hzk]; push_cast; rfl)

namespace Knot

variable {F C : Set (EuclideanSpace ℝ (Fin 3))} {p : EuclideanSpace ℝ (Fin 3)}

/-- The open coordinate half-spaces are convex. -/
theorem convex_coord_halfSpaces (i : Fin 3) :
    Convex ℝ {y : EuclideanSpace ℝ (Fin 3) | 0 < y i} ∧
      Convex ℝ {y : EuclideanSpace ℝ (Fin 3) | y i < 0} :=
  ⟨convex_halfSpace_gt (f := fun y : EuclideanSpace ℝ (Fin 3) => y i)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0,
    convex_halfSpace_lt (f := fun y : EuclideanSpace ℝ (Fin 3) => y i)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0⟩

/-- Near a point of a surface the complement has two preconnected sides, each of which comes up
to all nearby points of the surface. -/
theorem IsSurfaceAt.exists_two_sides (h : IsSurfaceAt F p)
    {O : Set (EuclideanSpace ℝ (Fin 3))} (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ U P N : Set (EuclideanSpace ℝ (Fin 3)), IsOpen U ∧ p ∈ U ∧ U ⊆ O ∧ IsPreconnected P ∧
      IsPreconnected N ∧ U \ F = P ∪ N ∧ ∀ q ∈ U ∩ F, q ∈ closure P ∧ q ∈ closure N := by
  obtain ⟨φ, -, hpφ, hF⟩ := h
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
    (φ.symm.continuousOn.isOpen_inter_preimage φ.open_target hO) (φ p)
    ⟨φ.map_source hpφ, by rw [mem_preimage, φ.left_inv hpφ]; exact hpO⟩
  have hmem : ∀ x ∈ φ.source, (x ∈ F ↔ φ x 0 = 0) := fun x hx => by
    refine ⟨fun hxF => chart_mem_of_mem hF hx hxF, fun hx0 => ?_⟩
    obtain ⟨z, ⟨hz, hzF⟩, hzx⟩ := hF.ge ⟨φ.map_source hx, hx0⟩
    rwa [← φ.injOn hz hx hzx]
  let B := Metric.ball (φ p) r
  have hBt : B ⊆ φ.target := fun y hy => (hball hy).1
  refine ⟨φ.source ∩ φ ⁻¹' B, φ.symm '' (B ∩ {y | 0 < y 0}), φ.symm '' (B ∩ {y | y 0 < 0}),
    φ.isOpen_inter_preimage Metric.isOpen_ball, mem_inter hpφ (mem_preimage.2 (Metric.mem_ball_self hr)),
    fun x hx => φ.left_inv hx.1 ▸ (mem_preimage.1 (hball hx.2).2), ?_, ?_, ?_, ?_⟩
  · exact ((convex_ball _ _).inter (convex_coord_halfSpaces 0).1).isPreconnected.image _
      (φ.symm.continuousOn.mono (inter_subset_left.trans hBt))
  · exact ((convex_ball _ _).inter (convex_coord_halfSpaces 0).2).isPreconnected.image _
      (φ.symm.continuousOn.mono (inter_subset_left.trans hBt))
  · ext x
    constructor
    · rintro ⟨⟨hx, hxB⟩, hxF⟩
      rcases lt_trichotomy (φ x 0) 0 with h0 | h0 | h0
      · exact Or.inr ⟨φ x, ⟨hxB, h0⟩, φ.left_inv hx⟩
      · exact absurd ((hmem x hx).2 h0) hxF
      · exact Or.inl ⟨φ x, ⟨hxB, h0⟩, φ.left_inv hx⟩
    · rintro (⟨y, ⟨hy, hy0 : 0 < y 0⟩, rfl⟩ | ⟨y, ⟨hy, hy0 : y 0 < 0⟩, rfl⟩) <;>
      · refine ⟨⟨φ.map_target (hBt hy), by rwa [mem_preimage, φ.right_inv (hBt hy)]⟩, fun hyF => ?_⟩
        have := (hmem _ (φ.map_target (hBt hy))).1 hyF
        rw [φ.right_inv (hBt hy)] at this
        linarith
  · rintro q ⟨⟨hq, hqB⟩, hqF⟩
    have hq0 : φ q 0 = 0 := (hmem q hq).1 hqF
    have key : ∀ (c : ℝ) (S : Set (EuclideanSpace ℝ (Fin 3))),
        (∀ᶠ s in 𝓝[>] (0 : ℝ), φ q + (c * s) • EuclideanSpace.single 0 1 ∈ S) →
        q ∈ closure (φ.symm '' (B ∩ S)) := fun c S hS => by
      have hl : Tendsto (fun s : ℝ => φ q + (c * s) • EuclideanSpace.single 0 1) (𝓝[>] 0)
          (𝓝 (φ q)) := by
        have : Continuous fun s : ℝ => φ q + (c * s) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
          fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto (f := fun s => φ.symm (φ q + (c * s) • EuclideanSpace.single 0 1))
        ?_ ((hl.eventually (Metric.isOpen_ball.mem_nhds (mem_preimage.1 hqB))).and hS |>.mono
          fun s hs => ⟨_, hs, rfl⟩)
      have := (φ.continuousAt_symm (φ.map_source hq)).tendsto.comp hl
      rwa [φ.left_inv hq] at this
    constructor
    · exact key 1 _ (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) => by simpa [hq0] using hs)
    · exact key (-1) _ (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) => by simpa [hq0] using hs)

/-- Near a point of the edge of a surface with edge the complement is preconnected, and the point
is a limit of it. -/
theorem IsSurfaceWithEdgeAt.exists_preconnected_compl (h : IsSurfaceWithEdgeAt F C p) (hpC : p ∈ C)
    {O : Set (EuclideanSpace ℝ (Fin 3))} (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ U : Set (EuclideanSpace ℝ (Fin 3)), IsOpen U ∧ p ∈ U ∧ U ⊆ O ∧ IsPreconnected (U \ F) ∧
      ∀ q ∈ U ∩ F, q ∈ closure (U \ F) := by
  obtain ⟨φ, -, hpφ, hF, hC⟩ := h
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
    (φ.symm.continuousOn.isOpen_inter_preimage φ.open_target hO) (φ p)
    ⟨φ.map_source hpφ, by rw [mem_preimage, φ.left_inv hpφ]; exact hpO⟩
  have hmem : ∀ x ∈ φ.source, (x ∈ F ↔ φ x 0 = 0 ∧ 0 ≤ φ x 1) := fun x hx => by
    refine ⟨fun hxF => chart_mem_of_mem hF hx hxF, fun hx0 => ?_⟩
    obtain ⟨z, ⟨hz, hzF⟩, hzx⟩ := hF.ge ⟨φ.map_source hx, hx0⟩
    rwa [← φ.injOn hz hx hzx]
  obtain ⟨hc0 : φ p 0 = 0, hc1 : φ p 1 = 0⟩ := chart_mem_of_mem hC hpφ hpC
  let B := Metric.ball (φ p) r
  have hBt : B ⊆ φ.target := fun y hy => (hball hy).1
  let P := B ∩ {y | 0 < y 0}
  let N := B ∩ {y | y 0 < 0}
  let D := B ∩ {y | y 1 < 0}
  have hline : ∀ (i : Fin 3) (a : ℝ), |a| < r → φ p + a • EuclideanSpace.single i 1 ∈ B :=
    fun i a ha => by simpa [B, dist_eq_norm, norm_smul] using ha
  have hcx : ∀ i : Fin 3, IsPreconnected (B ∩ {y : EuclideanSpace ℝ (Fin 3) | 0 < y i}) ∧
      IsPreconnected (B ∩ {y : EuclideanSpace ℝ (Fin 3) | y i < 0}) := fun i =>
    ⟨((convex_ball _ _).inter (convex_coord_halfSpaces i).1).isPreconnected,
      ((convex_ball _ _).inter (convex_coord_halfSpaces i).2).isPreconnected⟩
  have hconn : IsPreconnected (P ∪ D ∪ N) := by
    have h2 : r / 2 < r := half_lt_self hr
    have habs : |r / 2| < r := by rw [abs_of_pos (half_pos hr)]; exact h2
    have habs' : |-(r / 2)| < r := by rw [abs_neg]; exact habs
    have hr2 : r / 4 + r / 4 = r / 2 := by ring
    have hin : ∀ a b : ℝ, |a| ≤ r / 4 → |b| ≤ r / 4 →
        φ p + a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 ∈ B := fun a b ha hb => by
      rw [show B = Metric.ball (φ p) r from rfl, Metric.mem_ball, dist_eq_norm, add_assoc,
        add_sub_cancel_left]
      refine lt_of_le_of_lt (norm_add_le _ _) ?_
      simp only [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
      linarith
    have h4 : |r / 4| ≤ r / 4 := by rw [abs_of_pos (by linarith)]
    have h4' : |-(r / 4)| ≤ r / 4 := by rw [abs_neg]; exact h4
    refine IsPreconnected.union (φ p + (-(r / 4)) • EuclideanSpace.single 0 1 +
      (-(r / 4)) • EuclideanSpace.single 1 1) (Or.inr ⟨hin _ _ h4' h4', ?_⟩)
      ⟨hin _ _ h4' h4', ?_⟩
      (IsPreconnected.union (φ p + (r / 4) • EuclideanSpace.single 0 1 +
        (-(r / 4)) • EuclideanSpace.single 1 1) ⟨hin _ _ h4 h4', ?_⟩ ⟨hin _ _ h4 h4', ?_⟩
        (hcx 0).1 (hcx 1).2) (hcx 0).2
    all_goals simp [hc0, hc1, hr]
  have hset : (φ.source ∩ φ ⁻¹' B) \ F = φ.symm '' (P ∪ D ∪ N) := by
    ext x
    constructor
    · rintro ⟨⟨hx, hxB⟩, hxF⟩
      refine ⟨φ x, ?_, φ.left_inv hx⟩
      rcases lt_trichotomy (φ x 0) 0 with h0 | h0 | h0
      · exact Or.inr ⟨hxB, h0⟩
      · exact Or.inl (Or.inr ⟨hxB, lt_of_not_ge fun h1 => hxF ((hmem x hx).2 ⟨h0, h1⟩)⟩)
      · exact Or.inl (Or.inl ⟨hxB, h0⟩)
    · rintro ⟨y, hy, rfl⟩
      have hyB : y ∈ B := by rcases hy with (h | h) | h <;> exact h.1
      refine ⟨⟨φ.map_target (hBt hyB), by rwa [mem_preimage, φ.right_inv (hBt hyB)]⟩,
        fun hyF => ?_⟩
      have h' := (hmem _ (φ.map_target (hBt hyB))).1 hyF
      rw [φ.right_inv (hBt hyB)] at h'
      rcases hy with (⟨-, h : 0 < y 0⟩ | ⟨-, h : y 1 < 0⟩) | ⟨-, h : y 0 < 0⟩ <;> linarith
  refine ⟨φ.source ∩ φ ⁻¹' B, φ.isOpen_inter_preimage Metric.isOpen_ball,
    mem_inter hpφ (mem_preimage.2 (Metric.mem_ball_self hr)), fun x hx => φ.left_inv hx.1 ▸ (mem_preimage.1 (hball hx.2).2),
    ?_, ?_⟩
  · rw [hset]
    refine hconn.image _ (φ.symm.continuousOn.mono fun y hy => hBt ?_)
    rcases hy with (h | h) | h <;> exact h.1
  · rintro q ⟨⟨hq, hqB⟩, hqF⟩
    rw [hset]
    have hq0 : φ q 0 = 0 := ((hmem q hq).1 hqF).1
    have hl : Tendsto (fun s : ℝ => φ q + s • EuclideanSpace.single 0 1) (𝓝[>] 0) (𝓝 (φ q)) := by
      have : Continuous fun s : ℝ => φ q + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
        fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto (f := fun s => φ.symm (φ q + s • EuclideanSpace.single 0 1))
      ?_ ((hl.eventually (Metric.isOpen_ball.mem_nhds (mem_preimage.1 hqB))).and self_mem_nhdsWithin |>.mono
        fun s hs => ⟨_, Or.inl (Or.inl ⟨hs.1, ?_⟩), rfl⟩)
    · have := (φ.continuousAt_symm (φ.map_source hq)).tendsto.comp hl
      rwa [φ.left_inv hq] at this
    · simpa [hq0] using hs.2

/-- **One period next to a surface.**  If near the connected surface `F` with edge `C` a
continuous function on the complement of `F` takes no value in `T ℤ`, then near `F` its values
lie between two consecutive multiples of `T`. -/
theorem exists_nhds_forall_mem_Ioo (hF : IsPreconnected F) (hint : ∀ p ∈ F \ C, IsSurfaceAt F p)
    (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p) (hCne : C.Nonempty)
    {O : Set (EuclideanSpace ℝ (Fin 3))} (hO : IsOpen O) (hFO : F ⊆ O)
    {θ : EuclideanSpace ℝ (Fin 3) → ℝ} (hθ : ContinuousOn θ Fᶜ) {T : ℝ} (hT : 0 < T)
    (hne : ∀ x ∈ O, x ∉ F → ∀ m : ℤ, θ x ≠ m * T) :
    ∃ (k : ℤ) (W : Set (EuclideanSpace ℝ (Fin 3))), IsOpen W ∧ F ⊆ W ∧ W ⊆ O ∧
      ∀ x ∈ W, x ∉ F → θ x ∈ Ioo ((k : ℝ) * T) ((k + 1) * T) := by
  classical
  let Good : ℤ → EuclideanSpace ℝ (Fin 3) → Prop := fun k p =>
    ∃ W, IsOpen W ∧ p ∈ W ∧ W ⊆ O ∧ ∀ x ∈ W, x ∉ F → θ x ∈ Ioo ((k : ℝ) * T) ((k + 1) * T)
  have hside : ∀ S, IsPreconnected S → S ⊆ O \ F →
      ∃ k : ℤ, ∀ x ∈ S, θ x ∈ Ioo ((k : ℝ) * T) ((k + 1) * T) := fun S hS hSO =>
    exists_forall_mem_Ioo_period hS (hθ.mono fun x hx => (hSO hx).2) hT
      fun x hx => hne x (hSO hx).1 (hSO hx).2
  have hsame : ∀ {k l : ℤ} {x : EuclideanSpace ℝ (Fin 3)}, θ x ∈ Ioo ((k : ℝ) * T) ((k + 1) * T) →
      θ x ∈ Ioo ((l : ℝ) * T) ((l + 1) * T) → k = l := by
    intro k l x hk hl
    have h1 : k < l + 1 := by
      exact_mod_cast lt_of_mul_lt_mul_right (hk.1.trans hl.2) hT.le
    have h2 : l < k + 1 := by
      exact_mod_cast lt_of_mul_lt_mul_right (hl.1.trans hk.2) hT.le
    omega
  have hlim : ∀ q ∈ F, q ∈ closure Fᶜ := fun q hq => by
    by_cases hqC : q ∈ C
    · obtain ⟨U, -, hqU, -, -, hUq⟩ := (hedge q hqC).exists_preconnected_compl hqC hO (hFO hq)
      exact closure_mono (fun x hx => hx.2) (hUq q ⟨hqU, hq⟩)
    · obtain ⟨U, P, N, -, hqU, -, -, -, hPN, hUq⟩ :=
        (hint q ⟨hq, hqC⟩).exists_two_sides hO (hFO hq)
      exact closure_mono (fun x hx => (hPN.ge (Or.inl hx)).2) (hUq q ⟨hqU, hq⟩).1
  have huniq : ∀ q ∈ F, ∀ k l, Good k q → Good l q → k = l := by
    rintro q hq k l ⟨W, hW, hqW, -, hk⟩ ⟨W', hW', hqW', -, hl⟩
    obtain ⟨x, hx, hxF⟩ := mem_closure_iff.1 (hlim q hq) _ (hW.inter hW') ⟨hqW, hqW'⟩
    exact hsame (hk x hx.1 hxF) (hl x hx.2 hxF)
  -- every point is good
  have hedgeGood : ∀ p ∈ F, p ∈ C → ∃ k, Good k p := fun p hp hpC => by
    obtain ⟨U, hU, hpU, hUO, hpre, -⟩ := (hedge p hpC).exists_preconnected_compl hpC hO (hFO hp)
    obtain ⟨k, hk⟩ := hside _ hpre fun x hx => ⟨hUO hx.1, hx.2⟩
    exact ⟨k, U, hU, hpU, hUO, fun x hx hxF => hk x ⟨hx, hxF⟩⟩
  have : PreconnectedSpace F := isPreconnected_iff_preconnectedSpace.1 hF
  have hclopen : IsClopen {p : F | ∃ k, Good k p} := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun p hp => ?_), isOpen_iff_mem_nhds.2 ?_⟩
    · have hpC : (p : EuclideanSpace ℝ (Fin 3)) ∉ C := fun h => hp (hedgeGood _ p.2 h)
      obtain ⟨U, P, N, hU, hpU, hUO, hP, hN, hPN, hUq⟩ :=
        (hint p ⟨p.2, hpC⟩).exists_two_sides hO (hFO p.2)
      obtain ⟨kP, hkP⟩ := hside P hP fun x hx =>
        ⟨hUO (hPN.ge (Or.inl hx)).1, (hPN.ge (Or.inl hx)).2⟩
      obtain ⟨kN, hkN⟩ := hside N hN fun x hx =>
        ⟨hUO (hPN.ge (Or.inr hx)).1, (hPN.ge (Or.inr hx)).2⟩
      refine mem_of_superset ((hU.preimage continuous_subtype_val).mem_nhds hpU) fun q hqU => ?_
      rintro ⟨k, W, hW, hqW, hWO, hk⟩
      obtain ⟨x, hxW, hxP⟩ := mem_closure_iff.1 (hUq q ⟨hqU, q.2⟩).1 W hW hqW
      obtain ⟨y, hyW, hyN⟩ := mem_closure_iff.1 (hUq q ⟨hqU, q.2⟩).2 W hW hqW
      have e1 : kP = k := hsame (hkP x hxP) (hk x hxW (hPN.ge (Or.inl hxP)).2)
      have e2 : kN = k := hsame (hkN y hyN) (hk y hyW (hPN.ge (Or.inr hyN)).2)
      refine hp ⟨k, U, hU, hpU, hUO, fun z hz hzF => ?_⟩
      rcases hPN.le ⟨hz, hzF⟩ with hzP | hzN
      · exact e1 ▸ hkP z hzP
      · exact e2 ▸ hkN z hzN
    · rintro p ⟨k, W, hW, hpW, hWO, hk⟩
      exact mem_of_superset ((hW.preimage continuous_subtype_val).mem_nhds hpW)
        fun q hq => ⟨k, W, hW, hq, hWO, hk⟩
  obtain ⟨c, hc⟩ := hCne
  have hcF : c ∈ F := (hedge c hc).mem hc
  have hall := hclopen.eq_univ ⟨⟨c, hcF⟩, hedgeGood c hcF hc⟩
  choose k hk using fun p : F => eq_univ_iff_forall.1 hall p
  have hconst : IsLocallyConstant k := (IsLocallyConstant.iff_eventually_eq _).2 fun p => by
    obtain ⟨W, hW, hpW, hWO, hWk⟩ := hk p
    filter_upwards [(hW.preimage continuous_subtype_val).mem_nhds hpW] with q hq
    exact huniq q q.2 _ _ (hk q) ⟨W, hW, hq, hWO, hWk⟩
  choose W hW hpW hWO hWk using hk
  refine ⟨k ⟨c, hcF⟩, ⋃ p, W p, isOpen_iUnion hW, fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, hpW _⟩,
    iUnion_subset hWO, fun x hx hxF => ?_⟩
  obtain ⟨p, hp⟩ := mem_iUnion.1 hx
  rw [hconst.apply_eq_of_preconnectedSpace ⟨c, hcF⟩ p]
  exact hWk p x hp hxF

end Knot
