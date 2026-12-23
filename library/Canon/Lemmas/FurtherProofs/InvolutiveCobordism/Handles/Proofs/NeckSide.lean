/-
A side of a three-manifold completed by half of a neck.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.FlatSide
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Handles.MirrorBalls
import Canon.Lemmas.FurtherProofs.RibbonDiagrams.NeckCoordinates

/-!
# The side of a manifold with a neck

Let the two balls of a neck lie next to each other in a chart in which a side of the manifold is a
half-space. Half of the neck completes the side to one of the manifold with the neck: its frontier
comes from that of the side, and meets the middle sphere of the neck in an equator.

## Main definitions

* `FurtherProofs.InvolutiveCobordism.neckSide`: the side.

## Main results

* `FurtherProofs.InvolutiveCobordism.neck_mem_neckSide_iff`: the side on the neck.
* `FurtherProofs.InvolutiveCobordism.mem_frontier_neckSide_iff`,
  `FurtherProofs.InvolutiveCobordism.neck_mem_frontier_neckSide_iff`: its frontier.
-/

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

namespace FurtherProofs.InvolutiveCobordism

open RibbonDiagrams

/-- A map that carries the neighbourhoods of a point to those of its image carries the frontier of
a set to that of its image. -/
theorem mem_frontier_iff_of_map_nhds_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {x : X} (hf : map f (𝓝 x) = 𝓝 (f x)) {A : Set X} {B : Set Y}
    (h : ∀ᶠ z in 𝓝 x, z ∈ A ↔ f z ∈ B) : x ∈ frontier A ↔ f x ∈ frontier B := by
  simp only [frontier_eq_closure_inter_closure, mem_inter_iff, mem_closure_iff_frequently, ← hf,
    frequently_map]
  exact and_congr (frequently_congr h) (frequently_congr (h.mono fun z hz => not_congr hz))

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))} {d ρ : ℝ} {i : N → M}
  {G : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → N} {U : Set M}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The two balls of a neck next to each other lie in the chart. -/
theorem mirrorBalls_mem (hd : 0 < d) (hρ : ρ ∈ Ioo 0 (d / 2)) (ht : closedBall 0 (4 * d) ⊆ e.target)
    (c : Bool) {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ ≤ 1) :
    mirrorBalls e d ρ c y ∈ e.source ∧ e (mirrorBalls e d ρ c y) =
      !₂[ρ * y 0, bif c then d + ρ * y 1 else -(d + ρ * y 1), ρ * y 2] := by
  have h : !₂[ρ * y 0, bif c then d + ρ * y 1 else -(d + ρ * y 1), ρ * y 2] ∈ e.target := by
    refine ht (mem_closedBall_zero_iff.2 (abs_le_of_sq_le_sq' ?_ (by positivity)).2)
    have h1 : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 ≤ 1 := by
      have := EuclideanSpace.real_norm_sq_eq y
      rw [Fin.sum_univ_three] at this
      rw [← this]
      exact pow_le_one₀ (norm_nonneg y) hy
    have h2 : y 1 ≤ 1 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 2)]
    have h3 : ‖!₂[ρ * y 0, bif c then d + ρ * y 1 else -(d + ρ * y 1), ρ * y 2]‖ ^ 2 =
        ρ ^ 2 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) + 2 * (d * ρ) * y 1 + d ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      cases c <;> simp <;> ring
    rw [h3]
    have := hρ.1
    have := hρ.2
    have h4 : ρ ^ 2 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) ≤ ρ ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg ρ) h1
    have h5 : 2 * (d * ρ) * y 1 ≤ 2 * (d * ρ) := mul_le_of_le_one_right (by positivity) h2
    nlinarith
  exact ⟨e.map_target h, e.right_inv h⟩

/-- The points of the neck off its middle sphere, in the chart of the two balls. -/
theorem chart_neck (h : IsNeck i G (mirrorBalls e d ρ)) (hd : 0 < d) (hρ : ρ ∈ Ioo 0 (d / 2))
    (ht : closedBall 0 (4 * d) ⊆ e.target) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (h0 : s ≠ 0)
    (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : i (G (s, v)) ∈ e.source ∧ e (i (G (s, v))) =
      !₂[ρ * |s| * v.1 0, (if 0 < s then d else -d) + ρ * s * v.1 1, ρ * |s| * v.1 2] := by
  have hn {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ‖t • (v : EuclideanSpace ℝ (Fin 3))‖ ≤ 1 := by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg ht.1.le]
    exact ht.2.le
  rcases h0.lt_or_gt with h0 | h0
  · have hs' : -s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [hs.1]⟩
    have h1 := (h.apply_neck _ hs' v).2
    rw [neg_neg] at h1
    obtain ⟨h2, h3⟩ := mirrorBalls_mem hd hρ ht false (hn hs')
    rw [h1]
    refine ⟨h2, h3.trans ?_⟩
    ext l
    fin_cases l <;> simp [abs_of_neg h0, h0.not_gt] <;> ring
  · have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨h0, hs.2⟩
    obtain ⟨h2, h3⟩ := mirrorBalls_mem hd hρ ht true (hn hs')
    rw [(h.apply_neck _ hs' v).1]
    refine ⟨h2, h3.trans ?_⟩
    ext l
    fin_cases l <;> simp [abs_of_pos h0, h0] <;> ring

/-- The side of a manifold completed by a neck: what comes from a side of the manifold without the
centres of the balls, and half of the middle sphere of the neck. -/
def neckSide (i : N → M) (G : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → N) (U : Set M) :
    Set N :=
  {x | (x ∉ G '' ({0} ×ˢ univ) ∧ i x ∈ U) ∨
    ∃ v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, x = G (0, v) ∧ v.1 0 < 0}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- Off the middle sphere the side of the manifold with a neck comes from the given side. -/
theorem mem_neckSide_iff {x : N} (hx : x ∉ G '' ({0} ×ˢ univ)) :
    x ∈ neckSide i G U ↔ i x ∈ U :=
  ⟨fun h => h.elim And.right fun ⟨v, hv, _⟩ => absurd ⟨(0, v), ⟨rfl, mem_univ v⟩, hv.symm⟩ hx,
    fun h => .inl ⟨hx, h⟩⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- A side which is a half-space in a chart is one in two balls next to each other. -/
theorem mirrorBalls_mem_iff (hd : 0 < d) (hρ : ρ ∈ Ioo 0 (d / 2))
    (ht : closedBall 0 (4 * d) ⊆ e.target) (heU : ∀ x ∈ e.source, x ∈ U ↔ e x 0 < 0) (c : Bool)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ ball 0 1) : mirrorBalls e d ρ c y ∈ U ↔ y 0 < 0 := by
  obtain ⟨h1, h2⟩ := mirrorBalls_mem hd hρ ht c (mem_ball_zero_iff.1 hy).le
  rw [heU _ h1, h2]
  exact ⟨fun h => neg_of_mul_neg_right h hρ.1.le, mul_neg_of_pos_of_neg hρ.1⟩

/-- On the neck between two balls in which a side is a half-space, the side of the manifold with the
neck is half of each sphere. -/
theorem neck_mem_neckSide_iff {b : Bool → EuclideanSpace ℝ (Fin 3) → M} (h : IsNeck i G b)
    (hb : ∀ c, ∀ y ∈ ball 0 1, b c y ∈ U ↔ y 0 < 0) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : G (s, v) ∈ neckSide i G U ↔ v.1 0 < 0 := by
  have key : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ c, b c (t • (v : EuclideanSpace ℝ (Fin 3))) ∈ U ↔ v.1 0 < 0 :=
    fun t ht c => (hb c _ (by
      rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg ht.1.le]
      exact ht.2)).trans ⟨fun h => neg_of_mul_neg_right h ht.1.le, mul_neg_of_pos_of_neg ht.1⟩
  rcases eq_or_ne s 0 with rfl | h0
  · refine ⟨fun hm => hm.elim (fun h' => absurd ⟨(0, v), ⟨rfl, mem_univ v⟩, rfl⟩ h'.1) ?_,
      fun hv => .inr ⟨v, rfl, hv⟩⟩
    rintro ⟨w, hw, hw0⟩
    have hvw : v = w := congrArg Prod.snd (h.injOn_neck ⟨hs, mem_univ v⟩ ⟨hs, mem_univ w⟩ hw)
    rwa [hvw]
  · rw [mem_neckSide_iff (h.notMem_middle hs h0 v)]
    rcases h0.lt_or_gt with h0 | h0
    · have hs' : -s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [hs.1]⟩
      rw [← key _ hs' false, ← (h.apply_neck _ hs' v).2, neg_neg]
    · rw [(h.apply_neck _ ⟨h0, hs.2⟩ v).1, key _ ⟨h0, hs.2⟩]

/-- Off the middle sphere the frontier of the side of the manifold with a neck comes from that of
the given side. -/
theorem mem_frontier_neckSide_iff [T2Space N] {b : Bool → EuclideanSpace ℝ (Fin 3) → M}
    (h : IsNeck i G b) {x : N} (hx : x ∉ G '' ({0} ×ˢ univ)) :
    x ∈ frontier (neckSide i G U) ↔ i x ∈ frontier U := by
  refine mem_frontier_iff_of_map_nhds_eq
    (h.isLocalDiffeomorphOn.isLocalHomeomorphOn.map_nhds_eq hx) ?_
  filter_upwards [h.isClosed_middle.isOpen_compl.mem_nhds hx] with y hy using mem_neckSide_iff hy

/-- The frontier of the side of the manifold with a neck meets each sphere of the neck in its
equator. -/
theorem neck_mem_frontier_neckSide_iff [IsManifold (𝓡 3) ∞ N]
    {b : Bool → EuclideanSpace ℝ (Fin 3) → M} (h : IsNeck i G b)
    (hb : ∀ c, ∀ y ∈ ball 0 1, b c y ∈ U ↔ y 0 < 0) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    G (s, v) ∈ frontier (neckSide i G U) ↔ v.1 0 = 0 := by
  let f : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ := fun q => q.2.1 0
  have hf : Continuous f := by fun_prop
  have hev : ∀ᶠ q in 𝓝 (s, v), q ∈ {q | f q < 0} ↔ G q ∈ neckSide i G U := by
    filter_upwards [prod_mem_nhds (isOpen_Ioo.mem_nhds hs) univ_mem] with q hq
    exact (neck_mem_neckSide_iff h hb hq.1 q.2).symm
  rw [← mem_frontier_iff_of_map_nhds_eq (h.isLocalDiffeomorphAt hs v).map_nhds_eq' hev]
  refine ⟨fun hv => frontier_lt_subset_eq hf continuous_const hv, fun hv => ?_⟩
  rw [(isOpen_lt hf continuous_const).frontier_eq]
  refine ⟨?_, fun hlt => (show f (s, v) < 0 from hlt).ne hv⟩
  -- a great circle through the point
  set w : ℝ → EuclideanSpace ℝ (Fin 3) := fun t =>
    Real.cos t • (v : EuclideanSpace ℝ (Fin 3)) - Real.sin t • EuclideanSpace.single 0 1
  have hw : ∀ t, w t ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun t => by
    have h1 : ‖v.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 v.2, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, show v.1 0 = 0 from hv] at h1
    rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [w, show v.1 0 = 0 from hv]
    linear_combination Real.cos t ^ 2 * h1 + Real.cos_sq_add_sin_sq t
  have hc : Continuous w := by fun_prop
  have ht : Tendsto (fun t => (s, (⟨w t, hw t⟩ : sphere _ _))) (𝓝[>] (0 : ℝ)) (𝓝 (s, v)) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((continuous_const.prodMk (hc.subtype_mk hw)).tendsto' 0 _
      (Prod.ext rfl (Subtype.ext (by simp [w]))))
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
  show w t 0 < 0
  simpa [w, show v.1 0 = 0 from hv] using Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2

end FurtherProofs.InvolutiveCobordism
