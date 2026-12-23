/-
Propagators extend continuously to the parameters of a tree.
-/
import Canon.Lemmas.Jacobi.PointClusters.PairPull
import Canon.Lemmas.Jacobi.PointClusters.Tree

/-!
# Propagators on the parameters of a tree

Points near a configuration `z` are read in the chart at their place, those near infinity in the
parametrisation of the end.  On the closure of the admissible parameters of a tree whose trees
are the clusters of `z`, the pull-back of a propagator by every pair of points extends
continuously: two points of a cluster factor through one of the polar maps.

## Main definitions

* `Jacobi.PointClusters.placeMap`: the coordinates about a point.
* `Jacobi.PointClusters.IsRadius`: balls in these coordinates that keep the clusters apart.
* `Jacobi.PointClusters.closedParameters`: the closure of the admissible parameters near `z`.
* `Jacobi.PointClusters.PairCase`: the ways a pair of points meets the boundary.

## Main results

* `Jacobi.PointClusters.exists_pairCase`: every pair meets the boundary through a polar map.
* `Jacobi.PointClusters.exists_extension`: the continuous extension.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Jacobi.PointClusters

namespace Tree

variable {m : ℕ} (S : Tree m)

theorem between_self (p : Fin m → E3) (k : Fin m) : S.between p k k = 1 :=
  Finset.prod_eq_one fun l hl => by
    obtain ⟨-, -, h1, h2⟩ := Finset.mem_filter.1 hl
    exact absurd h2 (not_le.2 h1)

theorem between_pos {p : Fin m → E3} (hp : S.Pos p) (k v : Fin m) : 0 < S.between p k v :=
  Finset.prod_pos fun l hl => hp l (Finset.mem_filter.1 hl).2.1

end Tree

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

open Classical in
/-- The coordinates about the point `x`: the parametrisation `e` at its centre, else a chart. -/
def placeMap (e : E3 → M) (x : M) : E3 → M :=
  if x = e 0 then e else (extChartAt (𝓡 3) x).symm

open Classical in
/-- The coordinates of the point `x` itself. -/
def placeCentre (e : E3 → M) (x : M) : E3 :=
  if x = e 0 then 0 else extChartAt (𝓡 3) x x

/-- The place of a point of the configuration `z`, infinity standing for the origin. -/
def place {m : ℕ} (e : E3 → M) (z : Fin m → M) : Option (Fin m) → M :=
  fun a => a.elim (e 0) z

/-- The closed balls of radius `ε` in the coordinates about the places are inside the
coordinates, inside radius `r` at infinity, and have disjoint images at different places. -/
structure IsRadius {m : ℕ} (e : E3 → M) (r : ℝ) (z : Fin m → M) (ε : ℝ) : Prop where
  pos : 0 < ε
  lt_radius : ε < r
  mem_target : ∀ a, place e z a ≠ e 0 → ∀ u ∈ Metric.closedBall (placeCentre e (place e z a)) ε,
    u ∈ (extChartAt (𝓡 3) (place e z a)).target
  ne_of_place_ne : ∀ a b, place e z a ≠ place e z b →
    ∀ u ∈ Metric.closedBall (placeCentre e (place e z a)) ε,
    ∀ w ∈ Metric.closedBall (placeCentre e (place e z b)) ε,
      placeMap e (place e z a) u ≠ placeMap e (place e z b) w

variable {m : ℕ} {e : E3 → M} {r ε : ℝ} {z : Fin m → M}

theorem placeMap_infinity : placeMap e (e 0) = e := if_pos rfl

theorem placeCentre_infinity : placeCentre e (e 0) = 0 := if_pos rfl

theorem placeMap_finite {x : M} (h : x ≠ e 0) : placeMap e x = (extChartAt (𝓡 3) x).symm :=
  if_neg h

/-- The closure of the admissible parameters of the points in the balls. -/
def closedParameters (S : Tree m) (e : E3 → M) (z : Fin m → M) (ε : ℝ) : Set (Fin m → E3) :=
  closure {p | S.Admissible p ∧
    ∀ a, S.point p a ∈ Metric.closedBall (placeCentre e (place e z a)) ε}

/-- A point of the configuration with parameters `p`. -/
def placedPoint (S : Tree m) (e : E3 → M) (z : Fin m → M) (a : Option (Fin m))
    (p : Fin m → E3) : M :=
  placeMap e (place e z a) (S.point p a)

section

variable {S : Tree m} (hS : S.Valid) {p : Fin m → E3}
include hS

theorem point_mem_ball (hp : p ∈ closedParameters S e z ε) (a : Option (Fin m)) :
    S.point p a ∈ Metric.closedBall (placeCentre e (place e z a)) ε := by
  refine closure_minimal (t := {p | S.point p a ∈ Metric.closedBall (placeCentre e (place e z a)) ε})
    (fun q hq => hq.2 a) (Metric.isClosed_closedBall.preimage (S.contDiff_point hS a).continuous) hp

omit hS in
theorem ratio_nonneg (hp : p ∈ closedParameters S e z ε) {l : Fin m} (hl : S.parent l ≠ none) :
    0 ≤ p l (S.face l) :=
  closure_minimal (t := {p : Fin m → E3 | 0 ≤ p l (S.face l)}) (fun _ hq => (hq.1.1 l hl).le)
    (isClosed_Ici.preimage (Tree.contDiff_coord l _).continuous) hp

omit hS in
theorem scale_nonneg (hp : p ∈ closedParameters S e z ε) (v : Fin m) : 0 ≤ S.scale p v :=
  Finset.prod_nonneg fun _ hl => ratio_nonneg hp (Finset.mem_filter.1 hl).2.1

omit hS in
theorem between_nonneg (hp : p ∈ closedParameters S e z ε) (k v : Fin m) : 0 ≤ S.between p k v :=
  Finset.prod_nonneg fun _ hl => ratio_nonneg hp (Finset.mem_filter.1 hl).2.1

/-- Two points of one tree differ by a scale times a smooth function without zeros. -/
theorem exists_factor_closed {a b : Option (Fin m)} (hroot : S.root a = S.root b) (hab : a ≠ b) :
    ∃ (k : Fin m) (g : (Fin m → E3) → E3), ContDiff ℝ ∞ g ∧
      (∀ q, S.point q b - S.point q a = S.scale q k • g q) ∧
      ∀ q ∈ closedParameters S e z ε, g q ≠ 0 := by
  obtain ⟨k, g, -, -, hg, hid, hbd⟩ := S.exists_factor hS a b hroot hab
  refine ⟨k, g, hg, hid, fun q hq => norm_pos_iff.1 (lt_of_lt_of_le
    (pow_pos (by norm_num : (0 : ℝ) < 1 / 3) (max (S.lvl a) (S.lvl b))) ?_)⟩
  exact closure_minimal (t := {q | (1 / 3 : ℝ) ^ max (S.lvl a) (S.lvl b) ≤ ‖g q‖})
    (fun _ hq => hbd _ hq.1) (isClosed_le continuous_const hg.continuous.norm) hq

end

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}
  {S : Tree m}

section Places

variable (he : IsEndParametrisation o e) (hr : r ≤ 1) (hε : IsRadius e r z ε)
include hr hε

omit [IsManifold (𝓡 3) ∞ M] in
/-- The balls at infinity lie in the domain of the parametrisation. -/
theorem norm_lt_of_mem_ball {a : Option (Fin m)} (ha : place e z a = e 0) {u : E3}
    (hu : u ∈ Metric.closedBall (placeCentre e (place e z a)) ε) :
    ‖u‖ < r ∧ u ∈ Metric.ball (0 : E3) 1 := by
  rw [ha, placeCentre_infinity, mem_closedBall_zero_iff] at hu
  have := hε.lt_radius
  exact ⟨hu.trans_lt this, mem_ball_zero_iff.2 (hu.trans_lt (this.trans_le hr))⟩

include he

/-- The coordinates are smooth near the balls. -/
theorem eventually_contMDiffAt_placeMap {a : Option (Fin m)} {u : E3}
    (hu : u ∈ Metric.closedBall (placeCentre e (place e z a)) ε) :
    ∀ᶠ w in 𝓝 u, ContMDiffAt 𝓘(ℝ, E3) (𝓡 3) ∞ (placeMap e (place e z a)) w := by
  by_cases ha : place e z a = e 0
  · have h := norm_lt_of_mem_ball hr hε ha hu
    rw [ha, placeMap_infinity]
    filter_upwards [Metric.isOpen_ball.mem_nhds h.2] with w hw
    exact (he.1 ⟨w, hw⟩).contMDiffAt
  · rw [placeMap_finite ha]
    filter_upwards [(isOpen_extChartAt_target _).mem_nhds (hε.mem_target a ha u hu)] with w hw
    exact (contMDiffOn_extChartAt_symm _).contMDiffAt ((isOpen_extChartAt_target _).mem_nhds hw)

/-- The coordinates are smooth on the balls. -/
theorem contMDiffAt_placeMap {a : Option (Fin m)} {u : E3}
    (hu : u ∈ Metric.closedBall (placeCentre e (place e z a)) ε) :
    ContMDiffAt 𝓘(ℝ, E3) (𝓡 3) ∞ (placeMap e (place e z a)) u :=
  (eventually_contMDiffAt_placeMap he hr hε hu).self_of_nhds

/-- The coordinates are injective on the balls. -/
theorem placeMap_injective {a : Option (Fin m)} {u w : E3}
    (hu : u ∈ Metric.closedBall (placeCentre e (place e z a)) ε)
    (hw : w ∈ Metric.closedBall (placeCentre e (place e z a)) ε)
    (h : placeMap e (place e z a) u = placeMap e (place e z a) w) : u = w := by
  by_cases ha : place e z a = e 0
  · rw [ha, placeMap_infinity] at h
    exact he.2.1 (norm_lt_of_mem_ball hr hε ha hu).2 (norm_lt_of_mem_ball hr hε ha hw).2 h
  · rw [placeMap_finite ha] at h
    exact (extChartAt (𝓡 3) (place e z a)).symm.injOn (hε.mem_target a ha u hu)
      (hε.mem_target a ha w hw) h

variable (hS : S.Valid) (hiff : ∀ a b, S.root a = S.root b ↔ place e z a = place e z b)
include hS hiff

/-- At positive parameters the points and infinity are distinct. -/
theorem placedPoint_ne {p : Fin m → E3} (hp : p ∈ closedParameters S e z ε) (hpos : S.Pos p)
    {a b : Option (Fin m)} (hab : a ≠ b) :
    placedPoint S e z a p ≠ placedPoint S e z b p := by
  have hua := point_mem_ball hS hp a
  have hub := point_mem_ball hS hp b
  by_cases h : place e z a = place e z b
  · intro heq
    obtain ⟨k, g, -, hid, hne⟩ := exists_factor_closed (e := e) (z := z) (ε := ε) hS ((hiff a b).2 h) hab
    unfold placedPoint at heq
    rw [← h] at hub heq
    have := hid p
    rw [← placeMap_injective he hr hε hua hub heq, sub_self] at this
    exact smul_ne_zero (S.scale_pos hpos k).ne' (hne p hp) this.symm
  · exact hε.ne_of_place_ne a b h _ hua _ hub

omit hiff in
/-- A point of the configuration is a smooth function of the parameters near closed parameters. -/
theorem eventually_contMDiffAt_placedPoint {p : Fin m → E3}
    (hp : p ∈ closedParameters S e z ε) (a : Option (Fin m)) :
    ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ, Fin m → E3) (𝓡 3) ∞ (placedPoint S e z a) q := by
  refine ((S.contDiff_point hS a).continuous.continuousAt.eventually
    (eventually_contMDiffAt_placeMap he hr hε (point_mem_ball hS hp a))).mono fun q hq => ?_
  exact hq.comp q (S.contDiff_point hS a).contMDiff.contMDiffAt

omit he hr hε hS hiff [IsManifold (𝓡 3) ∞ M] in
theorem placedPoint_none (p : Fin m → E3) : placedPoint S e z none p = e 0 := by
  unfold placedPoint
  rw [S.point_none, show place e z none = e 0 from rfl, placeMap_infinity]

end Places

omit [IsManifold (𝓡 3) ∞ M] in
/-- A pair of composites with maps of space is differentiable. -/
theorem mdifferentiableAt_pair {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {g₁ g₂ : E3 → M} (f₁ f₂ : P → E3) {q : P} (hf₁ : DifferentiableAt ℝ f₁ q)
    (hf₂ : DifferentiableAt ℝ f₂ q) (hg₁ : MDifferentiableAt 𝓘(ℝ, E3) (𝓡 3) g₁ (f₁ q))
    (hg₂ : MDifferentiableAt 𝓘(ℝ, E3) (𝓡 3) g₂ (f₂ q)) :
    MDifferentiableAt 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) (fun w => (g₁ (f₁ w), g₂ (f₂ w))) q :=
  MDifferentiableAt.prodMk (hg₁.comp q hf₁.mdifferentiableAt) (hg₂.comp q hf₂.mdifferentiableAt)

/-- The pull-back by the points of `a` and `b` extends continuously near `p₀`. -/
def ExtendsAt (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    (S : Tree m) (e : E3 → M) (z : Fin m → M) (ε : ℝ) (a b : Option (Fin m))
    (p₀ : Fin m → E3) : Prop :=
  ∃ N ∈ 𝓝 p₀, ∃ h : (Fin m → E3) → (Fin m → E3) [⋀^Fin 2]→L[ℝ] ℝ,
    ContinuousOn h (N ∩ closedParameters S e z ε) ∧
      EqOn (pairPull η (placedPoint S e z a) (placedPoint S e z b)) h
        (N ∩ closedParameters S e z ε ∩ {p | S.Pos p})

/-- A lift of the points of `a` and `b` to the parameters of a polar map near `p₀`. -/
def PlacedLift {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ} (S : Tree m)
    (e : E3 → M) (z : Fin m → M) (ε : ℝ) (Q : P → M × M) (dom : Set P)
    (depth : Fin k → P →L[ℝ] ℝ) (a b : Option (Fin m)) (p₀ : Fin m → E3) : Prop :=
  LiftsTo Q dom depth (placedPoint S e z a) (placedPoint S e z b) (closedParameters S e z ε)
    {p | S.Pos p} p₀

/-- How the points of `a` and `b` meet the boundary of the pairs near `p₀`: not at all, through
one of the four polar maps, or as such a pair in the other order. -/
inductive PairCase (S : Tree m) (e : E3 → M) (r : ℝ) (z : Fin m → M) (ε : ℝ)
    (p₀ : Fin m → E3) : Option (Fin m) → Option (Fin m) → Prop
  | apart {a b : Option (Fin m)}
      (h : ∀ p ∈ closedParameters S e z ε, placedPoint S e z a p ≠ placedPoint S e z b p ∧
        placedPoint S e z a p ≠ e 0 ∧ placedPoint S e z b p ≠ e 0) :
      PairCase S e r z ε p₀ a b
  | diagonal {a b : Option (Fin m)} (x₀ : M)
      (h : PlacedLift S e z ε
        (fun q => ((extChartAt (𝓡 3) x₀).symm (polarMap q).1,
          (extChartAt (𝓡 3) x₀).symm (polarMap q).2))
        (polarDomain x₀ ∩ {q | (extChartAt (𝓡 3) x₀).symm (polarMap q).1 ≠ e 0 ∧
          (extChartAt (𝓡 3) x₀).symm (polarMap q).2 ≠ e 0})
        (fun _ : Fin 1 => (ContinuousLinearMap.fst ℝ ℝ E3).comp
          (ContinuousLinearMap.snd ℝ E3 (ℝ × E3))) a b p₀) :
      PairCase S e r z ε p₀ a b
  | firstInfinity {a b : Option (Fin m)} (x₀ : M)
      (h : PlacedLift S e z ε
        (fun q : ℝ × E3 × E3 => (e (q.1 • q.2.1), (extChartAt (𝓡 3) x₀).symm q.2.2))
        {q | 0 ≤ q.1 ∧ q.2.1 ≠ 0 ∧ ‖q.1 • q.2.1‖ < r ∧ q.2.2 ∈ (extChartAt (𝓡 3) x₀).target ∧
          (extChartAt (𝓡 3) x₀).symm q.2.2 ≠ e 0 ∧
          (extChartAt (𝓡 3) x₀).symm q.2.2 ≠ e (q.1 • q.2.1)}
        (firstDepth _) a b p₀) :
      PairCase S e r z ε p₀ a b
  | infinity {a b : Option (Fin m)}
      (h : PlacedLift S e z ε
        (fun q : ℝ × ℝ × E3 × E3 => (e (q.1 • q.2.2.1), e (q.1 • (q.2.2.1 + q.2.1 • q.2.2.2))))
        {q | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ q.2.2.1 ≠ 0 ∧ q.2.2.2 ≠ 0 ∧ q.2.2.1 + q.2.1 • q.2.2.2 ≠ 0 ∧
          ‖q.1 • q.2.2.1‖ < r ∧ ‖q.1 • (q.2.2.1 + q.2.1 • q.2.2.2)‖ < r}
        (twoDepths _) a b p₀) :
      PairCase S e r z ε p₀ a b
  | fasterInfinity {a b : Option (Fin m)}
      (h : PlacedLift S e z ε
        (fun q : ℝ × ℝ × E3 × E3 => (e ((q.1 * q.2.1) • q.2.2.1), e (q.1 • q.2.2.2)))
        {q | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ q.2.2.1 ≠ 0 ∧ q.2.2.2 ≠ 0 ∧ q.2.1 • q.2.2.1 ≠ q.2.2.2 ∧
          ‖(q.1 * q.2.1) • q.2.2.1‖ < r ∧ ‖q.1 • q.2.2.2‖ < r}
        (twoDepths _) a b p₀) :
      PairCase S e r z ε p₀ a b
  | swap {a b : Option (Fin m)} (hab : a ≠ b) (ha : a ≠ none) (hb : b ≠ none)
      (h : PairCase S e r z ε p₀ a b) : PairCase S e r z ε p₀ b a

section Cases

variable (he : IsEndParametrisation o e) (hr : r ≤ 1) (hε : IsRadius e r z ε) (hS : S.Valid)
  (hiff : ∀ a b, S.root a = S.root b ↔ place e z a = place e z b)
include he hr hε hS hiff

omit he hr hiff [IsManifold (𝓡 3) ∞ M] in
/-- Points at different finite places. -/
theorem pairCase_apart {a b : Option (Fin m)} {p₀ : Fin m → E3}
    (ha : place e z a ≠ e 0) (hb : place e z b ≠ e 0) (hab : place e z a ≠ place e z b) :
    PairCase S e r z ε p₀ a b := by
  refine .apart fun p hp => ?_
  have hne : ∀ {c : Option (Fin m)}, place e z c ≠ e 0 → placedPoint S e z c p ≠ e 0 :=
    fun {c} hc => by
      rw [← placedPoint_none (S := S) (z := z) (e := e) p]
      exact hε.ne_of_place_ne c none hc _ (point_mem_ball hS hp c) _ (point_mem_ball hS hp none)
  exact ⟨hε.ne_of_place_ne a b hab _ (point_mem_ball hS hp a) _ (point_mem_ball hS hp b),
    hne ha, hne hb⟩

omit he hr in
/-- Points at one finite place. -/
theorem pairCase_diagonal {a b : Option (Fin m)} {p₀ : Fin m → E3}
    (hne : a ≠ b) (ha : place e z a ≠ e 0)
    (hab : place e z a = place e z b) : PairCase S e r z ε p₀ a b := by
  obtain ⟨k, g, hg, hid, hg0⟩ := exists_factor_closed (e := e) (z := z) (ε := ε) hS ((hiff a b).2 hab) hne
  set x₀ := place e z a with hx₀
  have hmap : placeMap e x₀ = (extChartAt (𝓡 3) x₀).symm := placeMap_finite ha
  have hsum : ∀ p, S.point p a + S.scale p k • g p = S.point p b := fun p => by
    rw [← hid p]
    abel
  have hb' : ∀ p ∈ closedParameters S e z ε, S.point p b ∈ (extChartAt (𝓡 3) x₀).target :=
    fun p hp => by
      have := hε.mem_target b (by rwa [← hab]) _ (point_mem_ball hS hp b)
      rwa [← hab] at this
  refine .diagonal x₀ ⟨fun p => (S.point p a, S.scale p k, g p),
    (S.contDiff_point hS a).prodMk ((S.contDiff_scale k).prodMk hg), ?_, ?_,
    Eventually.of_forall fun p => ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with p hp
    have hne0 : ∀ c : Option (Fin m), place e z c = x₀ → S.point p c ∈ (extChartAt (𝓡 3) x₀).target
        → (extChartAt (𝓡 3) x₀).symm (S.point p c) ≠ e 0 := fun c hc _ => by
      have h := hε.ne_of_place_ne c none (hc ▸ ha) _ (point_mem_ball hS hp c) _
        (point_mem_ball hS hp none)
      rwa [hc, hmap, S.point_none, show place e z none = e 0 from rfl, placeMap_infinity] at h
    have hta := hε.mem_target a ha _ (point_mem_ball hS hp a)
    refine ⟨⟨hta, ?_, scale_nonneg hp k, hg0 p hp⟩, ?_, ?_⟩
    · show S.point p a + S.scale p k • g p ∈ _
      rw [hsum]
      exact hb' p hp
    · exact hne0 a rfl hta
    · show (extChartAt (𝓡 3) x₀).symm (S.point p a + S.scale p k • g p) ≠ e 0
      rw [hsum]
      exact hne0 b hab.symm (hb' p hp)
  · exact Eventually.of_forall fun p hp _ => S.scale_pos hp k
  · show _ = ((extChartAt (𝓡 3) x₀).symm (S.point p a),
      (extChartAt (𝓡 3) x₀).symm (S.point p a + S.scale p k • g p))
    rw [hsum]
    unfold placedPoint
    rw [← hab, ← hx₀, hmap]
  · filter_upwards [self_mem_nhdsWithin] with p hp _
    have hd : ∀ u ∈ (extChartAt (𝓡 3) x₀).target,
        MDifferentiableAt 𝓘(ℝ, E3) (𝓡 3) (extChartAt (𝓡 3) x₀).symm u := fun u hu =>
      ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hu)).mdifferentiableAt (by simp)
    refine mdifferentiableAt_pair (fun q : E3 × ℝ × E3 => q.1)
      (fun q : E3 × ℝ × E3 => q.1 + q.2.1 • q.2.2) (by fun_prop) (by fun_prop)
      (hd _ (hε.mem_target a ha _ (point_mem_ball hS hp a))) (hd _ ?_)
    show S.point p a + S.scale p k • g p ∈ _
    rw [hsum]
    exact hb' p hp

/-- The first point at infinity, the second at a finite place. -/
theorem pairCase_infinity_finite {a b : Option (Fin m)} {p₀ : Fin m → E3}
    (ha : place e z a = e 0) (han : a ≠ none)
    (hb : place e z b ≠ e 0) : PairCase S e r z ε p₀ a b := by
  obtain ⟨k, g, hg, hid, hg0⟩ := exists_factor_closed (e := e) (z := z) (ε := ε) hS
    ((hiff none a).2 (show place e z none = place e z a from ha.symm)) han.symm
  simp only [S.point_none, sub_zero] at hid
  set x₀ := place e z b with hx₀
  refine .firstInfinity x₀ ⟨fun p => (S.scale p k, g p, S.point p b),
    (S.contDiff_scale k).prodMk (hg.prodMk (S.contDiff_point hS b)), ?_, ?_,
    Eventually.of_forall fun p => ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with p hp
    have hb0 := hε.ne_of_place_ne b none hb _ (point_mem_ball hS hp b) _
      (point_mem_ball hS hp none)
    rw [← hx₀, placeMap_finite hb, S.point_none, show place e z none = e 0 from rfl,
      placeMap_infinity] at hb0
    have hba := hε.ne_of_place_ne b a (by rw [ha]; exact hb) _ (point_mem_ball hS hp b) _
      (point_mem_ball hS hp a)
    rw [← hx₀, placeMap_finite hb, ha, placeMap_infinity, hid] at hba
    refine ⟨scale_nonneg hp k, hg0 p hp, ?_, hε.mem_target b hb _ (point_mem_ball hS hp b), hb0,
      hba⟩
    show ‖S.scale p k • g p‖ < r
    rw [← hid]
    exact (norm_lt_of_mem_ball hr hε ha (point_mem_ball hS hp a)).1
  · exact Eventually.of_forall fun p hp _ => S.scale_pos hp k
  · show _ = (e (S.scale p k • g p), (extChartAt (𝓡 3) x₀).symm (S.point p b))
    rw [← hid]
    unfold placedPoint
    rw [ha, placeMap_infinity, ← hx₀, placeMap_finite hb]
  · filter_upwards [self_mem_nhdsWithin] with p hp _
    refine mdifferentiableAt_pair (fun q : ℝ × E3 × E3 => q.1 • q.2.1)
      (fun q : ℝ × E3 × E3 => q.2.2) (by fun_prop) (by fun_prop)
      ((he.1 ⟨_, ?_⟩).mdifferentiableAt (by simp))
      (((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds
          (hε.mem_target b hb _ (point_mem_ball hS hp b)))).mdifferentiableAt (by simp))
    show S.scale p k • g p ∈ Metric.ball (0 : E3) 1
    rw [← hid]
    exact (norm_lt_of_mem_ball hr hε ha (point_mem_ball hS hp a)).2

/-- Both points at infinity: with the largest scale as the unit, either both are away from the
origin, or one tends to it faster. -/
theorem pairCase_infinity {a b : Option (Fin m)} {p₀ : Fin m → E3}
    (hp₀ : p₀ ∈ closedParameters S e z ε) (hne : a ≠ b) (han : a ≠ none) (hbn : b ≠ none)
    (ha : place e z a = e 0) (hb : place e z b = e 0) : PairCase S e r z ε p₀ a b := by
  obtain ⟨ka, ga, hga, hida, hga0⟩ := exists_factor_closed (e := e) (z := z) (ε := ε) hS
    ((hiff none a).2 (show place e z none = place e z a from ha.symm)) han.symm
  obtain ⟨kb, gb, hgb, hidb, hgb0⟩ := exists_factor_closed (e := e) (z := z) (ε := ε) hS
    ((hiff none b).2 (show place e z none = place e z b from hb.symm)) hbn.symm
  obtain ⟨kd, gd, hgd, hidd, hgd0⟩ := exists_factor_closed (e := e) (z := z) (ε := ε) hS
    ((hiff a b).2 (ha.trans hb.symm)) hne
  simp only [S.point_none, sub_zero] at hida hidb
  obtain ⟨k, hka, hkb, hkd, hk⟩ : ∃ k, S.rank k ≤ S.rank ka ∧ S.rank k ≤ S.rank kb ∧
      S.rank k ≤ S.rank kd ∧ (k = ka ∨ k = kb ∨ k = kd) := by
    obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image ({ka, kb, kd} : Finset (Fin m)) S.rank
      ⟨ka, by simp⟩
    exact ⟨k, hmin _ (by simp), hmin _ (by simp), hmin _ (by simp), by simpa using hk⟩
  let A : (Fin m → E3) → E3 := fun p => S.between p k ka • ga p
  let B : (Fin m → E3) → E3 := fun p => S.between p k kb • gb p
  let T : (Fin m → E3) → E3 := fun p => S.between p k kd • gd p
  have hA : ContDiff ℝ ∞ A := (S.contDiff_between k ka).smul hga
  have hB : ContDiff ℝ ∞ B := (S.contDiff_between k kb).smul hgb
  have hT : ContDiff ℝ ∞ T := (S.contDiff_between k kd).smul hgd
  have hPa : ∀ p, S.point p a = S.scale p k • A p := fun p => by
    rw [hida, smul_smul, ← S.scale_eq_mul_between p hka]
  have hPb : ∀ p, S.point p b = S.scale p k • B p := fun p => by
    rw [hidb, smul_smul, ← S.scale_eq_mul_between p hkb]
  have hPT : ∀ p, S.scale p k • (A p + T p) = S.point p b := fun p => by
    rw [smul_add, ← hPa, smul_smul, ← S.scale_eq_mul_between p hkd, ← hidd]
    abel
  have hsum : A p₀ + T p₀ = B p₀ :=
    closure_minimal (t := {p | A p + T p = B p})
      (fun p hp => smul_right_injective E3 (S.scale_pos hp.1.1 k).ne'
        ((hPT p).trans (hPb p)))
      (isClosed_eq (hA.continuous.add hT.continuous) hB.continuous) hp₀
  have hone : A p₀ ≠ 0 ∨ B p₀ ≠ 0 := by
    by_contra h
    push Not at h
    have hT0 : T p₀ = 0 := by simpa [h.1, h.2] using hsum
    rcases hk with rfl | rfl | rfl
    · exact hga0 p₀ hp₀ (by simpa [A, S.between_self] using h.1)
    · exact hgb0 p₀ hp₀ (by simpa [B, S.between_self] using h.2)
    · exact hgd0 p₀ hp₀ (by simpa [T, S.between_self] using hT0)
  have hnorm : ∀ p ∈ closedParameters S e z ε,
      (‖S.point p a‖ < r ∧ S.point p a ∈ Metric.ball (0 : E3) 1) ∧
        ‖S.point p b‖ < r ∧ S.point p b ∈ Metric.ball (0 : E3) 1 := fun p hp =>
    ⟨norm_lt_of_mem_ball hr hε ha (point_mem_ball hS hp a),
      norm_lt_of_mem_ball hr hε hb (point_mem_ball hS hp b)⟩
  have hed : ∀ u ∈ Metric.ball (0 : E3) 1, MDifferentiableAt 𝓘(ℝ, E3) (𝓡 3) e u := fun u hu =>
    (he.1 ⟨u, hu⟩).mdifferentiableAt (by simp)
  have hpair : ∀ (x y : Option (Fin m)), place e z x = e 0 → place e z y = e 0 → ∀ p,
      (placedPoint S e z x p, placedPoint S e z y p) = (e (S.point p x), e (S.point p y)) := by
    intro x y hx hy p
    unfold placedPoint
    rw [hx, hy, placeMap_infinity]
  have fast : ∀ (x y : Option (Fin m)) (kx : Fin m) (gx C : (Fin m → E3) → E3),
      place e z x = e 0 → place e z y = e 0 → S.rank k ≤ S.rank kx →
      ContDiff ℝ ∞ gx → ContDiff ℝ ∞ C → (∀ p, S.point p x = S.scale p kx • gx p) →
      (∀ p, S.point p y = S.scale p k • C p) → gx p₀ ≠ 0 → S.between p₀ k kx • gx p₀ = 0 →
      C p₀ ≠ 0 → (∀ p ∈ closedParameters S e z ε,
        (‖S.point p x‖ < r ∧ S.point p x ∈ Metric.ball (0 : E3) 1) ∧
          ‖S.point p y‖ < r ∧ S.point p y ∈ Metric.ball (0 : E3) 1) →
      PairCase S e r z ε p₀ x y := by
    intro x y kx gx C hx hy hkx hgx hC hidx hidy hgx0 hzero hC0 hn
    have hx' : ∀ p, (S.scale p k * S.between p k kx) • gx p = S.point p x := fun p => by
      rw [hidx, ← S.scale_eq_mul_between p hkx]
    refine .fasterInfinity ⟨fun p => (S.scale p k, S.between p k kx, gx p, C p),
      (S.contDiff_scale k).prodMk ((S.contDiff_between k kx).prodMk (hgx.prodMk hC)), ?_, ?_,
      Eventually.of_forall fun p => ?_, ?_⟩
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds ((hgx.continuous.continuousAt).eventually_ne hgx0),
        nhdsWithin_le_nhds ((hC.continuous.continuousAt).eventually_ne hC0),
        nhdsWithin_le_nhds (((((S.contDiff_between k kx).continuous.smul hgx.continuous).sub
          hC.continuous).continuousAt).eventually_ne
            (show S.between p₀ k kx • gx p₀ - C p₀ ≠ 0 by simpa [hzero] using hC0))] with p hp h1 h2 h3
      refine ⟨scale_nonneg hp k, between_nonneg hp k kx, h1, h2, sub_ne_zero.1 h3, ?_, ?_⟩
      · show ‖(S.scale p k * S.between p k kx) • gx p‖ < r
        rw [hx']
        exact (hn p hp).1.1
      · show ‖S.scale p k • C p‖ < r
        rw [← hidy]
        exact (hn p hp).2.1
    · refine Eventually.of_forall fun p hp i => ?_
      fin_cases i
      · exact S.scale_pos hp k
      · exact S.between_pos hp k kx
    · show _ = (e ((S.scale p k * S.between p k kx) • gx p), e (S.scale p k • C p))
      rw [hx', ← hidy, hpair x y hx hy]
    · filter_upwards [self_mem_nhdsWithin] with p hp _
      refine mdifferentiableAt_pair (fun q : ℝ × ℝ × E3 × E3 => (q.1 * q.2.1) • q.2.2.1)
        (fun q : ℝ × ℝ × E3 × E3 => q.1 • q.2.2.2) (by fun_prop) (by fun_prop)
        (hed _ ?_) (hed _ ?_)
      · show (S.scale p k * S.between p k kx) • gx p ∈ _
        rw [hx']
        exact (hn p hp).1.2
      · show S.scale p k • C p ∈ _
        rw [← hidy]
        exact (hn p hp).2.2
  by_cases hA0 : A p₀ = 0
  · exact fast a b ka ga B ha hb hka hga hB hida hPb (hga0 p₀ hp₀) hA0
      (hone.resolve_left (not_not_intro hA0)) hnorm
  by_cases hB0 : B p₀ = 0
  · exact PairCase.swap hne.symm hbn han
      (fast b a kb gb A hb ha hkb hgb hA hidb hPa (hgb0 p₀ hp₀) hB0 hA0
        fun p hp => (hnorm p hp).symm)
  refine .infinity ⟨fun p => (S.scale p k, S.between p k kd, A p, gd p),
    (S.contDiff_scale k).prodMk ((S.contDiff_between k kd).prodMk (hA.prodMk hgd)), ?_, ?_,
    Eventually.of_forall fun p => ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds ((hA.continuous.continuousAt).eventually_ne hA0),
      nhdsWithin_le_nhds ((hA.continuous.add hT.continuous).continuousAt.eventually_ne
        (show A p₀ + T p₀ ≠ 0 by rwa [hsum]))] with p hp h1 h2
    refine ⟨scale_nonneg hp k, between_nonneg hp k kd, h1, hgd0 p hp, h2, ?_, ?_⟩
    · show ‖S.scale p k • A p‖ < r
      rw [← hPa]
      exact (hnorm p hp).1.1
    · show ‖S.scale p k • (A p + T p)‖ < r
      rw [hPT]
      exact (hnorm p hp).2.1
  · refine Eventually.of_forall fun p hp i => ?_
    fin_cases i
    · exact S.scale_pos hp k
    · exact S.between_pos hp k kd
  · show _ = (e (S.scale p k • A p), e (S.scale p k • (A p + T p)))
    rw [← hPa, hPT, hpair a b ha hb]
  · filter_upwards [self_mem_nhdsWithin] with p hp _
    refine mdifferentiableAt_pair (fun q : ℝ × ℝ × E3 × E3 => q.1 • q.2.2.1)
      (fun q : ℝ × ℝ × E3 × E3 => q.1 • (q.2.2.1 + q.2.1 • q.2.2.2)) (by fun_prop) (by fun_prop)
      (hed _ ?_) (hed _ ?_)
    · show S.scale p k • A p ∈ _
      rw [← hPa]
      exact (hnorm p hp).1.2
    · show S.scale p k • (A p + T p) ∈ _
      rw [hPT]
      exact (hnorm p hp).2.2

/-- **Every pair meets the boundary through a polar map.** -/
theorem exists_pairCase {a b : Fin m} {p₀ : Fin m → E3} (hab : a ≠ b)
    (hp₀ : p₀ ∈ closedParameters S e z ε) : PairCase S e r z ε p₀ (some a) (some b) := by
  have hne : some a ≠ some b := fun h => hab (Option.some_injective _ h)
  by_cases ha : place e z (some a) = e 0 <;> by_cases hb : place e z (some b) = e 0
  · exact pairCase_infinity he hr hε hS hiff hp₀ hne (by simp) (by simp) ha hb
  · exact pairCase_infinity_finite he hr hε hS hiff ha (by simp) hb
  · exact .swap hne.symm (by simp) (by simp)
      (pairCase_infinity_finite he hr hε hS hiff hb (by simp) ha)
  · by_cases h : place e z (some a) = place e z (some b)
    · exact pairCase_diagonal hε hS hiff hne ha h
    · exact pairCase_apart hε hS ha hb h

end Cases

section Propagator

variable [T2Space M] (hη : IsPropagator o e r τ η) (hε : IsRadius e r z ε) (hS : S.Valid)
  (hiff : ∀ a b, S.root a = S.root b ↔ place e z a = place e z b)
include hη hε hS hiff

omit [T2Space M] in
/-- The other order of the pair. -/
theorem ExtendsAt.swap {a b : Option (Fin m)} {p₀ : Fin m → E3} (hab : a ≠ b) (ha : a ≠ none)
    (hb : b ≠ none) (h : ExtendsAt η S e z ε a b p₀) : ExtendsAt η S e z ε b a p₀ := by
  obtain ⟨⟨he, -, hr, -⟩, -, -, hanti, -⟩ := hη
  obtain ⟨N, hN, f, hf, hEq⟩ := h
  refine ⟨N, hN, -f, hf.neg, fun p hp => ?_⟩
  have hne : ∀ {c : Option (Fin m)}, c ≠ none → placedPoint S e z c p ≠ e 0 := fun {c} hc => by
    rw [← placedPoint_none (S := S) (z := z) (e := e) p]
    exact placedPoint_ne he hr hε hS hiff hp.1.2 hp.2 hc
  rw [Pi.neg_apply, ← hEq hp]
  exact pairPull_swap fun x y x' y' =>
    hanti _ _ (placedPoint_ne he hr hε hS hiff hp.1.2 hp.2 hab) (hne ha) (hne hb) x y x' y'

/-- **The propagator extends continuously to the parameters of a tree.** -/
theorem exists_extension {a b : Fin m} {p₀ : Fin m → E3} (hab : a ≠ b)
    (hp₀ : p₀ ∈ closedParameters S e z ε) : ExtendsAt η S e z ε (some a) (some b) p₀ := by
  have hη' := hη
  obtain ⟨⟨he, -, hr, -⟩, hsm, -, -, hbd, hinf, hfast⟩ := hη
  suffices ∀ x y, PairCase S e r z ε p₀ x y → ExtendsAt η S e z ε x y p₀ from
    this _ _ (exists_pairCase he hr hε hS hiff hab hp₀)
  intro x y h
  induction h with
  | apart h =>
    exact ⟨univ, univ_mem, _, fun p hp => (continuousAt_pairPull
      ((isOpen_ne_fun continuous_fst continuous_snd).inter
        ((isOpen_ne_fun continuous_fst continuous_const).inter
          (isOpen_ne_fun continuous_snd continuous_const)))
      hsm (eventually_contMDiffAt_placedPoint he hr hε hS hp.2 _)
      (eventually_contMDiffAt_placedPoint he hr hε hS hp.2 _) (h p hp.2)).continuousWithinAt,
      fun _ _ => rfl⟩
  | diagonal x₀ h => exact exists_continuousOn_of_hasBoundaryValue (hbd x₀).1 h
  | firstInfinity x₀ h => exact exists_continuousOn_of_hasBoundaryValue (hbd x₀).2 h
  | infinity h => exact exists_continuousOn_of_hasBoundaryValue hinf h
  | fasterInfinity h => exact exists_continuousOn_of_hasBoundaryValue hfast h
  | swap hab ha hb _ ih => exact ExtendsAt.swap hη' hε hS hiff hab ha hb ih

end Propagator

end Jacobi.PointClusters

end
