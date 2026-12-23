/-
Convergence in the quasi-isometric topology as convergence in the Gromov–Hausdorff space.
-/
import Canon.Lemmas.Hyperbolic.IsometryLift
import Canon.Lemmas.Hyperbolic.QuasiIsometry
import Mathlib.Topology.MetricSpace.GromovHausdorff
import Mathlib.Topology.MetricSpace.Perfect

/-!
# The quasi-isometric topology and the Gromov–Hausdorff space

Purcell, *Hyperbolic knot theory*, Definition 6.25, calls the convergence of metric spaces with base
points in the quasi-isometric topology also their convergence in the Gromov–Hausdorff topology. This
file compares it with Mathlib's space `GromovHausdorff.GHSpace` of compact metric spaces.

## Main definitions

* `Hyperbolic.ghBall x r`: the closed ball of radius `r` about `x` in a proper metric space, as a
  point of the Gromov–Hausdorff space; `Hyperbolic.CompleteStructure.ghBall` for complete
  hyperbolic manifolds.

## Main results

* `Hyperbolic.ConvergesQuasiIsometrically.tendsto_ghBall`: if proper metric spaces with base points
  converge in the quasi-isometric topology, then their closed balls about the base points converge
  in the Gromov–Hausdorff space.
* `Hyperbolic.convergesQuasiIsometrically_iff_tendsto_ghBall`: the converse holds when the closed
  balls have no isolated point.
* `Hyperbolic.CompleteStructure.convergesGeometrically_iff_tendsto_ghBall`: complete hyperbolic
  manifolds with base points converge geometrically exactly when their closed balls about the base
  points converge in the Gromov–Hausdorff space.
-/

universe u v

open Filter GromovHausdorff Metric Set Topology
open scoped Cardinal NNReal

noncomputable section

namespace Hyperbolic

/-- The closed ball of radius `r` about the point `x` of a proper metric space, as a point of the
Gromov–Hausdorff space of compact metric spaces. -/
def ghBall {X : Type u} [MetricSpace X] [ProperSpace X] (x : X) (r : ℝ≥0) : GHSpace :=
  (⟨⟨closedBall x r, isCompact_closedBall x r⟩, x, mem_closedBall_self r.2⟩ :
    TopologicalSpace.NonemptyCompacts X).toGHSpace

/-- A metric space with countable basis has at most continuum many points. -/
theorem mk_le_continuum_of_secondCountable (X : Type u) [MetricSpace X]
    [SecondCountableTopology X] : Cardinal.mk X ≤ 𝔠 := by
  have h : Function.Injective fun x : X =>
      {s : TopologicalSpace.countableBasis X | x ∈ s.1} := fun x y hxy => by
    refine Inseparable.eq ((TopologicalSpace.isBasis_countableBasis X).inseparable_iff.2 ?_)
    intro s hs
    exact Set.ext_iff.1 hxy ⟨s, hs⟩
  refine (Cardinal.mk_le_of_injective h).trans ?_
  rw [Cardinal.mk_set]
  refine (Cardinal.power_le_power_left two_ne_zero ?_).trans_eq Cardinal.two_power_aleph0
  exact Cardinal.mk_le_aleph0_iff.2 (TopologicalSpace.countable_countableBasis X).to_subtype

/-- In a closed ball without isolated point of a complete metric space, every point of the ball has
at least continuum many points of the ball near it. -/
theorem continuum_le_mk_of_preperfect {X : Type u} [MetricSpace X] [CompleteSpace X] {x a : X}
    {r c : ℝ} (h : Preperfect (closedBall x r)) (hc : 0 < c) (ha : a ∈ closedBall x r) :
    𝔠 ≤ Cardinal.mk {b : X | b ∈ closedBall x r ∧ dist b a < c} := by
  have h1 : Perfect (closure (ball a (c / 2) ∩ closedBall x r)) :=
    (h.open_inter isOpen_ball).perfect_closure
  obtain ⟨f, hf, -, hinj⟩ := h1.exists_nat_bool_injection
    ⟨a, subset_closure ⟨mem_ball_self (by positivity), ha⟩⟩
  have hmem : ∀ s, f s ∈ {b : X | b ∈ closedBall x r ∧ dist b a < c} := fun s => by
    have h2 := closure_inter_subset_inter_closure _ _ (hf ⟨s, rfl⟩)
    refine ⟨by rw [← (isClosed_closedBall (x := x)).closure_eq]; exact h2.2, ?_⟩
    have h3 := closure_ball_subset_closedBall h2.1
    exact (mem_closedBall.1 h3).trans_lt (by linarith)
  have h4 := Cardinal.lift_mk_le_lift_mk_of_injective (f := fun s => (⟨f s, hmem s⟩ :
    {b : X | b ∈ closedBall x r ∧ dist b a < c})) fun s t hst => hinj (congrArg Subtype.val hst)
  have h5 : Cardinal.mk (ℕ → Bool) = 𝔠 := by simp
  rwa [h5, Cardinal.lift_continuum, Cardinal.lift_id'] at h4

/-- The image of a proper metric space is proper under a surjection `f` that does not increase the
distances, if for all points `p` of the source and `a` of the image there is a point over `a` as
near to `p` as `a` is to `f p`. -/
theorem properSpace_of_surjective {X : Type u} {Y : Type v} [PseudoMetricSpace X] [ProperSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : ∀ p q, dist (f p) (f q) ≤ dist p q)
    (hsurj : Function.Surjective f) (h : ∀ p a, ∃ q, f q = a ∧ dist p q ≤ dist (f p) a) :
    ProperSpace Y := by
  refine ⟨fun y r => ?_⟩
  obtain ⟨p, rfl⟩ := hsurj y
  have h1 : f '' closedBall p r = closedBall (f p) r := by
    refine Subset.antisymm ?_ fun a ha => ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact (hf q p).trans hq
    · obtain ⟨q, rfl, hq⟩ := h p a
      exact ⟨q, mem_closedBall'.2 (hq.trans (mem_closedBall'.1 ha)), rfl⟩
  rw [← h1]
  exact (isCompact_closedBall p r).image (LipschitzWith.mk_one hf).continuous

/-- A set in which every point has other points of the set arbitrarily near has no isolated
point. -/
theorem preperfect_of_forall_exists {X : Type u} [PseudoMetricSpace X] {s : Set X}
    (h : ∀ a ∈ s, ∀ δ : ℝ, 0 < δ → ∃ b ∈ s, dist b a < δ ∧ b ≠ a) : Preperfect s := fun a ha => by
  rw [accPt_iff_nhds]
  intro U hU
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨b, hb, hd, hba⟩ := h a ha δ hδ
  exact ⟨b, ⟨hδU hd, hb⟩, hba⟩

/-- The distance of two closed balls in the Gromov–Hausdorff space is at most half the distortion of
a surjection of the one onto the other. -/
theorem dist_ghBall_le {X : Type u} {Y : Type v} [MetricSpace X] [ProperSpace X] [MetricSpace Y]
    [ProperSpace Y] {x : X} {y : Y} {r : ℝ≥0} {δ : ℝ}
    {f : closedBall x (r : ℝ) → closedBall y (r : ℝ)} (hf : Function.Surjective f)
    (h : ∀ a b, |dist a b - dist (f a) (f b)| ≤ δ) :
    dist (ghBall x r) (ghBall y r) ≤ δ / 2 := by
  have : Nonempty (closedBall x (r : ℝ)) := ⟨⟨x, mem_closedBall_self r.2⟩⟩
  have : Nonempty (closedBall y (r : ℝ)) := ⟨⟨y, mem_closedBall_self r.2⟩⟩
  have : CompactSpace (closedBall x (r : ℝ)) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall x r)
  have : CompactSpace (closedBall y (r : ℝ)) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall y r)
  have h1 := ghDist_le_of_approx_subsets (s := univ) (fun a => f a.1) (ε₁ := 0) (ε₂ := δ) (ε₃ := 0)
    (fun a => ⟨a, mem_univ a, (dist_self a).le⟩) (fun b => by
      obtain ⟨a, rfl⟩ := hf b
      exact ⟨⟨a, mem_univ a⟩, (dist_self _).le⟩) fun a b => h a.1 b.1
  rw [zero_add, add_zero] at h1
  exact h1

/-- A quasi-isometry of closed balls of radius `r` with constants `K ≥ 1` and `c ≥ 0` changes the
distances by at most `2 r (K - 1) + c`. -/
theorem IsQuasiIsometry.abs_dist_sub_le {X : Type u} {Y : Type v} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {x : X} {y : Y} {r K c : ℝ} (hK : 1 ≤ K) (hc : 0 ≤ c)
    {f : closedBall x r → closedBall y r} (hf : IsQuasiIsometry K c f) (a b : closedBall x r) :
    |dist a b - dist (f a) (f b)| ≤ 2 * r * (K - 1) + c := by
  obtain ⟨h1, h2⟩ := hf.1.forall_dist hc a b
  have h3 : dist a b ≤ 2 * r := by
    have := dist_triangle_right (a : X) b x
    have h4 := mem_closedBall.1 a.2
    have h5 := mem_closedBall.1 b.2
    change dist (a : X) b ≤ 2 * r
    linarith
  have h0 : 0 ≤ dist a b := dist_nonneg
  have h4 : dist a b * (K - 1) ≤ 2 * r * (K - 1) :=
    mul_le_mul_of_nonneg_right h3 (by linarith)
  have h5 : dist a b - K⁻¹ * dist a b ≤ dist a b * (K - 1) := by
    have h6 : 1 - K⁻¹ ≤ K - 1 := by
      have h7 : (K - 1) * (1 - K⁻¹) = K - 1 - (1 - K⁻¹) := by
        field_simp
      have h8 : 0 ≤ (K - 1) * (1 - K⁻¹) :=
        mul_nonneg (by linarith) (by linarith [inv_le_one_of_one_le₀ hK])
      linarith
    nlinarith
  rw [abs_le]
  constructor <;> linarith

/-- **Convergence in the quasi-isometric topology is Gromov–Hausdorff convergence.** If proper
metric spaces with base points converge in the quasi-isometric topology, then their closed balls
of every radius about the base points converge in the Gromov–Hausdorff space. -/
theorem ConvergesQuasiIsometrically.tendsto_ghBall {X : ℕ → Type u} [∀ n, MetricSpace (X n)]
    [∀ n, ProperSpace (X n)] {Y : Type v} [MetricSpace Y] [ProperSpace Y] {x : ∀ n, X n} {y : Y}
    (h : ConvergesQuasiIsometrically x y) {r : ℝ≥0} (hr : 0 < r) :
    Tendsto (fun n => ghBall (x n) r) atTop (𝓝 (ghBall y r)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N, hN⟩ := h δ hδ r hr
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * r / δ)
  refine ⟨max N M + 1, fun n hn => ?_⟩
  obtain ⟨f, hf⟩ := hN n (by omega)
  have hMn : (M : ℝ) < n := by
    exact_mod_cast (le_max_right N M).trans_lt hn
  have hn0 : (0 : ℝ) < n := (Nat.cast_nonneg M).trans_lt hMn
  have h1 : 2 * (r : ℝ) * (1 / n) < δ := by
    rw [mul_one_div, div_lt_iff₀ hn0, mul_comm δ]
    exact (div_lt_iff₀ hδ).1 (hM.trans hMn)
  have h2 := dist_ghBall_le hf.1.1.2
    (hf.abs_dist_sub_le (le_add_of_nonneg_right (by positivity)) hδ.le)
  rw [add_sub_cancel_left] at h2
  linarith

/-- Closed balls at distance less than `δ` in the Gromov–Hausdorff space have maps in both
directions, of which the first changes the distances by at most `2 δ` and the second is inverse to
it up to `2 δ`. -/
theorem exists_maps_of_dist_ghBall_lt {X : Type u} {Y : Type v} [MetricSpace X] [ProperSpace X]
    [MetricSpace Y] [ProperSpace Y] {x : X} {y : Y} {r : ℝ≥0} {δ : ℝ}
    (h : dist (ghBall x r) (ghBall y r) < δ) :
    ∃ (F : closedBall x (r : ℝ) → closedBall y (r : ℝ))
      (G : closedBall y (r : ℝ) → closedBall x (r : ℝ)),
      (∀ a b, |dist a b - dist (F a) (F b)| ≤ 2 * δ) ∧ ∀ b, dist (F (G b)) b ≤ 2 * δ := by
  have : Nonempty (closedBall x (r : ℝ)) := ⟨⟨x, mem_closedBall_self r.2⟩⟩
  have : Nonempty (closedBall y (r : ℝ)) := ⟨⟨y, mem_closedBall_self r.2⟩⟩
  have : CompactSpace (closedBall x (r : ℝ)) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall x r)
  have : CompactSpace (closedBall y (r : ℝ)) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall y r)
  obtain ⟨Φ, Ψ, hΦ, hΨ, he⟩ := ghDist_eq_hausdorffDist (closedBall x (r : ℝ))
    (closedBall y (r : ℝ))
  have h1 : hausdorffDist (range Φ) (range Ψ) < δ := he ▸ h
  have hfin : hausdorffEDist (range Φ) (range Ψ) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded (range_nonempty Φ) (range_nonempty Ψ)
      (isCompact_range hΦ.continuous).isBounded (isCompact_range hΨ.continuous).isBounded
  have hF : ∀ a, ∃ b, dist (Φ a) (Ψ b) < δ := fun a => by
    obtain ⟨_, ⟨b, rfl⟩, hb⟩ := exists_dist_lt_of_hausdorffDist_lt (mem_range_self a) h1 hfin
    exact ⟨b, hb⟩
  have hG : ∀ b, ∃ a, dist (Φ a) (Ψ b) < δ := fun b => by
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := exists_dist_lt_of_hausdorffDist_lt' (mem_range_self b) h1 hfin
    exact ⟨a, ha⟩
  choose F hF using hF
  choose G hG using hG
  refine ⟨F, G, fun a b => ?_, fun b => ?_⟩
  · rw [← hΦ.dist_eq, ← hΨ.dist_eq, abs_le]
    have t1 := dist_triangle4 (Φ a) (Ψ (F a)) (Ψ (F b)) (Φ b)
    have t2 := dist_triangle4 (Ψ (F a)) (Φ a) (Φ b) (Ψ (F b))
    rw [dist_comm (Ψ (F b)) (Φ b)] at t1
    rw [dist_comm (Ψ (F a)) (Φ a)] at t2
    constructor <;> linarith [hF a, hF b]
  · rw [← hΨ.dist_eq]
    have t := dist_triangle_left (Ψ (F (G b))) (Ψ b) (Φ (G b))
    linarith [hF (G b), hG b]

/-- **The quasi-isometric topology is the Gromov–Hausdorff topology.** Proper metric spaces with
base points, whose closed balls of positive radius about the base points have no isolated point,
converge in the quasi-isometric topology exactly when these closed balls converge in the
Gromov–Hausdorff space. -/
theorem convergesQuasiIsometrically_iff_tendsto_ghBall {X : ℕ → Type u} [∀ n, MetricSpace (X n)]
    [∀ n, ProperSpace (X n)] {Y : Type v} [MetricSpace Y] [ProperSpace Y] {x : ∀ n, X n} {y : Y}
    (hX : ∀ n, ∀ r : ℝ, 0 < r → Preperfect (closedBall (x n) r))
    (hY : ∀ r : ℝ, 0 < r → Preperfect (closedBall y r)) :
    ConvergesQuasiIsometrically x y ↔
      ∀ r : ℝ≥0, 0 < r → Tendsto (fun n => ghBall (x n) r) atTop (𝓝 (ghBall y r)) := by
  refine ⟨fun h r hr => h.tendsto_ghBall hr, fun h ε hε r hr => ?_⟩
  lift r to ℝ≥0 using hr.le
  have hc : 0 < ε / 22 := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (h r hr) (ε / 44) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨F, G, hF, hG⟩ := exists_maps_of_dist_ghBall_lt (hN n hn.le)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hn
  have hK1 : (1 : ℝ) ≤ 1 + 1 / n := le_add_of_nonneg_right (by positivity)
  have hK2 : (1 : ℝ) + 1 / n ≤ 2 := by
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_of_lt hn
    have h2 : (1 : ℝ) / n ≤ 1 := (div_le_one hn0).2 h1
    linarith
  have e1 : 2 * (ε / 44) = ε / 22 := by ring
  have e2 : 22 * (ε / 22) = ε := by ring
  rw [e1] at hF hG
  obtain ⟨f, hf⟩ := exists_isQuasiIsometry_closedBall_of_maps hK1 hK2 hc (F := F) (G := G)
    (fun a b => by
      have h1 := abs_le.1 (hF a b)
      have h2 : 0 ≤ dist a b := dist_nonneg
      have h3 := mul_le_mul_of_nonneg_right hK1 h2
      have h4 := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hK1) h2
      constructor <;> linarith)
    hG (mk_le_continuum_of_secondCountable _) (mk_le_continuum_of_secondCountable _)
    (fun a ha => continuum_le_mk_of_preperfect (hX n r hr) hc ha)
    fun b hb => continuum_le_mk_of_preperfect (hY r hr) hc hb
  exact ⟨f, e2 ▸ hf⟩

namespace CompleteStructure

/-- A complete hyperbolic manifold is a proper metric space: its closed balls are compact. -/
theorem properSpace {X : Type u} [TopologicalSpace X] (S : CompleteStructure X) :
    @ProperSpace X S.pseudoMetricSpace :=
  @properSpace_of_surjective UpperHalfSpace X _ _ S.pseudoMetricSpace S.proj
    S.manifoldDist_proj_le S.proj_surj fun p a => by
      obtain ⟨q, hq, hd⟩ := S.exists_proj_eq_dist_eq p a
      exact ⟨q, hq, hd.le⟩

/-- The closed balls of positive radius in a complete hyperbolic manifold have no isolated point. -/
theorem preperfect_closedBall {X : Type u} [TopologicalSpace X] (S : CompleteStructure X) (x : X)
    {r : ℝ} (hr : 0 < r) :
    @Preperfect X S.pseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (@closedBall X S.pseudoMetricSpace x r) := by
  refine @preperfect_of_forall_exists X S.pseudoMetricSpace _ fun a ha δ hδ => ?_
  by_contra! h
  have h1 : Subsingleton {b : X | S.manifoldDist b x ≤ r ∧ S.manifoldDist b a < δ} :=
    ⟨fun b b' => Subtype.ext ((h b b.2.1 b.2.2).trans (h b' b'.2.1 b'.2.2).symm)⟩
  exact absurd ((S.continuum_le_mk_setOf hr hδ ha).trans (Cardinal.le_one_iff_subsingleton.2 h1))
    (not_le.2 (by exact_mod_cast Cardinal.nat_lt_continuum 1))

/-- The closed ball of radius `r` about the point `x` of a complete hyperbolic manifold, with the
distances of the manifold, as a point of the Gromov–Hausdorff space. -/
def ghBall {X : Type u} [TopologicalSpace X] (S : CompleteStructure X) (x : X) (r : ℝ≥0) :
    GHSpace :=
  @Hyperbolic.ghBall X S.metricSpace S.properSpace x r

/-- **Geometric convergence is Gromov–Hausdorff convergence.** Complete hyperbolic manifolds with
base points converge geometrically exactly when their closed balls of every positive radius about
the base points converge in the Gromov–Hausdorff space. -/
theorem convergesGeometrically_iff_tendsto_ghBall {X : ℕ → Type u} [∀ n, TopologicalSpace (X n)]
    {Y : Type v} [TopologicalSpace Y] {S : ∀ n, CompleteStructure (X n)} {x : ∀ n, X n}
    {T : CompleteStructure Y} {y : Y} :
    ConvergesGeometrically S x T y ↔
      ∀ r : ℝ≥0, 0 < r → Tendsto (fun n => (S n).ghBall (x n) r) atTop (𝓝 (T.ghBall y r)) :=
  @convergesQuasiIsometrically_iff_tendsto_ghBall X (fun n => (S n).metricSpace)
    (fun n => (S n).properSpace) Y T.metricSpace T.properSpace x y
    (fun n _ hr => (S n).preperfect_closedBall (x n) hr) fun _ hr => T.preperfect_closedBall y hr

end CompleteStructure

end Hyperbolic
