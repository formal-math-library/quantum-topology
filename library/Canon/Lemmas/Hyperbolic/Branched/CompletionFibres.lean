/-
The fibres of a completed lifted covering.
-/
import Canon.Lemmas.Hyperbolic.Branched.AxisBall

/-!
# The fibres of the completed covering

Over a smooth point and over a point of an axis the fibres of the completion are uniformly
discrete, and every point over a neighbour lies near the fibre.  So deck transformations without
fixed points over a compact set move the points over it by a definite amount.

## Main results

* `Hyperbolic.Branched.LiftedSpace.exists_fibre_near`, `eq_of_fibre_near`: over a smooth point.
* `Hyperbolic.Branched.exists_axisFibre_near`, `eq_of_axisFibre_near`: over an axis.
* `Hyperbolic.Branched.exists_pos_forall_le_dist_completion`: **the thick part**.
-/

open Set Metric Filter Topology
open Hyperbolic.InfiniteCone
open UniformSpace (Completion)
open scoped ENNReal NNReal

noncomputable section

namespace Hyperbolic.Branched

variable {X : Type*} [MetricSpace X]

/-- **Isometries without fixed points over a compact set move by a definite amount.**  The
points over each point of the set are isolated uniformly and lie near all points over its
neighbours. -/
theorem exists_pos_forall_le_dist {Y : Type*} [MetricSpace Y] {proj : X → Y} {C : Set Y}
    (hC : IsCompact C) {S : Set (X ≃ᵢ X)} (hS : ∀ φ ∈ S, ∀ x, proj (φ x) = proj x)
    (hlift : ∀ y ∈ C, ∀ ε > 0, ∃ η > 0, ∀ x, dist (proj x) y < η →
      ∃ z, proj z = y ∧ dist x z < ε)
    (hsep : ∀ y ∈ C, ∃ ε > 0, ∀ z z', proj z = y → proj z' = y → dist z z' < ε → z = z')
    (hfix : ∀ φ ∈ S, ∀ z, proj z ∈ C → φ z ≠ z) :
    ∃ δ > 0, ∀ x, proj x ∈ C → ∀ φ ∈ S, δ ≤ dist x (φ x) := by
  by_contra hne
  push Not at hne
  choose x hxC φ hφ hx using fun n : ℕ => hne (1 / (n + 1)) (by positivity)
  obtain ⟨y, hy, s, hs, hlim⟩ := hC.tendsto_subseq hxC
  obtain ⟨ε, hε, hsep⟩ := hsep y hy
  obtain ⟨η, hη, hlift⟩ := hlift y hy (ε / 3) (by positivity)
  have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hs.tendsto_atTop
  obtain ⟨n, hn1, hn2⟩ := ((Metric.tendsto_nhds.1 hlim η hη).and
    (h0.eventually (eventually_lt_nhds (show (0 : ℝ) < ε / 3 by positivity)))).exists
  obtain ⟨z, hz, hzx⟩ := hlift _ hn1
  simp only [Function.comp_apply] at hn2
  refine hfix _ (hφ (s n)) z (hz ▸ hy) (hsep _ _ ((hS _ (hφ _) z).trans hz) hz ?_)
  have h1 := dist_triangle4 (φ (s n) z) (φ (s n) (x (s n))) (x (s n)) z
  rw [(φ (s n)).isometry.dist_eq, dist_comm z, dist_comm (φ (s n) (x (s n)))] at h1
  linarith [hx (s n)]

variable {E Y : Type*} [TopologicalSpace E] [MetricSpace Y] [CompleteSpace Y] {π : E → Y}
  {h : IsLiftCover π}

namespace LiftedSpace

omit [CompleteSpace Y] in
/-- The distance of two points of the covering space in the completion. -/
theorem dist_coe_coe (p q : LiftedSpace h) :
    dist (p : Completion (LiftedSpace h)) q = (liftEDist π p q).toReal := by
  rw [Completion.dist_eq, dist_edist, edist_eq]

/-- Near a smooth point every point lies near its fibre. -/
theorem exists_fibre_near {y : Y} (hy : y ∈ range π) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ x : Completion (LiftedSpace h), dist (proj x) y < η →
      ∃ z, proj z = y ∧ dist x z < ε := by
  obtain ⟨ε₁, hε₁, -, hnear⟩ := exists_sheets h hy
  refine ⟨min ε₁ (ε / 2), lt_min hε₁ (half_pos hε), fun x hx => ?_⟩
  obtain ⟨p, hp⟩ := Metric.denseRange_iff.1 Completion.denseRange_coe x
    (min (ε / 2) (min ε₁ (ε / 2) - dist (proj x) y)) (lt_min (half_pos hε) (sub_pos.2 hx))
  have h1 := dist_proj_le (p : Completion (LiftedSpace h)) x
  rw [proj_coe, dist_comm _ x] at h1
  have h2 : dist (base p) y < min ε₁ (ε / 2) := by
    linarith [dist_triangle (base p) (proj x) y, hp.trans_le (min_le_right _ _)]
  obtain ⟨q, hq, hqd⟩ := hnear p (mem_ball.2 (h2.trans_le (min_le_left _ _)))
  have h3 : ∀ q' : LiftedSpace h, liftEDist π q' p = edist y (base p) →
      dist (p : Completion (LiftedSpace h)) q' = dist (base p) y := fun q' e => by
    rw [dist_comm, dist_coe_coe, e, ← dist_edist, dist_comm]
  refine ⟨((↑) : LiftedSpace h → Completion (LiftedSpace h)) q,
    (proj_coe _).trans hq, ?_⟩
  linarith [h3 q hqd, dist_triangle x (p : Completion (LiftedSpace h))
    (((↑) : LiftedSpace h → Completion (LiftedSpace h)) q),
    hp.trans_le (min_le_left _ _), h2.trans_le (min_le_right _ _)]

/-- The fibre over a smooth point is uniformly discrete. -/
theorem eq_of_fibre_near {y : Y} (hy : y ∈ range π) :
    ∃ ε > 0, ∀ z z' : Completion (LiftedSpace h), proj z = y → proj z' = y →
      dist z z' < ε → z = z' := by
  obtain ⟨ε, hε, hU, -⟩ := exists_sheets h hy
  refine ⟨ε, hε, fun z z' hz hz' hd => ?_⟩
  obtain ⟨p, rfl⟩ : z ∈ range ((↑) : LiftedSpace h → Completion (LiftedSpace h)) := by
    rw [range_coe, mem_preimage, hz]; exact hy
  obtain ⟨q, rfl⟩ : z' ∈ range ((↑) : LiftedSpace h → Completion (LiftedSpace h)) := by
    rw [range_coe, mem_preimage, hz']; exact hy
  rw [proj_coe] at hz hz'
  obtain ⟨U, -, hpU, -, hinj, hsub, -⟩ := hU p hz
  rw [dist_coe_coe] at hd
  replace hd := (ENNReal.lt_ofReal_iff_toReal_lt (liftEDist_lt_top h _ _).ne).2 hd
  refine congrArg _ (hinj (hsub ⟨?_, hd⟩) hpU (hz'.trans hz.symm)).symm
  show dist (base q) (base p) < ε
  rw [hz', hz, dist_self]
  exact hε

end LiftedSpace

open LiftedSpace

variable {Sing : Set Y} {y : Y} (C : AxisChart Y Sing y)

/-- Near an axis every point lies near the fibre of the axis. -/
theorem exists_axisFibre_near (hrange : range π = Singᶜ) (hfree : MeridianFree C π) {ε : ℝ}
    (hε : 0 < ε) : ∃ η > 0, ∀ x : Completion (LiftedSpace h), dist (proj x) y < η →
      ∃ z, proj z = y ∧ dist x z < ε := by
  have hR := C.radius_pos
  refine ⟨min (C.radius / 8) (ε / 2), lt_min (by positivity) (half_pos hε), fun x hx => ?_⟩
  set η := min (C.radius / 8) (ε / 2)
  obtain ⟨e, he⟩ := Metric.denseRange_iff.1 Completion.denseRange_coe x
    (min (ε / 2) (η - dist (proj x) y)) (lt_min (half_pos hε) (sub_pos.2 hx))
  have h1 := dist_proj_le (e : Completion (LiftedSpace h)) x
  rw [proj_coe, dist_comm _ x] at h1
  have h2 : dist (π e) y < η := by
    show dist (base e) y < η
    linarith [dist_triangle (base e) (proj x) y, he.trans_le (min_le_right _ _)]
  obtain ⟨p, hp, hpe⟩ : π e ∈ C.fold '' punctured C.radius := by
    rw [C.image_fold_punctured]
    exact ⟨h2.trans_le ((min_le_left _ _).trans (by linarith)), hrange ▸ mem_range_self (f := π) e⟩
  have hpd : dist p (axisPt 0) < η := by rwa [← C.dist_fold_center hp.1, hpe]
  have hp4 : p ∈ punctured (C.radius / 4) :=
    ⟨mem_ball.2 (hpd.trans_le ((min_le_left _ _).trans (by linarith))), hp.2⟩
  obtain ⟨s, hs, hse⟩ := exists_isAxisSheet h hrange hp hpe.symm
  obtain ⟨Φ, hΦd, hΦA, hproj⟩ := hs.exists_extension (h := h) hrange hfree
  have ho : axisPt 0 ∈ ball (axisPt 0) (C.radius / 4) := mem_ball_self (by positivity)
  refine ⟨Φ (axisPt 0), by rw [hproj _ ho, C.fold_center], ?_⟩
  have h3 := hΦd p hp4.1 _ ho
  rw [hΦA p hp4, hse] at h3
  linarith [dist_triangle x (((↑) : LiftedSpace h → Completion (LiftedSpace h)) e) (Φ (axisPt 0)),
    he.trans_le (min_le_left _ _), hpd.trans_le (min_le_right _ _)]

/-- The fibre over a point of an axis is uniformly discrete. -/
theorem eq_of_axisFibre_near (hrange : range π = Singᶜ) (hfree : MeridianFree C π) :
    ∃ ε > 0, ∀ z z' : Completion (LiftedSpace h), proj z = y → proj z' = y →
      dist z z' < ε → z = z' := by
  refine ⟨C.radius / 8, by linarith [C.radius_pos], fun z z' hz hz' hd => ?_⟩
  obtain ⟨Φ, s, hb⟩ := exists_isAxisBall hrange hfree hz
  obtain ⟨p, hp, rfl⟩ : z' ∈ Φ '' ball (axisPt 0) (C.radius / 8) := by
    rw [hb.image_eq, mem_ball, dist_comm]; exact hd
  have h1 := C.dist_fold_center (ball_subset_ball (by linarith [C.radius_pos]) hp)
  rw [← hb.proj_eq p hp, hz', dist_self] at h1
  rw [dist_eq_zero.1 h1.symm, hb.map_center]

/-- **The thick part.**  Over a compact set of smooth and axis points, deck transformations
without fixed points there move every point by a definite amount. -/
theorem exists_pos_forall_le_dist_completion (hrange : range π = Singᶜ)
    (haxis : ∀ y ∈ Sing, ∃ C : AxisChart Y Sing y, MeridianFree C π) {K : Set Y} (hK : IsCompact K)
    {S : Set (Completion (LiftedSpace h) ≃ᵢ Completion (LiftedSpace h))}
    (hS : ∀ φ ∈ S, ∀ x, proj (φ x) = proj x)
    (hfix : ∀ φ ∈ S, ∀ z, proj z ∈ K → φ z ≠ z) :
    ∃ δ > 0, ∀ x, proj x ∈ K → ∀ φ ∈ S, δ ≤ dist x (φ x) := by
  refine exists_pos_forall_le_dist hK hS (fun y _ ε hε => ?_) (fun y _ => ?_) hfix <;>
    by_cases hy : y ∈ Sing
  · obtain ⟨C, hC⟩ := haxis y hy
    exact exists_axisFibre_near C hrange hC hε
  · exact LiftedSpace.exists_fibre_near (hrange ▸ hy) hε
  · obtain ⟨C, hC⟩ := haxis y hy
    exact eq_of_axisFibre_near C hrange hC
  · exact LiftedSpace.eq_of_fibre_near (hrange ▸ hy)

end Hyperbolic.Branched
