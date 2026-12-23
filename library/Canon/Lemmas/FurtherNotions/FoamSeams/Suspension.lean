/-
A closed foam with two tetrahedral points.
-/
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherNotions.FoamSeams.Tetrahedron

/-!
# A closed foam with two tetrahedral points

The six arcs between four points of the sphere are shrunk to a point in both directions of time.
The set that they sweep out is the part of a round 3-sphere over the tetrahedral cone.  It has the
models of a foam at each of its points.

## Main results

* `FurtherNotions.FoamSeams.suspension`: the set.
* `FurtherNotions.FoamSeams.hasFoamModel_suspension`: its local models.
* `FurtherNotions.FoamSeams.hasLocalModel_suspension_apex`: its two tetrahedral points.
-/

open Set Filter Topology InstantonWeb
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace FurtherNotions.FoamSeams

/-- The points of the sphere of radius `1/4` about `(1/2, 0)` over the cone on the six arcs. -/
def suspension (v : Fin 4 → Space) (mid : Fin 4 → Fin 4 → Space) : Set SpaceTime :=
  {q | ((0 : ℝ), q.2) ∈ tetrahedralModel v mid ∧ (q.1 - 1 / 2) ^ 2 + ‖q.2‖ ^ 2 = 1 / 16}

variable {v : Fin 4 → Space} {mid : Fin 4 → Fin 4 → Space}

theorem time_mem_Icc_suspension {q : SpaceTime} (hq : q ∈ suspension v mid) :
    q.1 ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
  have := hq.2
  constructor <;> nlinarith [sq_nonneg ‖q.2‖]

/-- The cone is kept by positive multiples. -/
theorem smul_mem_tetrahedralModel_iff {r : ℝ} (hr : 0 < r) {x : Space} :
    ((0 : ℝ), r • x) ∈ tetrahedralModel v mid ↔ ((0 : ℝ), x) ∈ tetrahedralModel v mid := by
  have key {r : ℝ} (hr : 0 < r) {x : Space} (h : ((0 : ℝ), x) ∈ tetrahedralModel v mid) :
      ((0 : ℝ), r • x) ∈ tetrahedralModel v mid := by
    obtain ⟨-, j, k, hjk, s, t, u, hs, ht, hu, e⟩ := h
    refine ⟨rfl, j, k, hjk, r * s, r * t, r * u, by positivity, by positivity, by positivity, ?_⟩
    change r • x = _
    rw [show x = _ from e]
    module
  refine ⟨fun h => ?_, key hr⟩
  have := key (inv_pos.2 hr) h
  rwa [inv_smul_smul₀ hr.ne'] at this

/-- The cone on the arcs has the models of a foam at each of its points. -/
theorem hasFoamModel_tetrahedralModel (h : IsTetrahedralData v mid) {q : SpaceTime}
    (hq : q ∈ tetrahedralModel v mid) : HasFoamModel (tetrahedralModel v mid) q := by
  by_cases hn : ∃ i, ∃ r : ℝ, 0 ≤ r ∧ q.2 = r • v i
  · obtain ⟨i, r, hr, e⟩ := hn
    obtain rfl : q = (0, r • v i) := Prod.ext hq.1 e
    rcases hr.eq_or_lt with rfl | hr
    · refine Or.inr (Or.inr ⟨v, mid, h, ?_⟩)
      exact hasLocalModel_of_eventually (ContinuousLinearEquiv.refl ℝ SpaceTime)
        (.of_forall fun z => by simp [← Prod.zero_eq_mk])
    · exact Or.inr (Or.inl (hasLocalModel_seam_tetrahedral h i hr))
  · exact Or.inl (hasLocalModel_facet_tetrahedral h hq fun i r hr e => hn ⟨i, r, hr, e⟩)

/-- The suspension is compact. -/
theorem isCompact_suspension (h : IsTetrahedralData v mid) : IsCompact (suspension v mid) := by
  have hc : IsClosed {x : Space | ((0 : ℝ), x) ∈ tetrahedralModel v mid} := by
    have e : {x : Space | ((0 : ℝ), x) ∈ tetrahedralModel v mid} =
        ⋃ p ∈ {p : Fin 4 × Fin 4 | p.1 ≠ p.2}, sector v mid p.1 p.2 := by
      ext x
      simp [mem_tetrahedralModel]
    rw [e]
    exact (Set.toFinite _).isClosed_biUnion fun p hp => (isArc h hp).isClosed_arcSector
  refine Metric.isCompact_of_isClosed_isBounded ((hc.preimage continuous_snd).inter
    (isClosed_eq (by fun_prop) continuous_const)) ?_
  refine (Metric.isBounded_closedBall (x := (0 : SpaceTime)) (r := 1)).subset fun q hq => ?_
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  obtain ⟨a, b⟩ := time_mem_Icc_suspension hq
  refine max_le (by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith) ?_
  have := hq.2
  nlinarith [norm_nonneg q.2, sq_nonneg (q.1 - 1 / 2)]

/-- The suspension looks at each of its points like the cone at the point with the same place. -/
theorem hasLocalModel_suspension {q : SpaceTime} (hq : q ∈ suspension v mid) {S : Set SpaceTime}
    (hS : HasLocalModel (tetrahedralModel v mid) (0, q.2) S) :
    HasLocalModel (suspension v mid) q S := by
  -- coordinates in which the suspension is the cone
  obtain ⟨c, hc⟩ : ∃ c : ℝ, q.1 - 1 / 2 - c * ‖q.2‖ ^ 2 ≠ 0 := by
    by_cases h0 : q.1 - 1 / 2 = 0
    · refine ⟨1, ?_⟩
      have := hq.2
      rw [h0] at this ⊢
      intro e
      linarith
    · exact ⟨0, by simpa using h0⟩
  let f : SpaceTime → SpaceTime := fun z =>
    ((z.1 - 1 / 2) ^ 2 + ‖z.2‖ ^ 2 - 1 / 16, (1 + c * (z.1 - q.1)) • z.2)
  have hfq : f q = (0, q.2) := Prod.ext (sub_eq_zero.2 hq.2) (by simp [f])
  have hf : ContDiff ℝ ∞ f :=
    ((((contDiff_fst.sub contDiff_const).pow 2).add (contDiff_snd.norm_sq ℝ)).sub
      contDiff_const).prodMk
        ((contDiff_const.add (contDiff_const.mul (contDiff_fst.sub contDiff_const))).smul
          contDiff_snd)
  have hd : HasFDerivAt f _ q :=
    (((((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).sub_const (1 / 2)).pow 2).add
      (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).norm_sq).sub_const (1 / 16)).prodMk
        ((((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).sub_const q.1).const_mul c).const_add 1 |>.smul
          (hasFDerivAt_snd (𝕜 := ℝ) (p := q)))
  have key {L : SpaceTime →L[ℝ] SpaceTime} (hL : Function.Injective L) : Function.Bijective L :=
    ⟨hL, LinearMap.injective_iff_surjective.1 hL⟩
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ f q := by
    refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (.of_forall fun y => hf.contDiffAt) hd (key ((injective_iff_map_eq_zero _).2 fun z hz => ?_))
    have e1 := congrArg Prod.fst hz
    have e2 := congrArg Prod.snd hz
    simp at e1 e2
    rw [add_eq_zero_iff_eq_neg] at e2
    rw [e2, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at e1
    have h1 : z.1 = 0 := by
      refine (mul_eq_zero.1 (?_ : (q.1 - 1 / 2 - c * ‖q.2‖ ^ 2) * z.1 = 0)).resolve_left hc
      linear_combination e1 / 2
    exact Prod.ext h1 (by rw [e2, h1]; simp)
  have hX : ∀ᶠ z in 𝓝 q, z ∈ suspension v mid ↔ f z ∈ tetrahedralModel v mid := by
    have h1 : ∀ᶠ z : SpaceTime in 𝓝 q, 0 < 1 + c * (z.1 - q.1) := by
      have : Continuous fun z : SpaceTime => 1 + c * (z.1 - q.1) := by fun_prop
      exact this.continuousAt.eventually_const_lt (by simp)
    filter_upwards [h1] with z hz
    constructor
    · rintro ⟨hz1, hz2⟩
      have := (smul_mem_tetrahedralModel_iff hz).2 hz1
      exact ⟨sub_eq_zero.2 hz2, this.2⟩
    · rintro ⟨hz1, hz2⟩
      exact ⟨(smul_mem_tetrahedralModel_iff hz).1 ⟨rfl, hz2⟩, sub_eq_zero.1 hz1⟩
  exact hasLocalModel_comap hloc hX (by rwa [hfq])

/-- **The suspension has the models of a foam at each of its points.** -/
theorem hasFoamModel_suspension (h : IsTetrahedralData v mid) {q : SpaceTime}
    (hq : q ∈ suspension v mid) : HasFoamModel (suspension v mid) q := by
  rcases hasFoamModel_tetrahedralModel h hq.1 with h1 | ⟨d, hd, hne, h1⟩ | ⟨w, f, hw, h1⟩
  · exact Or.inl (hasLocalModel_suspension hq h1)
  · exact Or.inr (Or.inl ⟨d, hd, hne, hasLocalModel_suspension hq h1⟩)
  · exact Or.inr (Or.inr ⟨w, f, hw, hasLocalModel_suspension hq h1⟩)

/-- The points `(1/4, 0)` and `(3/4, 0)` of the suspension are tetrahedral points. -/
theorem hasLocalModel_suspension_apex {t : ℝ} (ht : t = 1 / 4 ∨ t = 3 / 4) :
    (t, (0 : Space)) ∈ suspension v mid ∧
      HasLocalModel (suspension v mid) (t, 0) (tetrahedralModel v mid) := by
  have hq : (t, (0 : Space)) ∈ suspension v mid := by
    refine ⟨⟨rfl, 0, 1, by decide, 0, 0, 0, le_rfl, le_rfl, le_rfl, by simp⟩, ?_⟩
    rcases ht with rfl | rfl <;> norm_num
  refine ⟨hq, hasLocalModel_suspension hq ?_⟩
  exact hasLocalModel_of_eventually (ContinuousLinearEquiv.refl ℝ SpaceTime)
    (.of_forall fun z => by simp [← Prod.zero_eq_mk])

end FurtherNotions.FoamSeams
