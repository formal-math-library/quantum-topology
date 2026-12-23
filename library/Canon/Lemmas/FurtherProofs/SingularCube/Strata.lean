/-
The strata of the surface of all changes of a cube between two of its links.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Strata
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.Equations
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.Joined
import Canon.Lemmas.FurtherProofs.SingularCube.Realization
import Canon.Lemmas.FurtherProofs.SingularCube.SaddleArcs

/-!
# The strata between two links of a cube

Each point of the surface of all changes of a cube can be moved within the surface to any earlier
link: first to the boundary of the ball which contains it, at a fixed time, and then along a line.
Off the surface all points are joined.

## Main results

* `FurtherProofs.SingularCube.IsSaddleCube.exists_mem_totalSurface_iff`: the surface in a ball at
  a fixed time.
* `FurtherProofs.SingularCube.IsSaddleCube.mem_totalSurface_congr`: off the open balls the surface
  does not change.
* `FurtherProofs.SingularCube.SaddleCube.Realization.exists_mem_of_isClopenOnStratumAt`: between
  two links each component of a stratum reaches the earlier one.
* `FurtherProofs.SingularCube.SaddleCube.Realization.exists_mem_of_isCompact`: inside of a compact
  hypersurface each component of a stratum reaches it.
-/

open Metric Set Manifold Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.SingularCube

section Balls

open InstantonFloer.CubeExample

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {N : ℕ}
  {L : (Fin N → Fin 3) → Set Y} {φ : Fin N → EuclideanSpace ℝ (Fin 3) → Y}

/-- A point of the closed unit ball `i` lies in no other closed unit ball. -/
private theorem IsSaddleCube.eq_of_mem (h : IsSaddleCube L φ) {i j : Fin N}
    {q : EuclideanSpace ℝ (Fin 3)} (hq : ‖q‖ ≤ 1) (hj : φ i q ∈ φ j '' closedBall 0 1) : i = j := by
  by_contra hij
  refine disjoint_left.1 (h.disjoint hij) ⟨q, mem_closedBall_zero_iff.2 (by linarith), rfl⟩
    (image_mono (closedBall_subset_closedBall (by norm_num)) hj)

/-- The unit spheres of the balls meet no open unit ball. -/
private theorem IsSaddleCube.notMem_image_ball (h : IsSaddleCube L φ) {i : Fin N}
    {q : EuclideanSpace ℝ (Fin 3)} (hq : ‖q‖ = 1) (j : Fin N) : φ i q ∉ φ j '' ball 0 1 := by
  rintro ⟨r, hr, hrq⟩
  have hr1 : ‖r‖ < 1 := mem_ball_zero_iff.1 hr
  obtain rfl := h.eq_of_mem hq.le ⟨r, ball_subset_closedBall hr, hrq⟩
  have h1 := h.injOn i (mem_closedBall_zero_iff.2 (by linarith))
    (mem_closedBall_zero_iff.2 (by linarith)) hrq
  rw [h1, hq] at hr1
  exact lt_irrefl 1 hr1

/-- **At a fixed time** a ball shows a picture or a stage of a change. -/
theorem IsSaddleCube.exists_mem_totalSurface_iff (h : IsSaddleCube L φ) (m : ℕ) (i : Fin N)
    (t : ℝ) : ∃ (j : ZMod 3) (s : ℝ), ∀ q : EuclideanSpace ℝ (Fin 3), ‖q‖ ≤ 1 →
      ((t, φ i q) ∈ totalSurface m L φ ↔ turnEquation j (s, q) = 0) := by
  obtain ⟨a, ha⟩ | ⟨j, hj⟩ := exists_mem_restTimes_or m i t
  · refine ⟨(a : ℕ), 0, fun q hq => ?_⟩
    have h1 : (t, φ i q) ∈ stillRegion φ fun _ => a := fun k hk => by
      obtain rfl := h.eq_of_mem hq hk
      exact ha
    exact (h.mem_totalSurface_iff h1).trans (h.mem_iff _ i (by linarith))
  · refine ⟨_, _, fun q hq => h.apply_mem_totalSurface_iff (j := j) ⟨hj, q, ?_, rfl⟩ (by linarith)⟩
    exact mem_ball_zero_iff.2 (by linarith)

/-- **Off the open balls** the surface does not change. -/
theorem IsSaddleCube.mem_totalSurface_congr (h : IsSaddleCube L φ) {m : ℕ} {y : Y}
    (hy : ∀ i, y ∉ φ i '' ball 0 1) (s t : ℝ) :
    (s, y) ∈ totalSurface m L φ ↔ (t, y) ∈ totalSurface m L φ := by
  by_cases hb : ∃ i, y ∈ φ i '' closedBall 0 1
  · obtain ⟨i, q, hq, rfl⟩ := hb
    have h1 : 1 ≤ ‖q‖ := not_lt.1 fun h => hy i ⟨q, mem_ball_zero_iff.2 h, rfl⟩
    have h2 := mem_closedBall_zero_iff.1 hq
    obtain ⟨j, s', hs⟩ := h.exists_mem_totalSurface_iff m i s
    obtain ⟨k, t', ht⟩ := h.exists_mem_totalSurface_iff m i t
    rw [hs q h2, ht q h2, turnEquation_eq_zero_congr h1]
  · have h1 (s : ℝ) : (s, y) ∈ stillRegion φ fun _ => (0 : Fin (m + 1)) := fun i hi =>
      (hb ⟨i, hi⟩).elim
    rw [h.mem_totalSurface_iff (h1 s), h.mem_totalSurface_iff (h1 t)]

end Balls

/-- The region between two graphs is connected. -/
private theorem isPreconnected_between {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    {f g : Y → ℝ} (hf : Continuous f) (hg : Continuous g) (h : ∀ y, f y < g y) :
    IsPreconnected {p : ℝ × Y | f p.2 < p.1 ∧ p.1 < g p.2} := by
  have h1 : {p : ℝ × Y | f p.2 < p.1 ∧ p.1 < g p.2} =
      (fun r : ℝ × Y => (f r.2 + r.1 * (g r.2 - f r.2), r.2)) '' Ioo 0 1 ×ˢ univ := by
    ext ⟨t, y⟩
    have h2 := sub_pos.2 (h y)
    constructor
    · rintro ⟨h3, h4⟩
      refine ⟨((t - f y) / (g y - f y), y), ⟨⟨div_pos (sub_pos.2 h3) h2,
        (div_lt_one h2).2 (sub_lt_sub_right h4 _)⟩, trivial⟩, Prod.ext ?_ rfl⟩
      show f y + (t - f y) / (g y - f y) * (g y - f y) = t
      rw [div_mul_cancel₀ _ h2.ne', add_sub_cancel]
    · rintro ⟨⟨s, y'⟩, ⟨⟨h3, h4⟩, -⟩, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      constructor <;> dsimp only <;> nlinarith
  rw [h1]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

open Orbifold OrbifoldSpace

variable {N m : ℕ} {X : SaddleCube N}

/-- **Between two links** each component of a stratum reaches the earlier one. -/
theorem SaddleCube.Realization.exists_mem_of_isClopenOnStratumAt (R : X.Realization m)
    {v w : Fin N → Fin (m + 1)} (hvw : w < v) {a b ε : ℝ} (ha : |a| < 1) (hb : |b| ≤ 1)
    (hε : a < ε) {V : Set (ConeManifold (R.equations.surface X.isSaddleCube m))}
    (hV : ∀ p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, R.graph v p.2 + a < p.1 →
      p.1 < R.graph w p.2 + b →
        IsClopenOnStratumAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) V p)
    {p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hp : p ∈ V) (hp₁ : R.graph v p.2 + a < p.1)
    (hp₂ : p.1 < R.graph w p.2 + b) :
    ∃ q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, q ∈ V ∧ R.graph v q.2 + a < q.1 ∧
      q.1 < R.graph v q.2 + ε ∧ q.1 < R.graph w q.2 + b := by
  let D := R.equations.surface X.isSaddleCube m
  let U : Set (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    {q | R.graph v q.2 + a < q.1 ∧ q.1 < R.graph w q.2 + b}
  have hg (u : Fin N → Fin (m + 1)) : Continuous (R.graph u) := (R.graph u).contMDiff.continuous
  have hgw (y) : R.graph v y + a < R.graph w y + b := by
    linarith [R.graph_add_two_le v w hvw y, (abs_lt.1 ha).2, (abs_le.1 hb).1]
  have hD : singularSet 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) = D.zeros :=
    ConeManifold.singularSet_eq
  -- connected parts of the strata
  have key {p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hp : p ∈ V)
      {A : Set (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hA : IsPreconnected A) (hAU : A ⊆ U)
      (hpA : p ∈ A) (hAD : ∀ y ∈ A, y ∈ D.zeros ↔ p ∈ D.zeros) : ∀ y ∈ A, y ∈ V :=
    ConeManifold.isLocallyDouble.subset_of_isPreconnected (X := ConeManifold D) hA
      (fun y hy => hV y (hAU hy).1 (hAU hy).2) hpA hp fun y hy =>
        (Set.ext_iff.1 hD y).trans ((hAD y hy).trans (Set.ext_iff.1 hD p).symm)
  -- points off the open balls move along lines
  have line {t : ℝ} {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hp : (t, y) ∈ V)
      (hU : (t, y) ∈ U) (hy : ∀ i, y ∉ X.ball i '' Metric.ball 0 1) :
      ∃ q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, q ∈ V ∧ R.graph v q.2 + a < q.1 ∧
        q.1 < R.graph v q.2 + ε ∧ q.1 < R.graph w q.2 + b := by
    obtain ⟨s, hs, hs'⟩ := exists_between (lt_min hU.1 (add_lt_add_right hε (R.graph v y)))
    have hst : s < t := hs'.trans_le (min_le_left _ _)
    refine ⟨(s, y), key hp (A := (fun s => (s, y)) '' Ioc (R.graph v y + a) t)
      (isPreconnected_Ioc.image _ (by fun_prop)) ?_ ⟨t, ⟨hU.1, le_rfl⟩, rfl⟩ ?_ _
      ⟨s, ⟨hs, hst.le⟩, rfl⟩, hs, hs'.trans_le (min_le_right _ _), hst.trans hU.2⟩
    · rintro _ ⟨r, hr, rfl⟩
      exact ⟨hr.1, hr.2.trans_lt hU.2⟩
    · rintro _ ⟨r, hr, rfl⟩
      exact X.isSaddleCube.mem_totalSurface_congr hy r t
  by_cases hpD : p ∈ D.zeros
  · by_cases hb : ∃ i, p.2 ∈ X.ball i '' Metric.ball 0 1
    · -- points in an open ball move to its boundary at a fixed time
      obtain ⟨t, _⟩ := p
      obtain ⟨i, q, hq, rfl⟩ := hb
      have hq1 := (mem_ball_zero_iff.1 hq).le
      obtain ⟨j, s, hs⟩ := X.isSaddleCube.exists_mem_totalSurface_iff m i t
      obtain ⟨A, hA1, hA, hqA, hA0, q', hq'A, hq'⟩ :=
        exists_isPreconnected_turnEquation j hq1 ((hs q hq1).1 hpD)
      have hgr (u : Fin N → Fin (m + 1)) {a} (ha : a ∈ closedBall 0 1) :
          R.graph u (X.ball i a) = innerLevel u i :=
        (R.eventually_graph_eq_innerLevel u i).self_of_nhdsSet _ ⟨a, ha, rfl⟩
      have hAU : (fun a => (t, X.ball i a)) '' A ⊆ U := by
        rintro _ ⟨a, ha, rfl⟩
        have h1 := hgr v (hA1 ha)
        have h2 := hgr w (hA1 ha)
        rw [hgr v (hA1 hqA)] at hp₁
        rw [hgr w (hA1 hqA)] at hp₂
        exact ⟨by rwa [h1], by rwa [h2]⟩
      refine line (key hp (hA.image (fun a => (t, X.ball i a)) ?_) hAU ⟨q, hqA, rfl⟩ ?_ _
        ⟨q', hq'A, rfl⟩) (hAU ⟨q', hq'A, rfl⟩) (X.isSaddleCube.notMem_image_ball hq')
      · exact (continuous_const.prodMk
          (X.isSaddleCube.isLocalDiffeomorph i).contMDiff.continuous).continuousOn
      · rintro _ ⟨a, ha, rfl⟩
        exact iff_of_true ((hs a (mem_closedBall_zero_iff.1 (hA1 ha))).2 (hA0 a ha)) hpD
    · exact line hp ⟨hp₁, hp₂⟩ fun i hi => hb ⟨i, hi⟩
  · -- the surface does not separate
    have hfin : 2 ≤ finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) := by
      rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin]
      norm_num
    have h1 := isSlight_of_forall_isSubmanifoldAt hfin D.isSubmanifoldAt
    have hv (c : ℝ) : Continuous fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      R.graph v q.2 + c := ((hg v).comp continuous_snd).add continuous_const
    have hw : Continuous fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => R.graph w q.2 + b :=
      ((hg w).comp continuous_snd).add continuous_const
    have hUo : IsOpen U := (isOpen_lt (hv a) continuous_fst).inter (isOpen_lt continuous_fst hw)
    have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      Subtype.preconnectedSpace (isPreconnected_sphere (by
        rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
        norm_num) 0 1)
    have hUc : IsPreconnected U := isPreconnected_between ((hg v).add continuous_const)
      ((hg w).add continuous_const) hgw
    obtain ⟨t, ht, ht'⟩ := exists_between (lt_min (hgw p.2) (add_lt_add_right hε (R.graph v p.2)))
    obtain ⟨q, ⟨hq, hq'⟩, hqD⟩ := h1.dense_compl.inter_open_nonempty
      (U ∩ {q | q.1 < R.graph v q.2 + ε}) (hUo.inter (isOpen_lt continuous_fst (hv ε)))
      ⟨(t, p.2), ⟨ht, ht'.trans_le (min_le_left _ _)⟩, ht'.trans_le (min_le_right _ _)⟩
    exact ⟨q, key hp (h1.isPreconnected_diff hUo hUc) sdiff_subset ⟨⟨hp₁, hp₂⟩, hpD⟩
      (fun y hy => iff_of_false hy.2 hpD) q ⟨hq, hqD⟩, hq.1, hq', hq.2⟩

/-- **Inside of a compact hypersurface** each component of a stratum reaches it. -/
theorem SaddleCube.Realization.exists_mem_of_isCompact (R : X.Realization m)
    {τ : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ} (hτ : Continuous τ)
    (hc : IsCompact {p | τ p ≤ 0}) {δ : ℝ} (hδ : 0 < δ)
    {V : Set (ConeManifold (R.equations.surface X.isSaddleCube m))}
    (hV : ∀ p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, τ p < δ →
      IsClopenOnStratumAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) V p)
    {p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hp : p ∈ V) (hpτ : τ p < δ) :
    ∃ q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, q ∈ V ∧ |τ q| < δ := by
  let D := R.equations.surface X.isSaddleCube m
  have hD : singularSet 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) = D.zeros :=
    ConeManifold.singularSet_eq
  by_contra! h
  -- otherwise the part of `V` inside is open and closed in all strata
  let B : Set (ConeManifold D) := {q | q ∈ V ∧ τ q < δ}
  have hB0 {q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hq : q ∈ B) : τ q ≤ 0 := by
    by_contra! h1
    exact (h q hq.1).not_gt (by rw [abs_of_pos h1]; exact hq.2)
  have hB : IsClopenOnStrata 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) B := fun q => by
    rcases lt_or_ge (τ q) δ with hq | hq
    · exact (hV q hq).congr ((hτ.continuousAt.eventually_lt continuousAt_const hq).mono
        fun y hy => (and_iff_left hy).symm)
    · exact isClopenOnStratumAt ((continuousAt_const.eventually_lt hτ.continuousAt
        (hδ.trans_le hq)).mono fun y hy => iff_of_false (fun h1 => (hB0 h1).not_gt hy)
          fun h1 => h1.2.not_ge hq)
  have key {p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hp : p ∈ B)
      {A : Set (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hA : IsPreconnected A)
      (hpA : p ∈ A) (hAD : ∀ y ∈ A, y ∈ D.zeros ↔ p ∈ D.zeros) : ∀ y ∈ A, y ∈ B :=
    ConeManifold.isLocallyDouble.subset_of_isPreconnected (X := ConeManifold D) hA
      (fun y _ => hB y) hpA hp fun y hy =>
        (Set.ext_iff.1 hD y).trans ((hAD y hy).trans (Set.ext_iff.1 hD p).symm)
  obtain ⟨T, hT⟩ := (hc.image continuous_fst).bddAbove
  have hTB {t : ℝ} (ht : T < t) (y) : (t, y) ∉ B := fun h1 => (hT ⟨_, hB0 h1, rfl⟩).not_gt ht
  have line {t : ℝ} {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hp : (t, y) ∈ B)
      (hy : ∀ i, y ∉ X.ball i '' Metric.ball 0 1) : False :=
    hTB (lt_add_one T) y (key hp (isPreconnected_range (f := fun s => (s, y)) (by fun_prop))
      ⟨t, rfl⟩ (by
        rintro _ ⟨r, rfl⟩
        exact X.isSaddleCube.mem_totalSurface_congr hy r t) _ ⟨T + 1, rfl⟩)
  by_cases hpD : p ∈ D.zeros
  · by_cases hb : ∃ i, p.2 ∈ X.ball i '' Metric.ball 0 1
    · obtain ⟨t, _⟩ := p
      obtain ⟨i, q, hq, rfl⟩ := hb
      have hq1 := (mem_ball_zero_iff.1 hq).le
      obtain ⟨j, s, hs⟩ := X.isSaddleCube.exists_mem_totalSurface_iff m i t
      obtain ⟨A, hA1, hA, hqA, hA0, q', hq'A, hq'⟩ :=
        exists_isPreconnected_turnEquation j hq1 ((hs q hq1).1 hpD)
      refine line (key ⟨hp, hpτ⟩ (hA.image (fun a => (t, X.ball i a)) ?_) ⟨q, hqA, rfl⟩ ?_ _
        ⟨q', hq'A, rfl⟩) (X.isSaddleCube.notMem_image_ball hq')
      · exact (continuous_const.prodMk
          (X.isSaddleCube.isLocalDiffeomorph i).contMDiff.continuous).continuousOn
      · rintro _ ⟨a, ha, rfl⟩
        exact iff_of_true ((hs a (mem_closedBall_zero_iff.1 (hA1 ha))).2 (hA0 a ha)) hpD
    · exact line ⟨hp, hpτ⟩ fun i hi => hb ⟨i, hi⟩
  · have hfin : 2 ≤ finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) := by
      rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin]
      norm_num
    have h1 := isSlight_of_forall_isSubmanifoldAt hfin D.isSubmanifoldAt
    have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      Subtype.preconnectedSpace (isPreconnected_sphere (by
        rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
        norm_num) 0 1)
    obtain ⟨q, hq, hqD⟩ := h1.dense_compl.inter_open_nonempty (Ioi T ×ˢ univ)
      (isOpen_Ioi.prod isOpen_univ) ⟨(T + 1, p.2), lt_add_one T, trivial⟩
    exact hTB hq.1 q.2 (key ⟨hp, hpτ⟩ (h1.isPreconnected_diff isOpen_univ isPreconnected_univ)
      ⟨trivial, hpD⟩ (fun y hy => iff_of_false hy.2 hpD) q ⟨trivial, hqD⟩)

end FurtherProofs.SingularCube
