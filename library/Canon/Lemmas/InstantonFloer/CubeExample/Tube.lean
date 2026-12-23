/-
Tubes of one radius around the links and the completed surfaces of the example.
-/
import Canon.Lemmas.InstantonFloer.CubeExample.Saddle
import Canon.Lemmas.Manifold.ConeAnglePiMetric.Tube.ConeAngle
import Canon.Lemmas.Manifold.ConeAnglePiMetric.Tube.Locality
import Canon.Lemmas.Manifold.ConeAnglePiMetric.Tube.Product

/-!
# Tubes of the example

The links and the completed surfaces are closed regular zero sets.  The surfaces are cylinders
before the time `1/8` and after `7/8`, so one radius serves all their tubes.

## Main definitions and results

* `InstantonFloer.CubeExample.exampleRadius`: a radius at most `1/32`.
* `InstantonFloer.CubeExample.hasTube_exampleRadius`: it is one for all links and surfaces.
-/

open Set Filter Topology Metric WithLp
open scoped ContDiff

noncomputable section

namespace InstantonFloer.CubeExample

open Manifold.ConeTube

/-- A link lies in the closed ball of radius `2`. -/
theorem norm_le_two_of_mem_exampleSet {j : ZMod 3} {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ exampleSet j) : ‖p‖ ≤ 2 := by
  rcases hp with hp | hp
  · linarith [((mem_image_innerArcs j p).1 hp).1]
  · obtain ⟨τ, -, rfl | rfl⟩ := (mem_outerArcs_iff p).1 hp <;>
      [rw [norm_invPoint (arcPoint_ne_zero τ)];
       rw [norm_invPoint (halfTurn_arcPoint_ne_zero τ), norm_halfTurn]] <;>
    · have h := norm_sq_arcPoint τ
      have hb := bend_le (1 - τ ^ 2)
      have hm : max (1 - τ ^ 2) 0 ≤ 1 := max_le (by nlinarith) zero_le_one
      rw [inv_le_comm₀ (norm_pos_iff.2 (arcPoint_ne_zero τ)) two_pos]
      nlinarith [norm_nonneg (arcPoint τ)]

/-- Membership in the surface in space-time. -/
theorem mem_exampleTube {j : ZMod 3} {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3))} :
    z ∈ exampleTube j ↔ (z.fst, z.snd) ∈ exampleSurface j := Iff.rfl

/-- A link has a point. -/
theorem nonempty_exampleSet (j : ZMod 3) : (exampleSet j).Nonempty :=
  ⟨invPoint (arcPoint 0), Or.inr ((mem_outerArcs_iff _).2 ⟨0, by simp, .inl rfl⟩)⟩

/-- The completed surface is closed. -/
theorem isClosed_exampleSurface (j : ZMod 3) : IsClosed (exampleSurface j) := by
  refine IsClosed.union (IsClosed.inter (isClosed_le
    (f := fun x : ℝ × EuclideanSpace ℝ (Fin 3) => ‖x.2‖) (by fun_prop) continuous_const)
    (isClosed_eq (contDiff_turnEquation j).continuous continuous_const)) (isClosed_univ.prod ?_)
  refine ContinuousOn.preimage_isClosed_of_isClosed
    (f := fun p => ballEquation (0, invPoint p)) (s := {p | 1 ≤ ‖p‖}) (t := {0}) (fun p hp => ?_)
    (isClosed_le continuous_const continuous_norm) isClosed_singleton
  refine (contDiff_ballEquation.continuous.continuousAt.comp (continuousAt_const.prodMk
    (contDiffAt_invPoint ?_).continuousAt)).continuousWithinAt
  intro h0
  rw [mem_ofPred_eq, h0, norm_zero] at hp
  linarith

/-- A link is closed. -/
theorem isClosed_exampleSet (j : ZMod 3) : IsClosed (exampleSet j) := by
  have e : exampleSet j = (fun p => ((0 : ℝ), p)) ⁻¹' exampleSurface j :=
    Set.ext fun p => (mem_exampleSurface_of_le j (by norm_num) p).symm
  rw [e]
  exact (isClosed_exampleSurface j).preimage (by fun_prop)

/-- A link is a regular zero set. -/
theorem isRegularZeroSet_exampleSet (j : ZMod 3) : IsRegularZeroSet (exampleSet j) := by
  intro p hp
  have hx := (mem_exampleSurface_of_le j (by norm_num : (0 : ℝ) ≤ 1 / 8) p).2 hp
  obtain ⟨U, F, hU, hxU, hF, hiff, hs⟩ := exists_equation_exampleSurface j hx
  have hd := ((hF.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)).hasFDerivAt
  refine ⟨(fun q => ((0 : ℝ), q)) ⁻¹' U, fun q => F (0, q), hU.preimage (by fun_prop), hxU,
    hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn (mapsTo_preimage _ _),
    fun q hq => by rw [← mem_exampleSurface_of_le j (by norm_num : (0 : ℝ) ≤ 1 / 8), hiff _ hq],
    fun c => ?_⟩
  have h1 : HasDerivAt (fun r : ℝ => F (r, p)) (fderiv ℝ F (0, p) (1, 0)) 0 :=
    hd.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) p))
  have h2 : ∀ᶠ r in 𝓝 (0 : ℝ), F (r, p) = 0 := by
    filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8),
      (show Continuous fun r : ℝ => (r, p) by fun_prop).continuousAt.eventually_mem
        (hU.mem_nhds hxU)] with r hr hrU
    exact (hiff _ hrU).1 ((mem_exampleSurface_of_le j (le_of_lt hr) p).2 hp)
  have h0 : fderiv ℝ F (0, p) (1, 0) = 0 :=
    (h1.congr_of_eventuallyEq (h2.mono fun r hr => hr.symm)).unique (hasDerivAt_const (0 : ℝ) _)
  obtain ⟨⟨r, v⟩, hv⟩ := hs c
  have hq : HasFDerivAt (fun q => F (0, q)) _ p := hd.comp p (hasFDerivAt_prodMk_right 0 p)
  refine ⟨v, ?_⟩
  rw [hq.fderiv, ← hv,
    show ((r, v) : ℝ × EuclideanSpace ℝ (Fin 3)) = r • (1, 0) + (0, v) by simp, map_add, map_smul,
    h0, smul_zero, zero_add]
  rfl

/-- The completed surface is closed in space-time. -/
theorem isClosed_exampleTube (j : ZMod 3) : IsClosed (exampleTube j) :=
  (isClosed_exampleSurface j).preimage (prod_continuous_ofLp 2 _ _)

/-- The coordinates of a point of space-time are at most its distance. -/
theorem dist_coords_le (y z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3))) :
    |y.fst - z.fst| ≤ dist y z ∧ ‖y.snd - z.snd‖ ≤ dist y z := by
  rw [dist_eq_norm]
  have h := prod_norm_sq_eq_of_L2 (y - z)
  rw [sub_fst, sub_snd] at h
  constructor
  · rw [← Real.norm_eq_abs, ← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero]
    linarith [sq_nonneg ‖y.snd - z.snd‖]
  · rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero]
    linarith [sq_nonneg ‖y.fst - z.fst‖]

/-- There is a radius, at most `1/32`, of a tube around every link and every completed surface. -/
theorem exists_exampleRadius : ∃ ε ≤ (1 / 32 : ℝ),
    ∀ j, HasTube (exampleSet j) ε ∧ HasTube (exampleTube j) ε := by
  choose a ha ha' using fun j => exists_tube_of_isCompact (isRegularZeroSet_exampleSet j)
    (isClosed_exampleSet j) (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 3)
  have hC : IsCompact (toLp 2 '' (Icc (-1 : ℝ) 2 ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 3)) :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).image (prod_continuous_toLp 2 _ _)
  choose b hb hb' using fun j =>
    exists_tube_of_isCompact (isRegularZeroSet_exampleTube j) (isClosed_exampleTube j) hC
  obtain ⟨ε, hε, hle⟩ : ∃ ε, 0 < ε ∧ ε ≤ 1 / 32 ∧ ∀ j, ε ≤ a j ∧ ε ≤ b j := by
    refine ⟨Finset.univ.inf' Finset.univ_nonempty (fun j => min (1 / 32) (min (a j) (b j))),
      (Finset.lt_inf'_iff _).2 fun j _ => by simp [ha j, hb j],
      (Finset.inf'_le _ (Finset.mem_univ (0 : ZMod 3))).trans (min_le_left _ _), fun j => ?_⟩
    have := (Finset.inf'_le (fun j => min (1 / 32 : ℝ) (min (a j) (b j))) (Finset.mem_univ j)).trans
      (min_le_right _ _)
    exact ⟨this.trans (min_le_left _ _), this.trans (min_le_right _ _)⟩
  have link : ∀ j, HasTube (exampleSet j) ε := fun j => by
    refine ⟨hε, fun x hx => ha' j x ?_ (hx.trans_le (hle.2 j).1)⟩
    obtain ⟨y, hy, hd⟩ := (infDist_lt_iff (nonempty_exampleSet j)).1 hx
    rw [mem_closedBall_zero_iff]
    have := norm_le_two_of_mem_exampleSet hy
    linarith [norm_le_norm_add_norm_sub' x y, dist_eq_norm x y, hle.1]
  refine ⟨ε, hle.1, fun j => ⟨link j, hε, fun z hz => ?_⟩⟩
  have hne := nonempty_exampleSet
  have hS : (exampleTube j).Nonempty := by
    obtain ⟨p, hp⟩ := hne j
    exact ⟨toLp 2 ((0 : ℝ), p), (mem_exampleSurface_of_le j (by norm_num) p).2 hp⟩
  obtain ⟨y, hy, hd⟩ := (infDist_lt_iff hS).1 hz
  -- away from the middle times the surface is a cylinder
  have cyl : ∀ k, exampleTube j ∩ ball z 1 = {q | q.snd ∈ exampleSet k} ∩ ball z 1 →
      IsTubePoint (exampleTube j) z := fun k hk => by
    have hyk : y.snd ∈ exampleSet k :=
      (hk.subset ⟨hy, by rw [mem_ball, dist_comm]; linarith [hle.1]⟩).1
    set T := {q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)) | q.snd ∈ exampleSet k} with hTdef
    have hyT : y ∈ T := by rw [hTdef, mem_ofPred_eq]; exact hyk
    have hT : infDist z T < ε := lt_of_le_of_lt (infDist_le_dist_of_mem hyT) hd
    have hP := ((link k).prod (isClosed_exampleSet k) (hne k)).2 z hT
    exact (IsTubePoint.congr (S := exampleTube j)
      (T := T) (r := 1) hP hk ⟨y, hyT⟩ (by linarith [hle.1])).2
  have hiff : ∀ k, (∀ q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)), dist q z < 1 →
      (q ∈ exampleTube j ↔ q.snd ∈ exampleSet k)) →
      exampleTube j ∩ ball z 1 = {q | q.snd ∈ exampleSet k} ∩ ball z 1 := fun k h => by
    ext q
    exact and_congr_left fun hq => h q hq
  rcases lt_or_ge z.fst (-1) with h1 | h1
  · refine cyl j (hiff j fun q hq => mem_exampleTube.trans
      (mem_exampleSurface_of_le j (t := q.fst) ?_ q.snd))
    linarith [abs_le.1 ((dist_coords_le q z).1.trans hq.le)]
  rcases lt_or_ge 2 z.fst with h2 | h2
  · refine cyl (j - 1) (hiff _ fun q hq => mem_exampleTube.trans
      (mem_exampleSurface_of_ge j (t := q.fst) ?_ q.snd))
    linarith [abs_le.1 ((dist_coords_le q z).1.trans hq.le)]
  refine hb' j z ⟨(z.fst, z.snd), ⟨⟨h1, h2⟩, mem_closedBall_zero_iff.2 ?_⟩, rfl⟩
    (hz.trans_le (hle.2 j).2)
  have hy2 : ‖y.snd‖ ≤ 2 := by
    rcases mem_exampleTube.1 hy with h | h
    · exact (show ‖y.snd‖ ≤ 1 from h.1).trans one_le_two
    · exact norm_le_two_of_mem_exampleSet (j := j) (Or.inr h.2)
  linarith [norm_le_norm_add_norm_sub' z.snd y.snd, (dist_coords_le z y).2, hle.1]

/-- The radius of the tubes of the example. -/
def exampleRadius : ℝ := exists_exampleRadius.choose

/-- The radius is at most `1/32`. -/
theorem exampleRadius_le : exampleRadius ≤ 1 / 32 := exists_exampleRadius.choose_spec.1

/-- The radius is that of a tube around every link and every completed surface. -/
theorem hasTube_exampleRadius (j : ZMod 3) :
    HasTube (exampleSet j) exampleRadius ∧ HasTube (exampleTube j) exampleRadius :=
  exists_exampleRadius.choose_spec.2 j

end InstantonFloer.CubeExample
