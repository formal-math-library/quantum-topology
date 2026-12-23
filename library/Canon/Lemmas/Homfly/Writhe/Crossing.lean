/-
The writhes of the three framed links of a crossing relation.
-/
import Canon.Lemmas.Homfly.Writhe.CrossingEdges
import Canon.Lemmas.Homfly.Writhe.CrossingPictures
import Canon.Lemmas.Homfly.Writhe.LocalChange

/-!
# The writhe at a crossing

Resolving a positive crossing lowers the writhe by one, resolving a negative one raises it by
one.

## Main results

* `Homfly.writhe_sub_of_positiveCrossing`: the positive crossing against the smoothing.
* `Homfly.writhe_sub_of_negativeCrossing`: the negative crossing against the smoothing.
-/

noncomputable section

namespace Homfly

open Set Function Filter Skein GaussLinking
open Knot (coords3 coords3_apply coords3_injective mirrorMap mirrorMap_apply)
open Knot.BallCurve (vec)
open scoped ContDiff Topology

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

namespace Writhe

/-- The pushed strands of the crossing are the edges at that distance. -/
theorem edge_crossArcs (a : ℝ) : edge crossArcs crossNormal a = crossEdge (-a) := by
  funext r v
  fin_cases r <;>
    simp [edge, crossArcs, crossNormal, crossEdge, Knot.overArc, Knot.underArc,
      AxisStrands.toLp_eq_vec, coords3_apply]

/-- Where a pushed strand of the smoothing lies. -/
theorem smooth_push_cases {a t : ℝ} (ha : |a| < 1 / 2) (r : Fin 2) :
    ∃ X Y : ℝ, coords3 (smoothArcs r t + a • normalField smoothArcs verticalField r t) = (X, Y, 0) ∧
      ((|t| ≤ 2 ∧ |X| < 3 ∧ |Y| < 3) ∨
        (2 < |t| ∧ ((X = t ∧ |Y| = |a|) ∨ (|X| = |a| ∧ Y = t)))) := by
  rcases le_or_gt |t| 2 with ht | ht
  · obtain ⟨p, q, hpq, hN, -⟩ := normalField_smoothArcs r t
    have hp : |p| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg q])
    have hq : |q| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg p])
    have hb : ∀ x k : ℝ, |x| ≤ |t| + smoothAbs t → |k| ≤ 1 → |x / 2 + a * k| < 3 := by
      intro x k hx hk
      have := smoothAbs_le t
      calc |x / 2 + a * k| ≤ |x / 2| + |a * k| := abs_add_le _ _
        _ < 3 := by
          rw [abs_div, abs_two, abs_mul]
          nlinarith [abs_nonneg a, abs_nonneg k]
    have h1 : |t - smoothAbs t| ≤ |t| + smoothAbs t :=
      (abs_sub _ _).trans_eq (by rw [abs_of_pos (smoothAbs_pos t)])
    have h2 : |t + smoothAbs t| ≤ |t| + smoothAbs t :=
      (abs_add_le _ _).trans_eq (by rw [abs_of_pos (smoothAbs_pos t)])
    fin_cases r
    · refine ⟨_, _, ?_, Or.inl ⟨ht, hb _ p h1 hp, hb _ q h2 hq⟩⟩
      simp_all [smoothArcs_apply, coords3_apply]
    · refine ⟨_, _, ?_, Or.inl ⟨ht, hb _ p h2 hp, hb _ q h1 hq⟩⟩
      simp_all [smoothArcs_apply, coords3_apply]
  · rcases lt_abs.1 ht with h | h
    · have e := (smoothAbs_outer (t := t)).1 (by linarith)
      have f := (normalField_smoothArcs_outer (t := t)).1 (by linarith)
      fin_cases r
      · exact ⟨a, t, by simp [smoothArcs_apply, e.1, f.1, coords3_apply],
          Or.inr ⟨ht, Or.inr ⟨rfl, rfl⟩⟩⟩
      · exact ⟨t, -a, by simp [smoothArcs_apply, e.1, f.2, coords3_apply],
          Or.inr ⟨ht, Or.inl ⟨rfl, abs_neg a⟩⟩⟩
    · have e := (smoothAbs_outer (t := t)).2 (by linarith)
      have f := (normalField_smoothArcs_outer (t := t)).2 (by linarith)
      fin_cases r
      · exact ⟨t, -a, by simp [smoothArcs_apply, e.1, f.1, coords3_apply],
          Or.inr ⟨ht, Or.inl ⟨rfl, abs_neg a⟩⟩⟩
      · exact ⟨a, t, by simp [smoothArcs_apply, e.1, f.2, coords3_apply],
          Or.inr ⟨ht, Or.inr ⟨rfl, rfl⟩⟩⟩

/-- The pushed strands of the smoothing stay in the plane of the cube and meet its faces at their
ends. -/
theorem smooth_edge_bounds {a : ℝ} (ha : |a| < 1 / 2) (r : Fin 2) :
    (∀ v, (edge smoothArcs (normalField smoothArcs verticalField) a r v).2.2 = 0) ∧
    (∀ v ∈ Icc (0 : ℝ) 1, edge smoothArcs (normalField smoothArcs verticalField) a r v ∈ cube) ∧
    (∀ v ∈ Ioo (0 : ℝ) 1, max |(edge smoothArcs (normalField smoothArcs verticalField) a r v).1|
      |(edge smoothArcs (normalField smoothArcs verticalField) a r v).2.1| < 3) ∧
    ∀ v, v = 0 ∨ v = 1 → max |(edge smoothArcs (normalField smoothArcs verticalField) a r v).1|
      |(edge smoothArcs (normalField smoothArcs verticalField) a r v).2.1| = 3 := by
  refine ⟨fun v => ?_, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩ <;>
    obtain ⟨X, Y, e, h⟩ := smooth_push_cases (t := -3 + 6 * v) ha r <;> simp only [edge, e]
  · refine ⟨?_, ?_, by norm_num⟩ <;>
      have hv' : |-3 + 6 * v| ≤ 3 := abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩ <;>
      rcases h with ⟨-, hX, hY⟩ | ⟨-, ⟨rfl, hY⟩ | ⟨hX, rfl⟩⟩ <;> linarith
  · have hv' : |-3 + 6 * v| < 3 := abs_lt.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩
    rcases h with ⟨-, hX, hY⟩ | ⟨-, ⟨rfl, hY⟩ | ⟨hX, rfl⟩⟩ <;> rw [max_lt_iff] <;>
      constructor <;> linarith
  · have hv' : |-3 + 6 * v| = 3 := by rcases hv with rfl | rfl <;> norm_num
    rcases h with ⟨h, -⟩ | ⟨-, ⟨rfl, hY⟩ | ⟨hX, rfl⟩⟩
    · linarith
    · rw [max_eq_left (by linarith), hv']
    · rw [max_eq_right (by linarith), hv']

/-- For small amounts the pushed smoothing is an inside pair and its closures do not link. -/
theorem eventually_smooth_closureLinking : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    IsInsidePair (edge smoothArcs (normalField smoothArcs verticalField) (-ε))
      (edge smoothArcs (normalField smoothArcs verticalField) ε) ∧
    closureLinking smoothArcs (normalField smoothArcs verticalField) ε = 0 := by
  have hind : ∀ r, ∀ x ∈ Icc (-3 : ℝ) 3, LinearIndependent ℝ
      ![deriv (smoothArcs r) x, normalField smoothArcs verticalField r x] := by
    intro r x hx
    obtain ⟨p, q, hpq, hN, horth⟩ := normalField_smoothArcs r x
    rw [hN, LinearIndependent.pair_iff' (isPicture_smoothArcs.deriv_ne r x hx)]
    intro a e
    rw [← e, inner_smul_right, mul_eq_zero, inner_self_eq_zero] at horth
    rcases horth with rfl | h
    · rw [zero_smul, ← Knot.BallCurve.vec_zero, Knot.BallCurve.vec_eq_iff] at e
      obtain ⟨rfl, rfl, -⟩ := e
      norm_num at hpq
    · exact isPicture_smoothArcs.deriv_ne r x hx h
  filter_upwards [isPicture_smoothArcs.eventually_push_ne contDiff_normalField_smoothArcs hind,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hne hε
  have hp : |-ε| < 1 / 2 := by rw [abs_neg, abs_of_pos hε.1]; exact hε.2
  have hn : |ε| < 1 / 2 := by rw [abs_of_pos hε.1]; exact hε.2
  have hc : ∀ a r, ContDiff ℝ 2 (edge smoothArcs (normalField smoothArcs verticalField) a r) := by
    intro a r
    exact coords3.contDiff.comp ((((isPicture_smoothArcs.contDiff r).of_le (by norm_cast)).add
      (((contDiff_normalField_smoothArcs r).of_le (by norm_cast)).const_smul a)).comp
        (contDiff_const.add (contDiff_const.mul contDiff_id)))
  have hx : ∀ v ∈ Icc (0 : ℝ) 1, -3 + 6 * v ∈ Icc (-3 : ℝ) 3 := fun v hv =>
    ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hne' : ∀ r r', ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      edge smoothArcs (normalField smoothArcs verticalField) (-ε) r u ≠
        edge smoothArcs (normalField smoothArcs verticalField) ε r' v :=
    fun r r' u hu v hv e => hne r r' _ (hx u hu) _ (hx v hv) (coords3_injective e)
  have h01 : ∀ u : ℝ, u = 0 ∨ u = 1 → u ∈ Icc (0 : ℝ) 1 := by rintro u (rfl | rfl) <;> simp
  have hJ : IsInsidePair (edge smoothArcs (normalField smoothArcs verticalField) (-ε))
      (edge smoothArcs (normalField smoothArcs verticalField) ε) := by
    refine ⟨hc _, hc _, fun r v hv => ⟨(smooth_edge_bounds hp r).2.1 v hv, ?_⟩,
      fun r v hv => ⟨(smooth_edge_bounds hn r).2.1 v hv, ?_⟩,
      fun r => (smooth_edge_bounds hp r).2.2.1, fun r => (smooth_edge_bounds hn r).2.2.1,
      fun r v hv => ⟨(smooth_edge_bounds hp r).1 v, (smooth_edge_bounds hp r).2.2.2 v hv⟩,
      fun r v hv => ⟨(smooth_edge_bounds hn r).1 v, (smooth_edge_bounds hn r).2.2.2 v hv⟩,
      hne', fun r r' u v hu hv h => ?_⟩
    · rw [(smooth_edge_bounds hp r).1 v]; simp
    · rw [(smooth_edge_bounds hn r).1 v]; simp
    · simp only [Prod.mk.injEq] at h
      exact hne' r r' u (h01 u hu) v (h01 v hv) (Prod.ext h.1 (Prod.ext h.2
        (((smooth_edge_bounds hp r).1 u).trans ((smooth_edge_bounds hn r').1 v).symm)))
  exact ⟨hJ, gaussLinking_closure_eq_zero_of_planar (Φ := id) contDiff_id (injOn_id _) hJ
    (fun r v _ => (smooth_edge_bounds hp r).1 v) fun r v _ => (smooth_edge_bounds hn r).1 v⟩

/-- **The crossing against the smoothing.** Curves showing the positive crossing have writhe one
more than curves that show the smoothing and agree with them outside. -/
theorem writhe_sub_eq_one {n n' : ℕ} {c N : Fin n → ℝ → R3} {c' N' : Fin n' → ℝ → R3}
    (h : IsFramed c N) (h' : IsFramed c' N') (hs : Shows crossArcs crossNormal c N)
    (hs' : Shows smoothArcs (normalField smoothArcs verticalField) c' N')
    (hag : Agree c N c' N') (hag' : Agree c' N' c N) : writhe c N - writhe c' N' = 1 := by
  have hM : ∀ r, ContDiff ℝ ∞ (crossNormal r) := fun r => by
    fin_cases r <;> exact contDiff_const
  have hev := eventually_bandLinking_sub h h' isPicture_crossArcs isPicture_smoothArcs hM hs hs'
    hag hag' (Equiv.refl _) (Equiv.swap 0 1) smoothArcs_ends.1 smoothArcs_ends.2
    contDiff_normalField_smoothArcs
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) (1 / 4) := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨ε, hε, h1, h2, ⟨h3, h4⟩, h5⟩ := (hsmall.and
    (h.eventually_bandLinking.and (h'.eventually_bandLinking.and
      (eventually_smooth_closureLinking.and hev)))).exists
  have hJ := isInsidePair_crossEdge hε.1 hε.2.le
  have e := h5 (by rwa [edge_crossArcs, edge_crossArcs, neg_neg]) h3
  rw [h1, h2, h4, closureLinking, edge_crossArcs, edge_crossArcs, neg_neg,
    gaussLinking_crossEdge hε.1 hε.2.le] at e
  have e' : (4 * Real.pi) * ((writhe c N : ℝ) - writhe c' N') = 4 * Real.pi * 1 := by linarith
  exact_mod_cast mul_left_cancel₀ (by positivity) e'

/-- Mirrored pictures are shown by the mirrored curves. -/
theorem Shows.mirror {n : ℕ} {β M : Fin 2 → ℝ → R3} {c N : Fin n → ℝ → R3}
    (hs : Shows β M c N) (hβ : ∀ r, Differentiable ℝ (β r)) (hc : ∀ j, Differentiable ℝ (c j)) :
    Shows (fun r t => mirrorMap (β r t)) (fun r t => mirrorMap (M r t))
      (fun j t => mirrorMap (c j t)) fun j t => mirrorMap (N j t) := by
  constructor
  · intro j u hu
    obtain ⟨r, x, hx, e⟩ := hs.mem j u (by
      simpa [Knot.mirrorMap_mirrorMap] using Knot.mirrorMap_mem_standardBall hu)
    exact ⟨r, x, hx, congrArg mirrorMap e⟩
  · intro r x hx
    obtain ⟨j, u, e, ⟨p, hp, e'⟩, e''⟩ := hs.exists_eq r x hx
    refine ⟨j, u, congrArg mirrorMap e, ⟨p, hp, ?_⟩, congrArg mirrorMap e''⟩
    have d1 := (mirrorMap.hasFDerivAt.comp_hasDerivAt u (hc j u).hasDerivAt).deriv
    have d2 := (mirrorMap.hasFDerivAt.comp_hasDerivAt x (hβ r x).hasDerivAt).deriv
    exact d1.trans ((congrArg mirrorMap e').trans ((map_smul mirrorMap _ _).trans
      (congrArg (p • ·) d2.symm)))

/-- Mirrored curves agree outside the cube if the curves do. -/
theorem Agree.mirror {n n' : ℕ} {c N : Fin n → ℝ → R3} {c' N' : Fin n' → ℝ → R3}
    (ha : Agree c N c' N') (hc : ∀ j, Differentiable ℝ (c j))
    (hc' : ∀ j, Differentiable ℝ (c' j)) :
    Agree (fun j t => mirrorMap (c j t)) (fun j t => mirrorMap (N j t))
      (fun j t => mirrorMap (c' j t)) fun j t => mirrorMap (N' j t) := by
  intro j u hu
  obtain ⟨j', u', e, ⟨p, hp, e'⟩, e''⟩ := ha j u fun h => hu (Knot.mirrorMap_mem_standardBall h)
  refine ⟨j', u', congrArg mirrorMap e, ⟨p, hp, ?_⟩, congrArg mirrorMap e''⟩
  have d1 := (mirrorMap.hasFDerivAt.comp_hasDerivAt u (hc j u).hasDerivAt).deriv
  have d2 := (mirrorMap.hasFDerivAt.comp_hasDerivAt u' (hc' j' u').hasDerivAt).deriv
  exact d1.trans ((congrArg mirrorMap e').trans ((map_smul mirrorMap _ _).trans
    (congrArg (p • ·) d2.symm)))

end Writhe

variable {F : Set ℂ} {φ : R3 → R3} {T T₀ : FramedCurves}

/-- **Resolving a positive crossing** lowers the writhe by one. -/
theorem writhe_sub_of_positiveCrossing (hφ : IsOrientedBall (Manifold.Orientation.euclidean 3) φ)
    (hT : IsSurfaceTangle F ∅ ∅ T) (hT₀ : IsSurfaceTangle F ∅ ∅ T₀)
    (h : ShowsPicture φ positiveCrossing T) (h₀ : ShowsPicture φ orientedSmoothing T₀)
    (ha : AgreeOff φ T T₀) : T.writhe - T₀.writhe = 1 := by
  obtain ⟨J, hJ, he, hd⟩ := exists_slide_chart hφ
  rw [← writhe_mapCurves hT hJ, ← writhe_mapCurves hT₀ hJ]
  have g := isSurfaceTangle_mapCurves hT hJ
  have g₀ := isSurfaceTangle_mapCurves hT₀ hJ
  have hag := agreeOff_mapCurves hJ he hT hT₀ ha
  rw [FramedCurves.writhe, FramedCurves.writhe, ← Writhe.writhe_sideNormal g.isFramed,
    ← Writhe.writhe_sideNormal g₀.isFramed]
  refine Writhe.writhe_sub_eq_one g.isFramed.sideNormal g₀.isFramed.sideNormal ?_ ?_
    (agree_of_agreeOff g g₀ hag) (agree_of_agreeOff g₀ g hag.symm)
  · exact Writhe.normalField_crossArcs ▸ shows_of_showsPicture g
      (β := Writhe.crossArcs) (f := Writhe.verticalField) Writhe.crossArcs_mem_iff
      (showsPicture_mapCurves hJ he hT hd h)
  · exact shows_of_showsPicture g₀ (β := Writhe.smoothArcs) (f := Writhe.verticalField)
      Writhe.smoothArcs_mem_iff (showsPicture_mapCurves hJ he hT₀ hd h₀)

/-- **Resolving a negative crossing** raises the writhe by one. -/
theorem writhe_sub_of_negativeCrossing (hφ : IsOrientedBall (Manifold.Orientation.euclidean 3) φ)
    (hT : IsSurfaceTangle F ∅ ∅ T) (hT₀ : IsSurfaceTangle F ∅ ∅ T₀)
    (h : ShowsPicture φ negativeCrossing T) (h₀ : ShowsPicture φ orientedSmoothing T₀)
    (ha : AgreeOff φ T T₀) : T.writhe - T₀.writhe = -1 := by
  obtain ⟨J, hJ, he, hd⟩ := exists_slide_chart hφ
  rw [← writhe_mapCurves hT hJ, ← writhe_mapCurves hT₀ hJ]
  have g := isSurfaceTangle_mapCurves hT hJ
  have g₀ := isSurfaceTangle_mapCurves hT₀ hJ
  have hag := agreeOff_mapCurves hJ he hT hT₀ ha
  rw [FramedCurves.writhe, FramedCurves.writhe, ← Writhe.writhe_sideNormal g.isFramed,
    ← Writhe.writhe_sideNormal g₀.isFramed]
  have hR : ∀ p, coords3 ((mirrorMap : R3 →L[ℝ] R3) p) = GaussLinking.reflection (coords3 p) :=
    fun p => by simp [mirrorMap_apply, GaussLinking.reflection_apply, coords3_apply]
  have hm : ∀ {n : ℕ} {c v : Fin n → ℝ → R3}, Writhe.IsFramed c v →
      Writhe.IsFramed (fun i t => mirrorMap (c i t)) fun i t => mirrorMap (v i t) := fun hf => by
    have hd' : ∀ p, fderiv ℝ (mirrorMap : R3 → R3) p = (mirrorMap : R3 →L[ℝ] R3) :=
      fun p => mirrorMap.fderiv
    have e := hf.map mirrorMap.contDiff mirrorMap.injective fun p => by
      rw [hd']; exact mirrorMap.injective
    simp only [hd'] at e
    exact e
  have hfl : ∀ (r : Fin 2) (t : ℝ), mirrorMap (Writhe.crossNormal r t) = Writhe.crossNormal r t := by
    intro r t
    fin_cases r <;> simp [Writhe.crossNormal, Writhe.mirrorMap_vec]
  have hmem : ∀ r t, mirrorMap (Writhe.crossArcs r t) ∈ standardBall ↔ t ∈ Icc (-3 : ℝ) 3 :=
    fun r t => ⟨fun hm' => (Writhe.crossArcs_mem_iff r t).1
        (by simpa [Knot.mirrorMap_mirrorMap] using Knot.mirrorMap_mem_standardBall hm'),
      fun ht => Knot.mirrorMap_mem_standardBall ((Writhe.crossArcs_mem_iff r t).2 ht)⟩
  have hdc : ∀ r, Differentiable ℝ fun t => mirrorMap (Writhe.crossArcs r t) := fun r =>
    mirrorMap.differentiable.comp
      ((Writhe.isPicture_crossArcs.contDiff r).differentiable (by simp))
  have hds : ∀ {L : FramedCurves}, IsSurfaceTangle univ ∅ ∅ L →
      ∀ j, Differentiable ℝ (L.2.2.2 j).1 :=
    fun hL j => (hL.isFramed.contDiff j).differentiable (by simp)
  have s := (Writhe.normalField_mirror_crossArcs ▸ shows_of_showsPicture g
    (β := fun r t => mirrorMap (Writhe.crossArcs r t)) (f := Writhe.verticalField) hmem
    (showsPicture_mapCurves hJ he hT hd h)).mirror hdc (hds g)
  have s₀ := (shows_of_showsPicture g₀ (β := Writhe.smoothArcs) (f := Writhe.verticalField)
    Writhe.smoothArcs_mem_iff (showsPicture_mapCurves hJ he hT₀ hd h₀)).mirror
      (fun r => (Writhe.isPicture_smoothArcs.contDiff r).differentiable (by simp)) (hds g₀)
  have hsm : (fun r t => mirrorMap (Writhe.smoothArcs r t)) = Writhe.smoothArcs := by
    funext r t
    fin_cases r <;> simp [Writhe.smoothArcs_apply, Writhe.mirrorMap_vec]
  have hsn : (fun r t => mirrorMap
      (Writhe.normalField Writhe.smoothArcs Writhe.verticalField r t)) =
      Writhe.normalField Writhe.smoothArcs Writhe.verticalField := by
    funext r t
    obtain ⟨p, q, -, e, -⟩ := Writhe.normalField_smoothArcs r t
    rw [e, Writhe.mirrorMap_vec, neg_zero]
  simp only [Knot.mirrorMap_mirrorMap, hfl] at s
  rw [hsm, hsn] at s₀
  have := Writhe.writhe_sub_eq_one (hm g.isFramed.sideNormal) (hm g₀.isFramed.sideNormal) s s₀
    ((agree_of_agreeOff g g₀ hag).mirror (hds g) (hds g₀))
    ((agree_of_agreeOff g₀ g hag.symm).mirror (hds g₀) (hds g))
  have e1 := Writhe.writhe_reflect g.isFramed.sideNormal (mirrorMap : R3 →L[ℝ] R3) hR
  have e2 := Writhe.writhe_reflect g₀.isFramed.sideNormal (mirrorMap : R3 →L[ℝ] R3) hR
  simp only [ContinuousLinearEquiv.coe_coe] at e1 e2
  linarith

end Homfly
