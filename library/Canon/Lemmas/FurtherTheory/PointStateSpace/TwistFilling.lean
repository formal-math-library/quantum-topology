/-
Fillings with a turnback do not see a twist below the point of colour two.
-/
import Canon.Lemmas.FurtherTheory.PointStateSpace.BallTangle
import Canon.Lemmas.FurtherTheory.PointStateSpace.Turning
import Canon.Lemmas.FurtherTheory.PointStateSpace.TwistTransport
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Skein.ImageClass
import Canon.Lemmas.Skein.Relative.CocorePush.Transport
import Canon.Lemmas.WRT.ExtendedValueTransport
import Canon.Lemmas.WRT.PointStateSpace.Cables

/-!
# The twisted strands against a turnback

The two strands in the ball at the three banded points, and the same strands with a full twist
below the point of colour two, have the same glued values with every filling with a turnback.

## Main results

* `FurtherTheory.BallTangle.isGluedValue_iff_of_hasTurnback`: this statement.
* `FurtherTheory.BallTangle.not_hasTurnback_strands`: the strands themselves have no turnback.
-/

open scoped Manifold ContDiff
open BordismB Set WRT

noncomputable section

namespace FurtherTheory.BallTangle

open StrandBand BallPoints RibbonTwist

variable (B : CGP.UnitBall.Model) {f : ℝ → ℝ} {φ : ℝ → ℝ}

/-- The angle of the twisted strands. -/
def twisting (u : ℝ) : ℝ := 2 * Real.pi * turning u

/-- The angle grows by a turn in a period. -/
theorem twisting_add_two_pi (u : ℝ) :
    twisting (u + 2 * Real.pi) = twisting u + 2 * Real.pi := by
  rw [twisting, twisting, turning_add_two_pi]
  ring

/-- No turning is a turning trivial near the sphere. -/
theorem isTurn_zero : IsTurn fun _ : ℝ => (0 : ℝ) :=
  ⟨contDiff_const, fun u => by simp, fun u => by simp, fun u _ _ => by simp⟩

/-- The twist is trivial near the sphere. -/
theorem isTurn_twisting : IsTurn twisting := by
  refine ⟨contDiff_const.mul contDiff_turning,
    fun u => by simp [twisting_add_two_pi], fun u => by simp [twisting_add_two_pi],
    fun u hu hr => ?_⟩
  have hC : 0 < 1 - Real.cos u := by
    linarith [Real.cos_nonpos_of_pi_div_two_le_of_le hu.1 (by linarith [hu.2])]
  rw [twisting, turning_of_mem hu]
  rcases le_or_gt 0 (Real.sin u) with hs | hs
  · rw [abs_of_nonneg hs] at hr
    rw [turn_of_le (by linarith)]
    simp
  · have : Real.sin u / (1 - Real.cos u) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs.le hC.le
    rw [turn_of_ge (by linarith)]
    simp

/-- A point below the plane through the centre turns about the axis by the full twist of its depth
under the sphere; the other points stay. On the strands this is a full twist below the south pole,
and only there it is used. It is not a twist of space: it jumps where the plane meets the collar. -/
def twistMap (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if p.2.2 < 0 then
    (p.1 * Real.cos (2 * Real.pi * turn (1 - Real.sqrt (sqNorm p))) +
        p.2.1 * Real.sin (2 * Real.pi * turn (1 - Real.sqrt (sqNorm p))),
      -(p.1 * Real.sin (2 * Real.pi * turn (1 - Real.sqrt (sqNorm p)))) +
        p.2.1 * Real.cos (2 * Real.pi * turn (1 - Real.sqrt (sqNorm p))), p.2.2)
  else p

/-- The map `twistMap` read in the ball. It too is used on the strands alone. -/
def twistBall (w : B.W.carrier) : B.W.carrier := B.σ (twistMap (B.ι w))

/-- Half of the turn is made in the middle of the collar. -/
theorem turn_middle : turn (3 / 512) = 1 / 2 := by
  have h : 0 < expNegInvGlue (1 / 2) := expNegInvGlue.pos_of_pos (by norm_num)
  rw [turn, show 256 * (3 / 512) - 1 = (1 / 2 : ℝ) by norm_num, Real.smoothTransition,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  field_simp
  norm_num

/-- The map `twistMap` is not continuous: in the middle of the collar the points just below the
plane through the centre make half a turn, and those of the plane none. -/
theorem not_continuous_twistMap : ¬ Continuous twistMap := fun h => by
  have h0 := ((continuous_fst.comp (h.comp (show Continuous fun t : ℝ =>
    (Real.sqrt ((509 / 512) ^ 2 - t ^ 2), (0 : ℝ), -t) by fun_prop))).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have h1 := ((show Continuous fun t : ℝ => -Real.sqrt ((509 / 512) ^ 2 - t ^ 2) by
    fun_prop).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h2 := tendsto_nhds_unique_of_eventuallyEq h0 h1 (by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
    have hs : Real.sqrt (sqNorm (Real.sqrt ((509 / 512) ^ 2 - t ^ 2), (0 : ℝ), -t)) =
        509 / 512 := by
      rw [Real.sqrt_eq_iff_eq_sq (by rw [sqNorm]; positivity) (by norm_num), sqNorm]
      simp only
      rw [Real.sq_sqrt (by nlinarith [ht.1, ht.2])]
      ring
    show (twistMap _).1 = _
    rw [twistMap, if_pos (show -t < 0 by linarith [ht.1]), hs,
      show (1 : ℝ) - 509 / 512 = 3 / 512 by norm_num, turn_middle,
      show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
    simp)
  norm_num [twistMap] at h2

/-- Away from the collar below the south pole the twist does nothing. -/
theorem twistMap_eq_self {p : ℝ × ℝ × ℝ}
    (h : p.2.2 < 0 → Real.sqrt (sqNorm p) ≤ 1 - 1 / 128) : twistMap p = p := by
  unfold twistMap
  split_ifs with h2
  · rw [turn_of_ge (by linarith [h h2]), mul_one, Real.cos_two_pi, Real.sin_two_pi]
    simp
  · rfl

/-- On the strands which do not turn the twist is the turning. -/
theorem twistMap_ballPoint (hf : IsAbsProfile f) {q : ℝ × ℝ} (hq : q ∈ halves) :
    twistMap (ballPoint f (fun _ => 0) q) = ballPoint f twisting q := by
  obtain ⟨u, T⟩ := q
  obtain ⟨hu, hT⟩ := hq
  have hp := Real.pi_gt_three
  have hcT : 0 < Real.cos T := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(abs_le.1 hT.2).1], by linarith [(abs_le.1 hT.2).2]⟩
  have hl := len_pos hf u T
  have hC : Real.cos u ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hu.1 (by linarith [hu.2])
  have hd : 0 < 1 - (len f u T)⁻¹ * Real.cos u := by
    linarith [mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hl.le) hC]
  have hz : (ballPoint f (fun _ : ℝ => (0 : ℝ)) (u, T)).2.2 =
      -(Real.cos T * ((len f u T)⁻¹ / (1 - (len f u T)⁻¹ * Real.cos u))) * Real.sin u := by
    simp [ballPoint, project, point, vec, height]
    ring
  have hk : 0 < Real.cos T * ((len f u T)⁻¹ / (1 - (len f u T)⁻¹ * Real.cos u)) := by positivity
  have hneg : (ballPoint f (fun _ : ℝ => (0 : ℝ)) (u, T)).2.2 < 0 ↔ 0 < Real.sin u := by
    rw [hz]
    constructor <;> intro h <;> nlinarith
  have hang : (0 < Real.sin u →
      turning u = turn (1 - Real.sqrt (sqNorm (ballPoint f (fun _ : ℝ => (0 : ℝ)) (u, T))))) ∧
      (Real.sin u ≤ 0 → turning u = 1) := by
    rw [turning_of_mem hu]
    refine ⟨fun hs => ?_, fun hs => turn_of_ge ?_⟩
    · set p := ballPoint f (fun _ : ℝ => (0 : ℝ)) (u, T) with hp'
      have hp0 : 0 ≤ sqNorm p := by rw [sqNorm]; positivity
      rcases le_or_gt (15 / 16) (Real.sqrt (sqNorm p)) with h | h
      · obtain ⟨-, hρ⟩ := near_sphere (r := Real.sqrt (sqNorm p)) hf (q := (u, T)) ⟨hu, hT⟩ h
          (Real.sq_sqrt hp0).symm
        rw [abs_of_pos hs] at hρ
        rw [hρ]
      · rw [turn_of_ge (h := 1 - Real.sqrt (sqNorm p)) (by linarith), turn_of_ge]
        by_contra hlt
        rw [not_le] at hlt
        have hr : 15 / 16 ≤ Real.sin u / (1 - Real.cos u) := by linarith
        have hSC := Real.sin_sq_add_cos_sq u
        rw [le_div_iff₀ (by linarith)] at hr
        have hhalf : 1 / 2 ≤ |Real.sin u| := by rw [abs_of_pos hs]; nlinarith
        have h1 := sqNorm_ballPoint (θ := fun _ : ℝ => (0 : ℝ)) hf (q := (u, T)) ⟨hu, hT⟩
        rw [← hp', point_three,
          show len f u T = 1 by rw [len, normSq_radial hf hhalf, Real.sqrt_one]] at h1
        have h2 : Real.sqrt (sqNorm p) = Real.sin u / (1 - Real.cos u) := by
          rw [h1.1, inv_one, one_mul, Real.sqrt_eq_iff_eq_sq
            (div_nonneg (by linarith [Real.neg_one_le_cos u]) (by linarith))
            (div_nonneg hs.le (by linarith))]
          have hne : 1 - Real.cos u ≠ 0 := by linarith
          field_simp
          linear_combination -hSC
        linarith
    · have : Real.sin u / (1 - Real.cos u) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hs (by linarith)
      linarith
  unfold twistMap
  rcases le_or_gt (Real.sin u) 0 with hs | hs
  · rw [if_neg (fun h => absurd (hneg.1 h) (not_lt.2 hs))]
    simp [ballPoint, project, point, vec, twisting, hang.2 hs]
  · rw [if_pos (hneg.2 hs), ← hang.1 hs]
    simp only [ballPoint, project, point, vec, twisting, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val, Real.cos_zero, Real.sin_zero]
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp <;> ring

/-- **The twist carries the strands onto the twisted strands.** -/
theorem image_twistBall (hf : IsAbsProfile f) :
    twistBall B '' strands B f (fun _ => 0) = strands B f twisting := by
  rw [strands, strands, image_image]
  refine image_congr fun q hq => ?_
  simp only [twistBall, ι_σ_ballPoint B hf hq, twistMap_ballPoint hf hq]

/-- In the square of the chart the arcs are only the segment under the arc about its pole. -/
theorem eq_arc_of_chart {x y : ℝ} (hx : |x| ≤ 1) {e : Fin 2} {T : ℝ}
    (hT : |T| ≤ 3 / 4) (h : chart (x, y) = SpherePoints.arc e (-T)) :
    y = 0 ∧ |x| ≤ Real.tan (3 / 8) ∧ e = 1 ∧ x = Real.tan (T / 2) := by
  have hp := Real.pi_gt_three
  obtain ⟨hT1, hT2⟩ := abs_le.1 hT
  have hc : chartVec (x, y) = SpherePoints.curve e (-T) := congrArg Subtype.val h
  have hd : (0 : ℝ) < 1 + x ^ 2 + y ^ 2 := by positivity
  have hy : y = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hc
    simpa [chartVec, SpherePoints.curve, hd.ne'] using this
  subst hy
  have hcT : 0 < Real.cos T := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have he : e = 1 := by
    by_contra he
    obtain rfl : e = 0 := by omega
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hc
    simp [chartVec, SpherePoints.curve, SpherePoints.poleSign] at this
    have hx2 : x ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
    rw [div_eq_iff (by positivity)] at this
    nlinarith
  subst he
  have hc2 : Real.cos (T / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hxe : x = Real.tan (T / 2) :=
    congrArg Prod.fst (injective_chart (h.trans (chart_tan hc2).symm))
  refine ⟨rfl, ?_, rfl, hxe⟩
  have hm := Real.strictMonoOn_tan.monotoneOn
  have hmem : ∀ {a : ℝ}, -(3 / 8) ≤ a → a ≤ 3 / 8 → a ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    fun h1 h2 => ⟨by linarith, by linarith⟩
  rw [hxe]
  refine abs_le.2 ⟨?_, hm (hmem (by linarith) (by linarith)) (hmem (by norm_num) le_rfl)
    (by linarith)⟩
  rw [← Real.tan_neg]
  exact hm (hmem le_rfl (by norm_num)) (hmem (by linarith) (by linarith)) (by linarith)

/-- The segment under the strands lies inside the square of the chart. -/
theorem tan_three_eighths : 0 < Real.tan (3 / 8) ∧ Real.tan (3 / 8) < 1 := by
  have hp := Real.pi_gt_three
  refine ⟨Real.tan_pos_of_pos_of_lt_pi_div_two (by norm_num) (by linarith), ?_⟩
  rw [← Real.tan_pi_div_four]
  exact Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (by norm_num) (by linarith) (by linarith)

/-- The ball read backwards, of weight zero. -/
abbrev coBall : ExtendedBordismB SpherePoints.sphereSurface ExtendedSurface.empty :=
  ⟨B.W.reverse, 0⟩

/-- Interchangeable strands: the values with a filling with a turnback agree. -/
theorem isGluedValue_iff_of_hasTurnback (p : ℕ) (A : ℂˣ) (hf : IsAbsProfile f)
    (hφ : IsHalfInterval φ) {F : PointFilling (points hφ)} (hF : F.HasTurnback) (z : ℂ) :
    F.IsGluedValue p A (coBall B) (strands B f fun _ => 0) z ↔
      F.IsGluedValue p A (coBall B) (strands B f twisting) z := by
  obtain ⟨i, k, k', δ, hkk, hδ, -, U, hU, hLU⟩ := hF
  revert k k'
  show ∀ k k' : Fin (colours i), _
  intro k k' hkk hLU
  obtain rfl : i = (0 : Fin 3) := by
    by_contra hi
    have : colours i = 1 := if_neg hi
    have hlt : k'.val < colours i := k'.isLt
    omega
  obtain rfl : k = (0 : Fin 2) := Fin.ext (by
    have := k'.isLt
    change k'.val < 2 at this
    simp
    omega)
  obtain rfl : k' = (1 : Fin 2) := Fin.ext (by simpa using hkk.symm)
  have hp := Real.pi_gt_three
  obtain ⟨hr, hr1⟩ := tan_three_eighths
  have hR : F.flatRectangle (0 : Fin 3) (Skein.cableStrand 2 0 (-1)) (Skein.cableStrand 2 1 1) δ =
      seamRectangle F.2.1.toBordismB chart (Real.tan (3 / 8)) δ := by
    have e0 : Skein.cableStrand 2 0 (-1) = -(3 / 4) := by
      norm_num [Skein.cableStrand, Skein.cableCentre]
    have e1 : Skein.cableStrand 2 1 1 = 3 / 4 := by
      norm_num [Skein.cableStrand, Skein.cableCentre]
    have hint : ∀ T ∈ Icc (-(3 / 4) : ℝ) (3 / 4),
        (points hφ).interval (0 : Fin 3) T = chart (Real.tan (T / 2), 0) := fun T hT =>
      (chart_tan (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hT.1], by linarith [hT.2]⟩).ne').symm
    rw [e0, e1, seamRectangle]
    show _ '' _ = _
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨h, T⟩, ⟨hh, hT⟩, rfl⟩
      refine ⟨(h, Real.tan (T / 2)), ⟨hh, abs_le.1 (eq_arc_of_chart (y := 0) (e := 1) (T := T)
        ?_ (abs_le.2 hT) (chart_tan (Real.cos_pos_of_mem_Ioo
          ⟨by linarith [hT.1], by linarith [hT.2]⟩).ne')).2.1⟩, ?_⟩
      · have hm := Real.strictMonoOn_tan.monotoneOn
        refine abs_le.2 ⟨?_, ?_⟩
        · rw [← Real.tan_pi_div_four, ← Real.tan_neg]
          exact hm ⟨by linarith, by linarith⟩ ⟨by linarith [hT.1], by linarith [hT.2]⟩
            (by linarith [hT.1])
        · rw [← Real.tan_pi_div_four]
          exact hm ⟨by linarith [hT.1], by linarith [hT.2]⟩ ⟨by linarith, by linarith⟩
            (by linarith [hT.2])
      · simp only [hint T hT]
    · rintro _ ⟨⟨h, x⟩, ⟨hh, hx⟩, rfl⟩
      have h1 := Real.arctan_strictMono.monotone hx.1
      have h2 := Real.arctan_strictMono.monotone hx.2
      rw [Real.arctan_neg, Real.arctan_tan (by linarith) (by linarith)] at h1
      rw [Real.arctan_tan (by linarith) (by linarith)] at h2
      have hT : 2 * Real.arctan x ∈ Icc (-(3 / 4) : ℝ) (3 / 4) := ⟨by linarith, by linarith⟩
      refine ⟨(h, 2 * Real.arctan x), ⟨hh, hT⟩, ?_⟩
      simp only [hint _ hT, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), Real.tan_arctan]
  change F.2.2.1 ∩ U = F.2.2.1 ∩
    F.flatRectangle (0 : Fin 3) (Skein.cableStrand 2 0 (-1)) (Skein.cableStrand 2 1 1) δ at hLU
  rw [hR] at hLU
  have hL : IsCompact F.2.2.1 := F.2.2.2.isRelLink.isCompact_of_isRelLink
  have hcoll : ∀ (h : ℝ) (y : (ClosedOrientedManifold.sphere 2).carrier),
      (coBall B).toBordismB.inCollar (Manifold.halfLineMk h, y) =
        B.W.outCollar (Manifold.halfLineMk h, y) := fun _ _ => rfl
  have hιc : ∀ {h : ℝ}, 0 ≤ h → h < 1 / 8 → ∀ y : (ClosedOrientedManifold.sphere 2).carrier,
      B.ι (B.W.outCollar (Manifold.halfLineMk h, y)) =
        ((1 - h) * y.1 0, (1 - h) * y.1 1, (1 - h) * y.1 2) := fun {h} h0 h8 y => by
    have hc : (Manifold.halfLineMk h).1 0 = h := Manifold.halfLineCoord_mk_of_nonneg h0
    rw [B.ι_outCollar _ (by rw [hc]; exact h8), hc]
  have key : ∀ (X : ExtendedBordismB F.1.1 ExtendedSurface.empty)
      (j₁ : F.2.1.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : B.W.carrier → X.toBordismB.carrier),
      F.2.1.IsGluing (coBall B) X j₁ j₂ →
      ∃ g : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ X.toBordismB.carrier,
        X.toBordismB.orientation.Preserves X.toBordismB.orientation g ∧
          g '' (j₁ '' F.2.2.1 ∪ j₂ '' strands B f fun _ => 0) =
            j₁ '' F.2.2.1 ∪ j₂ '' strands B f twisting := by
    intro X j₁ j₂ hG
    rw [← image_twistBall B hf]
    refine exists_diffeomorph_image_union_eq hG.1 injective_chart isLocalDiffeomorph_chart hr hr1
      hδ.le hL hU hLU (twistBall B) ?_ ?_ ?_
    · intro h hh x y hx _ hmem
      rw [hcoll] at hmem
      obtain ⟨e, T, -, hT, he⟩ := of_outCollar_mem_strands B hf hh.1 (by linarith [hh.2])
        (fun u _ _ => by simp) hmem
      obtain ⟨h1, h2, -⟩ := eq_arc_of_chart hx hT he
      exact ⟨h1, h2⟩
    · intro h hh x hx
      rw [hcoll, hcoll, twistBall, hιc hh.1 (by linarith [hh.2]), ← B.σ_ι (B.W.outCollar _),
        hιc hh.1 (by linarith [hh.2])]
      refine congrArg B.σ ?_
      have hx2 : x ^ 2 < 1 := by
        rw [← sq_abs]; nlinarith [abs_nonneg x]
      have hh1 : 0 < 1 - h := by linarith [hh.2]
      have hd : (0 : ℝ) < 1 + x ^ 2 := by positivity
      have hz : ((1 - h) * (chart (x, 0)).1 2) < 0 := by
        refine mul_neg_of_pos_of_neg hh1 ?_
        show chartVec (x, 0) 2 < 0
        simp [chartVec]
        exact div_neg_of_neg_of_pos (by linarith) (by positivity)
      have hn : Real.sqrt (sqNorm ((1 - h) * (chart (x, 0)).1 0, (1 - h) * (chart (x, 0)).1 1,
          (1 - h) * (chart (x, 0)).1 2)) = 1 - h := by
        rw [Real.sqrt_eq_iff_eq_sq (by rw [sqNorm]; positivity) hh1.le, sqNorm]
        linear_combination (1 - h) ^ 2 * sum_sq_coe (chart (x, 0))
      rw [twistMap, if_pos hz, hn, sub_sub_cancel]
      have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * turn h)
      have hden : 1 + (x * Real.cos (2 * Real.pi * turn h)) ^ 2 +
          (-(x * Real.sin (2 * Real.pi * turn h))) ^ 2 = 1 + x ^ 2 := by
        linear_combination x ^ 2 * hcs
      show _ = ((1 - h) * chartVec _ 0, (1 - h) * chartVec _ 1, (1 - h) * chartVec _ 2)
      simp only [chart, chartVec, Matrix.cons_val, hden]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp; ring
      · simp; ring
      · simp only
        rw [show 1 - (x * Real.cos (2 * Real.pi * turn h)) ^ 2 -
          (-(x * Real.sin (2 * Real.pi * turn h))) ^ 2 = 1 - x ^ 2 by
            linear_combination -(x ^ 2) * hcs]
        ring
    · rintro _ ⟨⟨u, T⟩, hq, rfl⟩ hne
      show B.σ (twistMap (B.ι _)) = _
      rw [ι_σ_ballPoint B hf hq]
      refine congrArg B.σ (twistMap_eq_self fun hz => ?_)
      by_contra hlt
      rw [not_le] at hlt
      set p := ballPoint f (fun _ : ℝ => (0 : ℝ)) (u, T) with hp'
      have hp0 : 0 ≤ sqNorm p := by rw [sqNorm]; positivity
      have hle : Real.sqrt (sqNorm p) ≤ 1 :=
        Real.sqrt_le_one.2 (sqNorm_ballPoint hf hq).2
      obtain ⟨hhalf, hρ⟩ := near_sphere (r := Real.sqrt (sqNorm p)) hf hq (by linarith)
        (Real.sq_sqrt hp0).symm
      have hmem : Real.sin u ≠ 0 := fun h0 => by norm_num [h0] at hhalf
      have hs : 0 < Real.sin u := by
        rcases lt_or_gt_of_ne hmem with h | h
        · exfalso
          have hr := ballPoint_radial (θ := fun _ : ℝ => (0 : ℝ)) (u := u) (T := T) hf 0
            (by simp [SpherePoints.poleSign]; rw [abs_of_neg h] at hhalf; linarith) (by simp)
            (by simp)
          rw [← hp'] at hr
          rw [hr] at hz
          have hcT : 0 < Real.cos T := Real.cos_pos_of_mem_Ioo
            ⟨by linarith [(abs_le.1 hq.2.2).1], by linarith [(abs_le.1 hq.2.2).2]⟩
          simp [SpherePoints.poleSign, SpherePoints.curve] at hz
          have hρ' : 0 ≤ -Real.sin u / (1 - Real.cos u) :=
            div_nonneg (by linarith) (by linarith [Real.cos_le_one u])
          nlinarith
        · exact h
      have hr := ballPoint_radial (θ := fun _ : ℝ => (0 : ℝ)) (u := u) (T := T) hf 1
        (by simp [SpherePoints.poleSign]; rw [abs_of_pos hs] at hhalf; linarith) (by simp)
        (by simp)
      rw [abs_of_pos hs] at hρ
      simp only [SpherePoints.poleSign, one_ne_zero, if_false, neg_neg, one_mul, hρ] at hr
      have hcT2 : Real.cos (T / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [(abs_le.1 hq.2.2).1], by linarith [(abs_le.1 hq.2.2).2]⟩).ne'
      have hxT := eq_arc_of_chart (y := 0) (e := 1) (T := T) (x := Real.tan (T / 2))
      have htan : |Real.tan (T / 2)| ≤ 1 := by
        have hm := Real.strictMonoOn_tan.monotoneOn
        obtain ⟨a, b⟩ := abs_le.1 hq.2.2
        rw [← Real.tan_pi_div_four]
        refine abs_le.2 ⟨?_, hm ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          (by linarith)⟩
        rw [← Real.tan_neg]
        exact hm ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      refine hne (1 - Real.sqrt (sqNorm p)) ⟨by linarith, by linarith⟩ (Real.tan (T / 2))
        (hxT htan hq.2.2 (chart_tan hcT2)).2.1 ?_
      rw [hcoll, chart_tan hcT2, ← B.σ_ι (B.W.outCollar _), hιc (by linarith) (by linarith),
        sub_sub_cancel]
      exact congrArg B.σ hr
  constructor
  · rintro ⟨X, LX, j₁, j₂, hG, hLX, hz⟩
    obtain ⟨g, hg, himg⟩ := key X j₁ j₂ hG
    refine ⟨X, ⟨g '' (LX : Set _),
      Skein.FramedLink.exists_bands_image_of_preserves g.contMDiff g.injective hg LX⟩,
      j₁, j₂, hG, ?_, hz.of_diffeomorph g hg rfl rfl⟩
    show g '' (LX : Set _) = _
    exact (congrArg (g '' ·) hLX).trans himg
  · rintro ⟨X, LX, j₁, j₂, hG, hLX, hz⟩
    obtain ⟨g, hg, himg⟩ := key X j₁ j₂ hG
    have hg' : X.toBordismB.orientation.Preserves X.toBordismB.orientation g.symm :=
      hg.of_inverse g.apply_symm_apply (g.contMDiff.mdifferentiable (by simp))
        (g.symm.contMDiff.mdifferentiable (by simp))
    refine ⟨X, ⟨g.symm '' (LX : Set _),
      Skein.FramedLink.exists_bands_image_of_preserves g.symm.contMDiff g.symm.injective hg' LX⟩,
      j₁, j₂, hG, ?_, hz.of_diffeomorph g.symm hg' rfl rfl⟩
    show g.symm '' (LX : Set _) = _
    exact (congrArg (g.symm '' ·) (hLX.trans himg.symm)).trans ((image_image _ _ _).trans
      ((image_congr fun x _ => g.symm_apply_apply x).trans (image_id' _)))

/-- The ball with the strands, of weight zero. -/
def filling (hf : IsAbsProfile f) (hφ : IsHalfInterval φ) : PointFilling (points hφ) :=
  ⟨⟨ExtendedSurface.empty, inferInstance⟩, ⟨B.W, 0⟩, strands B f (fun _ => 0),
    isTangle_strands B hf isTurn_zero hφ⟩

/-- **The strands have no turnback**: they join the point of colour two to the other points. -/
theorem not_hasTurnback_strands (hf : IsAbsProfile f) (hφ : IsHalfInterval φ) :
    ¬ (filling B hf hφ).HasTurnback := by
  rintro ⟨i, k, k', δ, hkk, hδ, hconn, -⟩
  revert k k'
  show ∀ k k' : Fin (colours i), _
  intro k k' hkk hconn
  obtain rfl : i = (0 : Fin 3) := by
    by_contra hi
    have : colours i = 1 := if_neg hi
    have hlt : k'.val < colours i := k'.isLt
    omega
  obtain rfl : k = (0 : Fin 2) := Fin.ext (by
    have := k'.isLt
    change k'.val < 2 at this
    simp
    omega)
  obtain rfl : k' = (1 : Fin 2) := Fin.ext (by simpa using hkk.symm)
  set S := fun j : Fin 2 => rect B f (fun _ => (0 : ℝ)) j '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
  have hclosed : ∀ j, IsClosed (S j) := fun j =>
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (contMDiffOn_rect B hf isTurn_zero j).continuousOn).isClosed
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hend : ∀ j : Fin 2, ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∧
      rect B f (fun _ => (0 : ℝ)) j (0, 0) ∈ strands B f (fun _ => 0) ∩
        (filling B hf hφ).flatRectangle (0 : Fin 3) (Skein.cableStrand 2 0 (-1))
          (Skein.cableStrand 2 1 1) δ := by
    intro j
    refine ⟨⟨⟨le_rfl, zero_le_one⟩, h0⟩, ?_, ?_⟩
    · rw [strands_eq B]
      exact ⟨j, 0, 0, le_rfl, zero_le_one, by norm_num, rfl⟩
    · obtain ⟨k, -, e0⟩ := (rect_ends B hf isTurn_zero hφ j h0).1
      refine ⟨(0, Skein.cableStrand 2 k (-0)), ⟨⟨le_rfl, hδ.le⟩, ?_⟩, e0.symm⟩
      fin_cases k <;> simp [Skein.cableStrand, Skein.cableCentre] <;> norm_num
  have hsub : strands B f (fun _ => 0) ⊆ S 0 ∪ S 1 := by
    rw [strands_eq B]
    rintro x ⟨j, s, t, hs0, hs1, ht, rfl⟩
    fin_cases j
    · exact Or.inl ⟨(s, t), ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩, rfl⟩
    · exact Or.inr ⟨(s, t), ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩, rfl⟩
  obtain ⟨x, -, ⟨q, hq, rfl⟩, q', hq', he⟩ := isPreconnected_closed_iff.1 hconn.isPreconnected
    (S 0) (S 1) (hclosed 0) (hclosed 1) (inter_subset_left.trans hsub)
    ⟨_, (hend 0).2, mem_image_of_mem _ (hend 0).1⟩ ⟨_, (hend 1).2, mem_image_of_mem _ (hend 1).1⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj (injOn_strand B hf isTurn_zero (place_mem hq') (place_mem hq) he)
  simp [centre] at h2
  linarith [hq.2.1, hq.2.2, hq'.2.1, hq'.2.2]

end FurtherTheory.BallTangle
