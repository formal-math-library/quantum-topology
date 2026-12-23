/-
Relative 2-handlebodies built from framed tangles without arcs.
-/
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardLink
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Thin
import Canon.Lemmas.FieldTheoryResults.RTDefect.LineSqueeze

/-!
# Framed links in the slab

A framed tangle without arcs is a framed link in its box.  The relative 2-handlebody in standard
form that is built from it has no 1-handles, and its framed link consists of the bands along the
components of the tangle.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_isBuiltFrom_bands`: the bands along the components.
-/

open Set Function Metric Filter Topology TopologicalSpace Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {c : ℕ} {k : ℕ → ℕ}

/-- A framed tangle without arcs is in place. -/
theorem isPlaced_of_closed (S : FramedTangleB 0 c) : IsPlaced 0 0 0 k S where
  hasVerticalEnds i := i.elim0
  hasBlackboardEnds i := i.elim0
  bottom x := by
    refine iff_of_false ?_ ?_
    · rintro (h | h)
      · obtain ⟨i, -⟩ := mem_iUnion.1 h
        exact i.elim0
      · obtain ⟨j, t, e⟩ := mem_iUnion.1 h
        have h1 := S.circle_mem_openBox j t
        rw [e] at h1
        exact lt_irrefl _ h1.2.2.2.2.1
    · rintro ⟨-, ⟨i, hi, -⟩ | ⟨i, hi, -⟩⟩ <;> exact absurd hi (by simp)
  top x := by
    refine iff_of_false ?_ ?_
    · rintro (h | h)
      · obtain ⟨i, -⟩ := mem_iUnion.1 h
        exact i.elim0
      · obtain ⟨j, t, e⟩ := mem_iUnion.1 h
        have h1 := S.circle_mem_openBox j t
        rw [e] at h1
        exact lt_irrefl _ h1.2.2.2.2.2
    · rintro ⟨-, i, hi, -⟩
      exact absurd hi (by simp)

/-- **The bands along the components of a framed tangle without arcs** make up the framed link of a
relative 2-handlebody without 1-handles that is built from the tangle. -/
theorem exists_isBuiltFrom_bands (S : FramedTangleB 0 c) (k : ℕ → ℕ) :
    ∃ (W : Handlebody 0 0) (b : Fin c → ℝ × ℝ → W.region.Front) (ε : ℝ), W.IsBuiltFrom 0 k S ∧
      IsThin ε S ∧ IsBandFamily (𝓡 3) b ∧ (W.link : Set W.region.Front) = bandSet b ∧
      ∀ j s r, |r| ≤ 1 → ∃ p : W.region.outside, W.region.toFront p = b j (s, r) ∧
        (p : Space) = boxPoint (S.circle j s + (ε * r) • S.circleFrame j s) := by
  have hS := isPlaced_of_closed (k := k) S
  obtain ⟨δ, hδ0, hδ'⟩ := exists_isThin hS.hasBlackboardEnds
  have hδ := hδ' δ hδ0 le_rfl
  have hh : 2 < S.height + 2 := by linarith [S.height_pos]
  let R := (standingBase 0 0 0 hh).region
  -- thinner bands, which can be extended
  obtain ⟨f, hf, -, hfm, hfe⟩ := FieldTheoryResults.RTDefect.exists_squeeze (l := -2) (r := 2) (ε := 1 / 8)
    (by norm_num) (by norm_num)
  let σ (y : ℝ) : ℝ := 4 * f y - 2
  have hσ : ContDiff ℝ ∞ σ := (contDiff_const.mul hf).sub contDiff_const
  have hσ1 (y : ℝ) : |σ y| ≤ 3 := by
    obtain ⟨h1, h2⟩ := hfm y
    exact abs_le.2 ⟨by simp only [σ]; linarith, by simp only [σ]; linarith⟩
  have hσe (y : ℝ) (hy : |y| ≤ 2) : σ y = y := by
    simp only [σ]
    rw [hfe y (abs_le.1 hy)]
    ring
  let ε : ℝ := δ / 3
  have hε : 0 < ε := by positivity
  have hεδ : ε ≤ δ := by simp only [ε]; linarith
  have hεr (r : ℝ) (hr : |r| ≤ 3) : |ε * r| ≤ δ := by
    rw [abs_mul, abs_of_pos hε]
    calc ε * |r| ≤ ε * 3 := mul_le_mul_of_nonneg_left hr hε.le
      _ = δ := by simp only [ε]; ring
  have hbet (j : Fin c) (s r : ℝ) (hr : |r| ≤ 3) :
      3 / 4 < boxPoint (S.circle j s + (ε * r) • S.circleFrame j s) 2 ∧
        boxPoint (S.circle j s + (ε * r) • S.circleFrame j s) 2 < S.height + 2 - 1 / 4 := by
    obtain ⟨h1, h2⟩ := hδ.height_mem (S.mem_framing_circle j s) (hεr r hr)
    have h3 (P : ℝ × ℝ × ℝ) : boxPoint P 2 = P.2.2 + 1 := rfl
    rw [h3]
    constructor <;> linarith
  have hout (j : Fin c) (s r : ℝ) (hr : |r| ≤ 3) :
      boxPoint (S.circle j s + (ε * r) • S.circleFrame j s) ∈ R.outside :=
    mem_outside_of_between hh (hbet j s r hr).1 (hbet j s r hr).2
  have hx₀ : boxPoint 0 ∈ R.outside :=
    mem_outside_of_between hh (show 3 / 4 < (0 : ℝ) + 1 by norm_num)
      (show (0 : ℝ) + 1 < S.height + 2 - 1 / 4 by linarith)
  let x₀ : R.Front := R.toFront ⟨_, hx₀⟩
  let b (j : Fin c) (q : ℝ × ℝ) : R.Front :=
    fieldStrip R x₀ ε (S.circle j) (S.circleFrame j) (q.1, σ q.2)
  have hbe (j : Fin c) (s r : ℝ) (hr : |r| ≤ 2) :
      b j (s, r) = fieldStrip R x₀ ε (S.circle j) (S.circleFrame j) (s, r) := by
    simp only [b, hσe r hr]
  have hb : IsBandFamily (𝓡 3) b := by
    refine ⟨fun j => ?_, fun j s t => ?_, fun j s t ht => ?_, fun j j' s t s' t' ht ht' e => ?_,
      fun j s t _ => BoundarylessManifold.isInteriorPoint⟩
    · have hg : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
          boxPoint (S.circle j q.1 + (ε * σ q.2) • S.circleFrame j q.1) :=
        contDiff_boxPoint.comp (((S.circle_contDiff j).comp contDiff_fst).add
          ((contDiff_const.mul (hσ.comp contDiff_snd)).smul
            ((S.circleFrame_contDiff j).comp contDiff_fst)))
      exact contMDiffOn_univ.1 ((contMDiffOn_point_comp x₀ hg).mono fun q _ =>
        hout j q.1 _ (hσ1 q.2))
    · simp only [b, fieldStrip, S.circle_periodic j s, S.circleFrame_periodic j s]
    · have h1 : b j =ᶠ[𝓝 (s, t)] fieldStrip R x₀ ε (S.circle j) (S.circleFrame j) := by
        have h2 : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, t), |q.2| < 2 :=
          (continuous_abs.comp continuous_snd).continuousAt.eventually_lt continuousAt_const
            (show |t| < 2 by linarith)
        filter_upwards [h2] with q hq
        exact hbe j q.1 q.2 hq.le
      rw [h1.mfderiv_eq]
      refine injective_mfderiv_fieldStrip x₀ (S.circle_contDiff j) (S.circleFrame_contDiff j) hε.ne'
        (hout j s t (by linarith)) ?_ (hδ.circle_immersed j s _ (hεr t (by linarith)))
      simpa using S.circleFrame_not_tangent j s 0
    · rw [hbe j s t (by linarith), hbe j' s' t' (by linarith)] at e
      have h1 := (rel_iff_of_between hh (hbet j s t (by linarith)).1
        (hbet j s t (by linarith)).2).1 ((Region.point_eq_point_iff (hout j s t (by linarith))
          (hout j' s' t' (by linarith))).1 e)
      obtain ⟨h2, h3⟩ := hδ.injective _ (S.mem_framing_circle j s) _ (S.mem_framing_circle j' s')
        _ _ (hεr t (by linarith)) (hεr t' (by linarith)) (boxPoint_injective h1)
      obtain ⟨h4, n, hn⟩ := S.toTangleB.circle_eq_imp (congrArg Prod.fst h2)
      refine ⟨h4, mul_left_cancel₀ hε.ne' h3, -n, ?_⟩
      push_cast
      linarith
  refine ⟨⟨standingBase 0 0 0 hh, ⟨bandSet b, c, b, hb, rfl⟩⟩, b, ε,
    ⟨hS, rfl, rfl, ε, hδ.mono hε hεδ, ?_⟩, hδ.mono hε hεδ, hb, rfl, fun j s r hr => ?_⟩
  · have hlow : lowerLegs 0 0 k ε = ∅ := eq_empty_of_forall_notMem fun p hp => by
      obtain ⟨-, ⟨i, hi, -⟩ | ⟨i, hi, -⟩⟩ := hp <;> exact absurd hi (by simp)
    have hup : upperLegs 0 (S.height + 2) ε = ∅ := eq_empty_of_forall_notMem fun p hp => by
      obtain ⟨-, i, hi, -⟩ := hp
      exact absurd hi (by simp)
    have key (p : Space) (hp : p ∈ R.outside) :
        p ∈ R.trace (bandSet b) ↔ p ∈ raise 1 '' ribbon ε S := by
      rw [Region.mem_trace_iff_point (x₀ := x₀) hp,
        ← exists_point_eq_iff_mem_ribbon rfl hh x₀ (hδ.mono hε hεδ) hp]
      constructor
      · rintro ⟨j, s, r, hr, e⟩
        exact ⟨_, S.mem_framing_circle j s, r, hr, (hbe j s r (by linarith)).symm.trans e⟩
      · rintro ⟨q, hq, r, hr, e⟩
        obtain ⟨i, -⟩ | ⟨j, s, rfl⟩ := hq
        · exact i.elim0
        · exact ⟨j, s, r, hr, (hbe j s r (by linarith)).trans e⟩
    show R.trace (bandSet b) = (R.outside : Set Space) ∩
      (lowerLegs 0 0 k ε ∪ raise 1 '' ribbon ε S ∪ upperLegs 0 (S.height + 2) ε)
    rw [hlow, hup, empty_union, union_empty]
    exact Set.ext fun p => ⟨fun hp => ⟨hp.1, (key p hp.1).1 hp⟩, fun hp => (key p hp.1).2 hp.2⟩
  · exact ⟨⟨_, hout j s r (by linarith)⟩,
      ((hbe j s r (by linarith)).trans (Region.point_of_mem (hout j s r (by linarith)))).symm, rfl⟩

end FurtherNotions.RelativeHandlebody

end
