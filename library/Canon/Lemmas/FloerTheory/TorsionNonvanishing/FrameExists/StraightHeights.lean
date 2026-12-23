/-
Dual bands straight at two outer heights.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Analysis.SmoothReparametrisation
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.FrameExists.CrossingBands
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.FrameExists.StripReparam
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Profile
import Canon.Lemmas.FloerAnalysis.ISO.GraphCurves
import Canon.Lemmas.FloerAnalysis.ISO.Transversal
import Canon.Lemmas.FloerAnalysis.SURG.RadialBands
import Canon.Lemmas.FloerTheory.GradingAgreement.Position

/-!
# Straight outer parts of dual bands

At almost every height beyond all crossings the lower circles cross the levels of crossing bands
transversally.  There they become radii after a change of angles, and a change of heights spreads
these heights over the outer quarters of the bands, keeping a radius in the region of the
basepoint.

## Main results

* `FloerTheory.TorsionNonvanishing.exists_heightStraighten`: straight angles near one height.
* `FloerTheory.TorsionNonvanishing.exists_straightBands`: the bands.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter MeasureTheory HeegaardFloer Manifold3

noncomputable section

namespace FloerTheory.TorsionNonvanishing

open FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (IsBand bandDeriv)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {d k : ℕ} {a b : Fin d → Circle → S} {z : S} {idx : Fin k → Fin d}
  {G : Fin k → ℝ × ℝ → S}

omit [RiemannSurface S] in
/-- Running the bands backwards keeps them. -/
theorem IsCrossingBands.flip {r : ℝ} (hG : IsCrossingBands a b z idx r G) (s : Fin k → Prop)
    [DecidablePred s] :
    IsCrossingBands a b z idx r fun i => if s i then G i else fun p => G i (-p.1, p.2) := by
  have hflip : ∀ (x : ℝ), (∃ l : ℤ, -x = l * (2 * π)) ↔ ∃ l : ℤ, x = l * (2 * π) := fun x =>
    ⟨fun ⟨l, h⟩ => ⟨-l, by push_cast; linarith⟩, fun ⟨l, h⟩ => ⟨-l, by push_cast; linarith⟩⟩
  refine ⟨fun i => ?_, fun i j p q hp hq e => ?_, fun i p hp => ?_, fun i p j hp hm => ?_,
    fun i p hp => ?_, fun i x hx => ?_⟩
  · show IsBand (if s i then G i else fun p => G i (-p.1, p.2))
    split_ifs
    exacts [hG.isBand i, (isBand_flip (hG.isBand i)).1]
  · split_ifs at e <;> exact hG.disjoint i j _ _ (by simpa) (by simpa) e
  · split_ifs <;> exact hG.ne_base i _ (by simpa)
  · split_ifs at hm <;> exact hG.eq_idx i _ j (by simpa) hm
  · split_ifs
    exacts [hG.mem_iff i p hp, (hG.mem_iff i (-p.1, p.2) hp).trans (hflip p.1)]
  · obtain ⟨t, ht, e⟩ := hG.middle i x hx
    refine ⟨t, ht, ?_⟩
    split_ifs <;> simp [e]

variable [CompactSpace S]

/-- **Straight angles near a height beyond the crossings.** -/
theorem exists_heightStraighten (ha : IsAttachingFamily a z) (hb : IsAttachingFamily b z)
    (hG : IsCrossingBands a b z idx (4 / 5) G) (i : Fin k) {e : ℝ} (he : 4 / 5 ≤ |e|)
    (he1 : |e| ≤ 19 / 20)
    (htr : ∀ j s θ, a j (Circle.exp s) = G i (θ, e) →
      signedArea (curveVelocity (a j ∘ Circle.exp) s) (curveVelocity (fun u => G i (u, e)) θ) ≠
        0) :
    ∃ (w : ℝ) (σ : ℝ × ℝ → ℝ), 0 < w ∧ ContDiff ℝ ∞ σ ∧
      (∀ s t, σ (s + 2 * π, t) = σ (s, t) + 2 * π) ∧
      (∀ p : ℝ × ℝ, |p.2| < 1 → 0 < deriv (fun s => σ (s, p.2)) p.1) ∧
      (∀ t : ℝ, |t| < 1 → σ (0, t) = 0) ∧
      (∀ j (p : ℝ × ℝ), |p.2| < 1 →
        (G i (σ p, w * p.2 + e) ∈ range (a j) ↔ G i (p.1, e) ∈ range (a j))) ∧
      ∀ j, ∀ x ∈ {x | G i (x, e) ∈ range (a j)},
        ∀ᶠ y in 𝓝 x, y ∈ {x | G i (x, e) ∈ range (a j)} → y = x := by
  have hB := hG.isBand i
  have he' : |e| < 1 := he1.trans_lt (by norm_num)
  set Ge : ℝ × ℝ → S := subBand (G i) e (1 / 20) with hGe
  have hGeb : IsBand Ge := isBand_subBand hB (by norm_num) (by linarith)
  have hGe0 : ∀ s, Ge (s, 0) = G i (s, e) := fun s => by simp [hGe, subBand]
  have hcross : ∀ j l s, G i (s, e) ∈ range (a j) → G i (s, e) ∈ range (b l) → False := by
    intro j l s hj hl
    obtain rfl := hG.eq_idx i (s, e) l he' hl
    obtain ⟨t, ht, e'⟩ := hG.middle i _ ⟨hl, mem_iUnion_of_mem j hj⟩
    have h2 : e = t := (hB.injective (s, e) (0, t) he' (ht.trans (by norm_num)) e').1
    exact absurd ht (not_lt.2 (h2 ▸ he))
  have hLb : IsRadialFamily (G i) b fun j => {s | j = idx i ∧ ∃ l : ℤ, s = l * (2 * π)} := by
    refine ⟨hb.1, fun j p hp => ⟨fun h => ?_, fun h => ?_⟩, fun j x hx => ?_⟩
    · obtain rfl := hG.eq_idx i p j hp h
      exact ⟨rfl, (hG.mem_iff i p hp).1 h⟩
    · rw [h.1]
      exact (hG.mem_iff i p hp).2 h.2
    · filter_upwards [Metric.ball_mem_nhds x Real.two_pi_pos] with y hy hy'
      obtain ⟨l, rfl⟩ := hy'.2
      obtain ⟨m, rfl⟩ := hx.2
      rw [Metric.mem_ball, Real.dist_eq, ← sub_mul, abs_mul, abs_of_pos Real.two_pi_pos] at hy
      have h1 : |((l - m : ℤ) : ℝ)| < 1 := by
        push_cast
        exact lt_of_mul_lt_mul_right (by linarith) Real.two_pi_pos.le
      rw [← Int.cast_abs] at h1
      have h2 : |l - m| < 1 := by exact_mod_cast h1
      rw [Int.abs_lt_one_iff, sub_eq_zero] at h2
      rw [h2]
  have hlev : ∀ s, bandDeriv Ge (s, 0) (1, 0) = curveVelocity (fun u => G i (u, e)) s := fun s => by
    rw [← curveVelocity_level hGeb]
    simp only [hGe0]
  obtain ⟨η, hη, hη1, G', hG', -, ⟨σ, hσ, hσ2, hσ0, hσG⟩, hrad⟩ := hGeb.exists_straighten
    (c := Sum.elim a b) (fun q => by rcases q with j | j; exacts [ha.1 j, hb.1 j])
    (fun q q' s hq hq' => by
      rw [hGe0] at hq hq'
      rcases q with j | j <;> rcases q' with l | l <;>
        simp only [Sum.elim_inl, Sum.elim_inr] at hq hq'
      · exact congrArg Sum.inl (by_contra fun h => disjoint_left.1 (ha.2.1 h) hq hq')
      · exact (hcross j l s hq hq').elim
      · exact (hcross l j s hq' hq).elim
      · exact congrArg Sum.inr (by_contra fun h => disjoint_left.1 (hb.2.1 h) hq hq'))
    (fun q u s hus => by
      rw [hlev]
      rw [hGe0] at hus
      have key : ∀ {A B : ℂ}, signedArea A B ≠ 0 → ((starRingEnd ℂ) A * B).im ≠ 0 :=
        fun {A B} h h0 => h (by simp [signedArea, Complex.mul_im] at h0 ⊢; linarith)
      rcases q with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr] at hus ⊢
      · obtain ⟨φ, rfl⟩ := Circle.exp_surjective u
        refine key ?_
        rw [← RegionIndex.curveVelocity_comp_exp (ha.isCurveFamily.contMDiff j) φ]
        exact htr j φ s hus
      · obtain ⟨v, hv, hv'⟩ := hLb.exists_velocity_eq hB
          (fun l u => hb.isCurveFamily.velocity_ne_zero l u) (p := (s, e)) he' hus
        refine key ?_
        rw [hv', curveVelocity_level hB, Isotopy.signedArea_map]
        exact mul_ne_zero (by simpa using hv)
          (Isotopy.signedArea_unit_ne_zero (hB.bandDeriv_injective he')))
  have hmem : ∀ j (p : ℝ × ℝ), |p.2| < 1 →
      (G i (σ p, η / 20 * p.2 + e) ∈ range (Sum.elim a b j) ↔
        G i (p.1, e) ∈ range (Sum.elim a b j)) := fun j p hp => by
    have h := hrad.mem_iff j p hp
    rw [hσG p hp, mem_ofPred_eq, hGe0] at h
    convert h using 3
    simp only [hGe, subBand]
    rw [div_mul_eq_mul_div, one_div, inv_mul_eq_div]
  refine ⟨η / 20, σ, by positivity, hσ, hσ2, fun p hp => deriv_angle_pos hGeb hG' hσ hσ0 hσG hp,
    fun t ht => ?_, fun j p hp => hmem (Sum.inl j) p hp, fun j x hx => ?_⟩
  · have hz : ∀ u : ℝ, |u| < 1 → ∃ l : ℤ, σ (0, u) = l * (2 * π) := fun u hu => by
      have h := (hmem (Sum.inr (idx i)) (0, u) hu).2
        ((hG.mem_iff i (0, e) he').2 ⟨0, by simp⟩)
      refine (hG.mem_iff i (σ (0, u), η / 20 * u + e) ?_).1 h
      obtain ⟨h1, h2⟩ := abs_lt.1 hu
      obtain ⟨h3, h4⟩ := abs_le.1 he1
      exact abs_lt.2 ⟨by nlinarith, by nlinarith⟩
    -- a continuous function with values multiples of a turn is constant
    by_contra hne
    obtain ⟨l, hl⟩ := hz t ht
    have hc : Continuous fun u : ℝ => σ (0, u) := hσ.continuous.comp (by fun_prop)
    have h0 : σ (0, 0) = 0 := hσ0 0
    have hbt : ∀ u ∈ uIcc 0 t, |u| < 1 := fun u hu => by
      rcases le_total 0 t with h | h
      · rw [uIcc_of_le h] at hu
        exact abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2, (abs_lt.1 ht).2]⟩
      · rw [uIcc_of_ge h] at hu
        exact abs_lt.2 ⟨by linarith [hu.1, (abs_lt.1 ht).1], by linarith [hu.2]⟩
    have hval : ∃ y ∈ uIcc (σ (0, 0)) (σ (0, t)), ∀ m : ℤ, y ≠ m * (2 * π) := by
      rw [h0, hl]
      rcases lt_or_gt_of_ne (show (l : ℤ) ≠ 0 from fun h => hne (by rw [hl, h]; simp)) with h | h
      · refine ⟨-π, mem_uIcc.2 (Or.inr ⟨?_, by linarith [Real.pi_pos]⟩), fun m hm => ?_⟩
        · have : (l : ℝ) ≤ -1 := by exact_mod_cast (by omega : l ≤ -1)
          nlinarith [Real.pi_pos]
        · have h1 : ((2 * m : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by
            push_cast
            exact mul_right_cancel₀ Real.pi_ne_zero (by linarith)
          have h2 := Int.cast_injective h1
          omega
      · refine ⟨π, mem_uIcc.2 (Or.inl ⟨Real.pi_pos.le, ?_⟩), fun m hm => ?_⟩
        · have : (1 : ℝ) ≤ l := by exact_mod_cast (by omega : 1 ≤ l)
          nlinarith [Real.pi_pos]
        · have h1 : ((2 * m : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
            push_cast
            exact mul_right_cancel₀ Real.pi_ne_zero (by linarith)
          have h2 := Int.cast_injective h1
          omega
    obtain ⟨y, hy, hym⟩ := hval
    obtain ⟨u, hu, rfl⟩ := intermediate_value_uIcc (f := fun u => σ (0, u)) hc.continuousOn hy
    obtain ⟨m, hm⟩ := hz u (hbt u hu)
    exact hym m hm
  · have h := hrad.discrete (Sum.inl j) x (show Ge (x, 0) ∈ range (a j) from (hGe0 x).symm ▸ hx)
    filter_upwards [h] with y hy hy'
    exact hy (show Ge (y, 0) ∈ range (a j) from (hGe0 y).symm ▸ hy')

/-- **Bands straight in their outer quarters.** -/
theorem exists_straightBands (ha : IsAttachingFamily a z) (hb : IsAttachingFamily b z)
    (hG : IsCrossingBands a b z idx (4 / 5) G)
    (htip : ∀ i, ∀ L ∈ Icc (-(9 / 10) : ℝ) (-(43 / 50)), ∃ C : Set S, IsCompact C ∧
      IsPreconnected C ∧ z ∈ C ∧ G i (π, L) ∈ C ∧ Disjoint C (circleSet a) ∧
      Disjoint C (circleSet b) ∧ ∀ l (p : ℝ × ℝ), |p.2| < -L → G l p ∉ C) :
    ∃ D : Fin k → ℝ × ℝ → S, IsCrossingBands a b z idx (1 / 2) D ∧
      (∀ i (t : ℝ), |t| < 1 → ∃ t' : ℝ, |t'| < 9 / 10 ∧
        (range fun s => D i (s, t)) = range fun s => G i (s, t')) ∧
      (∀ i (p : ℝ × ℝ), |p.2| < 1 →
        0 < signedArea (bandDeriv (D i) p ((1 : ℝ), (0 : ℝ)))
          (bandDeriv (D i) p ((0 : ℝ), (1 : ℝ)))) ∧
      (∀ i (p : ℝ × ℝ) j, |p.2| ≤ 1 → D i p ∈ range (b j) →
        j = idx i ∧ ∃ l : ℤ, p.1 = l * (2 * π)) ∧
      (∀ i, ∃ (H : ℝ × ℝ → S) (T : ℝ → ℝ), IsBand H ∧
        (∀ t : ℝ, |t| < 1 → H (0, t) ∈ range (b (idx i))) ∧ ContDiff ℝ ∞ T ∧
        (∀ t, 0 < deriv T t) ∧ (∀ t : ℝ, |t| < 3 / 2 → |T t| < 1) ∧
        ∀ t : ℝ, |t| ≤ 1 → D i (0, t) = H (0, T t)) ∧
      ∀ i, ∃ Ln Lf : Fin d → Set ℝ, IsRadialFamily (subBand (D i) (-3 / 4) (1 / 4)) a Ln ∧
        IsRadialFamily (subBand (D i) (3 / 4) (1 / 4)) a Lf ∧ (∀ j, 0 ∉ Ln j ∧ 0 ∉ Lf j) ∧
        ∃ s : ℝ, (∀ j, s ∉ Ln j) ∧ (∀ l : ℤ, s ≠ l * (2 * π)) ∧
          ∃ C : Set S, IsCompact C ∧ IsPreconnected C ∧ z ∈ C ∧ D i (s, -39 / 40) ∈ C ∧
            Disjoint C (circleSet a) ∧ Disjoint C (circleSet b) ∧
            ∀ l (p : ℝ × ℝ), |p.2| < 39 / 40 → D l p ∉ C := by
  classical
  -- positive bands
  set P : Fin k → Prop := fun i => ∀ p : ℝ × ℝ, |p.2| < 1 →
    0 < signedArea (bandDeriv (G i) p ((1 : ℝ), (0 : ℝ))) (bandDeriv (G i) p ((0 : ℝ), (1 : ℝ)))
  set H : Fin k → ℝ × ℝ → S := fun i => if P i then G i else fun p => G i (-p.1, p.2) with hH'
  have hH : IsCrossingBands a b z idx (4 / 5) H := hG.flip P
  have hHpos : ∀ i (p : ℝ × ℝ), |p.2| < 1 → 0 < signedArea (bandDeriv (H i) p ((1 : ℝ), (0 : ℝ)))
      (bandDeriv (H i) p ((0 : ℝ), (1 : ℝ))) := fun i p hp => by
    simp only [hH']
    split_ifs with h
    · exact h p hp
    · rw [(isBand_flip (hG.isBand i)).2 p hp, neg_pos]
      exact ((forall_pos_or_forall_neg (hG.isBand i)).resolve_left h) _ hp
  have hHG : ∀ i (p : ℝ × ℝ), ∃ q : ℝ × ℝ, q.2 = p.2 ∧ H i p = G i q := fun i p => by
    simp only [hH']
    split_ifs
    exacts [⟨p, rfl, rfl⟩, ⟨(-p.1, p.2), rfl, rfl⟩]
  have hHπ : ∀ i t, H i (π, t) = G i (π, t) := fun i t => by
    simp only [hH']
    split_ifs
    · rfl
    · show G i (-π, t) = G i (π, t)
      rw [← (hG.isBand i).periodic (-π) t]
      congr 2
      ring
  -- a height regular in every band on both sides
  have hreg : ∀ᵐ c : ℝ, ∀ i j, ∀ s θ, |(0 : ℝ) + c| < 1 →
      (a j ∘ Circle.exp) s = H i (θ, 0 + c) →
      signedArea (curveVelocity (a j ∘ Circle.exp) s)
        (curveVelocity (fun u => H i (u, 0 + c)) θ) ≠ 0 :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => (hH.isBand i).ae_transverse_graph_add
      (g := fun _ => (0 : ℝ)) contDiff_const (fun _ => rfl)
      ((ha.1 j).contMDiff.comp contMDiff_circleExp)
  obtain ⟨h, hh, hreg1, hreg2⟩ := (Measure.dense_of_ae (hreg.and
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
      hreg))).inter_open_nonempty (Ioo (87 / 100 : ℝ) (89 / 100)) isOpen_Ioo
    (nonempty_Ioo.2 (by norm_num))
  have habs : |h| = h := abs_of_pos (by linarith [hh.1])
  choose wn σn hwn hσn hσn2 hσn' hσn0 hmn hdn using fun i => exists_heightStraighten ha hb hH i
    (e := -h) (by rw [abs_neg, habs]; linarith [hh.1]) (by rw [abs_neg, habs]; linarith [hh.2])
    fun j s θ e => by
      simpa using hreg2 i j s θ (by rw [zero_add, abs_neg, habs]; linarith [hh.2])
        (by simpa using e)
  choose wf σf hwf hσf hσf2 hσf' hσf0 hmf hdf using fun i => exists_heightStraighten ha hb hH i
    (e := h) (by rw [habs]; linarith [hh.1]) (by rw [habs]; linarith [hh.2])
    fun j s θ e => by
      simpa using hreg1 i j s θ (by rw [zero_add, habs]; linarith [hh.2]) (by simpa using e)
  -- the change of heights
  obtain ⟨ε, hε, hεn, hεf, hε1⟩ : ∃ ε : ℝ, 0 < ε ∧ (∀ i, 2 * ε < wn i) ∧ (∀ i, 2 * ε < wf i) ∧
      ε < 1 / 100 := by
    have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), (∀ i, 2 * ε < wn i) ∧ (∀ i, 2 * ε < wf i) ∧ ε < 1 / 100 :=
      (eventually_all.2 fun i => ContinuousAt.eventually_lt (by fun_prop) continuousAt_const
        (by simpa using hwn i)).and ((eventually_all.2 fun i =>
          ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using hwf i)).and
        (eventually_lt_nhds (by norm_num)))
    exact ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists.imp fun ε h => ⟨h.2, h.1⟩
  obtain ⟨T, hT, hT', hTl, hTr⟩ := SmoothReparam.exists_contDiff_deriv_pos_eq_affine (a := -(2 / 5))
    (b := 2 / 5) (β₀ := -h + 3 / 4 * ε) (β₁ := h - 3 / 4 * ε) (by norm_num) hε hε
    (by linarith [hh.1])
  have hTm : StrictMono T := strictMono_of_deriv_pos hT'
  have hT2 : ∀ t : ℝ, |t| < 3 / 2 → |T t| < 1 := fun t ht => by
    have h1 := hTm (abs_lt.1 ht).1
    have h2 := hTm (abs_lt.1 ht).2
    rw [hTl (-(3 / 2)) (by norm_num)] at h1
    rw [hTr (3 / 2) (by norm_num)] at h2
    exact abs_lt.2 ⟨by linarith [hh.2], by linarith [hh.2]⟩
  have hT9 : ∀ t : ℝ, |t| < 1 → |T t| < 9 / 10 := fun t ht => by
    have h1 := hTm (abs_lt.1 ht).1
    have h2 := hTm (abs_lt.1 ht).2
    rw [hTl (-1) (by norm_num)] at h1
    rw [hTr 1 (by norm_num)] at h2
    exact abs_lt.2 ⟨by linarith [hh.2], by linarith [hh.2]⟩
  have hT1 : ∀ t : ℝ, |t| < 1 → |T t| < 1 := fun t ht => (hT9 t ht).trans (by norm_num)
  -- the change of angles
  set χn : ℝ → ℝ := fun t => 1 - Real.smoothStep (-(1 / 2)) (-(9 / 20)) t
  set χf : ℝ → ℝ := Real.smoothStep (9 / 20) (1 / 2)
  set ξn : Fin k → ℝ → ℝ := fun i t => ε / wn i * (t + 3 / 4)
  set ξf : Fin k → ℝ → ℝ := fun i t => ε / wf i * (t - 3 / 4)
  set σ : Fin k → ℝ × ℝ → ℝ := fun i p => p.1 + χn p.2 * (σn i (p.1, ξn i p.2) - p.1) +
    χf p.2 * (σf i (p.1, ξf i p.2) - p.1) with hσ'
  have hχn1 : ∀ {t : ℝ}, t ≤ -(1 / 2) → χn t = 1 := fun ht => by
    show 1 - Real.smoothStep (-(1 / 2)) (-(9 / 20)) _ = 1
    rw [Real.smoothStep_of_le (by norm_num) ht, sub_zero]
  have hχn0 : ∀ {t : ℝ}, -(9 / 20) ≤ t → χn t = 0 := fun ht => by
    show 1 - Real.smoothStep (-(1 / 2)) (-(9 / 20)) _ = 0
    rw [Real.smoothStep_of_ge (by norm_num) ht, sub_self]
  have hχf0 : ∀ {t : ℝ}, t ≤ 9 / 20 → χf t = 0 := fun ht =>
    Real.smoothStep_of_le (by norm_num) ht
  have hχf1 : ∀ {t : ℝ}, 1 / 2 ≤ t → χf t = 1 := fun ht =>
    Real.smoothStep_of_ge (by norm_num) ht
  have hχ01 : ∀ lo hi t, Real.smoothStep lo hi t ∈ Icc (0 : ℝ) 1 := fun lo hi t => by
    simp only [Real.smoothStep, mem_Icc]
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hξn : ∀ i {t : ℝ}, -1 ≤ t → t ≤ -(9 / 20) → |ξn i t| < 1 := fun i t h1 h2 => by
    have h3 : ε / wn i < 1 / 2 := by rw [div_lt_iff₀ (hwn i)]; linarith [hεn i]
    have h4 : 0 < ε / wn i := div_pos hε (hwn i)
    exact abs_lt.2 ⟨by simp only [ξn]; nlinarith, by simp only [ξn]; nlinarith⟩
  have hξf : ∀ i {t : ℝ}, t ≤ 1 → 9 / 20 ≤ t → |ξf i t| < 1 := fun i t h1 h2 => by
    have h3 : ε / wf i < 1 / 2 := by rw [div_lt_iff₀ (hwf i)]; linarith [hεf i]
    have h4 : 0 < ε / wf i := div_pos hε (hwf i)
    exact abs_lt.2 ⟨by simp only [ξf]; nlinarith, by simp only [ξf]; nlinarith⟩
  have hσs : ∀ i, ContDiff ℝ ∞ (σ i) := fun i => by
    have h1 : ContDiff ℝ ∞ χn := contDiff_const.sub (Real.contDiff_smoothStep _ _)
    have h2 : ContDiff ℝ ∞ χf := Real.contDiff_smoothStep _ _
    simp only [hσ', ξn, ξf]
    exact (contDiff_fst.add ((h1.comp contDiff_snd).mul
      (((hσn i).comp (contDiff_fst.prodMk (by fun_prop))).sub contDiff_fst))).add
        ((h2.comp contDiff_snd).mul
          (((hσf i).comp (contDiff_fst.prodMk (by fun_prop))).sub contDiff_fst))
  have hσ2' : ∀ i s t, σ i (s + 2 * π, t) = σ i (s, t) + 2 * π := fun i s t => by
    simp only [hσ', hσn2, hσf2]
    ring
  have hσpos : ∀ i (p : ℝ × ℝ), |p.2| ≤ 1 → 0 < deriv (fun s => σ i (s, p.2)) p.1 := by
    intro i p hp
    have hdn : HasDerivAt (fun s => σn i (s, ξn i p.2))
        (deriv (fun s => σn i (s, ξn i p.2)) p.1) p.1 :=
      (((hσn i).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) p.1).hasDerivAt
    have hdf : HasDerivAt (fun s => σf i (s, ξf i p.2))
        (deriv (fun s => σf i (s, ξf i p.2)) p.1) p.1 :=
      (((hσf i).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) p.1).hasDerivAt
    have hd : HasDerivAt (fun s => σ i (s, p.2))
        (1 + χn p.2 * (deriv (fun s => σn i (s, ξn i p.2)) p.1 - 1) +
          χf p.2 * (deriv (fun s => σf i (s, ξf i p.2)) p.1 - 1)) p.1 :=
      ((hasDerivAt_id' p.1).add ((hdn.sub (hasDerivAt_id' p.1)).const_mul (χn p.2))).add
        ((hdf.sub (hasDerivAt_id' p.1)).const_mul (χf p.2))
    rw [hd.deriv]
    rcases le_or_gt p.2 (-(9 / 20)) with hn | hn
    · have h := hσn' i (p.1, ξn i p.2) (hξn i (abs_le.1 hp).1 hn)
      rw [hχf0 (by linarith), zero_mul, add_zero]
      obtain ⟨h1, h2⟩ := hχ01 (-(1 / 2)) (-(9 / 20)) p.2
      simp only [χn]
      rcases h1.eq_or_lt with h3 | h3
      · rw [← h3, sub_zero, one_mul, add_sub_cancel]
        exact h
      · nlinarith [mul_nonneg (sub_nonneg.2 h2) h.le]
    · rw [hχn0 hn.le, zero_mul, add_zero]
      rcases le_or_gt p.2 (9 / 20) with hf | hf
      · simp [hχf0 hf]
      · have h := hσf' i (p.1, ξf i p.2) (hξf i (abs_le.1 hp).2 hf.le)
        obtain ⟨h1, h2⟩ := hχ01 (9 / 20) (1 / 2) p.2
        simp only [χf]
        rcases h2.eq_or_lt with h3 | h3
        · rw [h3, one_mul, add_sub_cancel]
          exact h
        · nlinarith [mul_nonneg h1 h.le]
  have hσ0' : ∀ i {t : ℝ}, |t| ≤ 1 → σ i (0, t) = 0 := fun i t ht => by
    simp only [hσ']
    rcases le_or_gt t (-(9 / 20)) with hn | hn
    · rw [hσn0 i _ (hξn i (abs_le.1 ht).1 hn), hχf0 (by linarith)]
      ring
    rcases le_or_gt t (9 / 20) with hf | hf
    · rw [hχn0 hn.le, hχf0 hf]
      ring
    · rw [hσf0 i _ (hξf i (abs_le.1 ht).2 hf.le), hχn0 hn.le]
      ring
  have hσnear : ∀ i s {t : ℝ}, t ≤ -(1 / 2) → σ i (s, t) = σn i (s, ξn i t) := fun i s t ht => by
    simp only [hσ', hχn1 ht, hχf0 (show t ≤ 9 / 20 by linarith)]
    ring
  have hσfar : ∀ i s {t : ℝ}, 1 / 2 ≤ t → σ i (s, t) = σf i (s, ξf i t) := fun i s t ht => by
    simp only [hσ', hχf1 ht, hχn0 (show -(9 / 20) ≤ t by linarith)]
    ring
  set D : Fin k → ℝ × ℝ → S := fun i p => H i (σ i p, T p.2) with hD
  have hDB := fun i => isBand_stripReparam (hH.isBand i) (hσs i) hT hT' hT1 (hσ2' i)
      (fun p hp => hσpos i p hp.le)
  have hσz : ∀ i (p : ℝ × ℝ), |p.2| ≤ 1 →
      ((∃ l : ℤ, σ i p = l * (2 * π)) ↔ ∃ l : ℤ, p.1 = l * (2 * π)) := by
    intro i p hp
    have hm : StrictMono fun s => σ i (s, p.2) :=
      strictMono_of_deriv_pos fun s => hσpos i (s, p.2) hp
    have hper : Periodic (fun s => σ i (s, p.2) - s) (2 * π) := fun s => by simp [hσ2']
    have hz : ∀ l : ℤ, σ i (l * (2 * π), p.2) = l * (2 * π) := fun l => by
      have := hper.int_mul l 0
      simp only [zero_add, hσ0' i hp] at this
      linarith
    refine ⟨fun ⟨l, hl⟩ => ⟨l, hm.injective ?_⟩, fun ⟨l, hl⟩ => ⟨l, ?_⟩⟩
    · show σ i (p.1, p.2) = σ i (l * (2 * π), p.2)
      rw [hz, ← hl]
    · rw [show p = (p.1, p.2) from rfl, hl, hz]
  have hTmid : T (-(1 / 2)) < -(4 / 5) ∧ 4 / 5 < T (1 / 2) := by
    rw [hTl _ (by norm_num), hTr _ (by norm_num)]
    constructor <;> linarith [hh.1]
  have hDC : IsCrossingBands a b z idx (1 / 2) D := by
    refine ⟨fun i => (hDB i).1, fun i j p q hp hq e =>
        hH.disjoint i j (σ i p, T p.2) (σ j q, T q.2) (hT1 _ hp) (hT1 _ hq) e,
      fun i p hp => hH.ne_base i (σ i p, T p.2) (hT1 _ hp),
      fun i p j hp => hH.eq_idx i (σ i p, T p.2) j (hT1 _ hp),
      fun i p hp => (hH.mem_iff i (σ i p, T p.2) (hT1 _ hp)).trans (hσz i p hp.le),
      fun i x hx => ?_⟩
    obtain ⟨t, ht, rfl⟩ := hH.middle i x hx
    obtain ⟨s, hs, hst⟩ := intermediate_value_Ioo (by norm_num : (-(1 / 2) : ℝ) ≤ 1 / 2)
      hT.continuous.continuousOn (show t ∈ Ioo _ _ from
        ⟨by linarith [hTmid.1, (abs_lt.1 ht).1], by linarith [hTmid.2, (abs_lt.1 ht).2]⟩)
    refine ⟨s, abs_lt.2 hs, ?_⟩
    simp only [hD, hσ0' i (show |s| ≤ 1 from ((abs_lt.2 hs).trans (by norm_num)).le), hst]
  refine ⟨D, hDC, fun i t ht => ⟨T t, hT9 t ht, ?_⟩, fun i => (hDB i).2 (hHpos i),
    fun i p j hp hm => ?_, fun i => ⟨H i, T,
    hH.isBand i, fun t ht => hH.radius_mem i ht, hT, hT', hT2, fun t ht => ?_⟩, fun i => ?_⟩
  · refine (Isotopy.surjective_of_add_period (h := fun s => σ i (s, t))
      ((hσs i).continuous.comp (by fun_prop)) fun s => hσ2' i s t).range_comp
      (fun s => H i (s, T t)) |>.trans ?_
    simp only [hH']
    split_ifs
    exacts [rfl, (Equiv.neg ℝ).surjective.range_comp fun s => G i (s, T t)]
  · have hTp : |T p.2| < 1 := hT2 _ (hp.trans_lt (by norm_num))
    obtain rfl := hH.eq_idx i (σ i p, T p.2) j hTp hm
    exact ⟨rfl, (hσz i p hp).1 ((hH.mem_iff i (σ i p, T p.2) hTp).1 hm)⟩
  · simp only [hD, hσ0' i ht]
  have hnear : ∀ j (p : ℝ × ℝ), |p.2| < 1 → (subBand (D i) (-3 / 4) (1 / 4) p ∈ range (a j) ↔
      p.1 ∈ {x | H i (x, -h) ∈ range (a j)}) := fun j p hp => by
    obtain ⟨h1, h2⟩ := abs_lt.1 hp
    have hT0 : T (1 / 4 * p.2 + -3 / 4) = wn i * (ε / wn i * (1 / 4 * p.2)) + -h := by
      rw [hTl _ (by linarith), ← mul_assoc (wn i), mul_div_cancel₀ _ (hwn i).ne']
      ring
    show H i (σ i (p.1, 1 / 4 * p.2 + -3 / 4), T (1 / 4 * p.2 + -3 / 4)) ∈ range (a j) ↔ _
    rw [hσnear i _ (by linarith), hT0,
      show ξn i (1 / 4 * p.2 + -3 / 4) = ε / wn i * (1 / 4 * p.2) by simp only [ξn]; ring]
    exact hmn i j (p.1, ε / wn i * (1 / 4 * p.2)) (by
      have := hξn i (t := 1 / 4 * p.2 + -3 / 4) (by linarith) (by linarith)
      rwa [show ξn i (1 / 4 * p.2 + -3 / 4) = ε / wn i * (1 / 4 * p.2) by
        simp only [ξn]; ring] at this)
  have hfar : ∀ j (p : ℝ × ℝ), |p.2| < 1 → (subBand (D i) (3 / 4) (1 / 4) p ∈ range (a j) ↔
      p.1 ∈ {x | H i (x, h) ∈ range (a j)}) := fun j p hp => by
    obtain ⟨h1, h2⟩ := abs_lt.1 hp
    have hT0 : T (1 / 4 * p.2 + 3 / 4) = wf i * (ε / wf i * (1 / 4 * p.2)) + h := by
      rw [hTr _ (by linarith), ← mul_assoc (wf i), mul_div_cancel₀ _ (hwf i).ne']
      ring
    show H i (σ i (p.1, 1 / 4 * p.2 + 3 / 4), T (1 / 4 * p.2 + 3 / 4)) ∈ range (a j) ↔ _
    rw [hσfar i _ (by linarith), hT0,
      show ξf i (1 / 4 * p.2 + 3 / 4) = ε / wf i * (1 / 4 * p.2) by simp only [ξf]; ring]
    exact hmf i j (p.1, ε / wf i * (1 / 4 * p.2)) (by
      have := hξf i (t := 1 / 4 * p.2 + 3 / 4) (by linarith) (by linarith)
      rwa [show ξf i (1 / 4 * p.2 + 3 / 4) = ε / wf i * (1 / 4 * p.2) by
        simp only [ξf]; ring] at this)
  have h00 : ∀ {e : ℝ}, 4 / 5 ≤ |e| → |e| < 1 → ∀ j, H i (0, e) ∉ range (a j) := by
    intro e he he1 j hj
    obtain ⟨t, ht, e'⟩ := hH.middle i _ ⟨hH.radius_mem i he1, mem_iUnion_of_mem j hj⟩
    have h2 : e = t := ((hH.isBand i).injective (0, e) (0, t) he1 (ht.trans (by norm_num)) e').1
    exact absurd ht (not_lt.2 (h2 ▸ he))
  refine ⟨_, _, ⟨ha.1, hnear, hdn i⟩, ⟨ha.1, hfar, hdf i⟩, fun j => ⟨?_, ?_⟩, ?_⟩
  · exact h00 (by rw [abs_neg, habs]; linarith [hh.1]) (by rw [abs_neg, habs]; linarith [hh.2]) j
  · exact h00 (by rw [habs]; linarith [hh.1]) (by rw [habs]; linarith [hh.2]) j
  -- the tip
  set L := T (-39 / 40) with hL'
  have hLeq : L = -h - 9 / 40 * ε := by rw [hL', hTl _ (by norm_num)]; ring
  have hTr' : T (39 / 40) = -L := by rw [hTr _ (by norm_num), hLeq]; ring
  obtain ⟨C, hCc, hCp, hzC, hLC, hCa, hCb, hCG⟩ :=
    htip i L ⟨by linarith [hh.2], by linarith [hh.1]⟩
  obtain ⟨s, hs, hsπ⟩ := intermediate_value_Ioo Real.two_pi_pos.le
    ((hσs i).continuous.comp (f := fun s : ℝ => (s, (-39 / 40 : ℝ))) (by fun_prop)).continuousOn
    (show π ∈ Ioo (σ i (0, -39 / 40)) (σ i (2 * π, -39 / 40)) from by
      have h0 := hσ0' i (show |(-39 / 40 : ℝ)| ≤ 1 by norm_num)
      have h2 := hσ2' i 0 (-39 / 40)
      rw [zero_add] at h2
      rw [h2, h0]
      exact ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩)
  have htip' : D i (s, -39 / 40) = G i (π, L) := by
    rw [hL', ← hHπ i]
    simp only [hD]
    rw [show σ i (s, -39 / 40) = π from hsπ]
  refine ⟨s, fun j hj => ?_, fun l hl => ?_, C, hCc, hCp, hzC, htip' ▸ hLC, hCa, hCb,
    fun l p hp hm => ?_⟩
  · refine disjoint_left.1 hCa (htip'.symm ▸ hLC) (mem_iUnion_of_mem j ?_)
    have h' := (hnear j (s, -(9 / 10)) (by norm_num)).2 hj
    rwa [show subBand (D i) (-3 / 4) (1 / 4) (s, -(9 / 10)) = D i (s, -39 / 40) by
      simp only [subBand]; norm_num] at h'
  · rw [hl] at hs
    have h1 : (0 : ℤ) < l := by
      exact_mod_cast (pos_of_mul_pos_left hs.1 Real.two_pi_pos.le : (0 : ℝ) < l)
    have h2 : l < 1 := by
      exact_mod_cast (lt_of_mul_lt_mul_right (show (l : ℝ) * (2 * π) < 1 * (2 * π) by
        linarith [hs.2]) Real.two_pi_pos.le : (l : ℝ) < 1)
    omega
  · obtain ⟨q, hq, e⟩ := hHG l (σ l p, T p.2)
    refine hCG l q ?_ (show G l q ∈ C from e ▸ hm)
    rw [hq]
    have h1 := hTm (abs_lt.1 hp).1
    have h2 := hTm (abs_lt.1 hp).2
    rw [show -(39 / 40 : ℝ) = -39 / 40 by norm_num, ← hL'] at h1
    rw [hTr'] at h2
    exact abs_lt.2 ⟨by simp only [neg_neg]; exact h1, h2⟩

end FloerTheory.TorsionNonvanishing

end
