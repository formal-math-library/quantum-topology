/-
Representatives that stand still at both ends with a prescribed frame at one end.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.Coefficients
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.StaticRep
import Canon.Lemmas.FloerAnalysis.Transverse.RegularClass
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.FlatCharts
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Setting

/-!
# Static representatives with a prescribed frame

Every class of discs between two closed straight subsets has a representative that stands still at
both ends, and its frame at the first or at the last end may be prescribed.

## Main results

* `SeidelSmith.IsStraightPair.exists_isOver_still`: representatives whose map stands still.
* `SeidelSmith.exists_isStaticBeyond`, `SeidelSmith.exists_isStaticBeyond_last`: representatives
  that stand still with a prescribed frame at the first or at the last end.
-/

open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y z : X} {φ : WhitneyClass Tα Tβ x y}

/-- A half strip on which a map is constant is an exponential end. -/
theorem convergesExponentially_of_eq {f : ℝ × ℝ → X} {R : ℝ}
    (h : ∀ p ∈ halfStrip R, f p = z) : ConvergesExponentially 𝓘(ℝ, Fin d → ℂ) f z := by
  refine ⟨1, one_pos, R, fun p hp => by rw [h p hp]; exact mem_extChartAt_source z,
    contDiffOn_const.congr fun p hp => by rw [h p hp], fun n => ⟨0, fun p hp => ?_⟩⟩
  rw [iteratedFDerivWithin_congr (f := fun _ => (0 : Fin d → ℂ))
    (fun q hq => by rw [h q hq, sub_self]) hp]
  simp

/-- Over every class there is a representative whose map stands still at both ends. -/
theorem IsStraightPair.exists_isOver_still [T2Space X] (h : IsStraightPair (d := d) Tα Tβ)
    (hα : IsClosed Tα) (hβ : IsClosed Tβ) {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJ : IsTamedPath Tα Tβ J) (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ)
    (φ : WhitneyClass Tα Tβ x y) :
    ∃ (r : StripRep d X) (R : ℝ), 0 ≤ R ∧ r.IsOver φ ∧ ∀ p ∈ HeegaardFloer.strip,
      (p.2 ≤ -R → r.map p = x) ∧ (R ≤ p.2 → r.map p = y) := by
  obtain ⟨v, R, hR, hv, -, hvx, hvy, u, hw, rfl, hvu⟩ :=
    exists_static_map (h.hasFlatCharts hα hβ) φ
  have hform : ∀ p ∈ HeegaardFloer.strip, stripForm u p = v p := fun p hp => by
    rw [hvu p hp, Transverse.diskExtension_stripPoint]
  have hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u :=
    StripDisc.isSmoothUpToBoundary_of_stripForm (hv.congr hform)
  have hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y :=
    ⟨convergesExponentially_of_eq (R := R) fun p hp => by
        have hq : ((p.1, -p.2) : ℝ × ℝ) ∈ HeegaardFloer.strip := ⟨hp.1, mem_univ _⟩
        rw [hform _ hq, hvx _ hq (neg_le_neg hp.2)],
      convergesExponentially_of_eq (R := R) fun p hp => by
        have hq : p ∈ HeegaardFloer.strip := ⟨hp.1, mem_univ _⟩
        rw [hform _ hq, hvy _ hq hp.2]⟩
  have : Fact ((1 : ENNReal) ≤ 4) := ⟨by norm_num⟩
  obtain ⟨e, he, hye, hy0, heflat⟩ := h.exists_chart y hy
  obtain ⟨T, hTs, hTinj, hT₀, hT₁⟩ := GLUA.exists_rotation d
  obtain ⟨hgy, hgx⟩ := GLUA.stripForm_limits hw
  obtain ⟨F, O, R', hF, -⟩ := h.exists_discCoordinates hx
    (TR.contMDiffOn_stripForm_of_smooth hsm) (StripDisc.stripForm_mem_of_zero hw)
    (StripDisc.stripForm_mem_of_one hw) hgy hgx he ⟨hye, hy0⟩ heflat hTs hTinj hT₀ hT₁
  obtain ⟨ρ, hρ, hs⟩ := hF.exists_sectionChart (p := 4) hw hsm hends hx hy
    h.flattened_snd h.flattened_fst
  obtain ⟨R₀, -, hs⟩ := hs ρ ⟨hρ, le_rfl⟩
  obtain ⟨δ, hδ, hs⟩ := hs (R₀ + 1) (lt_add_one R₀)
  obtain ⟨Φ, Ψ, W, hW, -, ξ, hξ, -⟩ := hs δ ⟨hδ, le_rfl⟩
  have hr := Transverse.isOver_chartRep hJ.1 hW
    (h.isStripCoeff_const hJ hW (EuclideanSpace ℝ (Fin 0))) hw hsm hends hξ
  refine ⟨_, R, hR, hr, fun p hp => ?_⟩
  have hmap : (Transverse.chartRep Φ J (CR.rep ξ)).map p = v p := by
    rw [Transverse.map_chartRep, ← hξ.2 p hp, hform p hp]
  exact ⟨fun ht => hmap.trans (hvx p hp ht), fun ht => hmap.trans (hvy p hp ht)⟩

/-- The frame of a representative at a time at which its map is constant. -/
theorem frame_of_map_eq {r : StripRep d X} (hr : r.IsOver φ) {t : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, r.map (s, t) = z) :
    ContDiffOn ℝ ∞ (fun s => r.frame (s, t)) (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (r.frame (s, t))) ∧
      r.frame (0, t) '' realVectors d = tangentVectors Tβ z ∧
      r.frame (1, t) '' realVectors d = tangentVectors Tα z := by
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ((s, t) : ℝ × ℝ) ∈ HeegaardFloer.strip :=
    fun s hs => ⟨hs, mem_univ _⟩
  refine ⟨fun s hs => ?_, fun s hs => ?_, ?_, ?_⟩
  · have hz : r.map (s, t) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := by
      rw [h s hs]
      exact mem_extChartAt_source z
    refine ((contDiffWithinAt_frameInChart hr (hmem s hs) hz).1.comp
      (f := fun s' : ℝ => ((s', t) : ℝ × ℝ)) s
      (contDiffWithinAt_id.prodMk contDiffWithinAt_const) hmem).congr (fun s' hs' => ?_) ?_
    · exact (by rw [frameInChart_eq, h s' hs', chartDeriv_self]; rfl :
        r.frameInChart z (s', t) = r.frame (s', t)).symm
    · exact (by rw [frameInChart_eq, h s hs, chartDeriv_self]; rfl :
        r.frameInChart z (s, t) = r.frame (s, t)).symm
  · obtain ⟨h1, h2⟩ := hr.2.1 _ (hmem s hs)
    exact ⟨⟨r.frame (s, t), r.coframe (s, t), h1, h2⟩, rfl⟩
  · rw [(hr.2.2.2.2.1 t).2, h 0 (left_mem_Icc.2 zero_le_one)]
  · rw [(hr.2.2.2.2.1 t).1, h 1 (right_mem_Icc.2 zero_le_one)]

/-- A representative that stands still at an end, with the potential of its frame, has that end. -/
theorem hasEnd_of_eq {r : StripRep d X} {σ : ℤˣ} {R : ℝ} {l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hl : ContDiffOn ℝ ∞ l (Icc 0 1)) (hlu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s))
    (h : ∀ p ∈ HeegaardFloer.strip, R ≤ ((σ : ℤ) : ℝ) * p.2 → r.map p = z ∧ r.frame p = l p.1 ∧
      r.potential p = Ring.inverse (l p.1) * derivWithin l (Icc 0 1) p.1) :
    r.HasEnd z σ := by
  have hd : ContDiffOn ℝ ∞ (derivWithin l (Icc 0 1)) (Icc 0 1) :=
    hl.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp)
  refine hasEnd_of_endLimits (R := R) (l := l)
    (fun p hp hpR => (h p hp hpR).1.symm ▸ mem_extChartAt_source z) hlu
    ((EndLimit.const _ σ).congr (T₀ := R) fun p hp hpR => by rw [(h p hp hpR).1])
    ((EndLimit.of_fst hl σ).congr (T₀ := R) fun p hp hpR => ?_)
    ((EndLimit.of_fst ((IndexBridge.contDiffOn_ringInverse hl hlu).mul hd) σ).congr (T₀ := R)
      fun p hp hpR => (h p hp hpR).2.2)
  rw [frameInChart_eq, (h p hp hpR).1, (h p hp hpR).2.1, chartDeriv_self]
  rfl

/-- A representative whose map stands still at both ends can be changed to one that stands still
with a prescribed frame at the first end; the frames at both ends change alike. -/
theorem exists_isStaticBeyond {r₀ : StripRep d X} (hr₀ : r₀.IsOver φ) {R : ℝ} (hR : 0 ≤ R)
    (hend : ∀ p ∈ HeegaardFloer.strip, (p.2 ≤ -R → r₀.map p = x) ∧ (R ≤ p.2 → r₀.map p = y))
    {l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hl : ContDiffOn ℝ ∞ l (Icc 0 1))
    (hlu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s)) (hl₀ : l 0 '' realVectors d = tangentVectors Tβ x)
    (hl₁ : l 1 '' realVectors d = tangentVectors Tα x) :
    ∃ r : StripRep d X, r.IsOver φ ∧ r.IsStaticBeyond (R + 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, r.frame (s, -(R + 1)) = l s ∧ r.map (s, R + 1) = y ∧
        r.frame (s, R + 1) = r₀.frame (s, R) * (Ring.inverse (r₀.frame (s, -R)) * l s) := by
  classical
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, ((s, t) : ℝ × ℝ) ∈ HeegaardFloer.strip :=
    fun s hs t => ⟨hs, mem_univ _⟩
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨hm, hmu, hm₀, hm₁⟩ := frame_of_map_eq hr₀ (t := -R)
    fun s hs => (hend _ (hmem s hs _)).1 le_rfl
  obtain ⟨hp, hpu, -, -⟩ := frame_of_map_eq hr₀ (t := R)
    fun s hs => (hend _ (hmem s hs _)).2 le_rfl
  -- the change of the first end
  set E : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun s => Ring.inverse (r₀.frame (s, -R)) * l s
  have hE : ContDiffOn ℝ ∞ E (Icc 0 1) := (IndexBridge.contDiffOn_ringInverse hm hmu).mul hl
  have hEu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (E s) := fun s hs =>
    (hmu s hs).ringInverse.mul (hlu s hs)
  have hEr : ∀ s ∈ Icc (0 : ℝ) 1, l s '' realVectors d = r₀.frame (s, -R) '' realVectors d →
      E s '' realVectors d = realVectors d := fun s hs he => by
    have h1 : Ring.inverse (r₀.frame (s, -R)) * r₀.frame (s, -R) = 1 :=
      Ring.inverse_mul_cancel _ (hmu s hs)
    have h2 : ∀ v, Ring.inverse (r₀.frame (s, -R)) (r₀.frame (s, -R) v) = v := fun v =>
      DFunLike.congr_fun h1 v
    show (fun v => Ring.inverse (r₀.frame (s, -R)) (l s v)) '' realVectors d = _
    rw [← image_image, he, image_image]
    simp [h2]
  -- the clamped time
  have hclamp : ∀ p ∈ HeegaardFloer.strip,
      r₀.map (p.1, GLUA.clampTime R p.2) = r₀.map p := fun p hp => by
    obtain ⟨c1, c2, -, c4, -⟩ := GLUA.clampTime_eq (t := p.2) hR
    rcases le_total |p.2| R with h | h
    · rw [c1 h]
    have hq := hend _ (hmem p.1 hp.1 (GLUA.clampTime R p.2))
    rcases le_abs.1 h with h | h
    · exact (hq.2 (c2 h).1).trans ((hend p hp).2 h).symm
    · exact (hq.1 (c4 (by linarith)).2).trans ((hend p hp).1 (by linarith)).symm
  -- the potentials of the two ends
  set lp : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun s => r₀.frame (s, R) * E s
  have hlp : ContDiffOn ℝ ∞ lp (Icc 0 1) := hp.mul hE
  have hlpu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (lp s) := fun s hs => (hpu s hs).mul (hEu s hs)
  set Q : (ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun m s =>
    Ring.inverse (m s) * derivWithin m (Icc 0 1) s
  have hQ : ∀ m : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), ContDiffOn ℝ ∞ m (Icc 0 1) →
      (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (m s)) → ContDiffOn ℝ ∞ (Q m) (Icc 0 1) := fun m hm hmu =>
    (IndexBridge.contDiffOn_ringInverse hm hmu).mul
      (hm.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp))
  set m : ℝ × ℝ → X := fun p =>
    if p ∈ HeegaardFloer.strip then r₀.map p else if p.2 ≤ 0 then x else y
  set G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p =>
    if p ∈ HeegaardFloer.strip then r₀.frame (p.1, GLUA.clampTime R p.2) * E p.1 else 0
  set S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p =>
    GLUA.stepAfter R (-p.2) • Q l p.1 + GLUA.stepAfter R p.2 • Q lp p.1
  set r : StripRep d X := (m, G, fun p => Ring.inverse (G p), S)
  have hmap : ∀ p ∈ HeegaardFloer.strip, r.map p = r₀.map p := fun p hp => if_pos hp
  have hframe : ∀ p ∈ HeegaardFloer.strip,
      r.frame p = r₀.frame (p.1, GLUA.clampTime R p.2) * E p.1 := fun p hp => if_pos hp
  have hunit : ∀ p ∈ HeegaardFloer.strip, IsUnit (r.frame p) := fun p hp => by
    obtain ⟨h1, h2⟩ := hr₀.2.1 (p.1, GLUA.clampTime R p.2) (hmem p.1 hp.1 _)
    have h3 : IsUnit (r₀.frame (p.1, GLUA.clampTime R p.2)) := ⟨⟨_, _, h1, h2⟩, rfl⟩
    rw [hframe p hp]
    exact h3.mul (hEu p.1 hp.1)
  have hzero : ∀ T : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), (0 : ℝ) • T = 0 := fun T => zero_smul ℝ T
  -- the values at the two ends
  have hneg : ∀ p : ℝ × ℝ, p.2 ≤ -(R + 1) → r.map p = x ∧
      (p ∈ HeegaardFloer.strip → r.frame p = l p.1) ∧ r.potential p = Q l p.1 := fun p ht => by
    refine ⟨?_, fun hp => ?_, ?_⟩
    · by_cases hp : p ∈ HeegaardFloer.strip
      · rw [hmap p hp, (hend p hp).1 (by linarith)]
      · exact (if_neg hp).trans (if_pos (by linarith))
    · rw [hframe p hp, (GLUA.clampTime_eq hR).2.2.2.2 ht, ← mul_assoc,
        Ring.mul_inverse_cancel _ (hmu p.1 hp.1), one_mul]
    · show GLUA.stepAfter R (-p.2) • Q l p.1 + GLUA.stepAfter R p.2 • Q lp p.1 = _
      rw [GLUA.stepAfter_eq_one (show R + 1 ≤ -p.2 by linarith),
        GLUA.stepAfter_eq_zero (show p.2 ≤ R by linarith), one_smul, hzero, add_zero]
  have hpos : ∀ p : ℝ × ℝ, R + 1 ≤ p.2 → r.map p = y ∧
      (p ∈ HeegaardFloer.strip → r.frame p = lp p.1) ∧ r.potential p = Q lp p.1 := fun p ht => by
    refine ⟨?_, fun hp => ?_, ?_⟩
    · by_cases hp : p ∈ HeegaardFloer.strip
      · rw [hmap p hp, (hend p hp).2 (by linarith)]
      · exact (if_neg hp).trans (if_neg (by linarith))
    · rw [hframe p hp, (GLUA.clampTime_eq hR).2.2.1 ht]
    · show GLUA.stepAfter R (-p.2) • Q l p.1 + GLUA.stepAfter R p.2 • Q lp p.1 = _
      rw [GLUA.stepAfter_eq_zero (show -p.2 ≤ R by linarith), GLUA.stepAfter_eq_one ht, one_smul,
        hzero, zero_add]
  have hoff : ∀ p : ℝ × ℝ, p ∉ HeegaardFloer.strip → r.frame p = 0 := fun p hp => if_neg hp
  have hframe_eq : ∀ (s t t' : ℝ) (e : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      (((s, t) : ℝ × ℝ) ∈ HeegaardFloer.strip → r.frame (s, t) = e s) →
      (((s, t') : ℝ × ℝ) ∈ HeegaardFloer.strip → r.frame (s, t') = e s) →
        r.frame (s, t) = r.frame (s, t') := fun s t t' e h h' => by
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · rw [h (hmem s hs t), h' (hmem s hs t')]
    · rw [hoff _ fun hp => hs hp.1, hoff _ fun hp => hs hp.1]
  have hst : r.IsStaticBeyond (R + 1) := fun s t t' htt ht ht' => by
    rcases le_abs.1 ht with h | h <;> rcases le_abs.1 ht' with h' | h'
    · obtain ⟨a1, a2, a3⟩ := hpos (s, t) h
      obtain ⟨b1, b2, b3⟩ := hpos (s, t') h'
      exact ⟨a1.trans b1.symm, hframe_eq s t t' lp a2 b2, a3.trans b3.symm⟩
    · nlinarith
    · nlinarith
    · obtain ⟨a1, a2, a3⟩ := hneg (s, t) (by show t ≤ _; linarith)
      obtain ⟨b1, b2, b3⟩ := hneg (s, t') (by show t' ≤ _; linarith)
      exact ⟨a1.trans b1.symm, hframe_eq s t t' l a2 b2, a3.trans b3.symm⟩
  refine ⟨r, ⟨?_, fun p hp => ⟨Ring.mul_inverse_cancel _ (hunit p hp),
      Ring.inverse_mul_cancel _ (hunit p hp)⟩, ?_, ?_, fun t => ⟨?_, ?_⟩, ?_, ?_⟩, hst,
    fun s hs => ⟨(hneg (s, -(R + 1)) le_rfl).2.1 (hmem s hs _), (hpos (s, R + 1) le_rfl).1,
      (hpos (s, R + 1) le_rfl).2.1 (hmem s hs _)⟩⟩
  · obtain ⟨u, hu, hq, hru⟩ := hr₀.1
    exact ⟨u, hu, hq, fun p hp => (hmap p hp).trans (hru p hp)⟩
  · refine contMDiffOn_tangent_of_chart ((contMDiffOn_map hr₀).congr hmap) fun p hp w hw => ?_
    have hψ : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((q.1, GLUA.clampTime R q.2) : ℝ × ℝ) :=
      contDiff_fst.prodMk ((GLUA.contDiff_clampTime R).comp contDiff_snd)
    have hw' : r₀.map (p.1, GLUA.clampTime R p.2) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) w).source := by
      rwa [hclamp p hp, ← hmap p hp]
    have key : ∀ q ∈ HeegaardFloer.strip, chartDeriv w (r.map q) * r.frame q =
        r₀.frameInChart w (q.1, GLUA.clampTime R q.2) * E q.1 := fun q hq => by
      rw [hmap q hq, hframe q hq, ← hclamp q hq, ← mul_assoc]
      rfl
    have h1 : ContDiffWithinAt ℝ ∞ (fun q : ℝ × ℝ => r₀.frameInChart w
        (q.1, GLUA.clampTime R q.2)) HeegaardFloer.strip p :=
      (contDiffWithinAt_frameInChart hr₀ (hmem p.1 hp.1 _) hw').1.comp
        (f := fun q : ℝ × ℝ => ((q.1, GLUA.clampTime R q.2) : ℝ × ℝ)) p hψ.contDiffWithinAt
          fun q hq => hmem q.1 hq.1 _
    have h2 : ContDiffWithinAt ℝ ∞ (fun q : ℝ × ℝ => E q.1) HeegaardFloer.strip p :=
      (hE p.1 hp.1).comp p contDiffWithinAt_fst fun q hq => hq.1
    exact (h1.mul h2).congr key (key p hp)
  · have hc : ∀ m : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), ContDiffOn ℝ ∞ m (Icc 0 1) →
        (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (m s)) →
          ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Q m p.1) HeegaardFloer.strip := fun m hm hmu =>
      (hQ m hm hmu).comp contDiff_fst.contDiffOn fun p hp => hp.1
    exact ((((GLUA.contDiff_stepAfter R).comp contDiff_snd.neg).contDiffOn.smul (hc l hl hlu)).add
      (((GLUA.contDiff_stepAfter R).comp contDiff_snd).contDiffOn.smul (hc lp hlp hlpu)))
  · rw [hframe _ (hmem 1 h1m t), hmap _ (hmem 1 h1m t), ← hclamp _ (hmem 1 h1m t)]
    show (fun v => r₀.frame (1, GLUA.clampTime R t) (E 1 v)) '' realVectors d = _
    rw [← image_image, hEr 1 h1m (hl₁.trans hm₁.symm)]
    exact (hr₀.2.2.2.2.1 _).1
  · rw [hframe _ (hmem 0 h0m t), hmap _ (hmem 0 h0m t), ← hclamp _ (hmem 0 h0m t)]
    show (fun v => r₀.frame (0, GLUA.clampTime R t) (E 0 v)) '' realVectors d = _
    rw [← image_image, hEr 0 h0m (hl₀.trans hm₀.symm)]
    exact (hr₀.2.2.2.2.1 _).2
  · refine hasEnd_of_eq (R := R + 1) hl hlu fun p hp ht => ?_
    obtain ⟨a1, a2, a3⟩ := hneg p (by simp at ht; linarith)
    exact ⟨a1, a2 hp, a3⟩
  · refine hasEnd_of_eq (R := R + 1) hlp hlpu fun p hp ht => ?_
    obtain ⟨a1, a2, a3⟩ := hpos p (by simpa using ht)
    exact ⟨a1, a2 hp, a3⟩

/-- Such a representative with a prescribed frame at the last end. -/
theorem exists_isStaticBeyond_last {r₀ : StripRep d X} (hr₀ : r₀.IsOver φ) {R : ℝ} (hR : 0 ≤ R)
    (hend : ∀ p ∈ HeegaardFloer.strip, (p.2 ≤ -R → r₀.map p = x) ∧ (R ≤ p.2 → r₀.map p = y))
    {l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hl : ContDiffOn ℝ ∞ l (Icc 0 1))
    (hlu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s)) (hl₀ : l 0 '' realVectors d = tangentVectors Tβ y)
    (hl₁ : l 1 '' realVectors d = tangentVectors Tα y) :
    ∃ r : StripRep d X, r.IsOver φ ∧ r.IsStaticBeyond (R + 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, r.frame (s, R + 1) = l s := by
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, ((s, t) : ℝ × ℝ) ∈ HeegaardFloer.strip :=
    fun s hs t => ⟨hs, mem_univ _⟩
  obtain ⟨hm, hmu, hm₀, hm₁⟩ := frame_of_map_eq hr₀ (t := -R)
    fun s hs => (hend _ (hmem s hs _)).1 le_rfl
  obtain ⟨hp, hpu, hp₀, hp₁⟩ := frame_of_map_eq hr₀ (t := R)
    fun s hs => (hend _ (hmem s hs _)).2 le_rfl
  have himg : ∀ s ∈ Icc (0 : ℝ) 1, l s '' realVectors d = r₀.frame (s, R) '' realVectors d →
      (r₀.frame (s, -R) * (Ring.inverse (r₀.frame (s, R)) * l s)) '' realVectors d =
        r₀.frame (s, -R) '' realVectors d := fun s hs e => by
    have h : ∀ v, Ring.inverse (r₀.frame (s, R)) (r₀.frame (s, R) v) = v := fun v =>
      DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hpu s hs)) v
    show (fun v => r₀.frame (s, -R) (Ring.inverse (r₀.frame (s, R)) (l s v))) '' _ = _
    rw [← image_image (r₀.frame (s, -R)), ← image_image (⇑(Ring.inverse (r₀.frame (s, R)))), e,
      image_image (⇑(Ring.inverse (r₀.frame (s, R))))]
    simp only [h, image_id']
  obtain ⟨r, hr, hst, hrl⟩ := exists_isStaticBeyond hr₀ hR hend
    (hm.mul ((IndexBridge.contDiffOn_ringInverse hp hpu).mul hl))
    (fun s hs => (hmu s hs).mul ((hpu s hs).ringInverse.mul (hlu s hs)))
    ((himg 0 (left_mem_Icc.2 zero_le_one) (hl₀.trans hp₀.symm)).trans hm₀)
    ((himg 1 (right_mem_Icc.2 zero_le_one) (hl₁.trans hp₁.symm)).trans hm₁)
  refine ⟨r, hr, hst, fun s hs => (hrl s hs).2.2.trans ?_⟩
  rw [← mul_assoc (Ring.inverse (r₀.frame (s, -R))), Ring.inverse_mul_cancel _ (hmu s hs), one_mul,
    ← mul_assoc, Ring.mul_inverse_cancel _ (hpu s hs), one_mul]

end SeidelSmith
