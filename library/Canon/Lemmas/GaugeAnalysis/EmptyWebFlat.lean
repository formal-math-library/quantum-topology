/-
A flat marked connection on the pair of the empty web and the Hopf link at infinity.
-/
import Canon.Lemmas.GaugeAnalysis.EmptyWebFlat.Lift
import Canon.Lemmas.GaugeAnalysis.EmptyWebFlat.Positive
import Canon.Lemmas.GaugeAnalysis.MarkedExamples.Monodromy

/-!
# A flat marked connection for the empty web

The lift off the arc changes its sign on a small circle round the arc, as two regions meet above
and below it with different quaternions.  So it is a marking, and the flat bundle with it is a
marked connection that is critical without perturbation: the sphere with the Hopf link at infinity
and the marked ball has a flat marked connection.  Whether the empty perturbation is good, as
the data of `J♯` ask, is not addressed.

## Main results

* `GaugeAnalysis.EmptyWebFlat.isMarking_arcLift`: the lift is a marking.
* `GaugeAnalysis.EmptyWebFlat.exists_criticalPoint`: the flat marked connection.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.SphereModel
open GaugeAnalysis.WebAtlas FarTopology.Excision.ParallelFrame

noncomputable section

namespace GaugeAnalysis.EmptyWebFlat

variable {r : ℝ}

/-- The chart index used along the arc. -/
def arcIndex : Bool × Bool := (false, false)

/-- The point of that chart over a point near the arc, in the coordinates at infinity. -/
def nearArc (r : ℝ) (y : Space) : E3 :=
  split.symm ((split (bandInv r arcIndex (fromInfinity y : Four))).1,
    mainRoot (split (bandInv r arcIndex (fromInfinity y : Four))).2)

theorem nearArc_spec (hr : 0 < r) {y : Space}
    (h : (fromInfinity y : Four) ∈ bandImage r arcIndex) :
    nearArc r y ∈ band arcIndex ∧ coverPoint r arcIndex (nearArc r y) = fromInfinity y := by
  obtain ⟨hz, hzp⟩ := bandInv_mem hr h
  have hsq : WebAtlas.sq (nearArc r y) = bandInv r arcIndex (fromInfinity y : Four) := by
    refine split.injective ?_
    rw [WebAtlas.sq, split.apply_symm_apply, nearArc, split.apply_symm_apply]
    exact Prod.ext rfl (mainRoot_sq _)
  refine ⟨?_, by rw [coverPoint_eq, hsq, hzp]⟩
  show |(nearArc r y) 0 - bandMid arcIndex.2| < Real.pi / 2
  rw [nearArc, split_symm_zero]
  exact hz

theorem snd_split_bandInv (r : ℝ) (p : Four) :
    (split (bandInv r arcIndex p)).2 = ‖(linkPair r p).1‖⁻¹ • (linkPair r p).2 :=
  congrArg Prod.snd (split.apply_symm_apply _)

theorem continuousAt_nearArc {y : Space} (ha : 0 < (linkPair r (fromInfinity y)).1.re)
    (hb : 0 < (linkPair r (fromInfinity y)).2.re) : ContinuousAt (nearArc r) y := by
  have hp : (fromInfinity y : Four) ∈ bandImage r arcIndex := by
    show _ ∈ Complex.slitPlane
    simpa [arcIndex, bandMid, phase_zero, twist] using Complex.mem_slitPlane_iff.2 (Or.inl ha)
  have hF : Continuous fun y : Space => (fromInfinity y : Four) :=
    continuous_subtype_val.comp continuous_fromInfinity
  have hB : ContinuousAt (fun y : Space => split (bandInv r arcIndex (fromInfinity y : Four))) y :=
    split.continuous.continuousAt.comp
      (((contDiffOn_bandInv r arcIndex).continuousOn.continuousAt
        ((isOpen_bandImage r arcIndex).mem_nhds hp)).comp
          (f := fun y : Space => (fromInfinity y : Four)) hF.continuousAt)
  have hs : (split (bandInv r arcIndex (fromInfinity y : Four))).2 ∈ Complex.slitPlane := by
    rw [snd_split_bandInv]
    refine Or.inl ?_
    rw [Complex.smul_re, smul_eq_mul]
    exact mul_pos (inv_pos.2 (norm_pos_iff.2 fun e => by simp [e] at ha)) hb
  exact split.symm.continuous.continuousAt.comp
    (hB.fst.prodMk (ContinuousAt.comp (g := mainRoot) (continuousAt_mainRoot hs) hB.snd))

theorem im_linkPair_fromInfinity (r : ℝ) (y : Space) :
    ∃ c : ℝ, 0 < c ∧ (linkPair r (fromInfinity y)).1.im = c * y 2 ∧
      (linkPair r (fromInfinity y)).2.im = -(c * y 1) := by
  refine ⟨2 / ((1 + 3 * r ^ 2 / 64) * (1 + ‖y‖ ^ 2)) * (1 + 3 * r ^ 2 / 64), by positivity,
    ?_, ?_⟩ <;>
    rw [linkPair_fromInfinity] <;>
    simp only [Prod.smul_fst, Prod.smul_snd, Complex.smul_im, smul_eq_mul] <;> ring

/-- At principal branches for both components the quotient is that of the two fixed quaternions. -/
theorem regionFrame_four_mul_three (r : ℝ) (i : Bool × Bool) (x : E3) :
    regionFrame r 4 i x * star (regionFrame r 3 i x) =
      if lowerHalf (linkPair r (coverPoint r i x)).1 then -1 else 1 := by
  have e4 : ∀ k, rootSign r 4 i x k = rootSign r 3 i x k := fun _ => rfl
  have hf : ∀ a b, frameSign 4 a b = (if a then -1 else 1) * frameSign 3 a b := fun a b => by
    simp [frameSign, usesMain]
  rw [regionFrame, regionFrame, e4, e4, hf]
  have h1 := (unit_mul_star (norm_frameSign 3 (lowerHalf (linkPair r (coverPoint r i x)).1)
    (lowerHalf (linkPair r (coverPoint r i x)).2))).1
  have h2 := (unit_mul_star (norm_kleinLift (rootSign r 3 i x false) (rootSign r 3 i x true))).1
  rw [star_mul]
  split_ifs
  · rw [neg_one_mul, mul_neg, neg_mul, mul_assoc, ← mul_assoc (frameSign 3 _ _), h1, one_mul, h2]
  · rw [one_mul, mul_assoc, ← mul_assoc (frameSign 3 _ _), h1, one_mul, h2]

/-- The lift has monodromy `-1` round the arc. -/
theorem isMarking_arcLift (hr : 0 < r) :
    (arcLift hr).IsMarking (markedBall r) (hopfArc r) := by
  refine MarkedExamples.isMarking_of_jump _ (fun m hm => ?_) fun m hm => ?_ <;>
    obtain ⟨⟨harc, hball⟩, hS⟩ := hm <;>
    obtain ⟨y₀, -, rfl⟩ := id hball <;>
    obtain ⟨h1, h2, ha, hb⟩ := (mem_hopfArc_iff hr hS).1 harc
  · have hF := isOpenEmbedding_fromInfinity
    have hG : Continuous fun y : Space => linkPair r (fromInfinity y : Four) :=
      (contDiff_linkPair r).continuous.comp (continuous_subtype_val.comp hF.continuous)
    have hV := inter_mem ((isOpen_markedBall r).mem_nhds hball)
      ((isClosed_sharpSet hr).isOpen_compl.mem_nhds hS)
    refine Marking.isCodimTwoAt_of_parametrisation (hF.toOpenPartialHomeomorph _) (x := y₀)
      (mem_univ _) (i := 1) (j := 2) (by decide) ?_ hV
    filter_upwards [(continuous_fst.comp hG).continuousAt.eventually
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds ha),
      (continuous_snd.comp hG).continuousAt.eventually
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hb),
      hF.continuous.continuousAt hV] with y hya hyb hy
    rw [h1, h2]
    exact (mem_hopfArc_iff hr hy.2).trans
      ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hya, hyb⟩⟩
  have himg : ∀ {y : Space}, 0 < (linkPair r (fromInfinity y)).1.re →
      (fromInfinity y : Four) ∈ bandImage r arcIndex := fun {y} h => by
    show _ ∈ Complex.slitPlane
    simpa [arcIndex, bandMid, phase_zero, twist] using Complex.mem_slitPlane_iff.2 (Or.inl h)
  obtain ⟨hx₀, hx₀e⟩ := nearArc_spec hr (himg ha)
  refine ⟨arcIndex, nearArc r y₀, hx₀, hx₀e, fun O hO hxO => ?_⟩
  have hF : Continuous fromInfinity := continuous_fromInfinity
  have hG : Continuous fun y : Space => linkPair r (fromInfinity y : Four) :=
    (contDiff_linkPair r).continuous.comp (continuous_subtype_val.comp hF)
  obtain ⟨ε, hε, hB⟩ := Metric.eventually_nhds_iff_ball.1
    (((continuous_fst.comp hG).continuousAt.eventually
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds ha)).and
      (((continuous_snd.comp hG).continuousAt.eventually
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hb)).and
      ((hF.continuousAt.eventually ((isOpen_markedBall r).mem_nhds hball)).and
      ((hF.continuousAt.eventually ((isClosed_sharpSet hr).isOpen_compl.mem_nhds hS)).and
        ((continuousAt_nearArc ha hb).eventually (hO.mem_nhds hxO))))))
  have hpiece : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ y ∈ Metric.ball y₀ ε, (y 2 ≠ 0 ∨ σ * y 1 < 0) →
      nearArc r y ∈ pieceSet r arcIndex (if σ = 1 then 3 else 4) := by
    intro σ hσ y hy hside
    obtain ⟨hre1, hre2, hyball, hyS, -⟩ := hB y hy
    obtain ⟨hband, he⟩ := nearArc_spec hr (himg hre1)
    obtain ⟨c, hc, hi1, hi2⟩ := im_linkPair_fromInfinity r y
    have hfree : IsFree ({1, 2} : Finset (Fin 3)) (nearArc r y) := by
      by_contra hf
      exact hyS (he ▸ (coverPoint_mem_sharpSet_iff hr _).2 hf)
    refine ⟨⟨hband, hfree⟩, by
      rw [he]
      refine ⟨hyball, ?_⟩
      rintro (h | h)
      · exact hyS h
      · obtain ⟨e1, e2, -⟩ := (mem_hopfArc_iff hr hyS).1 h
        rcases hside with h' | h'
        · exact h' e2
        · simp [e1] at h', ?_⟩
    rw [he]
    rcases hσ with rfl | rfl <;> norm_num <;>
      refine ⟨Or.inl hre1, Or.inl hre2, ?_, ?_⟩ <;> simp <;>
      rcases hside with h' | h'
    · exact Or.inl (by rw [hi1]; positivity)
    · exact Or.inr (by rw [hi2]; nlinarith)
    · exact Or.inl (by rw [hi1]; positivity)
    · exact Or.inr (by rw [hi2]; nlinarith)
  set δ := ε / 4 with hδ'
  have hδ : 0 < δ := by positivity
  have coord : ∀ a b, (y₀ + pt 0 a b) 1 = a ∧ (y₀ + pt 0 a b) 2 = b := fun a b => by
    simp [h1, h2]
  have hin : ∀ a b : ℝ, |a| ≤ δ → |b| ≤ δ → y₀ + pt 0 a b ∈ Metric.ball y₀ ε :=
    fun a b ha' hb' => by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, EuclideanSpace.norm_eq,
      Real.sqrt_lt' hε]
    simp only [Fin.sum_univ_three, pt_zero, pt_one, pt_two, Real.norm_eq_abs, abs_zero]
    nlinarith [abs_nonneg a, abs_nonneg b]
  set above : Set Space := Metric.ball y₀ ε ∩ {y | 0 < y 2} with habove
  set below : Set Space := Metric.ball y₀ ε ∩ {y | y 2 < 0} with hbelow
  let side : ℝ → Set Space := fun σ => Metric.ball y₀ ε ∩ {y | σ * y 1 < 0}
  let part : ℝ → Set Space := fun σ => above ∪ side σ ∪ below
  have hl : ∀ k : Fin 3, IsLinearMap ℝ fun y : Space => y k :=
    fun k => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hd : |δ| ≤ δ := (abs_of_pos hδ).le
  have hd' : |-δ| ≤ δ := by rw [abs_neg]; exact hd
  have hup : y₀ + pt 0 0 δ ∈ above :=
    ⟨hin 0 δ (by simp [hδ.le]) hd, by
      show (0 : ℝ) < (y₀ + pt 0 0 δ) 2
      rw [(coord _ _).2]; exact hδ⟩
  have hdown : y₀ + pt 0 0 (-δ) ∈ below :=
    ⟨hin 0 (-δ) (by simp [hδ.le]) hd', by
      show (y₀ + pt 0 0 (-δ)) 2 < (0 : ℝ)
      rw [(coord _ _).2]; linarith⟩
  have hpart : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → IsPreconnected (nearArc r '' part σ) ∧
      nearArc r '' part σ ⊆ O ∩ pieceSet r arcIndex (if σ = 1 then 3 else 4) := by
    intro σ hσ
    have hsub : part σ ⊆ Metric.ball y₀ ε := by
      rintro y ((h | h) | h) <;> exact h.1
    have hs : |-(σ * δ)| ≤ δ := by rcases hσ with rfl | rfl <;> simp [abs_of_pos hδ]
    have hneg : σ * -(σ * δ) < 0 := by rcases hσ with rfl | rfl <;> simp <;> linarith
    have hmeet : ∀ b, |b| ≤ δ → y₀ + pt 0 (-(σ * δ)) b ∈ side σ := fun b hb' =>
      ⟨hin _ _ hs hb', by show σ * (y₀ + pt 0 (-(σ * δ)) b) 1 < 0; rw [(coord _ _).1]; exact hneg⟩
    have hside' : Convex ℝ (side σ) := by
      refine (convex_ball _ _).inter (convex_halfSpace_lt ?_ 0)
      exact ⟨fun a b => by simp [mul_add], fun c a => by simp; ring⟩
    have hpre : IsPreconnected (part σ) :=
      IsPreconnected.union (y₀ + pt 0 (-(σ * δ)) (-δ))
        (Or.inr (hmeet _ hd'))
        ⟨hin _ _ hs hd', by
          show (y₀ + pt 0 (-(σ * δ)) (-δ)) 2 < (0 : ℝ)
          rw [(coord _ _).2]; linarith⟩
        (IsPreconnected.union (y₀ + pt 0 (-(σ * δ)) δ)
          ⟨hin _ _ hs hd, by
            show (0 : ℝ) < (y₀ + pt 0 (-(σ * δ)) δ) 2
            rw [(coord _ _).2]; exact hδ⟩ (hmeet _ hd)
          ((convex_ball _ _).inter (convex_halfSpace_gt (hl 2) 0)).isPreconnected
          hside'.isPreconnected)
        ((convex_ball _ _).inter (convex_halfSpace_lt (hl 2) 0)).isPreconnected
    refine ⟨hpre.image _ fun y hy =>
      (continuousAt_nearArc (hB y (hsub hy)).1 (hB y (hsub hy)).2.1).continuousWithinAt, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨(hB y (hsub hy)).2.2.2.2, hpiece σ hσ y (hsub hy) ?_⟩
    rcases hy with (h | h) | h
    · exact Or.inl (ne_of_gt h.2)
    · exact Or.inr h.2
    · exact Or.inl (ne_of_lt h.2)
  -- the piece of the fourth region is not that of the third
  have hne : pieceSet r arcIndex 4 ≠ pieceSet r arcIndex 3 := by
    intro e
    have hy : y₀ + pt 0 δ 0 ∈ Metric.ball y₀ ε := hin δ 0 hd (by simp [hδ.le])
    have h4 : nearArc r (y₀ + pt 0 δ 0) ∈ pieceSet r arcIndex 4 := by
      have h := hpiece (-1) (Or.inr rfl) _ hy (Or.inr (by rw [(coord _ _).1]; linarith))
      rwa [if_neg (by norm_num)] at h
    rw [e] at h4
    have h3 := h4.2.2
    rw [(nearArc_spec hr (himg (hB _ hy).1)).2] at h3
    obtain ⟨c, hc, hi1, hi2⟩ := im_linkPair_fromInfinity r (y₀ + pt 0 δ 0)
    rw [(coord _ _).2, mul_zero] at hi1
    rw [(coord _ _).1] at hi2
    rcases h3.2.2.1 rfl with h | h
    · exact h hi1
    · rw [hi2] at h
      nlinarith
  have hr3 : regionOf r (arcIndex, pieceSet r arcIndex 3) = 3 := by simp [regionOf]
  have hr4 : regionOf r (arcIndex, pieceSet r arcIndex 4) = 4 := by simp [regionOf, hne]
  obtain ⟨hC3, hC3'⟩ := hpart 1 (Or.inl rfl)
  obtain ⟨hC4, hC4'⟩ := hpart (-1) (Or.inr rfl)
  simp only [if_true, show ((-1 : ℝ) = 1) = False by norm_num, if_false] at hC3' hC4'
  refine ⟨(arcIndex, pieceSet r arcIndex 3), ⟨3, rfl⟩, (arcIndex, pieceSet r arcIndex 4), ⟨4, rfl⟩,
    rfl, rfl, _, _, hC3, hC4, hC3', hC4', nearArc r (y₀ + pt 0 0 δ),
    ⟨⟨_, Or.inl (Or.inl hup), rfl⟩, ⟨_, Or.inl (Or.inl hup), rfl⟩⟩, nearArc r (y₀ + pt 0 0 (-δ)),
    ⟨⟨_, Or.inr hdown, rfl⟩, ⟨_, Or.inr hdown, rfl⟩⟩, ?_⟩
  have hval : ∀ y ∈ Metric.ball y₀ ε,
      lowerHalf (linkPair r (coverPoint r arcIndex (nearArc r y))).1 = decide (y 2 < 0) := by
    intro y hy
    obtain ⟨c, hc, hi1, -⟩ := im_linkPair_fromInfinity r y
    rw [(nearArc_spec hr (himg (hB y hy).1)).2, lowerHalf, hi1]
    exact decide_eq_decide.2 (by constructor <;> intro h <;> nlinarith)
  have hlift : ∀ x, (arcLift hr).lift (arcIndex, pieceSet r arcIndex 3)
      (arcIndex, pieceSet r arcIndex 4) x x =
        regionFrame r (regionOf r (arcIndex, pieceSet r arcIndex 4)) arcIndex x *
          star (regionFrame r 3 arcIndex x) := fun x =>
    congrArg (fun m => regionFrame r (regionOf r (arcIndex, pieceSet r arcIndex 4)) arcIndex x *
      star (regionFrame r m arcIndex x)) hr3
  rw [hlift, hlift, hr4, regionFrame_four_mul_three, regionFrame_four_mul_three, hval _ hup.1,
    hval _ hdown.1,    (coord _ _).2, (coord _ _).2, decide_eq_false (not_lt.2 hδ.le),
    decide_eq_true (neg_lt_zero.2 hδ)]
  simp only [Bool.false_eq_true, if_false, if_true]
  intro h
  have := congrArg (fun q : ℍ[ℝ] => q.re) h
  norm_num at this

/-- **A flat connection for the empty web.**  For each radius the sphere has an atlas along the
Hopf link at infinity, with the orientation of the sphere and convex chart domains, a metric, and a
marked connection on it that is critical without perturbation, the marking being the ball and the
arc. -/
theorem exists_criticalPoint (hr : 0 < r) :
    ∃ (A : BifoldAtlas 3 (𝓡 3) ThreeSphere (sharpSet Web.empty r)) (g : BifoldMetric A)
      (c : MarkedConnection A (markedBall r) (hopfArc r)),
      IsPositiveAtlas A ∧ A.IsOriented ∧ (∀ i, Convex ℝ (A.domain i)) ∧
        c.form ∈ criticalForms g ([] : Perturbation A (markedBall r) (hopfArc r)) c.spin := by
  obtain ⟨g⟩ := nonempty_metric_flatAtlas hr
  exact ⟨flatAtlas hr, g,
    ⟨flatBundle hr, 0, isConnection_zero hr, arcLift hr, isMarking_arcLift hr⟩,
    isPositiveAtlas_flatAtlas hr, isOriented_of_isPositiveAtlas (isPositiveAtlas_flatAtlas hr),
    convex_band, mem_criticalSet_zero hr g _⟩

end GaugeAnalysis.EmptyWebFlat

end
