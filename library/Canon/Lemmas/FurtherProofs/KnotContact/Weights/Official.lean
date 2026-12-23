/-
The classes of the boundary arcs of a disc of a conormal torus give its weight and its word.
-/
import Canon.Lemmas.KnotContact.WeightUnique
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.OfficialCount
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Chord
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.NearestFrame

/-!
# Classes, weights and words of discs

A punctured disc of a conormal torus tends to the framed chords of its framed paths.  The classes
of its boundary arcs for the frames of these chords are its arc classes, and their sum is its
weight.

## Main results

* `KnotContact.ConeDisc.isFramedDisc`
* `KnotContact.ConeDisc.hasFramedWeight_of_hasClasses`
* `KnotContact.ConeDisc.hasDiscWord_of_hasClasses`
-/

open Set Filter Topology Metric Quaternion
open scoped Quaternion RealInnerProductSpace
open Manifold.ClosedBall.PositiveFrames (continuous_imVector imVector orthonormal_imPairFrame)

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase} {S : LinkCoordinates K p}

/-- Along an end a disc tends to the framed chord. -/
theorem FramedPath.tendsto_curve {u : ℂ → Phase} {x σ : ℝ} {c : ReebChord K}
    (γ : FramedPath K S.normal c) (h : IsAsymptoticTo u x σ c) {F : Filter ℂ}
    (hF : ∀ R : ℝ, ∀ᶠ z : ℂ in F, 0 ≤ (z - x).im ∧ z ≠ (x : ℂ) ∧ R ≤ σ * Real.log ‖z - x‖) :
    Tendsto (fun z => dist (unitCovector (u z)) ((γ.framedChord S).curve (z - x).arg)) F (𝓝 0) := by
  have h1 := tendsto_iff_dist_tendsto_zero.1 (tendsto_direction h hF)
  obtain ⟨a, -, hd⟩ := h
  obtain ⟨δ, hδ, C, R, hC⟩ := hd 0
  have h2 : Tendsto (fun z => dist (u z).1 ((γ.framedChord S).curve (z - x).arg).1) F (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun z => dist_nonneg)
      (g := fun z : ℂ => C * Real.exp (-δ * (σ * Real.log ‖z - x‖))) ?_ ?_
    · filter_upwards [hF R] with z ⟨h1, h2, h3⟩
      obtain ⟨hm, he, hre⟩ := exists_log_near h1 (sub_ne_zero.2 h2)
      have := hC _ hm (by rw [hre]; exact h3)
      rw [norm_iteratedFDerivWithin_zero, Prod.norm_def, he, add_sub_cancel, hre] at this
      have h4 : ((γ.framedChord S).curve (z - x).arg).1 =
          (chordCylinder c (Complex.log (z - x))).1 := by
        simp only [FramedPath.framedChord, chordCylinder, Complex.log_im]
      rw [dist_eq_norm, h4]
      exact (le_max_left _ _).trans this
    · have ht : Tendsto (fun z : ℂ => σ * Real.log ‖z - x‖) F atTop :=
        tendsto_atTop.2 fun R => (hF R).mono fun z hz => hz.2.2
      simpa using ((Real.tendsto_exp_atBot.comp
        (ht.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C)
  have h3 := h2.max h1
  rw [max_self] at h3
  exact h3

/-- Far out in the half plane. -/
theorem eventually_farEnd_log (R : ℝ) : ∀ᶠ z : ℂ in farEnd,
    0 ≤ (z - (0 : ℝ)).im ∧ z ≠ ((0 : ℝ) : ℂ) ∧ R ≤ 1 * Real.log ‖z - (0 : ℝ)‖ := by
  filter_upwards [eventually_far (Real.exp R)] with z ⟨hz, hn⟩
  have h0 : z ≠ 0 := fun e => by
    rw [e, norm_zero] at hn
    linarith [Real.exp_pos R]
  refine ⟨by simpa using (show 0 ≤ z.im from hz), by simpa using h0, ?_⟩
  have := Real.log_lt_log (Real.exp_pos R) hn
  rw [Real.log_exp] at this
  simpa using this.le

/-- Near a real point of the half plane. -/
theorem eventually_puncture_log (x R : ℝ) : ∀ᶠ z : ℂ in 𝓝[upperHalf \ {(x : ℂ)}] x,
    0 ≤ (z - x).im ∧ z ≠ (x : ℂ) ∧ R ≤ -1 * Real.log ‖z - x‖ := by
  have hb : ∀ᶠ v : ℂ in 𝓝 (x : ℂ), ‖v - x‖ < Real.exp (-R) :=
    mem_of_superset (Metric.ball_mem_nhds _ (Real.exp_pos _))
      fun v hv => by simpa [Metric.mem_ball, dist_eq_norm] using hv
  filter_upwards [mem_nhdsWithin_of_mem_nhds hb, self_mem_nhdsWithin] with v hv ⟨hu, hvi⟩
  have hne : v ≠ (x : ℂ) := hvi
  refine ⟨by simpa using (show 0 ≤ v.im from hu), hne, ?_⟩
  have := Real.log_lt_log (norm_pos_iff.2 (sub_ne_zero.2 hne)) hv
  rw [Real.log_exp] at this
  linarith

namespace ConeDisc

variable (D : ConeDisc K J) (S) (path : ∀ c : ReebChord K, FramedPath K S.normal c)

/-- A disc tends to the framed chords of its framed paths. -/
theorem isFramedDisc : S.IsFramedDisc D.toFun D.puncture
    (fun i => (path (D.negative i)).framedChord S) ((path D.positive).framedChord S) where
  continuousOn := D.contDiffOn.continuousOn
  fibre_ne_zero z hz hx := D.fibre_ne_zero z ⟨hz, hx⟩
  boundary t ht := Or.inl (D.boundary t ht)
  tendsto_top := by
    have h := (path D.positive).tendsto_curve D.asymptotic_positive eventually_farEnd_log
    simp only [Complex.ofReal_zero, sub_zero] at h
    exact h
  tendsto i := (path (D.negative i)).tendsto_curve (D.asymptotic_negative i)
    (eventually_puncture_log _)

theorem imQuat_direction_mul_self {z : ℂ} (hz : z ∈ puncturedHalf D.puncture) :
    imQuat (direction (D.toFun z)) * imQuat (direction (D.toFun z)) = -1 := by
  have h1 := EuclideanSpace.real_norm_sq_eq (direction (D.toFun z))
  rw [show ‖direction (D.toFun z)‖ = 1 by simp [direction, norm_smul, D.fibre_ne_zero z hz],
    Fin.sum_univ_three] at h1
  have key (q : ℍ[ℝ]) (h0 : q.re = 0) (h1 : 1 ^ 2 = q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) :
      q * q = -1 := by
    ext <;> simp [h0] <;> linarith
  exact key _ rfl h1

/-- The frames over a disc nearest to the frames `G`. -/
def nearestFrames (G : ℂ → sphere (0 : ℍ[ℝ]) 1) (z : ℂ) : sphere (0 : ℍ[ℝ]) 1 :=
  nearestFrame (imQuat (extendedDirection D z)) (G z)

variable {D S path} in
theorem isFrame_nearestFrames {G : ℂ → sphere (0 : ℍ[ℝ]) 1} (hG : Continuous G)
    (hne : ∀ z ∈ upperHalf, (∀ i, z ≠ D.puncture i) →
      (adPair (G z)).1 ≠ -imQuat (direction (D.toFun z)))
    (hfar : ∀ᶠ z in cocompact ℂ, G z = ((path D.positive).framedChord S).frame)
    (hnear : ∀ i, ∀ᶠ z in 𝓝 (D.puncture i : ℂ),
      G z = ((path (D.negative i)).framedChord S).frame) :
    IsFrame D.puncture D.toFun fun z => imVector (adPair (D.nearestFrames G z)).2 := by
  have hc : Continuous fun q : sphere (0 : ℍ[ℝ]) 1 => imVector (adPair q).2 :=
    continuous_imVector.comp (continuous_snd.comp continuous_adPair)
  have h1 (c : ReebChord K) : (adPair ((path c).framedChord S).frame).1 ≠ -imQuat c.start.2 :=
    ((path c).framedChord S).ne 0 ⟨le_rfl, Real.pi_pos.le⟩
  have h2 := (hc.tendsto _).comp (tendsto_nearestFrame
    ((continuous_imQuat.tendsto _).comp (tendsto_extendedDirection D))
    (tendsto_const_nhds.congr' (EventuallyEq.symm (hfar.filter_mono inf_le_left)))
    (h1 D.positive))
  refine ⟨fun z hz => (hc.tendsto _).comp (tendsto_nearestFrame
    ((continuous_imQuat.tendsto _).comp (continuousOn_extendedDirection D z hz))
    hG.continuousWithinAt ?_), ⟨_, h2⟩, fun z hz => ?_⟩
  · by_cases h : ∀ i, z ≠ D.puncture i
    · rw [(eventually_extendedDirection D h).eq_of_nhds]
      exact hne z hz h
    · obtain ⟨i, rfl⟩ : ∃ i, z = D.puncture i := by simpa [not_forall] using h
      rw [extendedDirection_puncture, (hnear i).self_of_nhds]
      exact h1 _
  · have h3 := orthonormal_imPairFrame (adPair_mem (D.nearestFrames G z))
    refine ⟨h3.1 1, ?_⟩
    have h4 : (adPair (D.nearestFrames G z)).1 = imQuat (direction (D.toFun z)) := by
      rw [nearestFrames, (eventually_extendedDirection D hz.2).eq_of_nhds]
      exact adPair_nearestFrame (D.imQuat_direction_mul_self hz) (hne z hz.1 hz.2)
    have h5 := h3.2 (by decide : (1 : Fin 3) ≠ 0)
    rwa [← imVector_imQuat (direction (D.toFun z)), ← h4]

/-- **Classes give the weight.** -/
theorem hasFramedWeight_of_hasClasses {A : Fin (D.arity + 1) → Fin 3 → ℤ}
    (hA : S.HasClasses D.toFun D.puncture (fun i => (path (D.negative i)).framedChord S)
      ((path D.positive).framedChord S) A) :
    D.HasArcTurns S.isSeifertNormal (fun c => (path c).toCappingCoord)
        (fun j l => A j l.castSucc) ∧
      D.HasFramedWeight S.isSeifertNormal path fun l => ∑ j, A j l := by
  obtain ⟨G, lift, hG, hne, hfar, hnear, hlift, hbot, htop, hpunc⟩ := hA
  have hcoord (t : ℝ) (ht : ∀ i, t ≠ D.puncture i) :
      torusPoint K S.normal (lift t 0) (lift t 1) = unitCovector (D.toFun t) ∧
        S.frameAt (lift t) = D.nearestFrames G t := by
    have ht' : ∀ i, (t : ℂ) ≠ D.puncture i := fun i h => ht i (Complex.ofReal_injective h)
    rw [nearestFrames, (eventually_extendedDirection D ht').eq_of_nhds]
    refine (LinkCoordinates.hasCoordinates_iff (fun h => ?_)
      (hne t (by simp [upperHalf]) ht')).1 (hlift t ht).2
    obtain ⟨-, s, hs, -⟩ := D.boundary t ht
    exact S.ne s (hs.trans h)
  have h1 : D.HasArcTurns S.isSeifertNormal (fun c => (path c).toCappingCoord)
      (fun j l => A j l.castSucc) := by
    let r (v : Fin 3 → ℝ) (l : Fin 2) : ℝ := v l.castSucc
    have hr : Continuous r := by fun_prop
    refine ⟨fun t => r (lift t), _, _, _, _, fun t ht => ⟨hr.continuousAt.comp (hlift t ht).1,
      (hcoord t ht).1⟩, (hr.tendsto _).comp htop, (hr.tendsto _).comp hbot,
      fun i => ⟨(hr.tendsto _).comp (hpunc i).1, (hr.tendsto _).comp (hpunc i).2⟩, fun j l => ?_⟩
    have e1 (c : ReebChord K) : r ((path c).framedChord S).left = (path c).finishAngles := by
      ext l
      fin_cases l <;> rfl
    have e2 (c : ReebChord K) : r ((path c).framedChord S).right = (path c).startAngles := by
      ext l
      fin_cases l <;> rfl
    simp only [e1, e2]
    have e3 (v : Fin 3 → ℝ) (n : Fin 3 → ℤ) :
        r (v + turns n) l = r v l + 2 * Real.pi * n l.castSucc := rfl
    induction j using Fin.lastCases with
    | last => simp [e2, e3]
    | cast i => simp [e1, e3]
  refine ⟨h1, ⟨_, h1, fun l => rfl⟩, ?_⟩
  let φ (v : Fin 3 → ℝ) : Fin 3 → ℝ := ![v 0, v 1, -(v 0 + v 1 + 2 * v 2)]
  have hφ : Continuous φ := by fun_prop
  refine ⟨_, fun t => φ (lift t), _, _, _, _, isFrame_nearestFrames hG hne hfar hnear,
    fun t ht => ⟨hφ.continuousAt.comp (hlift t ht).1, (hcoord t ht).1, ?_⟩,
    (hφ.tendsto _).comp htop, (hφ.tendsto _).comp hbot,
    fun i => ⟨(hφ.tendsto _).comp (hpunc i).1, (hφ.tendsto _).comp (hpunc i).2⟩, ?_⟩
  · obtain ⟨h2, h3⟩ := hcoord t ht
    set v := lift t
    have h4 : S.frameAt v * halfTurn (φ v 2) = S.frame (v 0, v 1) := by
      have : φ v 2 = -(v 0 + v 1 + 2 * v 2) := rfl
      rw [LinkCoordinates.frameAt, mul_assoc, ← halfTurn_add, this, add_neg_cancel, halfTurn_zero,
        mul_one]
    have h5 : (adPair (S.frameAt v)).1 = imQuat (direction (D.toFun t)) := by
      rw [LinkCoordinates.adPair_frameAt, h2]
      rfl
    have h7 := orthonormal_imPairFrame (adPair_mem (S.frameAt v))
    have h8 := adPair_mul_halfTurn_eq (q := S.frameAt v) (p := direction (D.toFun t))
      (e := imVector (adPair (S.frameAt v)).2) (by
        have h9 := h7.2 (by decide : (0 : Fin 3) ≠ 1)
        rwa [← imVector_imQuat (direction (D.toFun t)), ← h5])
      (Prod.ext h5 (imQuat_imVector (adPair_mem _).2.1).symm) (φ v 2)
    rw [h4, S.isTorusFrame.adPair_eq, Prod.mk.injEq] at h8
    simp only [← h3]
    exact (imVector_imQuat _).symm.trans ((congrArg imVector h8.2).trans (imVector_imQuat _))
  · have e1 (c : ReebChord K) (j : Fin 3) : φ ((path c).framedChord S).right j -
        φ ((path c).framedChord S).left j = (path c).jump j := by
      fin_cases j
      · rfl
      · rfl
      · simp [φ, FramedPath.framedChord, FramedPath.jump]
        ring
    have e2 (v : Fin 3 → ℝ) (n : Fin 3 → ℤ) : φ (v + turns n) = φ v + φ (turns n) := by
      ext j
      fin_cases j <;> simp [φ]
      ring
    have e3 : ∀ j, _ = ∑ i, φ (turns (A i)) j := fun j =>
      calc φ (((path D.positive).framedChord S).right + turns (A (Fin.last _))) j -
            φ ((path D.positive).framedChord S).left j - (path D.positive).jump j -
            ∑ i, (φ ((path (D.negative i)).framedChord S).right j -
              φ (((path (D.negative i)).framedChord S).left + turns (A i.castSucc)) j -
              (path (D.negative i)).jump j)
          = φ (turns (A (Fin.last _))) j - ∑ i : Fin D.arity, -φ (turns (A i.castSucc)) j := by
            rw [e2, Pi.add_apply, ← e1]
            congr 1
            · ring
            · refine Finset.sum_congr rfl fun i _ => ?_
              rw [e2, Pi.add_apply, ← e1]
              ring
        _ = _ := by
            rw [Fin.sum_univ_castSucc, Finset.sum_neg_distrib]
            ring
    refine ⟨(e3 0).trans ?_, (e3 1).trans ?_, ?_⟩
    · simp [φ, turns, Finset.mul_sum]
    · simp [φ, turns, Finset.mul_sum]
    · refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (e3 2) (e3 0)) (e3 1)).trans ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Int.cast_sum, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [φ, turns]
      ring

/-- The word and the exponent of `U` of a disc in terms of its classes. -/
theorem hasDiscWord_of_hasClasses {A : Fin (D.arity + 1) → Fin 3 → ℤ}
    (hA : S.HasClasses D.toFun D.puncture (fun i => (path (D.negative i)).framedChord S)
      ((path D.positive).framedChord S) A) :
    D.HasDiscWord S.isSeifertNormal path
      (alternatingWord (fun j => Multiplicative.ofAdd (A j 0, A j 1)) D.negative)
      (∑ j, A j 2) := by
  obtain ⟨h1, h2⟩ := D.hasFramedWeight_of_hasClasses S path hA
  exact ⟨_, _, h1, h2, rfl, rfl⟩

end ConeDisc

end KnotContact
