/-
Angles on the unit conormal torus of a knot, and angles of frames over it.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.CappingPaths
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Lifting
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.SeifertFrame

/-!
# Angles of frames over the conormal torus

The two coordinates of the unit conormal lift are angles with whole turns as periods.  A frame of
quaternions over a point of the lift has a third angle, by which the tangent of the knot is turned
in the frame.  The three angles have as periods the whole turns with an even sum, because the
quaternion frame of the covector and the tangent changes its sign along both periods of the torus.
The jump of a framed path is the difference of the angles at the two ends of its chord.

## Main definitions

* `KnotContact.frameMap`: the point and the quaternion frame with three given angles.
* `KnotContact.framePeriods`: the group of its periods.

## Main results

* `KnotContact.IsSeifertNormal.exists_lift`: paths on the lift have continuous coordinates.
* `KnotContact.IsTorusFrame.isAngleMap`: the periods of the three angles.
* `KnotContact.IsTorusFrame.sub_sub_jump_mem`: the jump of a framed path.
-/

open Metric Quaternion Set
open Manifold.ClosedBall.PositiveFrames (imVector)
open scoped Quaternion RealInnerProductSpace

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {N : ℝ → Space} {R : ℝ × ℝ → sphere (0 : ℍ[ℝ]) 1}

/-- The points of the lift depend continuously on the coordinates. -/
theorem IsSeifertNormal.continuous_torusPoint (hN : IsSeifertNormal K N) :
    Continuous fun a : ℝ × ℝ ↦ torusPoint K N a.1 a.2 := by
  have hcross : Continuous fun q : Space × Space ↦ cross q.1 q.2 := by
    simp only [cross, crossProduct]
    fun_prop
  have hd : Continuous (deriv (K 0)) := (K.contDiff 0).continuous_deriv (by simp)
  have hT : Continuous (unitTangent K) :=
    (hd.norm.inv₀ fun s ↦ norm_ne_zero_iff.2 (K.deriv_ne_zero 0 s)).smul hd
  have hK := (K.contDiff 0).continuous
  have hN' := hN.contDiff.continuous
  exact (hK.comp continuous_fst).prodMk (((Real.continuous_cos.comp continuous_snd).smul
    (hN'.comp continuous_fst)).add ((Real.continuous_sin.comp continuous_snd).smul
      (hcross.comp ((hT.comp continuous_fst).prodMk (hN'.comp continuous_fst)))))

/-- Two coordinates give the same point when they differ by whole turns. -/
theorem IsSeifertNormal.torusPoint_eq_iff (hN : IsSeifertNormal K N) {s θ s' θ' : ℝ} :
    torusPoint K N s θ = torusPoint K N s' θ' ↔
      ∃ m n : ℤ, s' - s = m * (2 * Real.pi) ∧ θ' - θ = n * (2 * Real.pi) := by
  refine ⟨fun h ↦ exists_int_of_torusPoint_eq hN h.symm, ?_⟩
  rintro ⟨m, n, hm, hn⟩
  obtain rfl : s' = s + m * (2 * Real.pi) := by linarith
  obtain rfl : θ' = θ + n * (2 * Real.pi) := by linarith
  have h₁ := (K.periodic 0).int_mul m s
  have h₂ := hN.periodic.int_mul m s
  have h₃ := (periodic_velocity K).int_mul m s
  simp only [torusPoint, unitTangent, h₁, h₂, h₃, Real.cos_add_int_mul_two_pi,
    Real.sin_add_int_mul_two_pi]

/-- The quaternions of half angles have the double turns as periods. -/
theorem halfTurn_eq_iff {x y : ℝ} :
    halfTurn x = halfTurn y ↔ ∃ n : ℤ, y - x = n * (4 * Real.pi) := by
  constructor
  · intro h
    have hc := congrArg (fun q : sphere (0 : ℍ[ℝ]) 1 ↦ (q : ℍ[ℝ]).re) h
    have hs := congrArg (fun q : sphere (0 : ℍ[ℝ]) 1 ↦ (q : ℍ[ℝ]).imI) h
    obtain ⟨n, hn⟩ := exists_int_of_cos_sin (x := y / 2) (y := x / 2) hc.symm hs.symm
    exact ⟨n, by linarith⟩
  · rintro ⟨n, hn⟩
    have h : y / 2 = x / 2 + n * (2 * Real.pi) := by linarith
    refine Subtype.ext ?_
    simp only [halfTurn, h, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    rfl

/-- The whole turns of two angles. -/
def torusPeriods : AddSubgroup (Fin 2 → ℝ) where
  carrier := {v | ∀ j, ∃ m : ℤ, v j = m * (2 * Real.pi)}
  zero_mem' _ := ⟨0, by simp⟩
  add_mem' := fun hv hw j ↦ by
    obtain ⟨m, hm⟩ := hv j
    obtain ⟨n, hn⟩ := hw j
    exact ⟨m + n, by rw [Pi.add_apply, hm, hn]; push_cast; ring⟩
  neg_mem' := fun hv j ↦ by
    obtain ⟨m, hm⟩ := hv j
    exact ⟨-m, by rw [Pi.neg_apply, hm]; push_cast; ring⟩

/-- **The coordinates of the lift.** -/
theorem IsSeifertNormal.isAngleMap (hN : IsSeifertNormal K N) :
    IsAngleMap (fun v : Fin 2 → ℝ ↦ torusPoint K N (v 0) (v 1)) torusPeriods where
  continuous := hN.continuous_torusPoint.comp (f := fun v : Fin 2 → ℝ ↦ (v 0, v 1)) (by fun_prop)
  eq_iff {v w} := by
    rw [hN.torusPoint_eq_iff]
    constructor
    · rintro ⟨m, n, hm, hn⟩ j
      fin_cases j
      exacts [⟨m, hm⟩, ⟨n, hn⟩]
    · intro h
      obtain ⟨m, hm⟩ := h 0
      obtain ⟨n, hn⟩ := h 1
      exact ⟨m, n, hm, hn⟩
  exists_int _ hv := hv
  mem m j := ⟨m j * 2, by push_cast; ring⟩

/-- Paths on the unit conormal lift have continuous coordinates. -/
theorem IsSeifertNormal.exists_lift (hN : IsSeifertNormal K N) {S : Set ℝ} (hS : S.OrdConnected)
    {f : ℝ → Phase} (hf : ContinuousOn f S) (h : ∀ s ∈ S, f s ∈ unitConormal K) :
    ∃ L : ℝ → ℝ × ℝ, ContinuousOn L S ∧ ∀ s ∈ S, torusPoint K N (L s).1 (L s).2 = f s := by
  obtain ⟨L, hL, hLf⟩ := hN.isAngleMap.exists_lift hS hf fun s hs ↦ by
    obtain ⟨a, ha⟩ := exists_torusPoint hN (h s hs)
    exact ⟨![a.1, a.2], ha⟩
  exact ⟨fun s ↦ (L s 0, L s 1), (continuousOn_pi.1 hL 0).prodMk (continuousOn_pi.1 hL 1), hLf⟩

/-- The whole turns of three angles with an even sum. -/
def framePeriods : AddSubgroup (Fin 3 → ℝ) where
  carrier := {v | (∀ j, ∃ m : ℤ, v j = m * (2 * Real.pi)) ∧
    ∃ m : ℤ, v 2 + v 0 + v 1 = m * (4 * Real.pi)}
  zero_mem' := ⟨fun _ ↦ ⟨0, by simp⟩, 0, by simp⟩
  add_mem' := by
    rintro v w ⟨hv, m, hm⟩ ⟨hw, n, hn⟩
    refine ⟨fun j ↦ ?_, m + n, ?_⟩
    · obtain ⟨a, ha⟩ := hv j
      obtain ⟨b, hb⟩ := hw j
      exact ⟨a + b, by rw [Pi.add_apply, ha, hb]; push_cast; ring⟩
    · simp only [Pi.add_apply]
      push_cast
      linarith
  neg_mem' := by
    rintro v ⟨hv, m, hm⟩
    refine ⟨fun j ↦ ?_, -m, ?_⟩
    · obtain ⟨a, ha⟩ := hv j
      exact ⟨-a, by rw [Pi.neg_apply, ha]; push_cast; ring⟩
    · simp only [Pi.neg_apply]
      push_cast
      linarith

/-- The point of the lift with two given coordinates, and the quaternion frame in which the tangent
of the knot has the third angle. -/
def frameMap (K : SpaceKnot) (N : ℝ → Space) (R : ℝ × ℝ → sphere (0 : ℍ[ℝ]) 1)
    (v : Fin 3 → ℝ) : Phase × sphere (0 : ℍ[ℝ]) 1 :=
  (torusPoint K N (v 0) (v 1), R (v 0, v 1) * halfTurn (-v 2))

namespace IsTorusFrame

variable (hN : IsSeifertNormal K N) (hR : IsTorusFrame K N R)
include hR

/-- Turned by both coordinates the frame is periodic. -/
theorem mul_halfTurn_eq {s θ s' θ' : ℝ} {m n : ℤ} (hm : s' - s = m * (2 * Real.pi))
    (hn : θ' - θ = n * (2 * Real.pi)) :
    R (s', θ') * halfTurn (s' + θ') = R (s, θ) * halfTurn (s + θ) := by
  have h (x : ℝ) : halfTurn (x + 2 * Real.pi) = -halfTurn x := by simpa using halfTurn_add_odd x 0
  have h₁ (θ : ℝ) : Function.Periodic (fun s ↦ R (s, θ) * halfTurn (s + θ)) (2 * Real.pi) :=
    fun s ↦ by
      have := hR.add_left (s, θ)
      dsimp only at this ⊢
      rw [this, add_right_comm, h]
      exact Subtype.ext (neg_mul_neg _ _)
  have h₂ (s : ℝ) : Function.Periodic (fun θ ↦ R (s, θ) * halfTurn (s + θ)) (2 * Real.pi) :=
    fun θ ↦ by
      have := hR.add_right (s, θ)
      dsimp only at this ⊢
      rw [this, ← add_assoc, h]
      exact Subtype.ext (neg_mul_neg _ _)
  obtain rfl : s' = s + m * (2 * Real.pi) := by linarith
  obtain rfl : θ' = θ + n * (2 * Real.pi) := by linarith
  exact ((h₁ _).int_mul m s).trans ((h₂ s).int_mul n θ)

include hN

/-- **The angles of frames over the lift.** -/
theorem isAngleMap : IsAngleMap (frameMap K N R) framePeriods where
  continuous := (hN.continuous_torusPoint.comp (f := fun v : Fin 3 → ℝ ↦ (v 0, v 1))
    (by fun_prop)).prodMk ((hR.continuous.comp (by fun_prop)).mul
      (continuous_halfTurn.comp (by fun_prop)))
  eq_iff {v w} := by
    have key (v : Fin 3 → ℝ) : R (v 0, v 1) * halfTurn (-v 2) =
        R (v 0, v 1) * halfTurn (v 0 + v 1) * halfTurn (-(v 2 + v 0 + v 1)) := by
      rw [mul_assoc, ← halfTurn_add]
      congr 2
      ring
    rw [frameMap, frameMap, Prod.mk.injEq, hN.torusPoint_eq_iff, key v, key w]
    constructor
    · rintro ⟨⟨m, n, hm, hn⟩, h⟩
      rw [hR.mul_halfTurn_eq hm hn, mul_right_inj, halfTurn_eq_iff] at h
      obtain ⟨k, hk⟩ := h
      refine ⟨fun j ↦ ?_, -k, by simp only [Pi.sub_apply]; push_cast; linarith⟩
      fin_cases j
      exacts [⟨m, hm⟩, ⟨n, hn⟩, ⟨-2 * k - m - n, by simp only [Pi.sub_apply]; push_cast; linarith⟩]
    · rintro ⟨h, k, hk⟩
      obtain ⟨m, hm⟩ := h 0
      obtain ⟨n, hn⟩ := h 1
      refine ⟨⟨m, n, hm, hn⟩, ?_⟩
      rw [hR.mul_halfTurn_eq hm hn, mul_right_inj, halfTurn_eq_iff]
      exact ⟨-k, by simp only [Pi.sub_apply] at hk; push_cast; linarith⟩
  exists_int _ hv := hv.1
  mem m := ⟨fun j ↦ ⟨m j * 2, by push_cast; ring⟩, m 2 + m 0 + m 1, by push_cast; ring⟩

omit hN

/-- The frames of three angles have the covector of the point. -/
theorem adPair_fst_eq {v : Fin 3 → ℝ} {x : Phase} {q : sphere (0 : ℍ[ℝ]) 1}
    (h : frameMap K N R v = (x, q)) : (adPair q).1 = imQuat x.2 := by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  rw [adPair_mul_halfTurn, hR.adPair_eq]

/-- A frame over a point of the lift with given coordinates has a third angle. -/
theorem exists_angle {a : ℝ × ℝ} {x : Phase} (ha : torusPoint K N a.1 a.2 = x)
    {q : sphere (0 : ℍ[ℝ]) 1} (hq : (adPair q).1 = imQuat x.2) :
    ∃ t, frameMap K N R ![a.1, a.2, t] = (x, q) := by
  obtain ⟨t, rfl⟩ := exists_eq_mul_halfTurn (p := q) (q := R a) (by rw [hq, hR.adPair_eq, ha])
  exact ⟨-t, by simp [frameMap, ha]⟩

/-- The third angle is that of the tangent of the knot in the frame. -/
theorem unitTangent_eq {v : Fin 3 → ℝ} {x : Phase} {q : sphere (0 : ℍ[ℝ]) 1} {e : Space}
    (h : frameMap K N R v = (x, q)) (hq : adPair q = (imQuat x.2, imQuat e)) (he : ⟪x.2, e⟫ = 0) :
    unitTangent K (v 0) = Real.cos (v 2) • e + Real.sin (v 2) • cross x.2 e := by
  have h₁ : q * halfTurn (v 2) = R (v 0, v 1) := by
    rw [← (Prod.mk.inj h).2, mul_assoc, ← halfTurn_add, neg_add_cancel, halfTurn_zero, mul_one]
  have h₂ := adPair_mul_halfTurn_eq he hq (v 2)
  rw [h₁, hR.adPair_eq] at h₂
  simpa only [imVector_imQuat] using congrArg imVector (Prod.mk.inj h₂).2

include hN

/-- **The jump of a framed path is the difference of the angles at the two ends of the chord**, up
to periods. -/
theorem sub_sub_jump_mem {c : ReebChord K} (γ : FramedPath K N c) {v w : Fin 3 → ℝ}
    {q : sphere (0 : ℍ[ℝ]) 1} (hv : frameMap K N R v = (c.start, q))
    (hw : frameMap K N R w = (c.finish, q)) : v - w - γ.jump ∈ framePeriods := by
  have h := hR.isAngleMap hN
  obtain ⟨t, ht⟩ := hR.exists_angle γ.torusPoint_finish (hR.adPair_fst_eq hw)
  have ht' : frameMap K N R ![γ.startCoord.1, γ.startCoord.2, t + γ.jump 2] = (c.start, q) := by
    refine Prod.ext γ.torusPoint_start (Eq.trans ?_ (Prod.mk.inj ht).2)
    show R γ.startCoord * halfTurn (-(t + γ.jump 2)) = R γ.finishCoord * halfTurn (-t)
    rw [hR.startCoord_eq, mul_assoc, ← halfTurn_add]
    congr 2
    ring
  have h₁ := framePeriods.sub_mem (h.eq_iff.1 (ht'.trans hv.symm)) (h.eq_iff.1 (ht.trans hw.symm))
  rw [sub_sub_sub_comm] at h₁
  convert h₁ using 2
  simp [FramedPath.jump]

end IsTorusFrame

end KnotContact
