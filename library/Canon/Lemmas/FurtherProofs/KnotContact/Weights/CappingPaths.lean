/-
Framed paths of the chords of a knot exist, with any jump of the right class.
-/
import Canon.Lemmas.KnotContact.TorusCoordinates
import Canon.Lemmas.Manifold.PositiveFramesSecondHomotopy
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.TorusFrame

/-!
# Framed paths

The jump of a framed path in the angle of the tangent is an angle between the quaternion frames at
the two ends of the chord.  Conversely every such angle is the jump of a framed path, as the unit
quaternions are simply connected.

## Main results

* `KnotContact.IsTorusFrame.startCoord_eq`: the jump joins the two frames.
* `KnotContact.IsTorusFrame.exists_framedPath`: every such angle is a jump.
* `KnotContact.IsTorusFrame.nonempty_framedPath`: every chord has a framed path.
-/

open Metric Quaternion Set
open scoped Quaternion RealInnerProductSpace unitInterval
open Manifold.ClosedBall.PositiveFrames (continuous_imVector imVector orthonormal_imPairFrame)

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {N : ℝ → Space} {R : ℝ × ℝ → sphere (0 : ℍ[ℝ]) 1} {c : ReebChord K}

theorem halfTurn_add (x y : ℝ) : halfTurn (x + y) = halfTurn x * halfTurn y := by
  refine Subtype.ext ?_
  have key : ∀ p q r : ℍ[ℝ], p.re = Real.cos (x / 2) → p.imI = Real.sin (x / 2) → p.imJ = 0 →
      p.imK = 0 → q.re = Real.cos (y / 2) → q.imI = Real.sin (y / 2) → q.imJ = 0 → q.imK = 0 →
      r.re = Real.cos ((x + y) / 2) → r.imI = Real.sin ((x + y) / 2) → r.imJ = 0 → r.imK = 0 →
      r = p * q := by
    intro p q r a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4
    ext <;> simp [a1, a2, a3, a4, b1, b2, b3, b4, c1, c2, c3, c4, add_div, Real.cos_add,
      Real.sin_add]
    ring
  exact key _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem halfTurn_zero : halfTurn 0 = 1 := by
  have h := halfTurn_add 0 0
  rwa [add_zero, left_eq_mul] at h

theorem imVector_imQuat (v : Space) : imVector (imQuat v) = v := by
  ext i
  fin_cases i <;> rfl

theorem imQuat_imVector {q : ℍ[ℝ]} (hq : q * q = -1) : imQuat (imVector q) = q :=
  QuaternionAlgebra.ext (re_eq_zero_and_normSq_of_mul_self_eq_neg_one hq).1.symm rfl rfl rfl

/-- The quaternion of a unit vector is a square root of minus one. -/
theorem imQuat_mul_self {v : Space} (hv : ‖v‖ = 1) : imQuat v * imQuat v = -1 := by
  have h : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 1 := by
    have := congrArg (· ^ 2) hv
    simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, ← sq] using this
  have key (a : ℍ[ℝ]) (h₀ : a.re = 0) (h₁ : a.imI = v 0) (h₂ : a.imJ = v 1) (h₃ : a.imK = v 2) :
      a * a = -1 := by
    ext <;> simp [h₀, h₁, h₂, h₃] <;> linarith
  exact key _ rfl rfl rfl rfl

/-- A vector of a frame turned about the other one. -/
theorem adPair_mul_halfTurn_eq {q : sphere (0 : ℍ[ℝ]) 1} {p e : Space} (h : ⟪p, e⟫ = 0)
    (hq : adPair q = (imQuat p, imQuat e)) (φ : ℝ) : adPair (q * halfTurn φ) =
      (imQuat p, imQuat (Real.cos φ • e + Real.sin φ • cross p e)) := by
  rw [adPair_mul_halfTurn, hq, imQuat_turn h]

/-- A unit quaternion times its conjugate is `1`. -/
private theorem mul_star_sphere (p : sphere (0 : ℍ[ℝ]) 1) :
    (p : ℍ[ℝ]) * star (p : ℍ[ℝ]) = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self]
  simp

/-- The conjugate of a unit quaternion times the quaternion is `1`. -/
private theorem star_mul_sphere (p : sphere (0 : ℍ[ℝ]) 1) :
    star (p : ℍ[ℝ]) * (p : ℍ[ℝ]) = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self]
  simp

/-- Two frames with the same first vector differ by a turn about it. -/
theorem exists_eq_mul_halfTurn {p q : sphere (0 : ℍ[ℝ]) 1} (h : (adPair p).1 = (adPair q).1) :
    ∃ t, p = q * halfTurn t := by
  have h1 : (q : ℍ[ℝ]) * (star (q : ℍ[ℝ]) * p) = p := by
    rw [← mul_assoc, mul_star_sphere, one_mul]
  have key (x y i : ℍ[ℝ]) (hx : star x * x = 1) (hy : star y * y = 1)
      (hxy : x * i * star x = y * i * star y) : star y * x * i = i * (star y * x) :=
    calc star y * x * i = star y * (x * i * star x) * x := by
          simp only [mul_assoc]
          rw [hx, mul_one]
      _ = star y * y * i * (star y * x) := by
          rw [hxy]
          simp only [mul_assoc]
      _ = i * (star y * x) := by rw [hy, one_mul]
  have key' (r i : ℍ[ℝ]) (hr : r * i = i * r) (h0 : i.re = 0) (h1 : i.imI = 1) (h2 : i.imJ = 0)
      (h3 : i.imK = 0) : r.imJ = 0 ∧ r.imK = 0 := by
    have h4 := congrArg QuaternionAlgebra.imJ hr
    have h5 := congrArg QuaternionAlgebra.imK hr
    simp [h0, h1, h2, h3] at h4 h5
    constructor <;> linarith
  have h3 : normSq (star (q : ℍ[ℝ]) * (p : ℍ[ℝ])) = 1 := by
    simp [normSq_eq_norm_mul_self]
  obtain ⟨h6, h7⟩ := key' _ _ (key p q _ (star_mul_sphere p) (star_mul_sphere q) h) rfl rfl rfl rfl
  generalize star (q : ℍ[ℝ]) * p = r at h1 h3 h6 h7
  rw [normSq_def', h6, h7] at h3
  have hz : ‖(⟨r.re, r.imI⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]
    linarith
  refine ⟨2 * Complex.arg ⟨r.re, r.imI⟩, Subtype.ext (h1.symm.trans (congrArg _ ?_))⟩
  have h8 : 2 * Complex.arg ⟨r.re, r.imI⟩ / 2 = Complex.arg ⟨r.re, r.imI⟩ := by ring
  ext
  · simp [halfTurn, h8, Complex.cos_arg (norm_ne_zero_iff.1 (hz.trans_ne one_ne_zero)), hz]
  · simp [halfTurn, h8, Complex.sin_arg, hz]
  · simpa [halfTurn] using h6
  · simpa [halfTurn] using h7

namespace IsTorusFrame

variable (hR : IsTorusFrame K N R)
include hR

/-- The jump of a framed path is an angle between the frames at the two ends of the chord. -/
theorem startCoord_eq (γ : FramedPath K N c) :
    R γ.startCoord = R γ.finishCoord * halfTurn (γ.jump 2) := by
  set a : ℝ → ℝ × ℝ := fun t => (1 - t) • γ.finishCoord + t • γ.startCoord
  have ha0 : a 0 = γ.finishCoord := by simp [a]
  have ha1 : a 1 = γ.startCoord := by simp [a]
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, (t, (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    fun t ht => ⟨ht, le_rfl, zero_le_one⟩
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q, adPair q = (imQuat (γ.frame (t, 0)).1,
      imQuat (γ.frame (t, 0)).2) → adPair (q * halfTurn (γ.angle t)) = adPair (R (a t)) := by
    intro t ht q hq
    obtain ⟨b1, b2⟩ := γ.bottom t ht
    rw [adPair_mul_halfTurn_eq (γ.orthonormal _ (hI t ht)).2.2 hq, hR.adPair_eq, ← b2, b1]
  obtain ⟨q₀, hq₀, h0⟩ : ∃ q₀, adPair q₀ = (imQuat (γ.frame (0, 0)).1,
      imQuat (γ.frame (0, 0)).2) ∧ R (a 0) = q₀ * halfTurn (γ.angle 0) := by
    obtain ⟨o1, o2, o3⟩ := γ.orthonormal _ (hI 0 ⟨le_rfl, zero_le_one⟩)
    obtain ⟨q, hq⟩ := exists_adPair_eq (imQuat_pair_mem o1 o2 o3)
    obtain h | h := adPair_eq_iff.1 (key 0 ⟨le_rfl, zero_le_one⟩ q hq)
    · exact ⟨q, hq, h⟩
    · exact ⟨-q, (adPair_neg q).trans hq, h.trans (Subtype.ext (neg_mul _ _).symm)⟩
  obtain ⟨g, hg, g0, g1, hgF⟩ :=
    exists_lift_frame γ.continuousOn_frame γ.orthonormal γ.edges q₀ hq₀
  let π' : ℝ → ℝ := fun s => (projIcc (0 : ℝ) 1 zero_le_one s : ℝ)
  have hπ' : Continuous π' := continuous_subtype_val.comp continuous_projIcc
  have hπI : ∀ s, π' s ∈ Icc (0 : ℝ) 1 := fun s => Subtype.coe_prop _
  have heq := congrFun (isCoveringMap_adPairCover.eq_of_comp_eq
    (g₁ := fun s => g (π' s) * halfTurn (γ.angle (π' s))) (g₂ := fun s => R (a (π' s)))
    ((hg.comp hπ').mul (continuous_halfTurn.comp (γ.continuousOn_angle.comp_continuous hπ' hπI)))
    (hR.continuous.comp (by fun_prop))
    (funext fun s => Subtype.ext (key _ (hπI s) _ (hgF _ (hπI s)))) 0
    (by simp [π', projIcc, g0, h0])) 1
  have h1 : q₀ * halfTurn (γ.angle 1) = R (a 1) := by simpa [π', projIcc, g1] using heq
  rw [← ha0, ← ha1, ← h1, h0, mul_assoc, ← halfTurn_add]
  simp [FramedPath.jump]

/-- **Every such angle is the jump of a framed path.** -/
theorem exists_framedPath {a b : ℝ × ℝ} (ha : torusPoint K N a.1 a.2 = c.start)
    (hb : torusPoint K N b.1 b.2 = c.finish) {t : ℝ} (ht : R a = R b * halfTurn t) :
    ∃ γ : FramedPath K N c, γ.startCoord = a ∧ γ.finishCoord = b ∧ γ.jump 2 = t := by
  have := simplyConnectedSpace_sphere
  let x : ℝ → ℝ × ℝ := fun u => (1 - u) • b + u • a
  let g : ℝ → sphere (0 : ℍ[ℝ]) 1 := fun u => R (x u) * halfTurn (-(t * u))
  have hg : Continuous g := (hR.continuous.comp (by fun_prop)).mul
    (continuous_halfTurn.comp (by fun_prop))
  have hgx (u : ℝ) : g u * halfTurn (t * u) = R (x u) := by
    rw [mul_assoc, ← halfTurn_add, neg_add_cancel, halfTurn_zero, mul_one]
  let p : Path (R b) (R b) :=
    { toFun := fun u => g u
      continuous_toFun := hg.comp continuous_subtype_val
      source' := by simp [g, x, halfTurn_zero]
      target' := by
        simp only [g, x, Icc.coe_one, sub_self, zero_smul, one_smul, zero_add, mul_one]
        rw [ht, mul_assoc, ← halfTurn_add, add_neg_cancel, halfTurn_zero, mul_one] }
  obtain ⟨F⟩ := SimplyConnectedSpace.paths_homotopic p (Path.refl (R b))
  let H : ℝ × ℝ → sphere (0 : ℍ[ℝ]) 1 := fun y =>
    F (projIcc (0 : ℝ) 1 zero_le_one y.2, projIcc (0 : ℝ) 1 zero_le_one y.1)
  have hH : Continuous H := F.continuous.comp ((continuous_projIcc.comp continuous_snd).prodMk
    (continuous_projIcc.comp continuous_fst))
  have hF (y : ℝ × ℝ) := orthonormal_imPairFrame (adPair_mem (H y))
  have h0 : ∀ r ∈ Icc (0 : ℝ) 1, H (0, r) = R b ∧ H (1, r) = R b ∧ H (r, 1) = R b := by
    intro r hr
    simp [H, projIcc]
  refine ⟨⟨⟨a, b, ha, hb⟩, fun u => t * u, by fun_prop,
    fun y => (imVector (adPair (H y)).1, imVector (adPair (H y)).2), Continuous.continuousOn ?_,
    fun y _ => ⟨(hF y).1 0, (hF y).1 1, (hF y).2 (by decide : (0 : Fin 3) ≠ 1)⟩,
    fun u hu => ?_, fun r hr => ?_⟩, rfl, rfl, by simp [FramedPath.jump]⟩
  · exact (continuous_imVector.comp (continuous_adPair.comp hH).fst).prodMk
      (continuous_imVector.comp (continuous_adPair.comp hH).snd)
  · have h1 : H (u, 0) = g u := by
      simp [H, projIcc_of_mem zero_le_one hu, p]
    have h2 : adPair (g u) = (imQuat (imVector (adPair (g u)).1),
        imQuat (imVector (adPair (g u)).2)) :=
      Prod.ext (imQuat_imVector (adPair_mem _).1).symm (imQuat_imVector (adPair_mem _).2.1).symm
    have h3 := adPair_mul_halfTurn_eq ((orthonormal_imPairFrame (adPair_mem (g u))).2
      (by decide : (0 : Fin 3) ≠ 1)) h2 (t * u)
    rw [hgx, hR.adPair_eq, Prod.mk.injEq] at h3
    simp only [h1]
    exact ⟨(imVector_imQuat _).symm.trans ((congrArg imVector h3.1).symm.trans
      (imVector_imQuat _)), (imVector_imQuat _).symm.trans ((congrArg imVector h3.2).trans
      (imVector_imQuat _))⟩
  · obtain ⟨h1, h2, h3⟩ := h0 r hr
    obtain ⟨h4, -⟩ := h0 0 ⟨le_rfl, zero_le_one⟩
    simp only [h1, h2, h3, h4, and_self]

/-- **Every chord has a framed path.** -/
theorem nonempty_framedPath (hN : IsSeifertNormal K N) (c : ReebChord K) :
    Nonempty (FramedPath K N c) := by
  obtain ⟨a, ha⟩ := exists_torusPoint hN c.start_mem
  obtain ⟨b, hb⟩ := exists_torusPoint hN c.finish_mem
  obtain ⟨t, ht⟩ : ∃ t, R a = R b * halfTurn t := exists_eq_mul_halfTurn (by
    rw [hR.adPair_eq, hR.adPair_eq, ha, hb]
    rfl)
  exact ⟨(hR.exists_framedPath ha hb ht).choose⟩

end IsTorusFrame

end KnotContact
