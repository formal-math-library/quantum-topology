/-
The torus knot framed by the torus it lies on.
-/
import Canon.Bridge.Proofs.Knot.Families.TorusKnot
import Canon.Homfly.TorusKnotTube
import Canon.Knot.SelfLinking
import Canon.Lemmas.CGP.ZeroFramedClosure
import Canon.Lemmas.Homfly.Satellite.AnnulusTubeUnique
import Canon.Lemmas.Homfly.Satellite.InnerTubes
import Canon.Lemmas.Knot.FramedTwistLinking
import Canon.Lemmas.Knot.TorusKnotSwap
import Canon.Lemmas.QuantumInvariant.TorusKnot.FramingNumber

/-!
# The framing of a torus knot by its torus

The torus knot `T(m, n)` lies on a torus of revolution, whose normal frames it with the self-linking
number `m n`.  So the framed knots of the type of `T(m, n)` with this self-linking number are the
cores of the tubes along which patterns are inserted into the torus knot.

* `Homfly.Annulus.linkingIntegral_cyl`: curves of one slope on nested tori have the linking number
  `m n`.
* `Homfly.Annulus.IsTorusKnotTube.exists_isTubularFamily`: a framed torus knot with the self-linking
  number `m n` is isotopic to the core of the tube.
-/

noncomputable section

namespace Homfly.Annulus

open Braid Braid.ClosedBraid Real Set
open scoped Manifold ContDiff

variable {m : ℕ} {n : ℤ}

/-- A knot of space that runs along the torus as `T(m, n)` does is the torus knot. -/
theorem isotopicB_torusKnotStage (hm : 0 < m) (h : Int.gcd m n = 1) (h' : Int.gcd n m = 1)
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : ∀ t, L 0 t = torusPoint (m * t) (n * t)) :
    (Knot.torusKnotStage n m h' 0).IsotopicB L := by
  refine (Knot.isotopicB_torusKnotStage h').trans (isotopic_revolution hm h
    (fun v ψ => (2 - v / 2 + (1 - 3 * v / 4) * sin ψ, (1 - 3 * v / 4) * cos ψ))
    (fun v => (1 - v) * (π / 2)) (by fun_prop) (by fun_prop) (fun v ψ => by simp)
    (fun v hv ψ => ?_) (Or.inr fun v hv ψ ψ' e => ?_) (fun t => ?_) fun t => ?_)
  · obtain ⟨h0, h1⟩ := hv
    show 0 < 2 - v / 2 + (1 - 3 * v / 4) * sin ψ
    nlinarith [neg_one_le_sin ψ]
  · have hr : 1 - 3 * v / 4 ≠ 0 := by linarith [hv.2]
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (mul_left_cancel₀ hr e2)
      (mul_left_cancel₀ hr (add_left_cancel e1))
  · show Knot.torusKnotFamily n m 1 t = _
    simp [Knot.torusKnotFamily, Knot.bentRingPoint, Knot.coreRadius, Knot.bendAngle,
      revolutionCurve, cyl]
  · rw [hL, torusPoint, revolutionCurve, sub_self, zero_mul, add_zero]
    exact congrArg (cyl · _) (Prod.ext (by ring) (by ring))

/-- The unit normal of the torus at the point with the angles `θ` and `φ`. -/
def torusNormal (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  cyl (sin φ, cos φ) θ

/-- The velocity of the torus knot. -/
theorem hasDerivAt_torusKnot (m : ℕ) (n : ℤ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => torusPoint (m * u) (n * u))
      ((m * (3 / 2 + sin (n * t) / 4)) • !₂[-sin (m * t), cos (m * t), 0] +
        (n / 4 : ℝ) • cyl (cos (n * t), -sin (n * t)) (m * t)) t := by
  have hm : HasDerivAt (fun u : ℝ => (m : ℝ) * u) m t := by
    simpa using (hasDerivAt_id t).const_mul _
  have hn : HasDerivAt (fun u : ℝ => (n : ℝ) * u) n t := by
    simpa using (hasDerivAt_id t).const_mul _
  refine ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt).comp_hasDerivAt t
    (hasDerivAt_pi.2 fun k => ?_)
  fin_cases k
  · exact (((hn.sin.div_const 4).const_add _).mul hm.cos).congr_deriv (by simp [cyl]; ring)
  · exact (((hn.sin.div_const 4).const_add _).mul hm.sin).congr_deriv (by simp [cyl]; ring)
  · exact (hn.cos.div_const 4).congr_deriv (by simp [cyl]; ring)

/-- The tangent of the torus around the core. -/
theorem deriv_torusPoint (θ φ : ℝ) :
    deriv (torusPoint θ) φ = (4⁻¹ : ℝ) • cyl (cos φ, -sin φ) θ := by
  refine HasDerivAt.deriv (((PiLp.continuousLinearEquiv 2 ℝ
    fun _ : Fin 3 => ℝ).symm.hasFDerivAt).comp_hasDerivAt φ (hasDerivAt_pi.2 fun k => ?_))
  fin_cases k
  · exact ((((hasDerivAt_sin φ).div_const 4).const_add _).mul_const _).congr_deriv
      (by simp [cyl]; ring)
  · exact ((((hasDerivAt_sin φ).div_const 4).const_add _).mul_const _).congr_deriv
      (by simp [cyl]; ring)
  · exact ((hasDerivAt_cos φ).div_const 4).congr_deriv (by simp [cyl]; ring)

/-- Combinations of the normal of the torus and its tangent around the core are not tangent to the
torus knot. -/
theorem eq_zero_of_eq_smul_deriv (hm : 0 < m) {a u c t : ℝ}
    (h : a • cyl (cos (n * t), -sin (n * t)) (m * t) + u • torusNormal (m * t) (n * t) =
      c • deriv (fun u : ℝ => torusPoint (m * u) (n * u)) t) : a = 0 ∧ u = 0 := by
  rw [(hasDerivAt_torusKnot m n t).deriv] at h
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
  have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
  simp [torusNormal, cyl] at h0 h1 h2
  have sθ := sin_sq_add_cos_sq (m * t)
  have sφ := sin_sq_add_cos_sq (n * t)
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hρ : 0 < 3 / 2 + sin (n * t) / 4 := by linarith [neg_one_le_sin (n * t)]
  have hc : c * (m * (3 / 2 + sin (n * t) / 4)) = 0 := by
    linear_combination sin (m * t) * h0 - cos (m * t) * h1 +
      (-c * (m * (3 / 2 + sin (n * t) / 4))) * sθ
  obtain rfl : c = 0 := (mul_eq_zero.1 hc).resolve_right (mul_pos hm' hρ).ne'
  constructor
  · linear_combination cos (n * t) * (cos (m * t) * h0 + sin (m * t) * h1) - sin (n * t) * h2 -
      a * sφ - (a * cos (n * t) ^ 2 + u * cos (n * t) * sin (n * t)) * sθ
  · linear_combination sin (n * t) * (cos (m * t) * h0 + sin (m * t) * h1) + cos (n * t) * h2 -
      u * sφ - (u * sin (n * t) ^ 2 + a * cos (n * t) * sin (n * t)) * sθ

/-- The linking integral of curves of one slope on nested tori. -/
theorem linkingIntegral_cyl (m : ℕ) (n : ℤ) {r r' : ℝ} (h0 : 0 ≤ r') (h : r' < r) (h1 : r < 3 / 2) :
    Knot.linkingIntegral (fun t => cyl (3 / 2 + r * sin (n * t), r * cos (n * t)) (m * t))
      (fun t => cyl (3 / 2 + r' * sin (n * t), r' * cos (n * t)) (m * t)) =
      4 * π * ((m * n : ℤ) : ℝ) := by
  have e (r t : ℝ) :
      (8 / 3 : ℝ) • Knot.coords3 (cyl (3 / 2 + r * sin (n * t), r * cos (n * t)) (m * t)) =
        GaussLinking.cyc (GaussLinking.torusPoint (8 / 3 * r) (((-n : ℤ) : ℝ) * t + π / 2)
          (((-m : ℤ) : ℝ) * t + π / 2)) := by
    rw [GaussLinking.cyc_apply, Knot.coords3_apply]
    simp [cyl, GaussLinking.torusPoint, cos_add_pi_div_two, sin_add_pi_div_two]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  rw [Knot.linkingIntegral, ← GaussLinking.gaussLinking_const_smul (k := 8 / 3) (by norm_num)]
  simp only [e]
  rw [GaussLinking.gaussLinking_cyc]
  have hf := GaussLinking.gaussLinking_eq_of_smooth_family (T := 2 * π)
    (g₁ := fun v s => GaussLinking.torusPoint (8 / 3 * r) (((-n : ℤ) : ℝ) * s + v * (π / 2))
      (((-m : ℤ) : ℝ) * s + v * (π / 2)))
    (g₂ := fun v s => GaussLinking.torusPoint (8 / 3 * r') (((-n : ℤ) : ℝ) * s + v * (π / 2))
      (((-m : ℤ) : ℝ) * s + v * (π / 2)))
    (by unfold GaussLinking.torusPoint; fun_prop) (by unfold GaussLinking.torusPoint; fun_prop)
    (fun v t => torusPoint_periodic_offset _ _ _ _ _ t)
    (fun v t => torusPoint_periodic_offset _ _ _ _ _ t)
    (fun v s t => GaussLinking.torusPoint_ne (by positivity) (by linarith) (by linarith) _ _ _ _)
    1 0
  simp only [one_mul, zero_mul, add_zero] at hf
  rw [hf, GaussLinking.gaussLinking_torusPoint_slope _ _ (by positivity) (by linarith)
    (by linarith)]
  push_cast
  ring

/-- **The torus knot framed by its torus.**  Every framed knot of the type of `T(m, n)` with the
self-linking number `m n` is isotopic to the framed core of a tube around `T(m, n)`. -/
theorem IsTorusKnotTube.exists_isTubularFamily (hm : 0 < m) (h : Int.gcd m n = 1)
    {E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hE : IsTorusKnotTube m n E)
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : K.toLink.toSphere.IsotopicB (Knot.torusKnot m n h)) (hf : K.IsSelfLinkingNumber (m * n)) :
    ∃ L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1, IsTubularFamily L (fun _ => E) ∧
      K.IsotopicB L := by
  have h' : Int.gcd n m = 1 := by rwa [Int.gcd_comm]
  obtain ⟨L, hL, hLf⟩ := exists_framedLink_of_isEmbeddingFamily (E := fun _ : Fin 1 => E)
    (hE.1.of_subset (fun _ _ => by simp [thickening]))
  have hL0 : L.toFun 0 = fun t => torusPoint (m * t) (n * t) :=
    funext fun t => ((hL.2 0 t).1).symm.trans (hE.2 t).1
  let L₂ : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1 :=
    { L.toLink with
      framing := fun _ t => torusNormal (m * t) (n * t)
      contDiff_framing' := fun _ => contDiff_cyl (by fun_prop) (by fun_prop)
      periodic_framing' := fun _ t => by
        have e : (m : ℝ) * (t + 2 * π) = m * t + (m : ℕ) * (2 * π) := by ring
        have e' : (n : ℝ) * (t + 2 * π) = n * t + (n : ℤ) * (2 * π) := by ring
        simp [torusNormal, cyl, e, e', cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]
      not_tangent' := fun i t c e => by
        obtain rfl := Subsingleton.elim i 0
        rw [show L.toLink.toFun 0 = _ from hL0] at e
        exact one_ne_zero (eq_zero_of_eq_smul_deriv (a := 0) (u := 1) hm
          (by rw [zero_smul, zero_add, one_smul]; exact e)).2 }
  refine ⟨L, hL, .trans (Knot.FramedLink.isotopic_iff_toLink_and_linkingIntegral_eq.2 ⟨?_, ?_⟩)
    (Knot.FramedLink.isotopic_of_framing_segment L L₂ (fun _ _ => rfl) fun u hu i t c e => ?_).symm⟩
  · refine Knot.Link.isotopic_of_isotopic_toSphere (hK.trans ?_)
    refine (Knot.torusKnot_isotopic_swap _ _ h h').trans ?_
    rw [← Knot.toSphere_torusKnotStage_zero h']
    exact Knot.Link.isotopic_toSphere_iff.2 (isotopicB_torusKnotStage hm h h' fun t =>
      congrFun hL0 t)
  · obtain ⟨ε₀, h0, hε⟩ := hf.exists_linkingIntegral_pushoff_eq
    refine ⟨min ε₀ 1, lt_min h0 one_pos, fun ε h1 h2 i => ?_⟩
    obtain rfl := Subsingleton.elim i 0
    rw [hε ε h1 (h2.trans (min_le_left _ _))]
    have h3 : ε ≤ 1 := h2.trans (min_le_right _ _)
    have e0 : L₂.toFun 0 = fun t =>
        cyl (3 / 2 + 1 / 4 * sin (n * t), 1 / 4 * cos (n * t)) (m * t) :=
      hL0.trans (funext fun t => congrArg (cyl · _) (Prod.ext (by ring) (by ring)))
    have e1 : L₂.pushoff 0 ε = fun t =>
        cyl (3 / 2 + (1 / 4 + ε) * sin (n * t), (1 / 4 + ε) * cos (n * t)) (m * t) := by
      funext t
      show L₂.toFun 0 t + ε • torusNormal (m * t) (n * t) = _
      rw [e0, torusNormal]
      ext k
      fin_cases k <;> simp [cyl] <;> ring
    have c1 : ContDiff ℝ 1 (L₂.toFun 0) := by
      rw [e0]
      exact (contDiff_cyl (f := fun t : ℝ => (3 / 2 + 1 / 4 * sin (n * t), 1 / 4 * cos (n * t)))
        (by fun_prop) (by fun_prop)).of_le ENat.LEInfty.out
    have c2 : ContDiff ℝ 1 (L₂.pushoff 0 ε) := by
      rw [e1]
      exact (contDiff_cyl (f := fun t : ℝ => (3 / 2 + (1 / 4 + ε) * sin (n * t),
        (1 / 4 + ε) * cos (n * t))) (by fun_prop) (by fun_prop)).of_le ENat.LEInfty.out
    rw [Knot.linkingIntegral_symm c1 c2 fun s t e => ?_, e0, e1,
      linkingIntegral_cyl m n (by norm_num) (by linarith) (by linarith)]
    rw [e0, e1] at e
    have e3 := (cyl_eq_cyl (by norm_num; nlinarith [neg_one_le_sin (n * s)])
      (by norm_num; nlinarith [neg_one_le_sin (n * t)]) e).1
    obtain ⟨e4, e5⟩ := Prod.ext_iff.1 e3
    dsimp only at e4 e5
    have e6 : (1 / 4 : ℝ) ^ 2 = (1 / 4 + ε) ^ 2 := by
      linear_combination (-(1 / 4) ^ 2) * sin_sq_add_cos_sq (n * s) +
        (1 / 4 + ε) ^ 2 * sin_sq_add_cos_sq (n * t) +
        (1 / 4 * sin (n * s) + (1 / 4 + ε) * sin (n * t)) * e4 +
        (1 / 4 * cos (n * s) + (1 / 4 + ε) * cos (n * t)) * e5
    nlinarith
  · obtain rfl := Subsingleton.elim i 0
    rw [show L.toFun 0 = _ from hL0] at e
    obtain ⟨d, b, hd, hdb⟩ := (hE.2 t).2
    rw [hLf, hdb, deriv_torusPoint] at e
    have := eq_zero_of_eq_smul_deriv (a := (1 - u) * (d / 4)) (u := u) (c := c - (1 - u) * b) hm
      (by
        rw [sub_smul, ← e]
        show _ + _ = (1 - u) • (d • (4⁻¹ : ℝ) • _ + b • _) + u • torusNormal (m * t) (n * t) - _
        module)
    obtain ⟨k1, rfl⟩ := this
    linarith

end Homfly.Annulus
