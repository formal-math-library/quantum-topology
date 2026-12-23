/-
Families of quaternions with one phase that does not vanish.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PhasePath
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Families of quaternions with one phase

The unit quaternions `q (t, p)` start from one, and during the time `t` their phases at the unit
vectors `m p` do not vanish. So these phases have angles that depend continuously on the time and
the place. The family is joined, with fixed ends, to another one along which the angles grow evenly.
The new family rests where nothing is turned at the end and the angle has come back to zero.

## Main results

* `FurtherProofs.KuperbergFramed.exists_angle_path`: the angles.
* `FurtherProofs.KuperbergFramed.exists_phase_family`: the new family.
-/

open Set Manifold3.KKT
open scoped Quaternion Topology

namespace FurtherProofs.KuperbergFramed

/-- A path of maps to the nonzero complex numbers that starts from positive numbers has a continuous
angle. -/
theorem exists_angle_path {X : Type*} [TopologicalSpace X] {U : Set X} {f : unitInterval × X → ℂ}
    (hf : ContinuousOn f (univ ×ˢ U)) (hne : ∀ t, ∀ p ∈ U, f (t, p) ≠ 0)
    (h0 : ∀ p ∈ U, f (0, p) = ‖f (0, p)‖) :
    ∃ θ : unitInterval × X → ℝ, ContinuousOn θ (univ ×ˢ U) ∧ (∀ p, θ (0, p) = 0) ∧
      ∀ t, ∀ p ∈ U, f (t, p) = ‖f (t, p)‖ * Complex.exp (θ (t, p) * Complex.I) := by
  classical
  have hf' : Continuous fun z : unitInterval × U => f (z.1, z.2) :=
    hf.comp_continuous (f := fun z : unitInterval × U => (z.1, (z.2 : X))) (by fun_prop)
      fun z => ⟨mem_univ _, z.2.2⟩
  have hn (z : unitInterval × U) : (‖f (z.1, z.2)‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne _ _ z.2.2))
  let H : C(unitInterval × U, Circle) :=
    ⟨fun z => ⟨f (z.1, z.2) / ‖f (z.1, z.2)‖, mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hne _ _ z.2.2))])⟩,
      (hf'.div (Complex.continuous_ofReal.comp hf'.norm) hn).subtype_mk _⟩
  have hH0 (p : U) : H (0, p) = Circle.exp (ContinuousMap.const U (0 : ℝ) p) := by
    rw [ContinuousMap.const_apply, Circle.exp_zero]
    refine Circle.ext ?_
    show f (0, p) / ‖f (0, p)‖ = 1
    nth_rw 1 [h0 p p.2]
    exact div_self (hn (0, p))
  let θ := Circle.isCoveringMap_exp.liftHomotopy H (.const U 0) hH0
  have hθ (z : unitInterval × U) : Circle.exp (θ z) = H z :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H (.const U 0) hH0) z
  have hθ0 (p : U) : θ (0, p) = 0 :=
    Circle.isCoveringMap_exp.liftHomotopy_zero H (.const U 0) hH0 p
  refine ⟨fun z => if h : z.2 ∈ U then θ (z.1, ⟨z.2, h⟩) else 0, ?_, fun p => ?_, fun t p hp => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous fun z : ↥((univ : Set unitInterval) ×ˢ U) =>
        θ (z.1.1, ⟨z.1.2, z.2.2⟩) := by fun_prop
    refine h1.congr fun z => ?_
    rw [domRestrict_apply, dif_pos z.2.2]
  · by_cases hp : p ∈ U
    · exact (dif_pos hp).trans (hθ0 _)
    · exact dif_neg hp
  · have h1 := congrArg (fun z : Circle => (z : ℂ)) (hθ (t, ⟨p, hp⟩))
    simp only [Circle.coe_exp] at h1
    simp only [dif_pos hp, h1]
    exact (mul_div_cancel₀ _ (hn (t, ⟨p, hp⟩))).symm

/-- A map that is continuous on an open part of a set, and is small near the other points of the
set, is continuous on the set. -/
theorem continuousOn_of_norm_le {X E : Type*} [TopologicalSpace X] [SeminormedAddGroup E]
    {S U : Set X} {f : X → E} {g : X → ℝ} (hU : ∀ x ∈ U, U ∈ 𝓝[S] x) (hf : ContinuousOn f U)
    (hg : ContinuousOn g S) (hle : ∀ x ∈ S, ‖f x‖ ≤ g x) (h0 : ∀ x ∈ S, x ∉ U → f x = 0 ∧ g x = 0) :
    ContinuousOn f S := fun x hx => by
  by_cases h : x ∈ U
  · exact (hf x h).mono_of_mem_nhdsWithin (hU x h)
  · rw [ContinuousWithinAt, (h0 x hx h).1]
    refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall hle) ?_
    rw [← (h0 x hx h).2]
    exact hg x hx

/-- Paths between the path of the part `seen q₀ m`, whose phase has the angle `θ₀`, and the path
`turnSeen q₁ m θ₁`, in which the angle grows evenly. -/
noncomputable def joinSeen (q₀ q₁ : ℍ[ℝ]) (m : VecThree) (θ₀ θ₁ r t : ℝ) : ℍ[ℝ] :=
  ((1 - r) • (seen q₀ m * (Complex.exp (-θ₀ * Complex.I) : ℂ)) + r • ((1 - t) • seen 1 m +
      t • (seen q₁ m * (Complex.exp (-θ₁ * Complex.I) : ℂ)))) *
    (Complex.exp (((1 - r) * θ₀ + r * (t * θ₁)) * Complex.I) : ℂ)

variable {q₀ q₁ : ℍ[ℝ]} {m : VecThree} {θ₀ θ₁ r t : ℝ}

theorem coe_exp_mul_coe_exp (a b : ℂ) :
    ((Complex.exp a : ℂ) : ℍ[ℝ]) * (Complex.exp b : ℂ) = (Complex.exp (a + b) : ℂ) := by
  rw [← Quaternion.coeComplex_mul, ← Complex.exp_add]

theorem joinSeen_zero (q₀ q₁ : ℍ[ℝ]) (m : VecThree) (θ₀ θ₁ t : ℝ) :
    joinSeen q₀ q₁ m θ₀ θ₁ 0 t = seen q₀ m := by
  simp [joinSeen, mul_assoc, coe_exp_mul_coe_exp]

theorem joinSeen_start (q₁ : ℍ[ℝ]) (m : VecThree) (θ₁ r : ℝ) :
    joinSeen 1 q₁ m 0 θ₁ r 0 = seen 1 m := by
  simp [joinSeen, ← add_smul]

theorem joinSeen_end (q₁ : ℍ[ℝ]) (m : VecThree) (θ₁ r : ℝ) :
    joinSeen q₁ q₁ m θ₁ θ₁ r 1 = seen q₁ m := by
  simp [joinSeen, ← add_smul, mul_assoc, coe_exp_mul_coe_exp, ← add_mul]

theorem joinSeen_one (h : θ₁ = 0 ∨ seen 1 m = 0) : joinSeen q₀ 1 m θ₀ θ₁ 1 t = seen 1 m := by
  rcases h with rfl | h
  · simp [joinSeen, ← add_smul]
  · simp [joinSeen, h]

theorem phase_joinSeen (hm : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 1)
    (h₀ : phase q₀ m = ‖phase q₀ m‖ * Complex.exp (θ₀ * Complex.I))
    (h₁ : phase q₁ m = ‖phase q₁ m‖ * Complex.exp (θ₁ * Complex.I)) :
    phase (joinSeen q₀ q₁ m θ₀ θ₁ r t) m =
      ((1 - r) * ‖phase q₀ m‖ + r * ((1 - t) * (1 + m 0) + t * ‖phase q₁ m‖) : ℝ) *
        Complex.exp (((1 - r) * θ₀ + r * (t * θ₁)) * Complex.I) := by
  have e (θ : ℝ) : Complex.exp (θ * Complex.I) * Complex.exp (-θ * Complex.I) = 1 := by
    rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
  simp only [joinSeen, phase_add, phase_smul, phase_mul_coe, phase_seen hm, phase_one]
  nth_rw 1 [h₀]
  nth_rw 1 [h₁]
  push_cast
  congr 1
  linear_combination (1 - (r : ℂ)) * ‖phase q₀ m‖ * e θ₀ + r * t * ‖phase q₁ m‖ * e θ₁

theorem phase_joinSeen_neg (hm : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 1) :
    phase (joinSeen q₀ q₁ m θ₀ θ₁ r t) (-m) = 0 := by
  simp [joinSeen, phase_add, phase_smul, phase_mul_coe, phase_seen_neg hm]

theorem norm_joinSeen_le (hr : r ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    ‖joinSeen q₀ q₁ m θ₀ θ₁ r t‖ ≤ ‖seen q₀ m‖ + (‖seen 1 m‖ + ‖seen q₁ m‖) := by
  have h₁ (a : ℝ) : ‖((Complex.exp (-a * Complex.I) : ℂ) : ℍ[ℝ])‖ = 1 := by
    simpa using norm_coe_exp (-a)
  have h₂ := norm_coe_exp ((1 - r) * θ₀ + r * (t * θ₁))
  push_cast at h₂
  have h₃ {c : ℝ} (hc : c ∈ Icc 0 1) (x : ℍ[ℝ]) : ‖c • x‖ ≤ ‖x‖ ∧ ‖(1 - c) • x‖ ≤ ‖x‖ := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hc.1, Real.norm_of_nonneg (sub_nonneg.2 hc.2)]
    exact ⟨mul_le_of_le_one_left (norm_nonneg _) hc.2,
      mul_le_of_le_one_left (norm_nonneg _) (by linarith [hc.1])⟩
  rw [joinSeen, norm_mul, h₂, mul_one]
  refine (norm_add_le _ _).trans (add_le_add ((h₃ hr _).2.trans ?_) ((h₃ hr _).1.trans ?_))
  · rw [norm_mul, h₁, mul_one]
  · refine (norm_add_le _ _).trans (add_le_add (h₃ ht _).2 ((h₃ ht _).1.trans ?_))
    rw [norm_mul, h₁, mul_one]

theorem continuous_joinSeen : Continuous fun z : (ℍ[ℝ] × ℍ[ℝ] × VecThree) × ℝ × ℝ × ℝ × ℝ =>
    joinSeen z.1.1 z.1.2.1 z.1.2.2 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 := by
  have hs {f : (ℍ[ℝ] × ℍ[ℝ] × VecThree) × ℝ × ℝ × ℝ × ℝ → ℍ[ℝ]} (hf : Continuous f) :
      Continuous fun z => seen (f z) z.1.2.2 :=
    continuous_seen.comp (hf.prodMk (by fun_prop))
  have h₁ := hs (f := fun z => z.1.1) (by fun_prop)
  have h₂ := hs (f := fun z => z.1.2.1) (by fun_prop)
  have h₃ := hs (f := fun _ => 1) continuous_const
  have h₄ : Continuous fun z : (ℍ[ℝ] × ℍ[ℝ] × VecThree) × ℝ × ℝ × ℝ × ℝ =>
      ((Complex.exp (-z.2.1 * Complex.I) : ℂ) : ℍ[ℝ]) := continuous_coeComplex.comp (by fun_prop)
  have h₅ : Continuous fun z : (ℍ[ℝ] × ℍ[ℝ] × VecThree) × ℝ × ℝ × ℝ × ℝ =>
      ((Complex.exp (-z.2.2.1 * Complex.I) : ℂ) : ℍ[ℝ]) := continuous_coeComplex.comp (by fun_prop)
  have h₆ : Continuous fun z : (ℍ[ℝ] × ℍ[ℝ] × VecThree) × ℝ × ℝ × ℝ × ℝ =>
      ((Complex.exp (((1 - z.2.2.2.1) * z.2.1 + z.2.2.2.1 * (z.2.2.2.2 * z.2.2.1)) * Complex.I) :
        ℂ) : ℍ[ℝ]) := continuous_coeComplex.comp (by fun_prop)
  unfold joinSeen
  fun_prop

/-- **A family of quaternions with one phase** is joined to one along which the angle of this phase
grows evenly. -/
theorem exists_phase_family {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    {S : Set M} (hS : IsClosed S) {m : M → VecThree} (hm : ContinuousOn m S)
    (hm1 : ∀ p ∈ S, m p 0 ^ 2 + m p 1 ^ 2 + m p 2 ^ 2 = 1) {q : unitInterval × M → ℍ[ℝ]}
    (hq : Continuous q) (hq1 : ∀ z, Quaternion.normSq (q z) = 1) (hq0 : ∀ p, q (0, p) = 1)
    (hz : ∀ t, ∀ p ∈ S, m p 0 = -1 → q (t, p) = 1)
    (hne : ∀ t, ∀ p ∈ S, m p 0 ≠ -1 → phase (q (t, p)) (m p) ≠ 0) {θ : unitInterval × M → ℝ}
    (hθ : ContinuousOn θ (univ ×ˢ {p ∈ S | m p 0 ≠ -1})) (hθ0 : ∀ p, θ (0, p) = 0)
    (e : ∀ t, ∀ p ∈ S, m p 0 ≠ -1 → phase (q (t, p)) (m p) =
      ‖phase (q (t, p)) (m p)‖ * Complex.exp (θ (t, p) * Complex.I)) :
    ∃ Q : unitInterval × M → ℍ[ℝ], Continuous Q ∧ (∀ z, Quaternion.normSq (Q z) = 1) ∧
      (∀ p, Q (0, p) = 1) ∧ (∀ p, Q (1, p) = q (1, p)) ∧
      (∀ t, ∀ p ∈ S, m p 0 ≠ -1 → phase (Q (t, p)) (m p) ≠ 0) ∧
      ∀ t, ∀ p ∈ S, q (1, p) = 1 → (m p 0 ≠ -1 → θ (1, p) = 0) → Q (t, p) = 1 := by
  have hm2 (p) (hp : p ∈ S) : (-m p) 0 ^ 2 + (-m p) 1 ^ 2 + (-m p) 2 ^ 2 = 1 := by
    simpa using hm1 p hp
  have hseen (p) (hp : p ∈ S) (h : m p 0 = -1) : seen 1 (m p) = 0 :=
    seen_eq_zero (hm1 p hp) h rfl rfl
  let X : unitInterval × unitInterval × M → ℍ[ℝ] := fun z =>
    joinSeen (q z.2) (q (1, z.2.2)) (m z.2.2) (θ z.2) (θ (1, z.2.2)) z.1 z.2.1
  let Y : unitInterval × unitInterval × M → ℍ[ℝ] := fun z =>
    (1 - (z.1 : ℝ)) • seen (q z.2) (-m z.2.2) + (z.1 : ℝ) • ((1 - (z.2.1 : ℝ)) • seen 1 (-m z.2.2) +
      (z.2.1 : ℝ) • seen (q (1, z.2.2)) (-m z.2.2))
  have hmc : ContinuousOn (fun z : unitInterval × unitInterval × M => m z.2.2)
      (univ ×ˢ univ ×ˢ S) := hm.comp (by fun_prop) fun z hz => hz.2.2
  have hs {f : unitInterval × unitInterval × M → ℍ[ℝ]} (hf : Continuous f)
      {n : unitInterval × unitInterval × M → VecThree} (hn : ContinuousOn n (univ ×ˢ univ ×ˢ S)) :
      ContinuousOn (fun z => seen (f z) (n z)) (univ ×ˢ univ ×ˢ S) :=
    continuous_seen.comp_continuousOn (hf.continuousOn.prodMk hn)
  have hqc : Continuous fun z : unitInterval × unitInterval × M => q (1, z.2.2) := by fun_prop
  have hX : ContinuousOn X (univ ×ˢ univ ×ˢ S) := by
    refine continuousOn_of_norm_le (U := univ ×ˢ univ ×ˢ {p ∈ S | m p 0 ≠ -1}) (fun z hzU => ?_) ?_
      (((hs (by fun_prop) hmc).norm.add ((hs continuous_const hmc).norm.add (hs hqc hmc).norm)))
      (fun z _ => norm_joinSeen_le z.1.2 z.2.1.2) fun z hzS hzU => ?_
    · have h1 : ContinuousWithinAt (fun z : unitInterval × unitInterval × M => m z.2.2 0)
          (univ ×ˢ univ ×ˢ S) z := (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.continuousAt
        |>.comp_continuousWithinAt (hmc z ⟨hzU.1, hzU.2.1, hzU.2.2.1⟩)
      filter_upwards [self_mem_nhdsWithin, h1.eventually_ne hzU.2.2.2] with x hx h'
        using ⟨hx.1, hx.2.1, hx.2.2, h'⟩
    · have h1 : ContinuousOn (fun z : unitInterval × unitInterval × M => θ z.2)
          (univ ×ˢ univ ×ˢ {p ∈ S | m p 0 ≠ -1}) := hθ.comp (by fun_prop) fun z hz => hz.2
      have h2 : ContinuousOn (fun z : unitInterval × unitInterval × M => θ (1, z.2.2))
          (univ ×ˢ univ ×ˢ {p ∈ S | m p 0 ≠ -1}) :=
        hθ.comp (by fun_prop) fun z hz => ⟨mem_univ _, hz.2.2⟩
      have h3 := hmc.mono (prod_mono_right (prod_mono_right fun p (hp : p ∈ S ∧ _) => hp.1) :
        univ ×ˢ univ ×ˢ {p ∈ S | m p 0 ≠ -1} ⊆ univ ×ˢ univ ×ˢ S)
      exact continuous_joinSeen.comp_continuousOn (f := fun z : unitInterval × unitInterval × M =>
        ((q z.2, q (1, z.2.2), m z.2.2), θ z.2, θ (1, z.2.2), (z.1 : ℝ), (z.2.1 : ℝ)))
        (((hq.comp continuous_snd).continuousOn.prodMk (hqc.continuousOn.prodMk h3)).prodMk
          (h1.prodMk (h2.prodMk (Continuous.continuousOn (by fun_prop)))))
    · obtain ⟨r, t, p⟩ := z
      have hp : p ∈ S := hzS.2.2
      have h1 : m p 0 = -1 := not_not.1 fun h => hzU ⟨mem_univ _, mem_univ _, hp, h⟩
      simp [X, joinSeen, hz _ p hp h1, hseen p hp h1]
  have hY : ContinuousOn Y (univ ×ˢ univ ×ˢ S) := by
    have h1 := hs (f := fun z => q z.2) (by fun_prop) hmc.neg
    have h2 := hs hqc hmc.neg
    have h3 := hs (f := fun _ => 1) continuous_const hmc.neg
    fun_prop
  have hXm (r t) (p) (hp : p ∈ S) (h : m p 0 ≠ -1) :
      phase (X (r, t, p) + Y (r, t, p)) (m p) ≠ 0 := by
    have h1 (q) : phase (seen q (-m p)) (m p) = 0 := by simpa using phase_seen_neg (hm2 p hp) q
    have h2 : phase (Y (r, t, p)) (m p) = 0 := by
      simp only [Y, phase_add, phase_smul, h1, mul_zero, add_zero]
    rw [phase_add, h2, add_zero, phase_joinSeen (hm1 p hp) (e t p hp h) (e 1 p hp h)]
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 (ne_of_gt ?_)) (Complex.exp_ne_zero _)
    have h3 := turnSeen_pos (hm1 p hp) h (hne 1 p hp h) t.2
    have h4 := norm_pos_iff.2 (hne t p hp h)
    rcases r.2.1.eq_or_lt with h5 | h5
    · simpa [← h5] using h4
    · have := mul_pos h5 h3
      have := mul_nonneg (sub_nonneg.2 r.2.2) h4.le
      linarith
  have hmod (a b : ℝ) (x : ℍ[ℝ]) : (1 - a) • x + a • ((1 - b) • x + b • x) = x := by module
  have hXY (r t) (p) (hp : p ∈ S) : X (r, t, p) + Y (r, t, p) ≠ 0 := by
    by_cases h : m p 0 = -1
    · have h1 := seen_add_seen_neg 1 (m p)
      rw [hseen p hp h, zero_add] at h1
      simp only [X, Y, joinSeen, hz _ p hp h, hseen p hp h, h1, hmod]
      simp
    · intro h1
      refine hXm r t p hp h ?_
      rw [h1]
      simpa using phase_smul 0 0 (m p)
  have hqq (z) : star (q z) * q z = 1 := by rw [Quaternion.star_mul_self, hq1, Quaternion.coe_one]
  have hqq' (z) : q z * star (q z) = 1 := by rw [Quaternion.self_mul_star, hq1, Quaternion.coe_one]
  obtain ⟨Q, hQ, hQ0, -, hQS, hQK⟩ := exists_extension (M := unitInterval × M)
    (S := univ ×ˢ S) (K := {0, 1} ×ˢ univ) (isClosed_univ.prod hS)
    (((finite_singleton 1).insert 0).isClosed.prod isClosed_univ)
    (q := fun z => star (q z.2) * (X z + Y z))
    ((continuous_star.comp (hq.comp continuous_snd)).continuousOn.mul (hX.add hY))
    (fun ⟨t, p⟩ _ => by simp [X, Y, joinSeen_zero, seen_add_seen_neg, hqq])
    (fun r ⟨t, p⟩ hp => mul_ne_zero (left_ne_zero_of_mul_eq_one (hqq (t, p))) (hXY r t p hp.2))
    fun r ⟨t, p⟩ hp => by
      rcases hp.2.1 with rfl | rfl
      · simp only [X, Y, hq0, hθ0, Icc.coe_zero, joinSeen_start]
        simp [← add_smul, seen_add_seen_neg]
      · simp only [X, Y, Icc.coe_one, joinSeen_end]
        simp [← add_smul, seen_add_seen_neg, hqq]
  have hP (z) : q z * Q (1, z) ≠ 0 := mul_ne_zero (left_ne_zero_of_mul_eq_one (hqq' z)) (hQ0 _)
  have hPS (t) (p) (hp : p ∈ S) : q (t, p) * Q (1, t, p) = X (1, t, p) + Y (1, t, p) := by
    rw [hQS 1 (t, p) ⟨mem_univ _, hp⟩, ← mul_assoc, hqq', one_mul]
  have hPc : Continuous fun z => q z * Q (1, z) := by fun_prop
  refine ⟨fun z => ‖q z * Q (1, z)‖⁻¹ • (q z * Q (1, z)),
    (hPc.norm.inv₀ fun z => norm_ne_zero_iff.2 (hP z)).smul hPc, fun z => ?_, fun p => ?_,
    fun p => ?_, fun t p hp h => ?_, fun t p hp h h' => ?_⟩
  · have := norm_ne_zero_iff.2 (hP z)
    rw [Quaternion.normSq_smul, Quaternion.normSq_eq_norm_mul_self]
    field_simp
  · simp [hQK 1 (0, p) ⟨.inl rfl, mem_univ _⟩, hq0]
  · have h := hq1 (1, p)
    rw [Quaternion.normSq_eq_norm_mul_self] at h
    have : ‖q (1, p)‖ = 1 := by nlinarith [norm_nonneg (q (1, p))]
    simp [hQK 1 (1, p) ⟨.inr rfl, mem_univ _⟩, this]
  · rw [phase_smul, hPS t p hp]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (inv_ne_zero (norm_ne_zero_iff.2
      (hPS t p hp ▸ hP (t, p)))))
      (hXm 1 t p hp h)
  · have h1 : X (1, t, p) = seen 1 (m p) := by
      simp only [X, h, Icc.coe_one]
      exact joinSeen_one ((em (m p 0 = -1)).symm.imp h' (hseen p hp))
    have h2 : Y (1, t, p) = seen 1 (-m p) := by
      simp [Y, h, ← add_smul]
    simp only [hPS t p hp, h1, h2, seen_add_seen_neg]
    simp

end FurtherProofs.KuperbergFramed
