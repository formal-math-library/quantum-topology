/-
A half turn fixes the twisted flat connection of the three-torus in the enlarged gauge group.
-/
import Canon.Lemmas.GaugeAnalysis.TwistedTorusDual

/-!
# The half turn of the twisted three-torus

The half turn about the first axis commutes with the changes of frames of the twisted bundle and
fixes the connection with zero components.  A quaternion over it anticommutes with those over the
half turns of the second period, so it lifts to an automorphism of determinant one exactly over the
open sets along whose loops the second coordinate winds evenly.  So it is an automorphism of a
critical non-degenerate marked connection in the gauge group enlarged by that class which is not
the identity: the enlarged group need not act freely.

## Main results

* `GaugeAnalysis.TwistedTorus.isTwistedIso_halfTurn`: the half turn is such an automorphism.
* `GaugeAnalysis.TwistedTorus.exists_automorphism`: the summary.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter
open InstantonWeb InstantonWeb.FlatModel InstantonFloer.Admissible.TorusModel
open FarTopology.Excision
open FarTopology.Excision.CircleModel (eq_or_neg_of_lifts)
open FarTopology.Excision.TorusModel (windingClass)
open GaugeAnalysis.Excision.TwistedTorus (turn turn_mul isRotation_turn powI powJ
  liftsRotation_pow powI_mul_powJ units_ne_zero)
open FarTopology.Excision.ParallelFrame (lifts_mul)
open Manifold.FlatTorus (proj)

noncomputable section

namespace GaugeAnalysis.TwistedTorus

/-- The half turn about the first axis in every frame. -/
def halfTurn : FrameZeroForm atlas := fun _ _ => turn 1 0

/-- The winding of the second coordinate. -/
def secondClass : signClasses Torus := windingClass (coordAngle 1)

/-- The half turn is not the identity. -/
theorem turn_one_zero_ne_one : turn 1 0 ≠ 1 := fun h => by
  have h' := congrArg (entry 1 1) h
  simp [turn, entry, ofMatrix_apply, Matrix.diagonal_apply] at h'
  norm_num at h'

/-- The lift of the half turn commutes with the frame of a piece up to the parity of the integral
part of the second coordinate. -/
theorem powI_mul_circleFrame (p : atlas.Index × Set (Coord 3)) (x : Coord 3) :
    powI 1 * circleFrame p x = (-1 : ℝ) ^ ⌊x 1⌋ • (circleFrame p x * powI 1) := by
  obtain ⟨hi, -⟩ := units_ne_zero
  have hc : powI 1 * powI ⌊x 0⌋ = powI ⌊x 0⌋ * powI 1 := by
    rw [powI, powI, ← zpow_add₀ hi, ← zpow_add₀ hi, add_comm]
  rw [circleFrame, mul_smul_comm, smul_mul_assoc, smul_comm, frameJI, ← mul_assoc,
    powI_mul_powJ, mul_assoc, mul_assoc, hc, ← mul_assoc (powJ ⌊x 1⌋)]
  congr 1
  rcases Int.even_or_odd ⌊x 1⌋ with h | h
  · rw [if_neg fun e => Int.not_odd_iff_even.2 h e.2, h.neg_one_zpow, one_mul, one_smul]
  · rw [if_pos ⟨odd_one, h⟩, h.neg_one_zpow, neg_one_mul, neg_smul, one_smul]

/-- The lift of the half turn commutes with the lift of the circle up to the parity of the
translation along the second period. -/
theorem powI_mul_lift {x y : Coord 3} (h : ∀ k, ∃ n : ℤ, (y - x) k = n)
    (p q : atlas.Index × Set (Coord 3)) :
    powI 1 * circleLift.lift p q x y =
      parity ((y - x) 1) • (circleLift.lift p q x y * powI 1) := by
  have hx := powI_mul_circleFrame p x
  have hy := powI_mul_circleFrame q y
  set s : ℝ := (-1 : ℝ) ^ ⌊x 1⌋ with hs
  set t : ℝ := (-1 : ℝ) ^ ⌊y 1⌋ with ht
  have hF := circleFrame_ne_zero p x
  have hinv : powI 1 * (circleFrame p x)⁻¹ = s • ((circleFrame p x)⁻¹ * powI 1) := by
    refine mul_left_cancel₀ hF ?_
    rw [← mul_assoc, mul_smul_comm, mul_inv_cancel_left₀ hF]
    refine mul_right_cancel₀ hF ?_
    rw [inv_mul_cancel_right₀ hF, smul_mul_assoc, hx, smul_smul, neg_one_zpow_sq, one_smul]
  have hts : t * s = parity ((y - x) 1) := by
    obtain ⟨b, hb⟩ := h 1
    rw [hb, parity_intCast, ht, hs, show ⌊y 1⌋ = ⌊x 1⌋ + b by
      rw [show y 1 = x 1 + b by simp at hb; linarith, Int.floor_add_intCast],
      zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), mul_comm _ ((-1 : ℝ) ^ b), mul_assoc,
      neg_one_zpow_sq, mul_one]
  show powI 1 * (circleFrame q y * (circleFrame p x)⁻¹) = _
  rw [← mul_assoc, hy, smul_mul_assoc, mul_assoc, hinv, mul_smul_comm, smul_smul, hts,
    ← mul_assoc]
  rfl

/-- A sign of a point does not change what a lift lies over. -/
theorem liftsRotation_componentParity {q : ℍ[ℝ]} {g : End3} (h : LiftsRotation q g) (k : Fin 3)
    (N : Set Torus) (x : Coord 3) : LiftsRotation (componentParity k N x • q) g := by
  have hc : componentParity k N x = 1 ∨ componentParity k N x = -1 := by
    unfold componentParity
    split_ifs
    · exact mul_self_eq_one_iff.1 (parity_sq _)
    · exact Or.inl rfl
  rcases hc with c | c
  · simpa [c] using h
  · exact ⟨by simp [c, h.1], fun v => by simpa [c] using h.2 v⟩

/-- Where the class vanishes the half turn lifts. -/
theorem isCompatible_halfTurn {N : Set Torus} (hNo : IsOpen N)
    (hN : VanishesOn secondClass N) : circleLift.IsCompatible circleLift N halfTurn := by
  refine ⟨fun p q x y => componentParity 1 N x • (circleLift.lift p q x y * powI 1), ?_, ?_, ?_⟩
  · exact fun p hp q hq x hx y hy e _ => liftsRotation_componentParity
      (lifts_mul (circleLift.liftsRotation p hp q hq x hx y hy e)
        (liftsRotation_pow 1).1) 1 N x
  · intro p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e' e'' hT
    have hf : componentParity 1 N x' = parity ((x' - x) 1) * componentParity 1 N x := by
      conv_lhs => rw [← add_sub_cancel x x']
      exact componentParity_add 1 hN hT (int_sub e)
    show componentParity 1 N x' • (circleLift.lift p' q' x' y' * powI 1) *
        circleLift.lift p p' x x' =
      circleLift.lift q q' y y' * componentParity 1 N x • (circleLift.lift p q x y * powI 1)
    rw [smul_mul_assoc, mul_assoc, powI_mul_lift (int_sub e), mul_smul_comm, smul_smul,
      mul_smul_comm, ← mul_assoc, ← mul_assoc, hf, mul_right_comm (parity _), parity_sq, one_mul,
      circleLift.lift_comp p hp p' hp' q' hq' x hx x' hx' y' hy' e (e.symm.trans e''),
      circleLift.lift_comp p hp q hq q' hq' x hx y hy y' hy' e' (e'.symm.trans e'')]
  · intro p hp q hq U ψ hl r hr
    have h1 : ContinuousAt (componentParity 1 N) r :=
      (continuousAt_const (y := componentParity 1 N r)).congr
        ((eventually_componentParity_eq 1 hNo hN hr.2.2).mono fun _ h => h.symm)
    exact h1.continuousWithinAt.smul (((circleLift.continuousOn_lift p hp q hq U ψ hl r
      ⟨hr.1, hr.2.1⟩).mono fun t ht => ⟨ht.1, ht.2.1⟩).mul continuousWithinAt_const)

/-- If the half turn lifts over a set off the circle, the second coordinate winds evenly along
its loops. -/
theorem vanishesOn_of_isCompatible_halfTurn {N : Set Torus}
    (hN : N ⊆ univ \ (∅ ∪ dualCircle)) (h : circleLift.IsCompatible circleLift N halfTurn) :
    VanishesOn secondClass N := by
  intro m γ hγ
  obtain ⟨u, hu1, hu2, hu3⟩ := h
  obtain ⟨x, y, P, hP⟩ := exists_path_lift γ
  have piece : ∀ t, ∃ p ∈ circleLift.pieces, P t ∈ p.2 := fun t =>
    exists_mem_piece fun h => (hN (hP t ▸ hγ ⟨t, rfl⟩ : proj (P t) ∈ N)).2 (Or.inr h)
  choose pc hpc hmem using piece
  let g : unitInterval → ℍ[ℝ] := fun t => u (pc t) (pc t) (P t) (P t)
  have hN' : ∀ t (p : atlas.Index × Set (Coord 3)), atlas.chart p.1 (P t) ∈ N := fun t p => by
    show proj (P t) ∈ N
    rw [hP]
    exact hγ ⟨t, rfl⟩
  have hval : ∀ t, g t = powI 1 ∨ g t = -powI 1 := fun t => by
    have h1 := hu1 _ (hpc t) _ (hpc t) _ (hmem t) _ (hmem t) rfl (hN' t _)
    change LiftsRotation _ (twist (P t - P t) * turn 1 0) at h1
    rw [sub_self, twist_zero, one_mul] at h1
    exact eq_or_neg_of_lifts h1 (liftsRotation_pow 1).1
  have hne : ∀ p q (a b : Coord 3), circleLift.lift p q a b ≠ 0 := fun p q a b =>
    mul_ne_zero (circleFrame_ne_zero q b) (inv_ne_zero (circleFrame_ne_zero p a))
  have hcomm : ∀ t (p q : atlas.Index × Set (Coord 3)) {a b : Coord 3},
      (∀ k, ∃ n : ℤ, (b - a) k = n) →
        g t * circleLift.lift p q a b = parity ((b - a) 1) • (circleLift.lift p q a b * g t) := by
    intro t p q a b hab
    rcases hval t with e | e <;> rw [e]
    · exact powI_mul_lift hab p q
    · rw [neg_mul, mul_neg, powI_mul_lift hab p q, smul_neg]
  have hsame : ∀ t, ∀ p ∈ circleLift.pieces, P t ∈ p.2 → u p p (P t) (P t) = g t := by
    intro t p hp hz
    have h2 := hu2 _ (hpc t) p hp _ (hpc t) p hp _ (hmem t) _ hz _ (hmem t) _ hz rfl rfl rfl
      (hN' t _)
    change u p p (P t) (P t) * _ = _ * g t at h2
    have h3 := hcomm t (pc t) p (a := P t) (b := P t) fun k => ⟨0, by simp⟩
    rw [sub_self, show parity ((0 : Coord 3) 1) = 1 by simp [parity], one_smul] at h3
    rw [← h3] at h2
    exact mul_right_cancel₀ (hne _ _ _ _) h2
  have hg : Continuous g :=
    continuous_diagonalValue (fun t => hP t ▸ hγ ⟨t, rfl⟩) hN hu3 hsame
  have hone : g 1 = g 0 := isPreconnected_univ.constant_of_mapsTo
    (T := ({powI 1, -powI 1} : Set ℍ[ℝ])) (Set.toFinite _).isDiscrete hg.continuousOn
    (fun t _ => hval t) (mem_univ _) (mem_univ _)
  have hP01 : atlas.chart (pc 0).1 (P 0) = atlas.chart (pc 1).1 (P 1) := by
    show proj (P 0) = proj (P 1)
    rw [hP, hP, γ.source, γ.target]
  obtain ⟨n, hn⟩ := int_sub hP01 1
  rw [secondClass, coordClass_eq 1 γ P hP (n := n) (by simpa using hn)]
  have h2 := hu2 _ (hpc 0) _ (hpc 1) _ (hpc 0) _ (hpc 1) _ (hmem 0) _ (hmem 1) _ (hmem 0) _
    (hmem 1) hP01 rfl hP01 (hN' 0 _)
  change g 1 * _ = _ * g 0 at h2
  rw [hone, hcomm 0 _ _ (int_sub hP01), hn, parity_intCast] at h2
  rcases Int.even_or_odd n with he | ho
  · rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact even_iff_two_dvd.1 he
  · exfalso
    rw [ho.neg_one_zpow, neg_smul, one_smul] at h2
    have h3 : circleLift.lift (pc 0) (pc 1) (P 0) (P 1) * g 0 = 0 :=
      (smul_eq_zero.1 ((two_smul ℝ _).trans (eq_neg_iff_add_eq_zero.1 h2.symm))).resolve_left
        two_ne_zero
    rcases mul_eq_zero.1 h3 with h3 | h3
    · exact hne _ _ _ _ h3
    · rcases hval 0 with e | e <;> simp [e, powI, units_ne_zero.1] at h3

/-- For a group of classes with the winding of the second coordinate the half turn is an
automorphism of the twisted flat marked connection. -/
theorem isTwistedIso_halfTurn {φ : AddSubgroup (signClasses Torus)} (hφ : secondClass ∈ φ) :
    IsTwistedIso φ circleConnection circleConnection halfTurn := by
  refine ⟨⟨fun _ => contDiffOn_const, fun _ _ _ => isRotation_turn 1 0,
      fun i j x y _ _ e => ?_⟩, fun i x _ μ => ?_, secondClass, hφ, fun N hNo hN =>
      ⟨vanishesOn_of_isCompatible_halfTurn hN, isCompatible_halfTurn hNo⟩⟩
  · show twist (y - x) * turn 1 0 = turn 1 0 * twist (y - x)
    rw [twist_eq (int_sub e), pointTurn, pointTurn, turn_mul, turn_mul, turn_mul, add_comm,
      zero_add, add_zero]
  · show (0 : End3) * turn 1 0 = turn 1 0 * 0 - pderiv μ (fun _ => turn 1 0) x
    simp [pderiv]

/-- A critical non-degenerate marked connection has an automorphism in the enlarged gauge group
that is not the identity. -/
theorem exists_automorphism :
    ∃ (c : MarkedConnection atlas (univ : Set Torus) dualCircle) (τ : FrameZeroForm atlas),
      (c.form ∈ criticalForms metric ([] : Perturbation atlas univ dualCircle) c.spin ∧
        IsNondegenerate metric ([] : Perturbation atlas univ dualCircle) c.spin c.form) ∧
      IsTwistedIso ⊤ c c τ ∧ ∃ i, ∃ x ∈ atlas.domain i, τ i x ≠ 1 :=
  ⟨circleConnection, halfTurn, circleConnection_nondegenerate,
    isTwistedIso_halfTurn (AddSubgroup.mem_top _), _, 0, self_mem_domain 0, turn_one_zero_ne_one⟩

end GaugeAnalysis.TwistedTorus

end
