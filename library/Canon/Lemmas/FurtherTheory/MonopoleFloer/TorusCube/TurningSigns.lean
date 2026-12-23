/-
The signs of the four sides of a square with two edges and two turns.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.EdgeSquares
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.TurningRadius

/-!
# Edges and turns

From an eigenspinor over one vertex of the cube one comes to the other eigenspinor over the next
vertex by an edge and a turn, in both orders.  One border frames the linearised equation for all
pairs of times, and its relative signs to the borders of the four sides give the product of their
signs: edges and turns commute, apart from signs that depend on the classes alone.

## Main definitions

* `TorusCube.turnBorder`: the border along a turn.
* `TorusCube.turnSign`: the sign `-1` of the turns from a stable to an unstable class.

## Main results

* `TorusCube.mul_signs_turnBorder`: the product of the signs of the four sides, from the sign of a
  transport.
* `TorusCube.eventually_mul_signs_turnBorder`: the same for coherent signs.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter Matrix
open UniformSpace (Completion)
open SingularInstanton (Border relSign TransportSign)
open FurtherProofs.MonopoleKnot FurtherProofs.InstantonKnot
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherTheory.TorusCube

section

/-- The function `χ` is smooth with compact support, non-negative and not zero. -/
def IsCutoff (χ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ t, 0 ≤ χ t) ∧ χ ≠ 0

/-- Cutoff functions may be moved. -/
theorem IsCutoff.comp_add {χ : ℝ → ℝ} (h : IsCutoff χ) (τ : ℝ) :
    IsCutoff fun t => χ (t + τ) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1.comp (contDiff_id.add contDiff_const), h2.comp_homeomorph (Homeomorph.addRight τ),
    fun t => h3 _, fun h => h4 (funext fun t => ?_)⟩
  simpa using congrFun h (t - τ)

/-- Cutoff functions are slow. -/
theorem IsCutoff.isSlow {χ : ℝ → ℝ} (h : IsCutoff χ) :
    IsSlow χ ∧ (∀ t, 0 ≤ χ t) ∧ χ ≠ 0 :=
  ⟨isSlow_of_hasCompactSupport h.1 h.2.1, h.2.2⟩

variable {x y : ℍ[ℝ]} (ex : unitI * x * unitI = x) (ey : unitI * y * unitI = -y) (hx : ‖x‖ = 1)
  (hy : ‖y‖ = 1) {m : Fin 3 → ℝ} (hm : ∀ j, m j ^ 2 = 1) (ν : Fin 3 → ℝ) (β : ℝ) (k : Fin 3)
include ex ey hx hy hm

/-- **The corners of a square**: the border of a turn followed by that of an edge has the
orientation of the common one. -/
theorem relSign_append_squareBorder {N N' N₀ : ℕ} (h0 : N + N' = N₀)
    (hN : SquareNeeds ν m β k N₀) {χ : Fin N → ℝ → ℝ} {χ' : Fin N' → ℝ → ℝ} {χ₀ : Fin N₀ → ℝ → ℝ}
    (hχ : ∀ j, IsCutoff (χ j)) (hχ' : ∀ j, IsCutoff (χ' j)) (hχ₀ : ∀ j, IsCutoff (χ₀ j)) {q : ℍ[ℝ]}
    (hq : ∀ t, 0 < ⟪turnSpinor x y t, q⟫) (a b : ℝ)
    (hB : (((cubeBorder χ (turnSpinor x y) ![(0, (x - y) * unitI), (0, x - y)]).transport
      (shift (-b)) (shift b)).append ((cubeBorder χ' (fun _ => q) ![(Pi.single k 1, 0)]).transport
        (shift (-a)) (shift a))).IsFraming (squareOperator ν β (fun _ => m) k (turnTime x y) a b)
          (weightedPaths (FlatTorus 3)) (weightedPaths (FlatTorus 3)) (evalForms (FlatTorus 3))) :
    relSign (squareOperator ν β (fun _ => m) k (turnTime x y) a b) (weightedPaths (FlatTorus 3))
      (weightedPaths (FlatTorus 3)) (evalForms (FlatTorus 3))
      (((cubeBorder χ (turnSpinor x y) ![(0, (x - y) * unitI), (0, x - y)]).transport
        (shift (-b)) (shift b)).append ((cubeBorder χ' (fun _ => q) ![(Pi.single k 1, 0)]).transport
          (shift (-a)) (shift a))) (squareBorder x y k χ₀) = 1 := by
  subst h0
  refine relSign_squareBorder ex ey hx hy hm ν β k a b hN (fun j => (hχ₀ j).isSlow) (fun j => ?_)
    (fun u => funext fun i => ?_) hB
  · have h1 {M : ℕ} {χ : Fin M → ℝ → ℝ} (hχ : ∀ j, IsCutoff (χ j)) {p : ℝ → ℍ[ℝ]}
        (hp : ContDiff ℝ ∞ p) {C : ℝ} (hC : ∀ t, ‖p t‖ ≤ C) (τ : ℝ)
        (h : ∀ t, 0 < ⟪turnSpinor x y (t + b), p (t + τ)⟫) (j : Fin M) :
        IsOutward (fun t => turnSpinor x y (t + b))
          (shift (-τ) fun t => (0, (0, fun _ => -χ j t • p t))) := by
      have h2 := isOutward_smul ((hχ j).comp_add τ).isSlow
        (hp.comp (contDiff_id.add contDiff_const)) (fun t => hC (t + τ)) h
      convert h2 using 1
      exact funext fun t => by simp [shift]
    have F := isMovingFrame_turnSpinor ex ey hx hy
    induction j using Fin.addCases with
    | left j =>
      refine (Fin.append_left _ _ j).symm ▸ h1 hχ F.contDiff.1 (fun t => (F.norm_eq_one t).1.le) b
        (fun t => ?_) j
      rw [real_inner_self_eq_norm_sq, (F.norm_eq_one _).1]
      norm_num
    | right j =>
      exact (Fin.append_right _ _ j).symm ▸ h1 hχ' contDiff_const (fun _ => le_rfl) a
        (fun t => hq (t + b)) j
  · fin_cases i
    · show 0 ⬝ᵥ (u (0 - b)).2.1 0 + ⟪(x - y) * unitI, (u (0 - b)).2.2 0⟫ =
        ⟪(x - y) * unitI, (u (-b)).2.2 0⟫
      simp
    · show 0 ⬝ᵥ (u (0 - b)).2.1 0 + ⟪x - y, (u (0 - b)).2.2 0⟫ = ⟪x - y, (u (-b)).2.2 0⟫
      simp
    · show Pi.single k 1 ⬝ᵥ (u (0 - a)).2.1 0 + ⟪(0 : ℍ[ℝ]), (u (0 - a)).2.2 0⟫ =
        (u (-a)).2.1 0 k
      simp

end

/-- The border along a turn from `x` to `y` on which the coefficient of the normal equation moves
from `a` to `b`. -/
def turnBorder (χ : ℝ → ℝ) (x y : ℍ[ℝ]) (a b : ℝ) :
    Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3)) :=
  if 0 < a ∧ b < 0 then cubeBorder ![χ] (turnSpinor x y) ![(0, (x - y) * unitI), (0, x - y)]
  else cubeBorder ![] (turnSpinor x y) ![(0, (x - y) * unitI), (0, x - y)]

/-- The sign `-1` of the turns from a stable to an unstable class. -/
def turnSign (a b : ℝ) : ℤ := if 0 < a ∧ b < 0 then -1 else 1

variable {x y : ℍ[ℝ]} (ex : unitI * x * unitI = x) (ey : unitI * y * unitI = -y) (hx : ‖x‖ = 1)
  (hy : ‖y‖ = 1) {m : Fin 3 → ℝ} (hm : ∀ j, m j ^ 2 = 1) {ν : Fin 3 → ℝ} {β : ℝ} {k : Fin 3}
  {a b : ℝ} (ea : 1 + ν ⬝ᵥ Function.update m k (-1) + β = a)
  (eb : -1 + ν ⬝ᵥ Function.update m k 1 + β = b)

variable (x y k) in
/-- The common border of a square. -/
private def commonBorder (χ : ℝ → ℝ) (a b : ℝ) :
    Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3)) :=
  if 0 < a ∧ b < 0 then squareBorder x y k ![χ]
  else if a < 0 ∧ 0 < b then ⟨0, 4, ![], freeEquations x y k, 0⟩
  else squareBorder x y k ![]

/-- The border frames the equation. -/
private def Frames (ν m : Fin 3 → ℝ) (β : ℝ) (k : Fin 3) (x y : ℍ[ℝ]) (a b : ℝ)
    (B : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))) : Prop :=
  B.IsFraming (squareOperator ν β (fun _ => m) k (turnTime x y) a b) (slowPaths (FlatTorus 3) 0)
    (slowPaths (FlatTorus 3) 0) (evalForms (FlatTorus 3))

include ex ey hx hy hm ea eb

/-- The common border frames all equations. -/
private theorem frames_commonBorder {χ : ℝ → ℝ} (hχ : IsCutoff χ) (ha : a ≠ 0) (hb : b ≠ 0)
    (s t : ℝ) : Frames ν m β k x y s t (commonBorder x y k χ a b) := by
  rcases ha.lt_or_gt with ha | ha <;> rcases hb.lt_or_gt with hb | hb <;>
    simp only [commonBorder, ha, hb, ha.not_gt, hb.not_gt, and_true, and_false, if_true, if_false]
  · exact isFraming_squareBorder ex ey hx hy hm ν β k s t
      (.inl ⟨rfl, by rw [ea, eb]; exact mul_pos_of_neg_of_neg ha hb⟩) fun j => j.elim0
  · exact isFraming_freeEquations ex ey hx hy hm ν β k s t (ea.trans_lt ha) (hb.trans_eq eb.symm)
  · exact isFraming_squareBorder ex ey hx hy hm ν β k s t
      (.inr ⟨rfl, ha.trans_eq ea.symm, eb.trans_lt hb⟩) fun (j : Fin 1) =>
        Subsingleton.elim 0 j ▸ hχ.isSlow
  · exact isFraming_squareBorder ex ey hx hy hm ν β k s t
      (.inl ⟨rfl, by rw [ea, eb]; exact mul_pos ha hb⟩) fun j => j.elim0

omit ex ey hx hy hm ea eb in
/-- A family with one cutoff function. -/
private theorem isCutoff_vec {χ : ℝ → ℝ} (hχ : IsCutoff χ) (j : Fin 1) : IsCutoff (![χ] j) :=
  Subsingleton.elim 0 j ▸ hχ

/-- The border of a turn at the time `-t` followed by that of an edge at the time `-s`. -/
private def corner (χ : ℝ → ℝ) (x y q : ℍ[ℝ]) (k : Fin 3) (s t a b c d : ℝ) :
    Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3)) :=
  ((turnBorder χ x y a b).transport (shift (-t)) (shift t)).append
    ((edgeBorder χ q k c d).transport (shift (-s)) (shift s))

omit ex ey hx hy hm ea eb in
/-- The equations of a turn and of an edge from an unstable to a stable class. -/
private theorem eq_cornerEquations {N N' : ℕ} {χ : Fin N → ℝ → ℝ} {χ' : Fin N' → ℝ → ℝ} {q : ℍ[ℝ]}
    {s t : ℝ} {Q : ExtendedPath (FlatTorus 3) → Fin 4 → ℝ}
    (hQ : Q = (((cubeBorder χ (turnSpinor x y) ![(0, (x - y) * unitI), (0, x - y)]).transport
      (shift (-t)) (shift t)).append ((cubeBorder χ' (fun _ => q)
        ![(Pi.single k 1, 0), (0, -q)]).transport (shift (-s)) (shift s))).Q)
    (u : ExtendedPath (FlatTorus 3)) : Q u = cornerEquations x y k s t q u := by
  subst hQ
  funext i
  fin_cases i
  · show 0 ⬝ᵥ (u (0 - t)).2.1 0 + ⟪(x - y) * unitI, (u (0 - t)).2.2 0⟫ =
      ⟪(x - y) * unitI, (u (-t)).2.2 0⟫
    simp
  · show 0 ⬝ᵥ (u (0 - t)).2.1 0 + ⟪x - y, (u (0 - t)).2.2 0⟫ = ⟪x - y, (u (-t)).2.2 0⟫
    simp
  · show Pi.single k 1 ⬝ᵥ (u (0 - s)).2.1 0 + ⟪(0 : ℍ[ℝ]), (u (0 - s)).2.2 0⟫ = (u (-s)).2.1 0 k
    simp
  · show 0 ⬝ᵥ (u (0 - s)).2.1 0 + ⟪-q, (u (0 - s)).2.2 0⟫ = -⟪q, (u (-s)).2.2 0⟫
    simp

omit ex ey hx hy hm ea eb in
/-- The unknown of a turn is a variation of the radius. -/
private theorem eq_neg_radiusPath (χ : ℝ → ℝ) (t : ℝ) :
    shift (-t) (fun r => (0, (0, fun _ => -χ r • turnSpinor x y r)) : ExtendedPath (FlatTorus 3)) =
      -radiusPath x y t fun r => χ (r + t) := by
  refine funext fun r => Prod.ext (funext fun _ => neg_zero.symm) (Prod.ext (funext fun _ =>
    neg_zero.symm) (funext fun _ => ?_))
  show -χ (r - -t) • turnSpinor x y (r - -t) = -(χ (r + t) • turnSpinor x y (r + t))
  rw [sub_neg_eq_add, neg_smul]

/-- The edge comes first. -/
private theorem relSign_edge_turn {χ : ℝ → ℝ} (hχ : IsCutoff χ) (h1 : χ 0 ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) {c : ℝ} (hc : c ≠ 0) (ec : b < c) {s t : ℝ} (hst : t < s)
    (hB : Frames ν m β k x y s t (corner χ x y x k s t c b a c)) :
    relSign (squareOperator ν β (fun _ => m) k (turnTime x y) s t) (slowPaths (FlatTorus 3) 0)
      (slowPaths (FlatTorus 3) 0) (evalForms (FlatTorus 3)) (corner χ x y x k s t c b a c)
        (commonBorder x y k χ a b) = 1 := by
  have hp (t : ℝ) := (inner_turnSpinor_end ex ey hx hy t).1.symm ▸ flowStable_pos t
  have hχ' := isCutoff_vec hχ
  have hN0 (h : 0 < a * b) : SquareNeeds ν m β k 0 := .inl ⟨rfl, by rwa [ea, eb]⟩
  have hN1 (ha : 0 < a) (hb : b < 0) : SquareNeeds ν m β k 1 :=
    .inr ⟨rfl, ha.trans_eq ea.symm, eb.trans_lt hb⟩
  have hχt := (hχ.comp_add t).isSlow
  rcases ha.lt_or_gt with ha | ha <;> rcases hc.lt_or_gt with hc | hc <;>
    rcases hb.lt_or_gt with hb | hb <;>
    simp only [corner, turnBorder, edgeBorder, commonBorder, ha, hb, hc, ha.not_gt, hb.not_gt,
      hc.not_gt, and_true, and_false, if_true, if_false] at hB ⊢
  · exact relSign_append_squareBorder ex ey hx hy hm ν β k (add_zero 0)
      (hN0 (mul_pos_of_neg_of_neg ha hb)) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
      hp s t hB
  · exact absurd ec (hc.trans hb).not_gt
  · obtain ⟨_, hr⟩ := exists_hasRatesAt_square ν β k s t m
    obtain ⟨z, hz, hz', h2⟩ := hr.exists_neg hχt.2.1 hχt.1 (neg_lt_neg hst) (ea.trans_lt ha)
      (eb.trans_lt hb) (by rwa [neg_add_cancel])
    exact relSign_extra ex ey hx hy hm ν β k s t (hN0 (mul_pos_of_neg_of_neg ha hb)) hz hz' hp
      (.inl ⟨h2, rfl⟩) (eq_neg_radiusPath χ t) (eq_cornerEquations (χ := ![χ]) (χ' := ![]) rfl)
      (fun i => by fin_cases i <;> rfl) hB
  · exact relSign_freeEquations ex ey hx hy hm ν β k s t (ea.trans_lt ha) (hb.trans_eq eb.symm) hp
      (eq_cornerEquations (χ := ![]) (χ' := ![]) rfl) hB
  · exact relSign_append_squareBorder ex ey hx hy hm ν β k (zero_add 1) (hN1 ha hb)
      (fun j => j.elim0) hχ' hχ' hp s t hB
  · exact absurd ec (hc.trans hb).not_gt
  · exact relSign_append_squareBorder ex ey hx hy hm ν β k (add_zero 1) (hN1 ha hb) hχ'
      (fun j => j.elim0) hχ' hp s t hB
  · exact relSign_append_squareBorder ex ey hx hy hm ν β k (add_zero 0) (hN0 (mul_pos ha hb))
      (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) hp s t hB

/-- The turn comes first. -/
private theorem relSign_turn_edge {χ : ℝ → ℝ} (hχ : IsCutoff χ) (h1 : χ 0 ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) {c : ℝ} (hc : c ≠ 0) (ec : c < a) {s t : ℝ} (hst : s < t)
    (hB : Frames ν m β k x y s t (corner χ x y y k s t a c c b)) :
    relSign (squareOperator ν β (fun _ => m) k (turnTime x y) s t) (slowPaths (FlatTorus 3) 0)
      (slowPaths (FlatTorus 3) 0) (evalForms (FlatTorus 3)) (corner χ x y y k s t a c c b)
        (commonBorder x y k χ a b) = if 0 < a ∧ c < 0 ∧ 0 < b then -1 else 1 := by
  have hp (t : ℝ) := (inner_turnSpinor_end ex ey hx hy t).2.symm ▸ flowUnstable_pos t
  have hχ' := isCutoff_vec hχ
  have hN0 (h : 0 < a * b) : SquareNeeds ν m β k 0 := .inl ⟨rfl, by rwa [ea, eb]⟩
  have hN1 (ha : 0 < a) (hb : b < 0) : SquareNeeds ν m β k 1 :=
    .inr ⟨rfl, ha.trans_eq ea.symm, eb.trans_lt hb⟩
  have hχt := (hχ.comp_add t).isSlow
  rcases ha.lt_or_gt with ha | ha <;> rcases hc.lt_or_gt with hc | hc <;>
    rcases hb.lt_or_gt with hb | hb <;>
    simp only [corner, turnBorder, edgeBorder, commonBorder, ha, hb, hc, ha.not_gt, hb.not_gt,
      hc.not_gt, and_true, and_false, if_true, if_false] at hB ⊢
  · exact relSign_append_squareBorder ex ey hx hy hm ν β k (add_zero 0)
      (hN0 (mul_pos_of_neg_of_neg ha hb)) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
      hp s t hB
  · exact relSign_freeEquations ex ey hx hy hm ν β k s t (ea.trans_lt ha) (hb.trans_eq eb.symm) hp
      (eq_cornerEquations (χ := ![]) (χ' := ![]) rfl) hB
  · exact absurd ec (ha.trans hc).not_gt
  · exact absurd ec (ha.trans hc).not_gt
  · exact relSign_append_squareBorder ex ey hx hy hm ν β k (add_zero 1) (hN1 ha hb) hχ'
      (fun j => j.elim0) hχ' hp s t hB
  · obtain ⟨_, hr⟩ := exists_hasRatesAt_square ν β k s t m
    obtain ⟨z, hz, hz', h2⟩ := hr.exists_pos hχt.2.1 hχt.1 (neg_lt_neg hst) (ha.trans_eq ea.symm)
      (hb.trans_eq eb.symm) (by rwa [neg_add_cancel])
    exact relSign_extra ex ey hx hy hm ν β k s t (hN0 (mul_pos ha hb)) hz hz' hp
      (.inr ⟨h2, rfl⟩) (eq_neg_radiusPath χ t) (eq_cornerEquations (χ := ![χ]) (χ' := ![]) rfl)
      (fun i => by fin_cases i <;> rfl) hB
  · exact relSign_append_squareBorder ex ey hx hy hm ν β k (zero_add 1) (hN1 ha hb)
      (fun j => j.elim0) hχ' hχ' hp s t hB
  · exact relSign_append_squareBorder ex ey hx hy hm ν β k (add_zero 0) (hN0 (mul_pos ha hb))
      (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) hp s t hB

omit eb in
/-- **The product of the signs of two edges and two turns**, from the sign of the transport. -/
theorem mul_signs_turnBorder {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ' : HasCompactSupport χ)
    (h0 : ∀ t, 0 ≤ χ t) (h1 : χ 0 ≠ 0) {a' b' : ℝ}
    (ea' : 1 + ν ⬝ᵥ Function.update m k 1 + β = a')
    (eb : -1 + ν ⬝ᵥ Function.update m k (-1) + β = b)
    (eb' : -1 + ν ⬝ᵥ Function.update m k 1 + β = b') (ha : a ≠ 0) (ha' : a' ≠ 0) (hb : b ≠ 0)
    (hb' : b' ≠ 0) {T : ℝ} (hT : 0 < T) {S : ℤ} (hS : S ≠ 0)
    (h : TransportSign (fun t => squareOperator ν β (fun _ => m) k (turnTime x y)
        (2 * T * (1 - t) : ℝ) (2 * T * t : ℝ)) (slowPaths (FlatTorus 3) 0)
      (slowPaths (FlatTorus 3) 0) (evalForms (FlatTorus 3))
      ((turnBorder χ x y a' b').append ((edgeBorder χ x k a a').transport (shift (-(2 * T)))
        (shift (2 * T))))
      (((turnBorder χ x y a b).transport (shift (-(2 * T))) (shift (2 * T))).append
        (edgeBorder χ y k b b'))
      ((-1) ^ ((turnBorder χ x y a' b').m * ((edgeBorder χ x k a a').m +
        (edgeBorder χ x k a a').n) + (turnBorder χ x y a b).n * ((edgeBorder χ y k b b').m +
          (edgeBorder χ y k b b').n)) * S)) :
    S = turnSign a' b' * edgeSign a a' * (turnSign a b * edgeSign b b') := by
  have hc : IsCutoff χ := ⟨hχ, hχ', h0, fun h => h1 (congrFun h 0)⟩
  have hT' : 0 < 2 * T := by positivity
  have e (b : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))) :
      b.transport (shift (-0)) (shift 0) = b := by
    have h : shift (0 : ℝ) = (id : ExtendedPath (FlatTorus 3) → _) :=
      funext fun v => funext fun t => congrArg v (sub_zero t)
    rw [neg_zero, h]
    rfl
  have hD (s t : ℝ) : IsLinearMap ℝ fun u : slowPaths (FlatTorus 3) 0 =>
      squareOperator ν β (fun _ => m) k (turnTime x y) s t u :=
    isLinearMap_cubeOperator fun _ => norm_turnSpinor ex ey hx hy _
  have hG := frames_commonBorder ex ey hx hy hm ea eb' hc ha hb'
  obtain ⟨hE, hF⟩ := h.isFraming (mul_ne_zero (by simp) hS)
  have h3 := FarFloer.Taubes.transportSign_eq_mul (G := commonBorder x y k χ a b')
    (U0 := slowPaths (FlatTorus 3) 0) (T0 := slowPaths (FlatTorus 3) 0) (fun t _ => hD _ _) h
    (mul_ne_zero (by simp) hS) (by have := hE.index_eq (hD _ _) (hG _ _); omega) fun t _ => hG _ _
  simp only [sub_zero, mul_one, mul_zero, sub_self] at h3 hE hF
  have h5 := relSign_edge_turn ex ey hx hy hm ea eb' hc h1 ha hb' ha' (by linarith) hT'
    (s := 2 * T) (t := 0)
  have h6 := relSign_turn_edge ex ey hx hy hm ea eb' hc h1 ha hb' hb (by linarith) hT'
    (s := 0) (t := 2 * T)
  simp only [corner, e] at h5 h6
  have h7 := h3.trans (congrArg₂ (· * ·) (h5 hE)
    ((SingularInstanton.relSign_comm (U0 := slowPaths (FlatTorus 3) 0)
      (T0 := slowPaths (FlatTorus 3) 0) (hD _ _)).trans (h6 hF)))
  have h8 : b < a := by linarith
  have h9 : b' < a' := by linarith
  clear h3 h5 h6 hG hE hF h hD e ea ea' eb eb'
  rcases ha.lt_or_gt with ha | ha <;> rcases ha'.lt_or_gt with ha' | ha' <;>
    rcases hb.lt_or_gt with hb | hb <;> rcases hb'.lt_or_gt with hb' | hb' <;>
    first
    | exact absurd h8 (ha.trans hb).not_gt
    | exact absurd h9 (ha'.trans hb').not_gt
    | simp only [turnBorder, turnSign, edgeBorder, edgeSign, ha, hb, ha', hb', ha.not_gt, hb.not_gt,
        ha'.not_gt, hb'.not_gt, and_true, and_false, if_true, if_false] at h7 ⊢
      simp [cubeBorder, Border.m, Border.n] at h7 ⊢
      omega

attribute [local instance] SliceDatum.normedSections SliceDatum.innerSections

omit eb in
/-- **The product of the signs of two edges and two turns**: an edge and a turn commute, apart from
the signs `-1` of the edges between unstable classes and of the turns from a stable to an unstable
one. -/
theorem eventually_mul_signs_turnBorder {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ' : HasCompactSupport χ) (h0 : ∀ t, 0 ≤ χ t) (h1 : χ 0 ≠ 0) {a' b' : ℝ}
    (ea' : 1 + ν ⬝ᵥ Function.update m k 1 + β = a')
    (eb : -1 + ν ⬝ᵥ Function.update m k (-1) + β = b)
    (eb' : -1 + ν ⬝ᵥ Function.update m k 1 + β = b') (ha : a ≠ 0) (ha' : a' ≠ 0) (hb : b ≠ 0)
    (hb' : b' ≠ 0)
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction datum.isLocalFrameOn datum.field)}
    {hT : SolvableOperator (freeOperator hn)}
    {K N : EReal → Module.End ℝ (FrameFields datum.isLocalFrameOn SpinorPair)}
    {k' : EReal → EReal → Module.End ℝ (FrameFields datum.isLocalFrameOn SpinorPair)}
    {B : C(EReal × EReal, Completion (FrameFields datum.isLocalFrameOn SpinorPair) →L[ℝ]
      Completion (FrameFields datum.isLocalFrameOn SpinorPair))}
    (h₀ : ∀ r : ℝ, HaveOperators (Y := datum.Slice) (cubePerturbation ν β)
      (fun b => cubePoint (Function.update m k r) 0 (turnTime x y b)) hn 0
        fun b => K b + ((r + 1) / 2) • (N b - K b))
    (h : IsSquareTerm hT (fun a b => K b + ((crossTime a + 1) / 2) • (N b - K b)) B)
    (h' : ∀ a b (v : FrameFields datum.isLocalFrameOn SpinorPair),
      ContinuousLinearMap.adjoint (B (a, b)) v = k' a b v)
    (hgap : ∀ τ u v, IsWeakEigenvector (-freeOperator hn + k' ⊤ ⊤) 0 τ u v → u = 0 ∧ v = 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {𝓛 : Type*}
      {L : 𝓛 → Completion (SmoothSection datum.pairs) →L[ℝ]
        Completion (SmoothSection datum.pairs)}
      {σ : 𝓛 → 𝓛 → BorderFunction datum.pairs.cylinder.jets
        (Lp SlicePair 2 datum.metric.cylinder.volume)},
      datum.AreSigns L σ → ∀ {v v' w w' : 𝓛}, L v = datum.sliceTerms B δ (⊤, ⊥) →
      L v' = datum.sliceTerms B δ (⊥, ⊥) → L w = datum.sliceTerms B δ (⊤, ⊤) →
      L w' = datum.sliceTerms B δ (⊥, ⊤) → ∀ {sb sc sf sg : ℤ},
        SliceDatum.IsSigned hδ (datum.cylinderOperator B δ ⊤ 0) (σ w v) (turnBorder χ x y a' b')
          sb →
        SliceDatum.IsSigned hδ (datum.cylinderOperator B δ ⊥ 0) (σ w' v') (turnBorder χ x y a b)
          sc →
        SliceDatum.IsSigned hδ (datum.cylinderOperator B δ 0 ⊥) (σ v v') (edgeBorder χ x k a a')
          sf →
        SliceDatum.IsSigned hδ (datum.cylinderOperator B δ 0 ⊤) (σ w w') (edgeBorder χ y k b b')
          sg →
        sb * sf * (sc * sg) = turnSign a' b' * edgeSign a a' * (turnSign a b * edgeSign b b') := by
  filter_upwards [eventually_transportSign_squareOperator h₀ h h' hgap] with δ h2 hδ 𝓛 L σ hσ v v'
    w w' hv hv' hw hw' sb sc sf sg gb gc gf gg
  obtain ⟨h3, h4⟩ := h2 hδ hσ hv hv' hw hw' gb gc gf gg
  obtain ⟨T, h5, hT⟩ := (h4.and (eventually_gt_atTop 0)).exists
  exact mul_signs_turnBorder ex ey hx hy hm ea hχ hχ' h0 h1 ea' eb eb' ha ha' hb hb' hT h3 h5

end FurtherTheory.TorusCube
