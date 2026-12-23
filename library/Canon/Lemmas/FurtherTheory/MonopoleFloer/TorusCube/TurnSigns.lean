/-
The signs of two edges and two turns on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.EdgeSigns

/-!
# Signs of edges and turns

From one eigenspace over a vertex of the cube one comes to the other eigenspace over the next vertex
by an edge and a turn, in both orders.  The trajectories have one sign each, for given framings of
the operators of the four critical points.  With the factors of the differential and of the map `U`
the products of the signs along the two ways are equal.

## Main definition

* `TorusCube.turnFactor`: the factor of the sign of a turn in the map `U`.

## Main results

* `TorusCube.isPlaneBorder_turnBorder`: the borders of the turns.
* `TorusCube.exists_trajectorySigns_turns`: **the relation**.
-/

open scoped Manifold ContDiff RealInnerProductSpace Quaternion
open Function MonopoleFloer Manifold Manifold.FlatTorus
open FurtherProofs.MonopoleKnot
open Supplements (IsGluingSign)
open SingularInstanton (Border)

noncomputable section

namespace FurtherTheory.TorusCube

/-- The factor of the sign of a trajectory in the map `U`: the border `f` frames the operator of its
start, and the coefficient of the normal equation moves from `a` to `b`. -/
def turnFactor (f : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))) (a b : ℝ) :
    ℤ :=
  if 0 < a ∧ b < 0 then -(-1) ^ (f.n + f.m) else 1

/-- The factor in terms of the border of the turn. -/
private theorem turnFactor_eq (f : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3)))
    (a b : ℝ) (χ : ℝ → ℝ) (x y : ℍ[ℝ]) :
    turnFactor f a b = (-1) ^ ((turnBorder χ x y a b).m * (f.m + f.n)) * turnSign a b := by
  rw [turnFactor, turnBorder, turnSign, add_comm f.n]
  split_ifs <;> simp [cubeBorder, Border.m]

private theorem turnSign_mul_self (a b : ℝ) : turnSign a b * turnSign a b = 1 := by
  rw [turnSign]
  split_ifs <;> rfl

/-- Two products of signs are equal if the product of all is `1`. -/
private theorem mul_eq_mul_of_mul {σ₁ σ₂ σ₃ σ₄ p₁ p₂ p₃ p₄ e₁ e₂ e₃ e₄ : ℤ} (h₁ : p₁ * p₁ = 1)
    (h₂ : p₂ * p₂ = 1) (h₃ : p₃ * p₃ = 1) (h₄ : p₄ * p₄ = 1) (h₅ : e₁ * e₁ = 1) (h₆ : e₂ * e₂ = 1)
    (h₇ : e₃ * e₃ = 1) (h₈ : e₄ * e₄ = 1)
    (h : σ₂ * σ₁ * (σ₃ * σ₄) = p₂ * p₁ * (p₃ * p₄) * (e₂ * e₁ * (e₃ * e₄))) :
    p₁ * e₁ * σ₁ * (p₂ * e₂ * σ₂) = p₃ * e₃ * σ₃ * (p₄ * e₄ * σ₄) := by
  refine Int.eq_of_mul_eq_one ?_
  calc _ = p₁ * p₂ * p₃ * p₄ * (e₁ * e₂ * e₃ * e₄) * (σ₂ * σ₁ * (σ₃ * σ₄)) := by ring
    _ = p₁ * p₁ * (p₂ * p₂) * (p₃ * p₃) * (p₄ * p₄) *
        (e₁ * e₁ * (e₂ * e₂) * (e₃ * e₃) * (e₄ * e₄)) := by
      rw [h]
      ring
    _ = 1 := by simp [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈]

variable {ν m : Fin 3 → ℝ} {β : ℝ} {k : Fin 3} {x y : ℍ[ℝ]} {χ : ℝ → ℝ}
  (ex : unitI * x * unitI = x) (ey : unitI * y * unitI = -y) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
  (h0 : HasRates ν β) (hm : ∀ j, m j ^ 2 = 1) (hχ : IsCutoff χ)
include ex ey hx hy h0 hm hχ

/-- **The border frames the equation** along a turn, and orients its solutions as the section
does. -/
theorem isPlaneBorder_turnBorder {a b : ℝ} (ea : 1 + ν ⬝ᵥ m + β = a) (eb : -1 + ν ⬝ᵥ m + β = b) :
    IsPlaneBorder isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (valueSection (x - y)) (turnPath m x y) (turnBorder χ x y a b) := by
  obtain ⟨_, hr⟩ := exists_hasRatesAt_turn ν m β
  have ha : a ≠ 0 := ea ▸ h0 _ _ hm (by norm_num)
  have hb : b ≠ 0 := eb ▸ h0 _ _ hm (by norm_num)
  have h1 : b < a := by linarith
  rw [ea, eb] at hr
  rw [turnBorder]
  split_ifs with h
  · exact isPlaneBorder_turnPath ex ey hx hy hm (χ := ![χ]) (fun j => by simpa using hχ.isSlow.1)
      (hr.isSolved_unknown h.1 h.2 id hχ.isSlow.1 hχ.2.2.1 hχ.2.2.2)
  · refine isPlaneBorder_turnPath ex ey hx hy hm (fun j => j.elim0) (hr.isSolved ?_ id)
    rcases ha.lt_or_gt with ha | ha
    · exact mul_pos_of_neg_of_neg ha (h1.trans ha)
    · exact mul_pos ha (hb.lt_or_gt.resolve_left fun hb => h ⟨ha, hb⟩)

/-- **The signs of two edges and two turns**, with the factors of the differential and of the map
`U`: the products along the two ways are equal. -/
theorem exists_trajectorySigns_turns [i : MeasurableSpace (FlatTorus 3)] [BorelSpace (FlatTorus 3)]
    (h1 : χ 0 ≠ 0) {a b c c' : ℝ} (ea : 1 + ν ⬝ᵥ update m k (-1) + β = a)
    (ec : 1 + ν ⬝ᵥ update m k 1 + β = c) (ec' : -1 + ν ⬝ᵥ update m k (-1) + β = c')
    (eb : -1 + ν ⬝ᵥ update m k 1 + β = b)
    {fa fb fc fc' : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))}
    (la : fa.IsFraming (endOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (cubePoint (update m k (-1)) 0 x)) (weightedPaths (FlatTorus 3)) (weightedPaths (FlatTorus 3))
        (evalForms (FlatTorus 3)))
    (lc : fc.IsFraming (endOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (cubePoint (update m k 1) 0 x)) (weightedPaths (FlatTorus 3)) (weightedPaths (FlatTorus 3))
        (evalForms (FlatTorus 3)))
    (lc' : fc'.IsFraming (endOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (cubePoint (update m k (-1)) 0 y)) (weightedPaths (FlatTorus 3)) (weightedPaths (FlatTorus 3))
        (evalForms (FlatTorus 3)))
    (lb : fb.IsFraming (endOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (cubePoint (update m k 1) 0 y)) (weightedPaths (FlatTorus 3)) (weightedPaths (FlatTorus 3))
        (evalForms (FlatTorus 3))) :
    ∃ σ₁ σ₂ σ₃ σ₄ : ℤ,
      ((∀ σ, IsGluingSign isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
        (crossPath m k x) (edgeBorder χ x k a c) fa fc σ ↔ σ = σ₁) ∧
      (∀ σ, IsGluingSign isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
        (turnPath (update m k 1) x y) (turnBorder χ x y c b) fc fb σ ↔ σ = σ₂) ∧
      (∀ σ, IsGluingSign isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
        (turnPath (update m k (-1)) x y) (turnBorder χ x y a c') fa fc' σ ↔ σ = σ₃) ∧
      ∀ σ, IsGluingSign isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
        (crossPath m k y) (edgeBorder χ y k c' b) fc' fb σ ↔ σ = σ₄) ∧
      edgeFactor fa a c * σ₁ * (turnFactor fc c b * σ₂) =
        turnFactor fa a c' * σ₃ * (edgeFactor fc' c' b * σ₄) := by
  obtain rfl : i = FlatTorus.instMeasurableSpace :=
    BorelSpace.measurable_eq.trans BorelSpace.measurable_eq.symm
  have hu {s t : ℝ} (hs : s ^ 2 = 1) (ht : t ^ 2 = 1) : s + ν ⬝ᵥ update m k t + β ≠ 0 :=
    h0 _ _ (update_sq_eq_one hm k ht) hs
  have hn : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have ex' : unitI * x * unitI = (1 : ℝ) • x := ex.trans (one_smul ℝ x).symm
  have ey' : unitI * y * unitI = (-1 : ℝ) • y := ey.trans (neg_one_smul ℝ y).symm
  obtain ⟨σ₂, σ₃, σ₁, σ₄, ⟨h2, h3, h4, h5⟩, h6⟩ := exists_trajectorySigns_cube (k := k) (.const m)
    (isConverging_turnTime x y) (EReal.rec hx (norm_turnSpinor ex ey hx hy) hy) h0 hm hm ex' ey'
    (fun _ _ => rfl)
    (isPlaneBorder_turnBorder ex ey hx hy h0 (update_sq_eq_one hm k (one_pow 2)) hχ ec eb).1
    (isPlaneBorder_turnBorder ex ey hx hy h0 (update_sq_eq_one hm k hn) hχ ea ec').1
    (isFraming_edgeBorder h0 hm hx ex' hχ ea ec) (isFraming_edgeBorder h0 hm hy ey' hχ ec' eb)
    la lc lc' lb (eventually_mul_signs_turnBorder ex ey hx hy hm ea hχ.1 hχ.2.1 hχ.2.2.1 h1 ec ec'
      eb (ea ▸ hu (one_pow 2) hn) (ec ▸ hu (one_pow 2) (one_pow 2)) (ec' ▸ hu hn hn)
        (eb ▸ hu hn (one_pow 2)))
  refine ⟨σ₁, σ₂, σ₃, σ₄, ⟨h4, h2, h3, h5⟩, ?_⟩
  rw [pow_add, pow_add, pow_add] at h6
  rw [edgeFactor_eq fa _ _ χ x k, edgeFactor_eq fc' _ _ χ y k, turnFactor_eq fc _ _ χ x y,
    turnFactor_eq fa _ _ χ x y]
  exact mul_eq_mul_of_mul (neg_one_pow_mul_self _) (neg_one_pow_mul_self _)
    (neg_one_pow_mul_self _) (neg_one_pow_mul_self _) (edgeSign_mul_self _ _)
    (turnSign_mul_self _ _) (turnSign_mul_self _ _) (edgeSign_mul_self _ _) h6

end FurtherTheory.TorusCube
