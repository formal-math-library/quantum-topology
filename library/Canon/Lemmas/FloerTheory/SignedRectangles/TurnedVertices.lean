/-
Signed ends at the four vertices from the two infinite ends of the turned frames.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.TurnedEnds

/-!
# Signed ends at the four vertices

Each vertex is at an infinite end after at most three turns: of one frame for heights above a fifth
and of another, whose height is then at least a fifth, below.  An end there of the sign `σ` times
the signs by which those turns carry the coordinates is an end of sign `σ` at the vertex (Ozsváth
and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*, §8.4.3, with
signs).

## Main results

* `FloerTheory.SignedRectangles.isSignedEnd_vertexEndSet_first`,
  `FloerTheory.SignedRectangles.isSignedEnd_vertexEndSet_second`,
  `FloerTheory.SignedRectangles.isSignedEnd_vertexEndSet_third`,
  `FloerTheory.SignedRectangles.isSignedEnd_vertexEndSet_last`: the four vertices.
-/

open Complex Set Metric Filter Topology HeegaardFloer FloerAnalysis
open scoped Real Manifold ContDiff

noncomputable section

namespace FloerTheory.SignedRectangles

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [MetricSpace X]
  [ChartedSpace E X] {J : ℝ × ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {Ta Tb Tc Td : Set X} {x y z v : X} {k : RectangleClass Ta Tb Tc Td x y z v}
  {q : ℝ × C(closedBall (0 : ℂ) 1, X)} {u : C(closedBall (0 : ℂ) 1, X)}
  {C : Set (Set ↥(rectangleModuli J k) × (↥(rectangleModuli J k) → ℝ))}
  {C₁ : Set (Set ↥(rectangleModuli (turnedFamily J) (turnClass k)) ×
    (↥(rectangleModuli (turnedFamily J) (turnClass k)) → ℝ))}
  {C₂ : Set (Set ↥(rectangleModuli (turnedFamily (turnedFamily J)) (turnClass (turnClass k))) ×
    (↥(rectangleModuli (turnedFamily (turnedFamily J)) (turnClass (turnClass k))) → ℝ))}
  {C₃ : Set (Set ↥(rectangleModuli (turnedFamily (turnedFamily (turnedFamily J)))
      (turnClass (turnClass (turnClass k)))) × (↥(rectangleModuli (turnedFamily (turnedFamily
      (turnedFamily J))) (turnClass (turnClass (turnClass k)))) → ℝ))}
  {σ ε₁ ε₂ ε₃ : ℤ}

private theorem sign_mul_cancel {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (τ : ℤ) : ε * (ε * τ) = τ := by
  rcases hε with rfl | rfl <;> simp

/-- A signed end in the turned space with the sign `ε * σ` is one of sign `σ`. -/
theorem isSignedEnd_vertexEndSet_of_turned_sign (m : Fin 4) (hq : 0 < q.1) {ε : ℤ}
    (hC : CarriesCoordinates (turnHomeomorph k) C C₁ ε) (hε : ε = 1 ∨ ε = -1)
    (h : IsSignedEnd C₁ (vertexEndSet
      (fun b : ↥(rectangleModuli (turnedFamily J) (turnClass k)) => b.1.2) (fun b => b.1.1) m
      (turnPair q).1 (turnPair q).2 u) (ε * σ)) :
    IsSignedEnd C (vertexEndSet (fun a : ↥(rectangleModuli J k) => a.1.2) (fun a => a.1.1) (m + 1)
      q.1 q.2 u) σ :=
  sign_mul_cancel hε σ ▸ isSignedEnd_vertexEndSet_of_turned m hq hC hε h

/-- The dual of a height up to a fifth is above a fifth. -/
theorem fifth_lt_dualHeight {h : ℝ} (hh : 0 < h) (h5 : h ≤ 1 / 5) : 1 / 5 < dualHeight h := by
  by_contra! hle
  have hd := exp_neg_dualHeight hh
  have key : ∀ r ≤ (1 / 5 : ℝ), 1 / 2 < Real.exp (-(π * r)) := fun r hr => by
    rw [← Real.exp_log (show (0 : ℝ) < 1 / 2 by norm_num), Real.exp_lt_exp, one_div, Real.log_inv]
    linarith [mul_le_mul_of_nonneg_left hr Real.pi_pos.le, Real.pi_lt_d2, Real.log_two_gt_d9]
  linarith [key h h5, key _ hle]

variable (hq : 0 < q.1)
include hq

/-- **The first vertex.** -/
theorem isSignedEnd_vertexEndSet_first (hnode : u (vertexPoint 0) = q.2 (rectangleVertex q.1 0))
    (hC₁ : CarriesCoordinates (turnHomeomorph k) C C₁ ε₁) (hε₁ : ε₁ = 1 ∨ ε₁ = -1)
    (hlow : 1 / 5 < q.1 → IsSignedEnd C (frameEndSet (fun a : ↥(rectangleModuli J k) => a.1.2)
      (fun a => a.1.1) true q.1 q.2 u) σ)
    (hhigh : q.1 ≤ 1 / 5 → IsSignedEnd C₁ (frameEndSet
      (fun b : ↥(rectangleModuli (turnedFamily J) (turnClass k)) => b.1.2) (fun b => b.1.1) false
      (turnPair q).1 (turnPair q).2 (Duality.halfTurn u)) (ε₁ * σ)) :
    IsSignedEnd C (vertexEndSet (fun a : ↥(rectangleModuli J k) => a.1.2) (fun a => a.1.1) 0
      q.1 q.2 (Duality.halfTurn u)) σ :=
  (lt_or_ge (1 / 5) q.1).elim
    (fun h => isSignedEnd_vertexEndSet_zero_of_frame hq hnode (hlow h))
    fun h => isSignedEnd_vertexEndSet_of_turned_sign 3 hq hC₁ hε₁ (hhigh h)

/-- **The second vertex.** -/
theorem isSignedEnd_vertexEndSet_second (hnode : u (vertexPoint 0) = q.2 (rectangleVertex q.1 1))
    (hC₁ : CarriesCoordinates (turnHomeomorph k) C C₁ ε₁) (hε₁ : ε₁ = 1 ∨ ε₁ = -1)
    (hC₂ : CarriesCoordinates (turnHomeomorph (turnClass k)) C₁ C₂ ε₂) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    (hlow : 1 / 5 < q.1 → IsSignedEnd C₂ (frameEndSet
      (fun b : ↥(rectangleModuli (turnedFamily (turnedFamily J)) (turnClass (turnClass k))) =>
        b.1.2)
      (fun b => b.1.1) false (turnPair (turnPair q)).1 (turnPair (turnPair q)).2
      (Duality.halfTurn u)) (ε₂ * (ε₁ * σ)))
    (hhigh : q.1 ≤ 1 / 5 → IsSignedEnd C₁ (frameEndSet
      (fun b : ↥(rectangleModuli (turnedFamily J) (turnClass k)) => b.1.2) (fun b => b.1.1) true
      (turnPair q).1 (turnPair q).2 u) (ε₁ * σ)) :
    IsSignedEnd C (vertexEndSet (fun a : ↥(rectangleModuli J k) => a.1.2) (fun a => a.1.1) 1
      q.1 q.2 (Duality.halfTurn u)) σ := by
  have h1 : 0 < (turnPair q).1 := dualHeight_pos hq
  refine isSignedEnd_vertexEndSet_of_turned_sign 0 hq hC₁ hε₁
    ((lt_or_ge (1 / 5) q.1).elim (fun h => ?_) fun h => ?_)
  · exact isSignedEnd_vertexEndSet_of_turned_sign 3 h1 hC₂ hε₂ (hlow h)
  · exact isSignedEnd_vertexEndSet_zero_of_frame h1
      (hnode.trans (turnPair_rectangleVertex 0 hq).symm) (hhigh h)

/-- **The third vertex.** -/
theorem isSignedEnd_vertexEndSet_third (hnode : u (vertexPoint 0) = q.2 (rectangleVertex q.1 2))
    (hC₁ : CarriesCoordinates (turnHomeomorph k) C C₁ ε₁) (hε₁ : ε₁ = 1 ∨ ε₁ = -1)
    (hC₂ : CarriesCoordinates (turnHomeomorph (turnClass k)) C₁ C₂ ε₂) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    (hC₃ : CarriesCoordinates (turnHomeomorph (turnClass (turnClass k))) C₂ C₃ ε₃)
    (hε₃ : ε₃ = 1 ∨ ε₃ = -1)
    (hlow : 1 / 5 < q.1 → IsSignedEnd C₂ (frameEndSet
      (fun b : ↥(rectangleModuli (turnedFamily (turnedFamily J)) (turnClass (turnClass k))) =>
        b.1.2)
      (fun b => b.1.1) true (turnPair (turnPair q)).1 (turnPair (turnPair q)).2 u)
      (ε₂ * (ε₁ * σ)))
    (hhigh : q.1 ≤ 1 / 5 → IsSignedEnd C₃ (frameEndSet
      (fun b : ↥(rectangleModuli (turnedFamily (turnedFamily (turnedFamily J)))
        (turnClass (turnClass (turnClass k)))) => b.1.2) (fun b => b.1.1) false
      (turnPair (turnPair (turnPair q))).1 (turnPair (turnPair (turnPair q))).2
      (Duality.halfTurn u)) (ε₃ * (ε₂ * (ε₁ * σ)))) :
    IsSignedEnd C (vertexEndSet (fun a : ↥(rectangleModuli J k) => a.1.2) (fun a => a.1.1) 2
      q.1 q.2 (Duality.halfTurn u)) σ := by
  have h1 : 0 < (turnPair q).1 := dualHeight_pos hq
  have h2 : 0 < (turnPair (turnPair q)).1 := dualHeight_pos h1
  refine isSignedEnd_vertexEndSet_of_turned_sign 1 hq hC₁ hε₁
    (isSignedEnd_vertexEndSet_of_turned_sign 0 h1 hC₂ hε₂
      ((lt_or_ge (1 / 5) q.1).elim (fun h => ?_) fun h => ?_))
  · exact isSignedEnd_vertexEndSet_zero_of_frame h2 (hnode.trans
      ((turnPair_rectangleVertex 1 hq).symm.trans (turnPair_rectangleVertex 0 h1).symm)) (hlow h)
  · exact isSignedEnd_vertexEndSet_of_turned_sign 3 h2 hC₃ hε₃ (hhigh h)

/-- **The last vertex.** -/
theorem isSignedEnd_vertexEndSet_last (hnode : u (vertexPoint 2) = q.2 (rectangleVertex q.1 3))
    (hC₁ : CarriesCoordinates (turnHomeomorph k) C C₁ ε₁) (hε₁ : ε₁ = 1 ∨ ε₁ = -1)
    (hC₂ : CarriesCoordinates (turnHomeomorph (turnClass k)) C₁ C₂ ε₂) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    (hC₃ : CarriesCoordinates (turnHomeomorph (turnClass (turnClass k))) C₂ C₃ ε₃)
    (hε₃ : ε₃ = 1 ∨ ε₃ = -1)
    (hlow : 1 / 5 < q.1 → IsSignedEnd C (frameEndSet (fun a : ↥(rectangleModuli J k) => a.1.2)
      (fun a => a.1.1) false q.1 q.2 u) σ)
    (hhigh : q.1 ≤ 1 / 5 → IsSignedEnd C₃ (frameEndSet
      (fun b : ↥(rectangleModuli (turnedFamily (turnedFamily (turnedFamily J)))
        (turnClass (turnClass (turnClass k)))) => b.1.2) (fun b => b.1.1) true
      (turnPair (turnPair (turnPair q))).1 (turnPair (turnPair (turnPair q))).2
      (Duality.halfTurn u)) (ε₃ * (ε₂ * (ε₁ * σ)))) :
    IsSignedEnd C (vertexEndSet (fun a : ↥(rectangleModuli J k) => a.1.2) (fun a => a.1.1) 3
      q.1 q.2 u) σ := by
  refine (lt_or_ge (1 / 5) q.1).elim (fun h => hlow h) fun h => ?_
  have h1 : 0 < (turnPair q).1 := dualHeight_pos hq
  have h2 : 0 < (turnPair (turnPair q)).1 := dualHeight_pos h1
  have h3 : 0 < (turnPair (turnPair (turnPair q))).1 := dualHeight_pos h2
  have e := isSignedEnd_vertexEndSet_zero_of_frame h3 ?_ (hhigh h)
  · rw [Duality.halfTurn_halfTurn] at e
    exact isSignedEnd_vertexEndSet_of_turned_sign 2 hq hC₁ hε₁
      (isSignedEnd_vertexEndSet_of_turned_sign 1 h1 hC₂ hε₂
        (isSignedEnd_vertexEndSet_of_turned_sign 0 h2 hC₃ hε₃ e))
  · refine ((congrArg u (Subtype.ext ?_)).trans hnode).trans ((turnPair_rectangleVertex 2 hq).symm
      |>.trans ((turnPair_rectangleVertex 1 h1).symm.trans (turnPair_rectangleVertex 0 h2).symm))
    simp [vertexPoint, Duality.negDisk]

end FloerTheory.SignedRectangles

end
