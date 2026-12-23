/-
Lemmas only: the edges of a triangle whose last middle coordinate keeps off half a turn.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Attain.Proofs.TurnLifts
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Members.Frame

/-!
# The edges of a spiral triangle

The third edge of a representative none of whose coordinates passes the point of the last middle
circle at half a turn turns, under a map to the circle that turns along no other middle circle, by
the change of the lifts from the top to the third vertex.

## Main results

* `FloerTheory.NegativeDefinite.topFirst_eq_mk_middle`: the top at the angle `0` of every circle.
* `FloerTheory.NegativeDefinite.exists_spiralEdges`: the three edges.
-/

open Set Function Metric HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Surgery FarFloer.Signs
open scoped Real

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} (F : TriangleFrame S t) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)

omit [RiemannSurface S] [Nonempty S] in
/-- The top is at the angle `0` of every middle circle. -/
theorem topFirst_eq_mk_middle :
    SymmetricProductSpace.mk (fun k => F.middleSystem hε hε' k (Circle.exp 0)) = F.topFirst ε := by
  refine congrArg SymmetricProductSpace.mk (funext fun k => ?_)
  induction k using Fin.lastCases with
  | last =>
    rw [middleSystem_last_exp, Fin.snoc_last, zero_div]
    exact congrArg F.torus (Prod.ext rfl (middleHeight_zero hε hε'))
  | cast i => rw [middleSystem_castSucc_exp, Fin.snoc_castSucc, Real.sin_zero, mul_zero]

/-- **The edges.**  A triangle none of whose coordinates passes the last middle circle at half a
turn on the boundary has edges with additive turns, the third one the change of the lifts. -/
theorem exists_spiralEdges (hc : IsCurveFamily (F.middleSystem hε hε'))
    {Ta Tb : Set (SymmetricProductSpace S (t + 1))} {x v : SymmetricProductSpace S (t + 1)}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S (t + 1))}
    (hu : IsWhitneyTriangle Ta Tb (torus (range ∘ F.middleSystem hε hε')) x (F.topFirst ε) v u)
    {Ψ : Fin (t + 1) → ℂ → S}
    (hΨ : ∀ z : closedBall (0 : ℂ) 1, u z = SymmetricProductSpace.mk fun k => Ψ k z)
    (hoff : ∀ z : ℂ, ‖z‖ = 1 → ∀ k,
      Ψ k z ≠ F.middleSystem hε hε' (Fin.last t) (Circle.exp π)) :
    ∃ (A : Path x v) (B : Path x (F.topFirst ε)) (C : Path (F.topFirst ε) v),
      (∀ r, A r ∈ Ta) ∧ (∀ r, B r ∈ Tb) ∧
      (∀ r, C r ∈ torus (range ∘ F.middleSystem hε hε')) ∧
      (∀ w : C(S, Circle), Circle.displacement (ClassExistence.productMap w) A =
        Circle.displacement (ClassExistence.productMap w) B +
          Circle.displacement (ClassExistence.productMap w) C) ∧
      ∀ (f : C(S, Circle)) (H : Fin (t + 1) → C(ℝ, ℝ)),
        (∀ k w, Circle.exp (H k w) = f (F.middleSystem hε hε' k (Circle.exp w))) →
        (∀ k, k ≠ Fin.last t →
          Circle.degree (f.comp ⟨F.middleSystem hε hε' k, hc.continuous k⟩) = 0) →
        ∀ r : Fin (t + 1) → ℝ,
          SymmetricProductSpace.mk (fun k => F.middleSystem hε hε' k (Circle.exp (r k))) = v →
          |r (Fin.last t)| < π →
          Circle.displacement (ClassExistence.productMap f) C =
            (∑ k, (H k (r k) - H k 0)) / (2 * π) := by
  set q := F.middleSystem hε hε' (Fin.last t) (Circle.exp π)
  have hu' : IsWhitneyTriangle Ta Tb
      {p | p ∈ torus (range ∘ F.middleSystem hε hε') ∧ q ∉ SymmetricProductSpace.points p}
      x (F.topFirst ε) v u :=
    ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1, fun z h1 h2 h3 =>
      ⟨hu.2.2.2.2.2 z h1 h2 h3, fun hq => by
        obtain ⟨k, hk⟩ := SymmetricProductSpace.mem_points_mk.1 (hΨ z ▸ hq)
        exact hoff z h1 k hk⟩⟩
  obtain ⟨A, B, C, hA, hB, hC, h⟩ := exists_paths_of_triangle hu'
  refine ⟨A, B, C, hA, hB, fun r => (hC r).1,
    fun w => by rw [Circle.displacement_homotopic _ h, Circle.displacement_trans],
    fun f H hH h0 r hr hrlast => ?_⟩
  refine displacement_eq_of_avoided hc f hH (Fin.last t) h0 C (fun s => (hC s).1)
    (topFirst_eq_mk_middle F hε hε') hr (fun s => (hC s).2)
    (FarFloer.Cosmetic.crossCount_eq_zero fun n hn => ?_)
  obtain ⟨h1, h2⟩ := mem_Icc.1 hn
  obtain ⟨r1, r2⟩ := abs_lt.1 hrlast
  have h3 := min_le_left (0 : ℝ) (r (Fin.last t))
  have h4 : -π < min 0 (r (Fin.last t)) := lt_min (by linarith [Real.pi_pos]) r1
  have h5 : max 0 (r (Fin.last t)) < π := max_lt Real.pi_pos r2
  have e1 : (-1 : ℝ) < n := by nlinarith [Real.pi_pos]
  have e2 : (n : ℝ) < 0 := by nlinarith [Real.pi_pos]
  have e1' : (-1 : ℤ) < n := by exact_mod_cast e1
  have e2' : n < 0 := by exact_mod_cast e2
  omega

end FloerTheory.NegativeDefinite

end
