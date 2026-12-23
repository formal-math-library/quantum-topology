import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.CoverTwist
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# The winding cochain, and square roots

A map `v` of a space to the circle has an integral cocycle: the angle of `v` along an edge, closed
up by the arguments at the ends. Where `v` has a square root the cocycle is even, up to the
coboundary of the label that tells which of the two square roots it is.

## Main definitions

* `HandleCalculus.Gompf.winding`: the cocycle.
* `HandleCalculus.Gompf.rootSheet`: the label of a point among the square roots of its square.

## Main results

* `HandleCalculus.Gompf.two_pi_mul_winding`: the cocycle is computed with any angle.
* `HandleCalculus.Gompf.isSheetLabel_rootSheet`: the cocycle of a square is even up to the label.
-/

open Canon Canon.EdgeTwist Real

noncomputable section

namespace HandleCalculus.Gompf

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- A singular simplex of the circle has an angle. -/
theorem exists_angle (σ : SingularSimplex Circle n) :
    ∃ g : C(ClosedSimplex n, ℝ), ∀ s, Circle.exp (g s) = σ s := by
  have : ContractibleSpace (ClosedSimplex n) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  have : LocallyPathConnectedSpace (ClosedSimplex n) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).locallyPathConnectedSpace
  obtain ⟨g, ⟨-, hg⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts σ
    (simplexVertex 0) _ (Circle.exp_arg _)
  exact ⟨g, congrFun hg⟩

/-- Two angles differ by a constant. -/
theorem angle_sub_eq {g g' : C(ClosedSimplex n, ℝ)}
    (h : ∀ s, Circle.exp (g s) = Circle.exp (g' s)) (s s' : ClosedSimplex n) :
    g' s - g s = g' s' - g s' := by
  have : PreconnectedSpace (ClosedSimplex n) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (n + 1))).isPreconnected
  have h1 : (fun a => g' a) = fun a => g a + (g' s' - g s') :=
    Circle.isCoveringMap_exp.eq_of_comp_eq g'.continuous (g.continuous.add continuous_const)
      (funext fun a => by
        change Circle.exp (g' a) = Circle.exp (g a + (g' s' - g s'))
        rw [Circle.exp_add, Circle.exp_sub, h, h, div_self', mul_one]) s' (by ring)
  have h2 := congrFun h1 s
  linarith

/-- The angle along an edge of the circle, closed up by the arguments of the ends, is a number of
turns. -/
theorem exists_turns (e : SingularSimplex Circle 1) : ∃ m : ℤ, ∀ g : C(ClosedSimplex 1, ℝ),
    (∀ s, Circle.exp (g s) = e s) → 2 * π * m =
      (g (simplexVertex 1) - Complex.arg (e (simplexVertex 1))) -
        (g (simplexVertex 0) - Complex.arg (e (simplexVertex 0))) := by
  obtain ⟨g, hg⟩ := exists_angle e
  have h : ∀ s, ∃ m : ℤ, g s = Complex.arg (e s) + m * (2 * π) := fun s =>
    Circle.exp_eq_exp.1 ((hg s).trans (Circle.exp_arg _).symm)
  obtain ⟨a, ha⟩ := h (simplexVertex 1)
  obtain ⟨b, hb⟩ := h (simplexVertex 0)
  refine ⟨a - b, fun g' hg' => ?_⟩
  have h1 := angle_sub_eq (fun s => (hg s).trans (hg' s).symm) (simplexVertex 1) (simplexVertex 0)
  push_cast
  linarith

/-- The winding cochain of a map to the circle. -/
def winding (v : C(X, Circle)) (e : SingularSimplex X 1) : ℤ := (exists_turns (v.comp e)).choose

/-- The winding cochain is computed with any angle. -/
theorem two_pi_mul_winding {v : C(X, Circle)} {e : SingularSimplex X 1} {g : C(ClosedSimplex 1, ℝ)}
    (hg : ∀ s, Circle.exp (g s) = v (e s)) : 2 * π * winding v e =
      (g (simplexVertex 1) - Complex.arg (v (e (simplexVertex 1)))) -
        (g (simplexVertex 0) - Complex.arg (v (e (simplexVertex 0)))) :=
  (exists_turns (v.comp e)).choose_spec g hg

/-- The winding cochain is a cocycle. -/
theorem winding_face (v : C(X, Circle)) (σ : SingularSimplex X 2) :
    winding v (σ.face 1) = winding v (σ.face 2) + winding v (σ.face 0) := by
  obtain ⟨g, hg⟩ := exists_angle (v.comp σ)
  have key := fun i : Fin 3 => two_pi_mul_winding (v := v) (e := σ.face i)
    (g := g.comp ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩) fun s => hg _
  have hv : ∀ (i : Fin 3) (m : Fin 2),
      stdSimplex.map i.succAbove (simplexVertex m) = simplexVertex (i.succAbove m) := fun i m =>
    stdSimplex.map_vertex _ _
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, hv, face_simplexVertex] at key
  have h : 2 * π * (winding v (σ.face 1) : ℝ) =
      2 * π * (winding v (σ.face 2) + winding v (σ.face 0) : ℤ) := by
    push_cast
    rw [mul_add, key, key, key, show (0 : Fin 3).succAbove 0 = 1 by decide,
      show (0 : Fin 3).succAbove 1 = 2 by decide, show (1 : Fin 3).succAbove 0 = 0 by decide,
      show (1 : Fin 3).succAbove 1 = 2 by decide, show (2 : Fin 3).succAbove 0 = 0 by decide,
      show (2 : Fin 3).succAbove 1 = 1 by decide]
    ring
  exact_mod_cast mul_left_cancel₀ two_pi_pos.ne' h

/-- On a closed edge the winding cochain is the number of turns. -/
theorem winding_eq {v : C(X, Circle)} {e : SingularSimplex X 1}
    (he : e (simplexVertex 1) = e (simplexVertex 0)) {g : C(ClosedSimplex 1, ℝ)}
    (hg : ∀ s, Circle.exp (g s) = v (e s)) {m : ℤ}
    (hm : g (simplexVertex 1) = g (simplexVertex 0) + 2 * π * m) : winding v e = m := by
  have h := two_pi_mul_winding hg
  rw [he, hm] at h
  have h1 : 2 * π * (winding v e : ℝ) = 2 * π * m := by linarith
  exact_mod_cast mul_left_cancel₀ two_pi_pos.ne' h1

/-- On the closed edges of a simply connected space the winding cochain is zero. -/
theorem winding_eq_zero [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] (v : C(X, Circle))
    {e : SingularSimplex X 1} (he : e (simplexVertex 1) = e (simplexVertex 0)) :
    winding v e = 0 := by
  obtain ⟨g, ⟨-, hg⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts v
    (e (simplexVertex 0)) _ (Circle.exp_arg _)
  refine winding_eq he (g := g.comp e) (fun s => congrFun hg (e s)) ?_
  rw [ContinuousMap.comp_apply, he, Int.cast_zero, mul_zero, add_zero]
  rfl

/-! ### Square roots -/

/-- The square root whose argument is half of the given one. -/
def halfRoot (z : Circle) : Circle := Circle.exp (Complex.arg z / 2)

open Classical in
/-- The label of a point of the circle among the two square roots of its square. -/
def rootSheet (z : Circle) : ℤ := if z = halfRoot (z ^ 2) then 0 else 1

/-- The square of the chosen root. -/
theorem halfRoot_sq (z : Circle) : halfRoot z ^ 2 = z := by
  rw [halfRoot, sq, ← Circle.exp_add, add_halves, Circle.exp_arg]

/-- A point is one of the two square roots of its square. -/
theorem eq_or_eq_neg_halfRoot (z : Circle) : z = halfRoot (z ^ 2) ∨ z = -halfRoot (z ^ 2) := by
  have h := congrArg (fun a : Circle => (a : ℂ)) (halfRoot_sq (z ^ 2))
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h.symm with h | h
  · exact .inl (Circle.ext h)
  · exact .inr (Circle.ext h)

/-- The other square root has the other label. -/
theorem rootSheet_neg (z : Circle) : rootSheet (-z) = 1 - rootSheet z := by
  rw [rootSheet, rootSheet, neg_sq]
  rcases eq_or_eq_neg_halfRoot z with h | h
  · rw [if_neg fun h1 => Circle.neg_ne_self z (h1.trans h.symm), if_pos h, sub_zero]
  · rw [if_pos (neg_eq_iff_eq_neg.2 h), if_neg fun h1 => Circle.neg_ne_self _ (h.symm.trans h1),
      sub_self]

/-- The label of a point with a given angle. -/
theorem even_sub_rootSheet {z : Circle} {x : ℝ} (hx : Circle.exp x = z) {m : ℤ}
    (hm : 2 * x = Complex.arg ((z ^ 2 : Circle) : ℂ) + 2 * π * m) : Even (m - rootSheet z) := by
  have h1 : z = halfRoot (z ^ 2) * Circle.exp (π * m) := by
    refine hx.symm.trans ?_
    rw [halfRoot, ← Circle.exp_add]
    congr 1
    linarith
  obtain ⟨k, rfl | rfl⟩ := m.even_or_odd'
  · have h2 : Circle.exp (π * (2 * k : ℤ)) = 1 := by
      rw [← Circle.exp_two_pi_mul_int k]
      congr 1
      push_cast
      ring
    rw [h2, mul_one] at h1
    rw [rootSheet, if_pos h1, sub_zero]
    exact even_two_mul k
  · have h2 : Circle.exp (π * (2 * k + 1 : ℤ)) = -1 := by
      have h3 : π * (2 * k + 1 : ℤ) = 2 * π * k + π := by
        push_cast
        ring
      rw [h3, Circle.exp_add, Circle.exp_two_pi_mul_int, one_mul]
      exact Circle.ext (by simp)
    rw [h2, mul_neg_one] at h1
    rw [rootSheet, if_neg fun h => Circle.neg_ne_self _ (h1.symm.trans h), add_sub_cancel_right]
    exact even_two_mul k

/-- **The winding cochain where there is a square root** is even up to the label of the root. -/
theorem isSheetLabel_rootSheet {v w : C(X, Circle)} (hw : ∀ x, w x ^ 2 = v x) :
    IsSheetLabel (winding v) fun x => rootSheet (w x) := by
  intro e
  obtain ⟨g, hg⟩ := exists_angle (w.comp e)
  have h0 : ∀ s, Circle.exp (2 * g s) = v (e s) := fun s => by
    rw [two_mul, Circle.exp_add, hg, ← sq]
    exact hw _
  have h : ∀ s, ∃ m : ℤ, 2 * g s = Complex.arg (v (e s)) + 2 * π * m := fun s => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((h0 s).trans (Circle.exp_arg _).symm)
    exact ⟨m, by rw [hm]; ring⟩
  obtain ⟨a, ha⟩ := h (simplexVertex 1)
  obtain ⟨b, hb⟩ := h (simplexVertex 0)
  have h1 := two_pi_mul_winding (v := v) (e := e) (g := ⟨fun s => 2 * g s, by fun_prop⟩) h0
  have h2 : winding v e = a - b := by
    have h3 : 2 * π * (winding v e : ℝ) = 2 * π * (a - b : ℤ) := by
      rw [h1, ContinuousMap.coe_mk, ha, hb]
      push_cast
      ring
    exact_mod_cast mul_left_cancel₀ two_pi_pos.ne' h3
  have h3 := even_sub_rootSheet (hg (simplexVertex 1)) (m := a) (by
    rw [ha, ← hw]; rfl)
  have h4 := even_sub_rootSheet (hg (simplexVertex 0)) (m := b) (by
    rw [hb, ← hw]; rfl)
  rw [h2, labelStep, sub_sub_sub_comm]
  exact h3.sub h4

end HandleCalculus.Gompf
