/-
The weight of a cusp loop on which a cocycle is odd.
-/
import Canon.Lemmas.FurtherTheory.KnotResurgence.CriticalSolutions.EdgeWeights
import Canon.Lemmas.FurtherTheory.KnotResurgence.CriticalSolutions.PathValues

/-!
# The weight of a loop that does not bound

Let the rows of the edges, with weights, and the row of a cusp loop, with a weight of order at most
two, agree at the three types of each tetrahedron.  If some integral path cocycle is odd on a simple
curve of the loop, its weight vanishes: the cocycle numbers the faces so that around every edge they
add up to zero, and the sum of the weights around the faces, each times its number, is the weight of
the loop times the value of the cocycle.

## Main results

* `FurtherTheory.CriticalSolutions.eq_zero_of_odd`: the weight vanishes.
-/

noncomputable section

open Finset Equiv SpineCalculus TuraevViro
open TuraevViro.GluedTetrahedra hiding sideCrossings
open TuraevViro.GluedTetrahedra.PotentialHolonomy

namespace FurtherTheory.CriticalSolutions

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {A : Type*} [AddCommGroup A]
  {L : T.CuspLoop}

open Classical in
/-- A loop crosses a face as often as its steps leave through the face. -/
theorem sideCrossings_eq (L : T.CuspLoop) (f : T.Face) :
    sideCrossings L (T.side (f, false)).1 (T.side (f, false)).2 =
      ∑ i, if crossedFace L i = f then 1 else 0 := by
  have hin := Equiv.sum_comp (Equiv.addRight (1 : Fin (L.n + 1))) fun i =>
    if (L.step i).1 = (T.side (f, false)).1 ∧ (L.step i).2 2 = (T.side (f, false)).2
      then (1 : ℤ) else 0
  rw [SpineCalculus.sideCrossings, sum_add_distrib, ← hin, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h2 := L.tet_step_succ i
  obtain ⟨g, β, hg⟩ := T.exists_side_eq ((L.step i).1, (L.step i).2 3)
  have hc : crossedFace L i = g := by rw [crossedFace, ← hg, Equiv.symm_apply_apply]
  have key : ∀ (x : T.Tet × Fin 4) (b : Bool), x = T.side (g, b) →
      ((x.1 = (T.side (f, false)).1 ∧ x.2 = (T.side (f, false)).2) ↔ g = f ∧ b = false) := by
    rintro _ b rfl
    rw [← Prod.ext_iff, T.side.injective.eq_iff, Prod.mk.injEq]
  have h1 : ((L.step (i + 1)).1, (L.step (i + 1)).2 2) = T.side (g, !β) := by
    have e1 : (T.side (g, β)).1 = (L.step i).1 := by rw [hg]
    have e2 : (T.side (g, β)).2 = (L.step i).2 3 := by rw [hg]
    rw [h2, ← e1, ← e2]
    cases β
    · exact T.neighbourSide_side_false g
    · exact T.neighbourSide_side_true g
  refine (congrArg₂ (· + ·) (if_congr (key _ _ h1) rfl rfl)
    (if_congr (key _ _ hg.symm) rfl rfl)).trans ?_
  rw [hc]
  cases β <;> simp

/-- **A loop on which a cocycle is odd has weight zero.** -/
theorem eq_zero_of_odd (hT : T.IsOneCusped) (k : T.Edge → A) {a : A} (ha : (2 : ℕ) • a = 0)
    (hrow : ∀ t j, ∑ e, (T.edgeCount e t j : ℤ) • k e + L.cornerCount t j • a =
      ∑ e, (T.edgeCount e t 1 : ℤ) • k e + L.cornerCount t 1 • a) (ψ : PathCocycle M ℤ)
    (C : L.SimpleCurve) (hC : ¬ 2 ∣ ψ.toFun C.path) : a = 0 := by
  classical
  obtain ⟨d, hd, hside⟩ := exists_sideSum_eq hT L k ha hrow
  obtain ⟨c, hc⟩ := exists_faceValue (T := T) ψ
  let h (e : T.Edge) : A := k e - d
  let F (t : T.Tet) (x y : Fin 4) : ℤ := if h : x ≠ y then pointValue ψ (edgePoint t h) else 0
  let E (t : T.Tet) (x y : Fin 4) : A := F t x y • h (T.joinEdge t x y)
  have h2 : ∀ (n : ℤ) e, n • h e + n • h e = 0 := fun n e => by
    rw [← two_nsmul, smul_comm, hd, smul_zero]
  have hs : ∀ t x y, E t x y = E t y x := fun t x y => by
    have hF : F t x y = F t y x := by
      rcases eq_or_ne x y with rfl | hxy
      · rfl
      · simp only [F, dif_pos hxy, dif_pos hxy.symm, edgePoint, or_comm]
    simp only [E, hF, joinEdge, TetEdge.join_comm x y]
  have hj : ∀ t x y, h (T.joinEdge t x y) = h (T.joinEdge t y x) := fun t x y => by
    simp only [joinEdge, TetEdge.join_comm x y]
  -- every edge of a tetrahedron lies on two of its sides
  have hsum : ∑ t, ∑ b, sideSum E t b = 0 := sum_eq_zero fun t _ => by
    simp only [Fin.sum_univ_four, sideSum, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, E]
    linear_combination (norm := abel) h2 (F t 0 1) (T.joinEdge t 0 1) +
      h2 (F t 0 2) (T.joinEdge t 0 2) + h2 (F t 0 3) (T.joinEdge t 0 3) +
      h2 (F t 1 2) (T.joinEdge t 1 2) + h2 (F t 1 3) (T.joinEdge t 1 3) +
      h2 (F t 2 3) (T.joinEdge t 2 3)
  -- across a face the values at its edges change by its number
  have hface : ∀ f, sideSum E (T.side (f, true)).1 (T.side (f, true)).2 +
      sideSum E (T.side (f, false)).1 (T.side (f, false)).2 =
        (c f * sideCrossings L (T.side (f, false)).1 (T.side (f, false)).2) • a := fun f => by
    obtain ⟨σ, hσ⟩ : ∃ σ : Perm (Fin 4), σ 3 = (T.side (f, false)).2 :=
      ⟨swap 3 _, swap_apply_left _ _⟩
    have hn : ∀ {i j}, i ≠ j → σ i ≠ σ j := fun h => σ.injective.ne h
    have hn' : ∀ {i j}, i ≠ j → T.perm f (σ i) ≠ T.perm f (σ j) := fun h =>
      (T.perm f).injective.ne (hn h)
    have hE : ∀ i j, i ≠ j → i ≠ 3 → j ≠ 3 →
        E (T.side (f, true)).1 (T.perm f (σ i)) (T.perm f (σ j)) +
          E (T.side (f, false)).1 (σ i) (σ j) =
            c f • h (T.joinEdge (T.side (f, false)).1 (σ i) (σ j)) := fun i j hij hi hj => by
        have := hc f _ _ (step_edgePoint f (hn hij) (hσ ▸ hn hi) (hσ ▸ hn hj))
        simp only [E, F, dif_pos (hn hij), dif_pos (hn' hij),
          T.joinEdge_glue f (hn hij) (hσ ▸ hn hi) (hσ ▸ hn hj), ← this, sub_smul]
        linear_combination (norm := abel) h2 _ _
    rw [mul_smul, ← hside, ← T.perm_apex f, ← hσ,
      sideSum_eq hs _ (hn' (i := 0) (j := 1) (by decide)) (hn' (i := 0) (j := 2) (by decide))
        (hn' (by decide)) (hn' (by decide)) (hn' (by decide)) (hn' (by decide)),
      sideSum_eq hs _ (hn (i := 0) (j := 1) (by decide)) (hn (i := 0) (j := 2) (by decide))
        (hn (by decide)) (hn (by decide)) (hn (by decide)) (hn (by decide)),
      sideSum_eq hj _ (hn (i := 0) (j := 1) (by decide)) (hn (i := 0) (j := 2) (by decide))
        (hn (by decide)) (hn (by decide)) (hn (by decide)) (hn (by decide)),
      smul_add, smul_add, ← hE 0 1 (by decide) (by decide) (by decide),
      ← hE 0 2 (by decide) (by decide) (by decide), ← hE 1 2 (by decide) (by decide) (by decide)]
    abel
  rw [← Fintype.sum_prod_type fun x : T.Tet × Fin 4 => sideSum E x.1 x.2, ← Equiv.sum_comp T.side,
    Fintype.sum_prod_type, sum_congr rfl fun f _ => (Fintype.sum_bool _).trans (hface f),
    ← sum_smul] at hsum
  simp only [sideCrossings_eq, mul_sum, mul_ite, mul_one, mul_zero] at hsum
  rw [sum_comm] at hsum
  simp only [sum_ite_eq, mem_univ, if_true] at hsum
  have h1 := two_dvd_apply_simpleCurve_sub ψ hc C
  rw [← one_zsmul a, ← hsum]
  exact zsmul_congr_of_two_dvd ha (by omega)

end FurtherTheory.CriticalSolutions

end
