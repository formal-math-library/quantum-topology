/-
Edge weights of a one-cusped triangulation with equal rows.
-/
import Canon.Lemmas.SpineCalculus.Flattening.Exists
import Canon.Lemmas.SpineCalculus.Flattening.ManyCusps

/-!
# Edge weights with equal rows

Let the rows of the edges, with weights `k` in an abelian group, and the row of a cusp loop, with a
weight `a` of order at most two, add up to one value at the three types of each tetrahedron of a
one-cusped triangulation.  Then the weights of the edges are equal up to elements of order two, and
the sum of these around a face is `a` times the number of crossings of the loop with the face.

## Main results

* `FurtherTheory.CriticalSolutions.exists_sideSum_eq`: the sums around the faces.
-/

noncomputable section

open Finset Equiv SpineCalculus TuraevViro
open TuraevViro.GluedTetrahedra hiding sideCrossings

namespace FurtherTheory.CriticalSolutions

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {A : Type*} [AddCommGroup A]

/-- A step cuts off a corner of a side, or enters or leaves through it. -/
theorem two_dvd_corner_sub : ∀ π σ : Perm (Fin 4), (2 : ℤ) ∣
    ((if π 0 = σ 0 ∧ π 1 = σ 1 then -(Perm.sign π : ℤ) else 0) +
        (if π 0 = σ 1 ∧ π 1 = σ 0 then -(Perm.sign π : ℤ) else 0) +
      ((if π 0 = σ 0 ∧ π 1 = σ 2 then -(Perm.sign π : ℤ) else 0) +
        if π 0 = σ 2 ∧ π 1 = σ 0 then -(Perm.sign π : ℤ) else 0) +
      ((if π 0 = σ 1 ∧ π 1 = σ 2 then -(Perm.sign π : ℤ) else 0) +
        if π 0 = σ 2 ∧ π 1 = σ 1 then -(Perm.sign π : ℤ) else 0)) -
      ((if π 2 = σ 3 then 1 else 0) + if π 3 = σ 3 then 1 else 0) := by
  decide +kernel

open Classical in
/-- The corner weights of a loop at the corners of a side count its crossings with the side, modulo
two. -/
theorem two_dvd_sum_loopWeight_sub (L : T.CuspLoop) (t : T.Tet) (b : Fin 4) :
    2 ∣ sideSum (fun t x y => loopWeight L t x y + loopWeight L t y x) t b -
      sideCrossings L t b := by
  obtain ⟨σ, rfl⟩ : ∃ σ : Perm (Fin 4), σ 3 = b := ⟨swap 3 b, swap_apply_left _ _⟩
  rw [sideSum_eq (fun t x y => add_comm _ _) t (a := σ 0) (b := σ 1) (c := σ 2)
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))]
  simp only [loopWeight, sideCrossings, ← sum_add_distrib, ← sum_sub_distrib]
  refine dvd_sum fun i _ => ?_
  by_cases ht : (L.step i).1 = t
  · simpa [ht] using two_dvd_corner_sub (L.step i).2 σ
  · simp [ht]

/-- **The sums of the edge weights around the faces.** -/
theorem exists_sideSum_eq (hT : T.IsOneCusped) (L : T.CuspLoop) (k : T.Edge → A) {a : A}
    (ha : (2 : ℕ) • a = 0)
    (hrow : ∀ t j, ∑ e, (T.edgeCount e t j : ℤ) • k e + L.cornerCount t j • a =
      ∑ e, (T.edgeCount e t 1 : ℤ) • k e + L.cornerCount t 1 • a) :
    ∃ d : A, (∀ e, (2 : ℕ) • (k e - d) = 0) ∧
      ∀ t b, sideSum (fun t x y => k (T.joinEdge t x y) - d) t b = sideCrossings L t b • a := by
  set w : T.Tet → Fin 4 → Fin 4 → A := fun t x y => loopWeight L t x y • a with hwdef
  have hw2 : ∀ t x y, (2 : ℕ) • w t x y = 0 := fun t x y => by
    rw [hwdef]
    dsimp only
    rw [smul_comm, ha, smul_zero]
  have hk : ∀ t j, oppositeSum (cornerEdgeWeight k w) t j =
      oppositeSum (cornerEdgeWeight k w) t 1 := by
    have h : ∀ t j, oppositeSum (cornerEdgeWeight k w) t j =
        ∑ e, (T.edgeCount e t j : ℤ) • k e + L.cornerCount t j • a := fun t j => by
      rw [sum_edgeCount_smul_eq_oppositeSum, ← turningRow_loopWeight, turningRow_eq_oppositeSum]
      simp only [oppositeSum, cornerEdgeWeight, hwdef, add_smul]
      abel
    exact fun t j => by rw [h, h, hrow]
  have hglue := fun (f : T.Face) (π : Perm (Fin 4)) (hπ : Perm.sign π = 1)
      (hb : π 1 = (T.side (f, false)).2) => by
    have := cornerWeight_flux_glue hT.1 (NeumannZagier.sideFlux_loopWeight_mem L) f π hπ hb
    exact congrArg (· • a) this
  simp only [sub_smul, neg_smul] at hglue
  -- the defect is one constant
  let D : T.Tet × Fin 4 → A := fun x => vertexDefect (cornerEdgeWeight k w) x.1 x.2
  have hstep : ∀ x y, T.VertexStep x y → D x = D y := by
    rintro ⟨t, x⟩ _ ⟨f, rfl, hx, rfl⟩
    obtain ⟨c, hac, hco⟩ := (by decide : ∀ a o : Fin 4, a ≠ o → ∃ c, a ≠ c ∧ c ≠ o) x _ hx
    have := two_nsmul_sub_vertexDefect_glue w hglue k hk f hac hx hco
    rw [hw2, hw2, zero_sub, zero_sub, neg_inj] at this
    exact this.symm
  obtain ⟨x, hx⟩ := hT.2.1
  have hD : ∀ t u, vertexDefect (cornerEdgeWeight k w) t u = D x := fun t u =>
    (congrArg (Quot.lift D hstep) (Quot.eqvGen_sound (hx (t, u)))).symm
  have hs := cornerEdgeWeight_comm k w
  refine ⟨D x, fun e => ?_, fun t b => ?_⟩
  · obtain ⟨t, u, v, huv, rfl⟩ := T.exists_joinEdge e
    have h := vertexDefect_add hs (hk t) huv
    rw [cornerEdgeWeight, nsmul_add, nsmul_add, hw2, hw2, add_zero, add_zero, hD, hD,
      ← two_nsmul] at h
    rw [nsmul_sub, h, sub_self]
  · obtain ⟨u, v, y, huv, huy, hub, hvy, hvb, hyb⟩ := (by decide : ∀ b : Fin 4, ∃ u v y : Fin 4,
      u ≠ v ∧ u ≠ y ∧ u ≠ b ∧ v ≠ y ∧ v ≠ b ∧ y ≠ b) b
    have h1 := vertexDefect_eq hs (hk t) huv huy hvy
    have h2 := vertexDefect_add hs (hk t) hvy
    rw [hD] at h1
    rw [hD, hD] at h2
    have h3 := zsmul_congr_of_two_dvd ha (two_dvd_sum_loopWeight_sub L t b)
    rw [← h3, sideSum_eq (fun t x y => by rw [joinEdge, TetEdge.join_comm, ← joinEdge]) t huv huy
      hub hvy hvb hyb, sideSum_eq (fun t x y => add_comm _ _) t huv huy hub hvy hvb hyb]
    simp only [cornerEdgeWeight, hwdef] at h1 h2
    have h4 : ∀ n : ℤ, n • a + n • a = 0 := fun n => by
      rw [← two_nsmul, smul_comm, ha, smul_zero]
    simp only [add_smul]
    linear_combination (norm := abel) -h1 + h2 - h4 (loopWeight L t u v) - h4 (loopWeight L t v u) -
      h4 (loopWeight L t u y) - h4 (loopWeight L t y u) - h4 (loopWeight L t v y) -
      h4 (loopWeight L t y v)

end FurtherTheory.CriticalSolutions

end
