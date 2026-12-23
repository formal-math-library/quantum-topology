/-
Two crossings of a drawn diagram with two common regions split its arcs in two classes.
-/
import Canon.Lemmas.Diagram.Raw.Drawing.Component

/-!
# Splitting a diagram at two crossings

Two crossings of a connected drawn diagram lie at two common regions, opposite to each other at both
crossings.  Then the arcs of the diagram fall in two classes, so that at every other crossing all
arcs are in one class, and at these two the arcs on the two sides of the line from the one region to
the other are in different classes.

## Main definition and result

* `FurtherNotions.TwistCurve.IsSplitting`
* `FurtherNotions.TwistCurve.exists_isSplitting`
-/

open Diagram Diagram.RawPD Diagram.RawPD.ComplexDrawing

noncomputable section

namespace FurtherNotions.TwistCurve

variable {P : RawPD} {o : P.Orientation} {k : ℕ}

/-- A class of arcs that contains, of the arcs at the crossing `c`, the two next to the corner `i`
counterclockwise, at `c'` the two next to the corner `j + 2`, and at every other crossing all arcs
or none. -/
structure IsSplitting (ε : P.Dart → Prop) (c c' : P.Crossing) (i j : ZMod 4) : Prop where
  edge : ∀ d, ε (P.edge d) ↔ ε d
  other : ∀ x, x ≠ c → x ≠ c' → ∀ s t, ε (x, s) ↔ ε (x, t)
  left : ∀ s, ε (c, s) ↔ s = i ∨ s = i + 1
  right : ∀ s, ε (c', s) ↔ s = j + 2 ∨ s = j + 2 + 1

/-- The arcs outside the class. -/
theorem IsSplitting.not {ε : P.Dart → Prop} {c c' : P.Crossing} {i j : ZMod 4}
    (h : IsSplitting ε c c' i j) : IsSplitting (fun d => ¬ ε d) c c' (i + 2) (j + 2) where
  edge d := not_congr (h.edge d)
  other x hx hx' s t := not_congr (h.other x hx hx' s t)
  left s := by
    rw [h.left]
    clear h
    revert s i
    decide
  right s := by
    rw [h.right]
    clear h
    revert s j
    decide

/-- **Splitting a diagram at two crossings with two common regions.** -/
theorem exists_isSplitting (A : P.ComplexDrawing o k) (hP : P.IsPieceMap fun _ => ())
    {c c' : P.Crossing} (hc : c ≠ c') {i j : ZMod 4}
    (h1 : (P.rotPerm * P.edgePerm).SameCycle (c, i) (c', j))
    (h2 : (P.rotPerm * P.edgePerm).SameCycle (c, i + 2) (c', j + 2)) :
    ∃ (l : ZMod 4) (ε : P.Dart → Prop), IsSplitting ε c c' i l ∧
      (P.rotPerm * P.edgePerm).SameCycle (c, i) (c', l) ∧
      (P.rotPerm * P.edgePerm).SameCycle (c, i + 2) (c', l + 2) := by
  classical
  -- the flow from one side of the line to the other
  have hflow : ∀ z, P.IsFlowOn (fun _ => ()) () z → ∀ x s,
      A.rightWinding (fun _ => ()) (x, s + 2) z =
        A.rightWinding (fun _ => ()) (x, s) z + (z (x, s) + z (x, s + 1)) := by
    intro z hz x s
    have h3 : ∀ d : P.Dart, A.rightWinding (fun _ => ()) (P.rot d) z =
        A.rightWinding (fun _ => ()) d z + z d := fun d => by
      obtain ⟨h4, h5⟩ := rightWinding_spec (A := A) hz hP (d := d) rfl
      rw [h5, ← h4, add_sub_cancel]
    have h4 : ((x, s + 2) : P.Dart) = P.rot (P.rot (x, s)) :=
      Prod.ext rfl (by change s + 2 = s + 1 + 1; ring)
    rw [h4, h3, h3, add_assoc]
    rfl
  have hflux : ∀ z, P.IsFlowOn (fun _ => ()) () z →
      z (c, i) + z (c, i + 1) = z (c', j) + z (c', j + 1) := fun z hz => by
    have h3 := hflow z hz c i
    have h4 := hflow z hz c' j
    rw [rightWinding_eq_of_sameCycle hP h2, rightWinding_eq_of_sameCycle hP h1] at h3
    linarith
  -- a potential that jumps at the two crossings only
  let α : P.Dart → ℤ := fun d => (if d = (c, i) then 1 else 0) + (if d = (c, i + 1) then 1 else 0) -
    ((if d = (c', j) then 1 else 0) + if d = (c', j + 1) then 1 else 0)
  have hα : ∀ z, P.IsFlowOn (fun _ => ()) () z → ∑ d, z d * α d = 0 := fun z hz => by
    have h3 := hflux z hz
    simp only [α, mul_sub, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    linarith
  obtain ⟨Φ, hΦ0, hΦ⟩ := hP.exists_potential c 0 (fun d => α d - α (P.edge d))
    (fun d => by rw [P.edge_edge, neg_sub]) fun z hz => by
      have h3 : ∑ d, (z d : ℂ) * α (P.edge d) = -∑ d, (z d : ℂ) * α d := by
        rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp P.edgePerm]
        refine Finset.sum_congr rfl fun d _ => ?_
        change (z (P.edge d) : ℂ) * α (P.edge (P.edge d)) = _
        rw [hz.1, P.edge_edge]
        push_cast
        ring
      have h4 : ∑ d, (z d : ℂ) * α d = 0 := by exact_mod_cast hα z hz
      simp only [mul_sub, Finset.sum_sub_distrib, h3, h4, neg_zero, sub_zero]
  have hint : ∀ x, ∃ n : ℤ, Φ x = n := by
    intro x
    have hx := hP.joined c x rfl
    induction hx with
    | refl => exact ⟨0, by simpa using hΦ0⟩
    | @tail a b _ hab ih =>
      obtain ⟨s, rfl⟩ := hab
      obtain ⟨n, hn⟩ := ih
      refine ⟨n + (α (a, s) - α (P.edge (a, s))), ?_⟩
      have h3 := hΦ (a, s) rfl
      simp only [hn] at h3
      push_cast
      linear_combination h3
  choose n hn using hint
  have hnc : n c = 0 := by exact_mod_cast (hn c).symm.trans hΦ0
  let ψ : P.Dart → ℤ := fun d => n d.1 + α d
  have hψ : ∀ d, ψ (P.edge d) = ψ d := fun d => by
    have h3 := hΦ d rfl
    rw [hn, hn] at h3
    have h4 : n (P.edge d).1 - n d.1 = α d - α (P.edge d) := by exact_mod_cast h3
    simp only [ψ]
    linarith
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  have hψc : ∀ s, ψ (c, s) = if s = i ∨ s = i + 1 then 1 else 0 := fun s => by
    by_cases h4 : s = i
    · simp [ψ, α, hnc, hc, h4, h10]
    · simp [ψ, α, hnc, hc, h4]
  have hψc' : ∀ s, ψ (c', s) = n c' - if s = j ∨ s = j + 1 then 1 else 0 := fun s => by
    by_cases h4 : s = j
    · simp [ψ, α, hc.symm, h4, h10, sub_eq_add_neg]
    · simp [ψ, α, hc.symm, h4, sub_eq_add_neg]
  have hψx : ∀ x, x ≠ c → x ≠ c' → ∀ s, ψ (x, s) = n x := fun x hx hx' s => by
    simp [ψ, α, hx, hx']
  -- the class of the arcs with an odd value
  have hleft : ∀ s, Odd (ψ (c, s)) ↔ s = i ∨ s = i + 1 := fun s => by
    rw [hψc]
    split_ifs with h3 <;> simp [h3]
  have hother : ∀ x, x ≠ c → x ≠ c' → ∀ s t, Odd (ψ (x, s)) ↔ Odd (ψ (x, t)) :=
    fun x hx hx' s t => by rw [hψx x hx hx', hψx x hx hx']
  by_cases hodd : Odd (n c')
  · refine ⟨j, fun d => Odd (ψ d), ⟨fun d => by rw [hψ], hother, hleft, fun s => ?_⟩, h1, h2⟩
    have h3 : ¬ (s = j ∨ s = j + 1) ↔ s = j + 2 ∨ s = j + 2 + 1 := by
      clear * -
      revert s j
      decide
    rw [← h3, hψc']
    split_ifs with h4
    · simpa [h4] using hodd.sub_odd odd_one
    · simpa [h4] using hodd
  -- otherwise no flow passes from one side to the other, and the four corners are on one face
  have hright : ∀ s, Odd (ψ (c', s)) ↔ s = j ∨ s = j + 1 := fun s => by
    rw [hψc']
    rw [Int.not_odd_iff_even] at hodd
    split_ifs with h3
    · simpa [h3] using hodd.sub_odd odd_one
    · simpa [h3] using hodd
  have h4 : ∀ s : ZMod 4, s + 2 + 2 = s := by decide
  have h3 : (P.rotPerm * P.edgePerm).SameCycle (c, i) (c, i + 2) := by
    refine sameCycle_of_rightWinding_eq (A := A) hP rfl (funext fun z => ?_)
    by_cases hz : P.IsFlowOn (fun _ => ()) () z
    swap
    · simp [rightWinding, hz]
    have h5 : ∑ d, (if Odd (ψ d) then z d else 0) = 0 := by
      have h6 : ∑ d, (if Odd (ψ d) then z d else 0) = -∑ d, if Odd (ψ d) then z d else 0 := by
        rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp P.edgePerm]
        refine Finset.sum_congr rfl fun d _ => ?_
        change (if Odd (ψ (P.edge d)) then z (P.edge d) else 0) = _
        rw [hψ, hz.1]
        split_ifs <;> simp
      linarith
    have hpair : ∀ x s, (∀ t, Odd (ψ (x, t)) ↔ t = s ∨ t = s + 1) →
        ∑ t, (if Odd (ψ (x, t)) then z (x, t) else 0) = z (x, s) + z (x, s + 1) :=
      fun x s hs => by
        rw [Fintype.sum_eq_add s (s + 1) (by simp [h10]) fun t ht =>
          if_neg fun h => ((hs t).1 h).elim ht.1 ht.2, if_pos ((hs s).2 (.inl rfl)),
          if_pos ((hs _).2 (.inr rfl))]
    rw [Fintype.sum_prod_type, Fintype.sum_eq_add c c' hc, hpair c i hleft, hpair c' j hright,
      ← hflux z hz] at h5
    · rw [hflow z hz c i]
      linarith
    · rintro x ⟨hx, hx'⟩
      by_cases h6 : Odd (ψ (x, 0))
      · exact (Finset.sum_congr rfl fun t _ => if_pos ((hother x hx hx' _ _).1 h6)).trans
          (hz.2.1 x)
      · exact Finset.sum_eq_zero fun t _ => if_neg fun h => h6 ((hother x hx hx' _ _).1 h)
  refine ⟨j + 2, fun d => Odd (ψ d), ⟨fun d => by rw [hψ], hother, hleft, fun s => ?_⟩,
    h3.trans h2, ?_⟩
  · rw [h4]
    exact hright s
  · rw [h4]
    exact h3.symm.trans h1

end FurtherNotions.TwistCurve
