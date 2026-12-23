/-
The groups of the complements of the two discs of Hayden and Sundberg.
-/
import Canon.Knot.BallSurface.HaydenSundberg
import Mathlib.GroupTheory.PresentedGroup

/-!
# The groups of the discs of Hayden and Sundberg

The complement of a disc that begins with a band move has the group of the knot with one more
relation: the two arcs that the band joins have the same meridian.  For both band moves on the
diagram of `J` this group is infinite cyclic.

## Main results

* `FurtherNotions.HaydenSundberg.eq_meridian`: labels of the darts that follow Wirtinger's relations
  and those of the band are all given by one meridian.
* `FurtherNotions.HaydenSundberg.nonempty_mulEquiv_int`: the group of each disc is infinite cyclic.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace FurtherNotions.HaydenSundberg

open Knot.HaydenSundberg

/-- The next dart on an arc: it passes its crossing if it lies above there, and follows the edge. -/
def along (x : Fin 17 × ZMod 4) : Fin 17 × ZMod 4 :=
  if x.2 = 1 ∨ x.2 = 3 then knotArcs x.1 (x.2 + 2) else knotArcs x.1 x.2

/-- The crossing where the arc above the given crossing begins. -/
def overArc : Fin 17 → Fin 17 := ![11, 6, 9, 16, 16, 0, 9, 16, 11, 11, 1, 4, 3, 6, 6, 4, 3]

/-- The crossing where the arc that ends below the given crossing begins. -/
def inArc : Fin 17 → Fin 17 := ![3, 0, 1, 15, 10, 14, 12, 9, 6, 5, 13, 7, 4, 11, 16, 8, 2]

/-- The knot leaves every crossing along the dart `0`. -/
theorem knotOut_zero : ∀ c, knotOut c 0 = true := by decide +kernel

/-- In less than twelve steps along the arcs the dart `1` of a crossing leads to the beginning of
the arc above it, and the dart `2` to that of the arc that ends below it. -/
theorem exists_iterate_along : ∀ c : Fin 17,
    (∃ n : Fin 12, along^[n] (c, 1) = (overArc c, 0)) ∧
      ∃ n : Fin 12, along^[n] (c, 2) = (inArc c, 0) := by
  decide +kernel

/-- The relations at the crossings and that of either band leave one label for all arcs. -/
theorem eq_of_relations {X : Type*} {c c' : X → X → X} (hc : ∀ x, c x x = x)
    (hc' : ∀ x, c' x x = x) {y : Fin 17 → X}
    (r : ∀ j, knotOut j 1 = true →
      c (y (overArc j)) (y j) = y (inArc j) ∧ c' (y (overArc j)) (y (inArc j)) = y j)
    (r' : ∀ j, knotOut j 1 = false →
      c' (y (overArc j)) (y j) = y (inArc j) ∧ c (y (overArc j)) (y (inArc j)) = y j)
    (h : y 16 = y 4 ∨ y 15 = y 7) (j : Fin 17) : y j = y 0 := by
  have r0 := r 0 rfl
  have r1 := r' 1 rfl
  have r2 := r' 2 rfl
  have r3 := r 3 rfl
  have r4 := r' 4 rfl
  have r5 := r' 5 rfl
  have r6 := r 6 rfl
  have r7 := r' 7 rfl
  have r8 := r' 8 rfl
  have r9 := r' 9 rfl
  have r10 := r 10 rfl
  have r11 := r 11 rfl
  have r12 := r' 12 rfl
  have r13 := r' 13 rfl
  have r14 := r 14 rfl
  have r15 := r' 15 rfl
  have r16 := r 16 rfl
  clear r r'
  simp only [overArc, inArc] at *
  fin_cases j <;> simp at * <;> grind

variable {G : Type*} [Group G] {g : Fin 17 × ZMod 4 → G}

/-- **One meridian.**  Labels of the darts by elements of a group, inverse at the two ends of an
edge before and after the band move and following Wirtinger's relations at the crossings, are all
given by one element. -/
theorem eq_meridian (i : Fin 2) (hJ : ∀ x, g (knotArcs x.1 x.2) = (g x)⁻¹)
    (hi : ∀ x, g (bandArcs i x) = (g x)⁻¹) (hover : ∀ c, g (c, 3) = (g (c, 1))⁻¹)
    (hunder : ∀ c, g (c, 2) = g (c, 1) * (g (c, 0))⁻¹ * (g (c, 1))⁻¹) (x : Fin 17 × ZMod 4) :
    g x = if knotOut x.1 x.2 then g (0, 0) else (g (0, 0))⁻¹ := by
  -- the meridians along the direction of the knot
  let h : Fin 17 × ZMod 4 → G := fun x => if knotOut x.1 x.2 then g x else (g x)⁻¹
  have hflip : ∀ x y : Fin 17 × ZMod 4, knotOut y.1 y.2 = !knotOut x.1 x.2 → g y = (g x)⁻¹ →
      h y = h x := fun x y ho hg => by
    simp only [h, ho, hg]
    cases knotOut x.1 x.2 <;> simp
  have hout : ∀ x : Fin 17 × ZMod 4,
      knotOut (knotArcs x.1 x.2).1 (knotArcs x.1 x.2).2 = !knotOut x.1 x.2 := by decide +kernel
  have hopp : ∀ c, h (c, 3) = h (c, 1) := fun c =>
    hflip (c, 1) (c, 3) (knotOut_add_two c 1) (hover c)
  have halong : ∀ x, h (along x) = h x := fun x => by
    rcases x with ⟨c, k⟩
    have hedge : ∀ y : Fin 17 × ZMod 4, h (knotArcs y.1 y.2) = h y := fun y =>
      hflip y _ (hout y) (hJ y)
    unfold along
    split_ifs with hk
    · rcases hk with hk | hk <;> obtain rfl : k = _ := hk
      · exact (hedge (c, 3)).trans (hopp c)
      · exact (hedge (c, 1)).trans (hopp c).symm
    · exact hedge (c, k)
  have hiter : ∀ (n : ℕ) x, h (along^[n] x) = h x := fun n => by
    induction n with
    | zero => exact fun x => rfl
    | succ n ih => exact fun x => (ih _).trans (halong x)
  let y : Fin 17 → G := fun c => h (c, 0)
  have h1 : ∀ c, h (c, 1) = y (overArc c) := fun c => by
    obtain ⟨⟨n, hn⟩, -⟩ := exists_iterate_along c
    rw [← hiter n, hn]
  have h2 : ∀ c, h (c, 2) = y (inArc c) := fun c => by
    obtain ⟨-, n, hn⟩ := exists_iterate_along c
    rw [← hiter n, hn]
  have h0 : ∀ c, h (c, 0) = g (c, 0) := fun c => if_pos (knotOut_zero c)
  have h2' : ∀ c, h (c, 2) = (g (c, 2))⁻¹ := fun c => if_neg (by
    have := knotOut_add_two c 0
    rw [knotOut_zero, zero_add] at this
    simp [this])
  have hunder' : ∀ c, h (c, 2) = g (c, 1) * h (c, 0) * (g (c, 1))⁻¹ := fun c => by
    rw [h2', hunder, h0]
    group
  have hband : ∀ x, h (bandArcs i x) = h x := fun x =>
    hflip x _ (knotOut_bandArcs i x) (hi x)
  have key : ∀ j, y j = y 0 := by
    refine eq_of_relations (c := fun a b => a * b * a⁻¹) (c' := fun a b => a⁻¹ * b * a)
      (by simp) (by simp) (fun j hj => ?_) (fun j hj => ?_) ?_
    · have : h (j, 1) = g (j, 1) := if_pos hj
      rw [← h1, ← h2, hunder', this]
      exact ⟨rfl, by simp [y, mul_assoc]⟩
    · have : h (j, 1) = (g (j, 1))⁻¹ := if_neg (by simp [hj])
      rw [← h1, ← h2, hunder', this]
      exact ⟨by simp [y], by simp [y, mul_assoc]⟩
    · revert hband
      revert i
      refine Fin.forall_fin_two.2 ⟨fun _ hb => Or.inl ?_, fun _ hb => Or.inr ?_⟩
      · exact (h1 3).symm.trans ((hb (15, 1)).trans (h1 15))
      · exact (h2 3).symm.trans (hb (7, 0))
  have hall : h x = g (0, 0) := by
    rw [← h0]
    rcases x with ⟨c, k⟩
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by revert k; decide
    rcases hk with rfl | rfl | rfl | rfl
    · exact key c
    · exact (h1 c).trans (key _)
    · exact (h2 c).trans (key _)
    · exact (hopp c).trans ((h1 c).trans (key _))
  rw [← hall]
  simp only [h]
  split_ifs <;> simp

/-- The relations between the meridians at the darts in the complement of the disc of a band move:
the two ends of an edge, before or after the move, have inverse meridians, so have the darts `1` and
`3` of the upper strand, and the meridian of the lower strand is conjugated by that of the upper. -/
def relators (i : Fin 2) : Set (FreeGroup (Fin 17 × ZMod 4)) :=
  {r | (∃ x, r = .of (knotArcs x.1 x.2) * .of x ∨ r = .of (bandArcs i x) * .of x) ∨
    ∃ c, r = .of (c, 3) * .of (c, 1) ∨ r = .of (c, 2) * (.of (c, 1) * .of (c, 0) * (.of (c, 1))⁻¹)}

/-- **The group of the complement of each disc is infinite cyclic.** -/
theorem nonempty_mulEquiv_int (i : Fin 2) :
    Nonempty (PresentedGroup (relators i) ≃* Multiplicative ℤ) := by
  let f : Fin 17 × ZMod 4 → Multiplicative ℤ := fun x =>
    if knotOut x.1 x.2 then .ofAdd 1 else .ofAdd (-1)
  have hf : ∀ x y : Fin 17 × ZMod 4, knotOut y.1 y.2 = !knotOut x.1 x.2 → f y * f x = 1 :=
    fun x y h => by
      simp only [f, h]
      cases knotOut x.1 x.2 <;> rfl
  have hrel : ∀ r ∈ relators i, FreeGroup.lift f r = 1 := by
    rintro r (⟨x, rfl | rfl⟩ | ⟨c, rfl | rfl⟩) <;>
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    · exact hf x _ (knotCode.2.out_edge x)
    · exact hf x _ (knotOut_bandArcs i x)
    · exact hf (c, 1) (c, 3) (knotOut_add_two c 1)
    · rw [mul_inv_cancel_comm]
      exact hf (c, 0) (c, 2) (knotOut_add_two c 0)
  let g : Fin 17 × ZMod 4 → PresentedGroup (relators i) := .of
  have hone : ∀ r ∈ relators i, PresentedGroup.mk (relators i) r = 1 := fun r hr =>
    PresentedGroup.one_of_mem hr
  have hg := eq_meridian (g := g) i
    (fun x => eq_inv_of_mul_eq_one_left (hone _ (Or.inl ⟨x, Or.inl rfl⟩)))
    (fun x => eq_inv_of_mul_eq_one_left (hone _ (Or.inl ⟨x, Or.inr rfl⟩)))
    (fun c => eq_inv_of_mul_eq_one_left (hone _ (Or.inr ⟨c, Or.inl rfl⟩)))
    (fun c => (eq_inv_of_mul_eq_one_left (hone _ (Or.inr ⟨c, Or.inr rfl⟩))).trans (by
      change (g (c, 1) * g (c, 0) * (g (c, 1))⁻¹)⁻¹ = _
      group))
  refine ⟨MonoidHom.toMulEquiv (PresentedGroup.toGroup hrel) (zpowersHom _ (g (0, 0)))
    (PresentedGroup.ext fun x => ?_) ?_⟩
  · rw [MonoidHom.comp_apply, PresentedGroup.toGroup.of, MonoidHom.id_apply]
    refine Eq.trans ?_ (hg x).symm
    simp only [f]
    split_ifs <;> simp
  · ext
    simp [g, f, knotOut_zero]

end FurtherNotions.HaydenSundberg

end
