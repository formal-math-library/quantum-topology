/-
Reversed loops on the cusps of a triangulation.
-/
import Canon.KnotResurgence.OneLoopInvariant
import Canon.KnotResurgence.ShapeHolonomy
import Canon.Lemmas.ThreeDIndex.Gluing

/-!
# Reversed loops on cusps

A normal loop can be run backwards.  The reversed loop represents the reversed curves, and it has
the same combinatorial flattenings.  The one-loop invariant changes its sign.

## Main definitions

* `TuraevViro.GluedTetrahedra.CuspLoop.reverse`: the reversed loop.

## Main results

* `TuraevViro.GluedTetrahedra.CuspLoop.Represents.reverse`
* `TuraevViro.GluedTetrahedra.CuspLoop.isCombinatorialFlattening_reverse`
* `TuraevViro.GluedTetrahedra.CuspLoop.oneLoopInvariant_reverse`
-/

noncomputable section

open Equiv Finset
open scoped unitInterval

namespace TuraevViro.GluedTetrahedra.CuspLoop

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (L : T.CuspLoop)

/-- The step before a step, in the reversed order. -/
theorem rev_succ_succ {n : ℕ} (i : Fin (n + 1)) : (i + 1).rev + 1 = i.rev := by
  rw [Fin.rev_add, sub_add_cancel]

/-- The **reversed loop** runs through the same triangles backwards. -/
def reverse : T.CuspLoop where
  n := L.n
  step i := ((L.step i.rev).1, (L.step i.rev).2 * swap 2 3)
  ideal_step i := L.ideal_step i.rev
  tet_step_succ i := by
    have h := L.tet_step_succ (i + 1).rev
    rw [rev_succ_succ] at h
    have h' := T.neighbourSide_neighbourSide (L.step (i + 1).rev).1 ((L.step (i + 1).rev).2 3)
    rw [← h] at h'
    simpa using h'.symm
  vertex_step_succ i := by
    have h := L.tet_step_succ (i + 1).rev
    have hv := L.vertex_step_succ (i + 1).rev
    rw [rev_succ_succ] at h hv
    have h' := T.gluingPerm_neighbourSide (L.step (i + 1).rev).1 ((L.step (i + 1).rev).2 3)
    rw [← h] at h'
    simp only [Perm.mul_apply, swap_apply_right]
    rw [h', Equiv.eq_symm_apply]
    exact hv.symm

/-- The steps of the reversed loop, in the order of the loop. -/
theorem reverse_step_rev (i : Fin (L.n + 1)) :
    L.reverse.step i.rev = ((L.step i).1, (L.step i).2 * swap 2 3) := by
  change ((L.step i.rev.rev).1, (L.step i.rev.rev).2 * swap 2 3) = _
  rw [Fin.rev_rev]

/-- The reversed loop cuts off the same corners, in the other sense. -/
theorem cornerCount_reverse (t : T.Tet) (j : Fin 3) :
    L.reverse.cornerCount t j = -L.cornerCount t j := by
  classical
  rw [cornerCount, cornerCount, ← sum_neg_distrib]
  refine (Equiv.sum_comp (Fin.revPerm (n := L.n + 1)) _).symm.trans (sum_congr rfl fun i _ => ?_)
  rw [Fin.revPerm_apply, reverse_step_rev]
  have h : leadingEdge ((L.step i).2 * swap 2 3) = leadingEdge (L.step i).2 := rfl
  simp only [h]
  split_ifs <;> simp

/-- **The reversed loop has the same combinatorial flattenings.** -/
theorem isCombinatorialFlattening_reverse {f : T.Tet → Fin 3 → ℤ} :
    T.IsCombinatorialFlattening L.reverse f ↔ T.IsCombinatorialFlattening L f := by
  simp [IsCombinatorialFlattening, cornerCount_reverse]

/-- **Reversal changes the sign of the one-loop invariant**, for each of the peripheral loops. -/
theorem oneLoopInvariant_reverse {ι : Type*} [DecidableEq ι] (e : T.Tet ≃ T.Edge) (r : ι ↪ T.Tet)
    (L : ι → T.CuspLoop) (k : ι) (z : T.Tet → ℂ) (f : T.Tet → Fin 3 → ℤ) :
    T.oneLoopInvariant e r (Function.update L k (L k).reverse) z f =
      -T.oneLoopInvariant e r L z f := by
  classical
  let s : T.Tet → ℤ := fun i => if i = r k then -1 else 1
  have h : ∀ j i t, T.gluingMatrix e r (Function.update L k (L k).reverse) j i t =
      s i * T.gluingMatrix e r L j i t := fun j i t => by
    simp only [gluingMatrix]
    by_cases hi : ∃ k', r k' = i
    · obtain ⟨k', rfl⟩ := hi
      rw [r.injective.extend_apply, r.injective.extend_apply]
      rcases eq_or_ne k' k with rfl | hk
      · simp [s, cornerCount_reverse]
      · simp [s, hk]
    · rw [Function.extend_apply' _ _ _ hi, Function.extend_apply' _ _ _ hi]
      have : i ≠ r k := fun h => hi ⟨k, h.symm⟩
      simp [s, this]
  have hs : ∏ i, (s i : ℂ) = -1 := by
    simp only [s, Int.cast_ite, Int.cast_neg, Int.cast_one]
    simp [Finset.prod_ite_eq']
  simp only [oneLoopInvariant]
  rw [← neg_div, ← neg_mul]
  congr 2
  rw [← neg_one_mul, ← hs, ← Matrix.det_diagonal, ← Matrix.det_mul]
  congr 1
  ext i t
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal, h]
  ring

/-- A chord run backwards. -/
theorem chordPoint_mul_swap (π : Perm (Fin 4)) (a b : Set.Ioo (0 : ℝ) 1) (s : I) :
    chordPoint (π * swap 2 3) b a s = chordPoint π a b (σ s) := by
  funext c
  obtain ⟨i, rfl⟩ := π.surjective c
  have h : (π * swap 2 3).symm (π i) = swap 2 3 i := by
    rw [Equiv.symm_apply_eq, Perm.mul_apply, swap_apply_self]
  simp only [chordPoint, Function.comp_apply, h, Equiv.symm_apply_apply, unitInterval.coe_symm_eq]
  fin_cases i
  · rfl
  · simp [swap_apply_of_ne_of_ne]
    ring
  · simp
  · simp

variable {L}

/-- A simple curve of a loop, run backwards, is one of the reversed loop. -/
theorem IsSimpleRealization.reverse {x : M} {γ : Path x x} (h : L.IsSimpleRealization γ) :
    L.reverse.IsSimpleRealization γ.symm := by
  obtain ⟨hinj, a, b, hγ⟩ := h
  refine ⟨fun s hs s' hs' h => ?_, fun i : Fin (L.n + 1) => b i.rev,
    fun i : Fin (L.n + 1) => a i.rev, fun (i : Fin (L.n + 1)) s => ?_⟩
  · have hlt : ∀ s : I, s ≠ 0 → ((σ s : I) : ℝ) < 1 := fun s hs => by
      have h : (0 : ℝ) < s := unitInterval.pos_iff_ne_zero.2 hs
      rw [unitInterval.coe_symm_eq]
      linarith
    have hpos : ∀ s' : I, (s' : ℝ) < 1 → γ.symm 0 = γ.symm s' → s' = 0 := fun s' hs' h => by
      by_contra h0
      have h1 := congrArg σ (@hinj 0 (by simp) (σ s') (hlt s' h0) (by simpa using h))
      rw [unitInterval.symm_zero, unitInterval.symm_symm] at h1
      exact hs'.ne (congrArg Subtype.val h1.symm)
    by_cases h0 : s = 0
    · subst h0
      exact (hpos s' hs' h).symm
    · by_cases h0' : s' = 0
      · subst h0'
        exact hpos s hs h.symm
      · exact unitInterval.symm_bijective.injective (hinj (hlt s h0) (hlt s' h0') h)
  · have hi : ((i.rev : ℕ) : ℝ) + (i : ℕ) = L.n := by
      have : (i.rev : ℕ) + i = L.n := by
        rw [Fin.val_rev]
        omega
      exact_mod_cast this
    have ht : 1 - ((i : ℕ) + (s : ℝ)) / (L.n + 1) = ((i.rev : ℕ) + ((σ s : I) : ℝ)) / (L.n + 1) := by
      have hn : (L.n : ℝ) + 1 ≠ 0 := by positivity
      rw [unitInterval.coe_symm_eq]
      field_simp
      linarith
    change γ.symm.extend (((i : ℕ) + (s : ℝ)) / (L.n + 1)) = _
    rw [Path.extend_symm_apply, ht]
    refine (hγ i.rev (σ s)).trans (congrArg (fun p => T.homeo (Quot.mk _ p))
      (Sigma.subtype_ext rfl ?_))
    exact (chordPoint_mul_swap _ _ _ s).symm

/-- **The reversed loop represents the reversed curves.** -/
theorem Represents.reverse {μ : C(Circle, M)} (h : L.Represents μ) :
    L.reverse.Represents (μ.comp ⟨fun θ => θ⁻¹, continuous_inv⟩) := by
  obtain ⟨x, γ, c, hγ, hc, ⟨H⟩⟩ := h
  refine ⟨x, γ.symm, c.comp ⟨fun θ => θ⁻¹, continuous_inv⟩, hγ.reverse, fun s => ?_,
    ⟨⟨⟨⟨fun p => H (p.1, p.2⁻¹), by fun_prop⟩, fun θ => ?_, fun θ => ?_⟩, fun t θ => ?_⟩⟩⟩
  · refine Eq.trans (congrArg c ?_) (hc (σ s))
    show (Circle.exp _)⁻¹ = _
    rw [← Circle.exp_neg, unitInterval.coe_symm_eq, mul_sub, mul_one, sub_eq_neg_add,
      Circle.exp_add, Circle.exp_two_pi, mul_one]
  · simp
  · simp
  · exact H.prop t θ⁻¹

end TuraevViro.GluedTetrahedra.CuspLoop

end
