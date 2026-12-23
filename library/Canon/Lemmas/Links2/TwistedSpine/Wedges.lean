/-
The boundary maps of the dual spine in terms of the wedges of an oriented ideal triangulation.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.SpineComplex
import Canon.Lemmas.Links2.TwistedSpine.Boundary
import Canon.Lemmas.Links2.TwistedSpine.Sheets

/-!
# Wedges and sheets

In an oriented ideal triangulation a wedge, an even ordering of the vertices of a tetrahedron, is a
directed sheet of the dual spine: it leads from the side opposite to its last vertex to the side
opposite to the one before.  So the boundary maps of the dual spine, for coefficients in `ℂ³`, are
those of the complex of parallel families on the wedges.

* `Published2.TwistedSpine.isParallelSection_edgeChain`: chains on the discs as parallel families.
* `Published2.TwistedSpine.edgeBoundary_eq_spineBoundaryTwo`,
  `Published2.TwistedSpine.faceBoundary_eq_spineBoundaryOne`: the boundary maps.
-/

universe u

open Equiv Matrix TuraevViro TuraevViro.GluedTetrahedra

namespace Published2.TwistedSpine

variable {M : Type u} [TopologicalSpace M] {T : GluedTetrahedra M}
  (A : Coefficients T ℂ fun _ => Fin 3 → ℂ) {B : T.Tet → Fin 4 → Matrix (Fin 3) (Fin 3) ℂ}
  (hB : ∀ f x, B (T.side (f, false)).1 (T.side (f, false)).2 *ᵥ x = A.transport f x)

/-- The family on the wedges given by a chain on the discs. -/
def wedgeFamily (Y : T.Tet → Fin 4 → Fin 4 → Fin 3 → ℂ) (s : T.Wedge) : Fin 3 → ℂ :=
  Y s.1 (s.2.1 3) (s.2.1 2)

include hB in
/-- The first boundary map. -/
theorem faceBoundary_eq_spineBoundaryOne (X : T.Face → Fin 3 → ℂ) :
    faceBoundary A X = T.spineBoundaryOne B X := by
  classical
  rw [faceBoundary_eq_sum]
  funext t
  show _ = -∑ b, _
  let F : T.Tet × Fin 4 → Fin 3 → ℂ := fun x =>
    if (T.side.symm x).2 then A.transport (T.side.symm x).1 (X (T.side.symm x).1)
    else -X (T.side.symm x).1
  have h1 (b : Fin 4) : -(if (T.side.symm (t, b)).2
      then -(B (T.side ((T.side.symm (t, b)).1, false)).1
        (T.side ((T.side.symm (t, b)).1, false)).2 *ᵥ X (T.side.symm (t, b)).1)
      else X (T.side.symm (t, b)).1) = F (t, b) := by
    simp only [F]
    split_ifs
    · rw [neg_neg, hB]
    · rfl
  have h2 : ∑ b, F (t, b) = ∑ x : T.Tet × Fin 4, if x.1 = t then F x else 0 := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single t (fun x _ hx => Finset.sum_eq_zero fun b _ =>
      if_neg hx) (fun hn => absurd (Finset.mem_univ t) hn)]
    simp
  rw [← Finset.sum_neg_distrib, Finset.sum_congr rfl fun b _ => h1 b, h2, ← Equiv.sum_comp T.side,
    Fintype.sum_prod_type, Finset.sum_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Fintype.sum_bool]
  simp only [F, Equiv.symm_apply_apply, Pi.sub_apply, Pi.single_apply, if_true, Bool.false_eq_true,
    if_false, eq_comm (a := t)]
  split_ifs <;> simp [sub_eq_add_neg]

include hB in
/-- A chain on the discs is a parallel family on the wedges. -/
theorem isParallelSection_edgeChain (h : T.IsOrientedIdeal)
    (hB' : ∀ f x, B (T.side (f, true)).1 (T.side (f, true)).2 *ᵥ x = (A.transport f).symm x)
    (Y : edgeChains (T := T) (V := fun _ => Fin 3 → ℂ) A.transport) :
    T.IsParallelSection h B (wedgeFamily Y.1) := by
  refine ⟨fun s => ?_, fun s => ?_⟩
  · have e3 : (nextWedge h s).2.1 3 = (T.neighbourSide s.1 (s.2.1 2)).2 :=
      congrArg Prod.snd (nextWedge_three h s)
    have e2 : (nextWedge h s).2.1 2 = T.gluingPerm s.1 (s.2.1 2) (s.2.1 3) := by
      simp [nextWedge, Perm.mul_apply]
    have hne : s.2.1 3 ≠ s.2.1 2 := s.2.1.injective.ne (by decide)
    rw [wedgeFamily, wedgeFamily, e3, e2]
    show Y.1 (T.neighbourSide s.1 (s.2.1 2)).1 _ _ = _
    clear e2 e3
    obtain ⟨t, π⟩ := s
    dsimp only at hne ⊢
    generalize π.1 3 = b at *
    generalize π.1 2 = d at *
    obtain ⟨f, i, hf⟩ := T.exists_side_eq (t, d)
    obtain ⟨rfl, rfl⟩ : (T.side (f, i)).1 = t ∧ (T.side (f, i)).2 = d := by simp [hf]
    cases i
    · rw [T.neighbourSide_side_false, T.gluingPerm_side_false, hB]
      exact Y.2.2.2 f b hne
    · rw [T.neighbourSide_side_true, T.gluingPerm_side_true, hB', LinearEquiv.eq_symm_apply]
      exact transport_edgeChain_symm Y.2 f b
  · refine Eq.trans ?_ (Y.2.2.1 s.1 (s.2.1 3) (s.2.1 2))
    simp [wedgeFamily, Wedge.reverse, Perm.mul_apply, swap_apply_def]

/-- The second boundary map. -/
theorem edgeBoundary_eq_spineBoundaryTwo
    (Y : edgeChains (T := T) (V := fun _ => Fin 3 → ℂ) A.transport) :
    edgeBoundary A Y = T.spineBoundaryTwo (wedgeFamily Y.1) := by
  funext f
  obtain ⟨π, hπ, hb⟩ := (by decide +kernel : ∀ b : Fin 4, ∃ π : Perm (Fin 4),
    Perm.sign π = 1 ∧ π 2 = b) (T.side (f, false)).2
  refine Eq.trans ?_ (Decoration.sum_leaving _ _ π hπ hb (wedgeFamily Y.1)).symm
  refine (edgeBoundary_apply A Y f).trans ((Equiv.sum_comp π _).symm.trans ?_)
  rw [Fin.sum_univ_four, ← hb, Y.2.1]
  simp [wedgeFamily, Perm.mul_apply, swap_apply_def]
  abel

end Published2.TwistedSpine
