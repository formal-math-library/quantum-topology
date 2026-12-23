/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cone.Star

/-!
# Other labels and states at a vertex of a region

The edges and triangles at a vertex get other labels and states.  The other sides of triangles and
the other triangles keep theirs.

## Main definitions

* `FurtherTheorems.GraphHQFT.Region.Star.centre`: the barycentres of the triangles at the vertex.

## Main results

* `FurtherTheorems.GraphHQFT.Region.Star.exists_edge_eq`: the edges at the vertex are sides of the
  triangles there only.
-/

open Function Set FieldTheoryResults.DeltaSurface

universe v'

noncomputable section

namespace FurtherTheorems.GraphHQFT.Region

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x}

/-- The triangles of a regular region have different barycentres. -/
theorem IsRegular.eq_of_barycenter (hP : P.IsRegular) {t t' : P.Index}
    (he : P.face t stdSimplex.barycenter = P.face t' stdSimplex.barycenter) : t = t' := by
  obtain ⟨n, e, positive, mate, h⟩ := hP.isClosedPattern
  have hb : ∀ r, (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)) r ≠ 0 := fun _ =>
    inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  rcases eq_or_eq_mate h.mate_mate (x := stdSimplex.barycenter) (Finset.card_le_one.2
    fun r hr => absurd (Finset.mem_filter.1 hr).2 (hb r))
    (h.glued (e.symm t, stdSimplex.barycenter) (e.symm t', stdSimplex.barycenter) (Subtype.ext (by
      simpa [rimFace] using he))) with ⟨e', -⟩ | ⟨k, hk, -, -⟩
  exacts [e.symm.injective e', absurd hk (hb k)]

namespace Star

variable {w : P.around.W} {l : Fin 3} {ι α β : Type} (K : P.Star w l ι α β)

/-- The barycentre of a triangle at the vertex. -/
def centre (i : ι) : P.around.W :=
  P.face (K.tri i) stdSimplex.barycenter

theorem exists_edge (c : α ⊕ β) : ∃ i j, K.edge i j = c := by
  rcases c with a | b
  · obtain ⟨i, rfl⟩ := K.surjective_fst a
    exact ⟨i, 0, rfl⟩
  · obtain ⟨i, rfl⟩ := K.surjective_snd b
    exact ⟨i, 1, rfl⟩

variable (hP : P.IsRegular)

include hP

/-- **The edges at the vertex** are sides of the triangles there only. -/
theorem exists_edge_eq {c : α ⊕ β} {t : P.Index} {m : Fin 3}
    (he : P.face t (sideMiddlePoint m) = K.mid c) :
    ∃ i j, K.tri i = t ∧ l.succAbove j = m ∧ K.edge i j = c := by
  obtain ⟨n, e, positive, mate, h⟩ := hP.isClosedPattern
  obtain ⟨i, j, rfl⟩ := K.exists_edge c
  have only : ∀ {m r : Fin 3}, (sideMiddlePoint m : stdSimplex ℝ (Fin 3)) r = 0 → r = m :=
    fun {m r} hr => by
      by_contra hne
      rw [sideMiddlePoint_apply, if_neg hne] at hr
      norm_num at hr
  have hx : (sideMiddlePoint m : stdSimplex ℝ (Fin 3)) m = 0 := by simp
  rw [← K.face_edge] at he
  rcases eq_or_eq_mate h.mate_mate (Finset.card_le_one.2 fun r hr r' hr' =>
    (only (Finset.mem_filter.1 hr).2).trans (only (Finset.mem_filter.1 hr').2).symm)
    (h.glued (e.symm (K.tri i), sideMiddlePoint (l.succAbove j)) (e.symm t, sideMiddlePoint m)
      (Subtype.ext (by simpa [rimFace] using he.symm))) with ⟨e₁, e₂⟩ | ⟨r, hr, e₁, e₂⟩
  · rw [← e₂] at hx
    exact ⟨i, j, e.symm.injective e₁, (only hx).symm, rfl⟩
  · obtain rfl := only hr
    rw [K.mate_tri h] at e₁ e₂
    rw [e₂, map_perm_apply] at hx
    exact ⟨_, j, (e.symm.injective e₁).symm, (((Equiv.symm_apply_eq _).1 (only hx)).trans
      (FieldTheoryResults.Orbifold.edgeTransfer_self _ _)).symm, K.edge_across h i j⟩

variable {Λ : Type*} (f : α ⊕ β → Λ) (χ : P.around.W → Λ)

omit hP in
/-- The other labels on the sides of the triangles at the vertex. -/
theorem extend_mid_face (i : ι) (j : Fin 2) :
    extend K.mid f χ (P.face (K.tri i) (sideMiddlePoint (l.succAbove j))) = f (K.edge i j) := by
  rw [K.face_edge, K.injective_mid.extend_apply]

/-- The sides opposite the vertex keep their labels. -/
theorem extend_mid_self (i : ι) : extend K.mid f χ (P.face (K.tri i) (sideMiddlePoint l)) =
    χ (P.face (K.tri i) (sideMiddlePoint l)) :=
  extend_apply' _ _ _ fun ⟨_, he⟩ => by
    obtain ⟨-, j, -, hj, -⟩ := K.exists_edge_eq hP he.symm
    exact Fin.succAbove_ne l j hj

/-- The sides of the other triangles keep their labels. -/
theorem extend_mid_of_notMem {t : P.Index} (ht : t ∉ range K.tri) (m : Fin 3) :
    extend K.mid f χ (P.face t (sideMiddlePoint m)) = χ (P.face t (sideMiddlePoint m)) :=
  extend_apply' _ _ _ fun ⟨_, he⟩ => by
    obtain ⟨i, -, hi, -⟩ := K.exists_edge_eq hP he.symm
    exact ht ⟨i, hi⟩

theorem injective_centre : Injective K.centre := fun _ _ he =>
  K.injective_tri (hP.eq_of_barycenter he)

variable (r : ι → Λ) (s : P.around.W → Λ)

/-- The other states of the triangles at the vertex. -/
theorem extend_centre_face (i : ι) :
    extend K.centre r s (P.face (K.tri i) stdSimplex.barycenter) = r i :=
  (K.injective_centre hP).extend_apply _ _ i

/-- The other triangles keep their states. -/
theorem extend_centre_of_notMem {t : P.Index} (ht : t ∉ range K.tri) :
    extend K.centre r s (P.face t stdSimplex.barycenter) = s (P.face t stdSimplex.barycenter) :=
  extend_apply' _ _ _ fun ⟨i, he⟩ => ht ⟨i, hP.eq_of_barycenter he⟩

end Star

end FurtherTheorems.GraphHQFT.Region

end
