import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.BlockElimination
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.Pivot

/-!
# Eliminations one after another

The elimination for a set of indices does not change whether the minor for a larger set is
invertible. The eliminations do not change block diagonal matrices.

## Main results

* `WebsterWilliamson.isUnit_corner_insert`: the minor for one more index.
* `WebsterWilliamson.Web.IsCut.points_elimination`,
  `WebsterWilliamson.Web.Pivot.points_elimination`: block diagonal matrices.
-/

open Matrix
open scoped Ring

noncomputable section

namespace WebsterWilliamson

section Ring

variable {R : Type*} [Ring R] {p q e g w : R} (hp : p * p = p)

include hp

/-- The elimination for a smaller idempotent does not change whether a corner is invertible. -/
theorem isUnit_corner_eliminateBlock_iff (hpq : p * q = p) (hqp : q * p = p)
    (h : IsUnit (corner p g)) :
    IsUnit (corner q (eliminateBlock p g)) ↔ IsUnit (corner q g) := by
  have key := insertBlock_eliminateBlock hp h
  generalize eliminateBlock p g = w at key ⊢
  generalize g * p * (corner p g)⁻¹ʳ * p + p * (corner p g)⁻¹ʳ * p * g = m at key
  have hp' (a : R) : p * (p * a) = p * a := by rw [← mul_assoc, hp]
  have hpq' (a : R) : p * (q * a) = p * a := by rw [← mul_assoc, hpq]
  have hqp' (a : R) : q * (p * a) = p * a := by rw [← mul_assoc, hqp]
  have e : corner q g = insertBlock p (corner q w) (q * m * q) := by
    rw [← key]
    simp only [corner, insertBlock, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, mul_assoc,
      hp', hpq, hpq', hqp, hqp']
    abel
  rw [e, isUnit_insertBlock_iff hp]

/-- The corner for a sum of orthogonal idempotents. -/
theorem corner_add (hpe : p * e = 0) (hep : e * p = 0) (hw : Commute p w) :
    corner (p + e) w = corner p w * corner e w := by
  have h₁ (a : R) : p * (e * a) = 0 := by rw [← mul_assoc, hpe, zero_mul]
  have h₂ (a : R) : p * (w * a) = w * (p * a) := by rw [← mul_assoc, hw.eq, mul_assoc]
  have h₃ : e * (w * p) = 0 := by rw [← hw.eq, ← mul_assoc, hep, zero_mul]
  simp only [corner, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, mul_assoc, hp, hpe, h₁,
    h₂, h₃, mul_zero]
  abel

/-- The elimination does not change block diagonal elements. -/
theorem eliminateBlock_eq_self (hw : IsUnit w) (hwp : Commute p w) : eliminateBlock p w = w := by
  simpa [insertBlock] using (eliminateBlock_insertBlock hp hw hwp 0).2

end Ring

section Matrices

variable {N : ℕ} {D : Set (Fin N)} {A : Type*} [CommRing A] {c : Fin N}

theorem isUnit_corner_singleton {g : Matrix (Fin N) (Fin N) A} (hc : IsUnit (g c c)) :
    IsUnit (corner (coordinateProjector {c} A) g) := by
  have e : corner (coordinateProjector {c} A) g = diagonal (Function.update 1 c (g c c)) := by
    ext i j
    rw [corner, one_sub_coordinateProjector, Matrix.add_apply, coordinateProjector_mul_mul_apply,
      coordinateProjector, diagonal_apply, diagonal_apply]
    obtain rfl | hi := eq_or_ne i c
    · obtain rfl | hj := eq_or_ne j i <;> simp [*, Ne.symm]
    · simp [hi]
  rw [e, isUnit_diagonal, Pi.isUnit_iff]
  intro i
  obtain rfl | hi := eq_or_ne i c <;> simp [*]

/-- The minor for one more index is invertible, if its diagonal entry after the elimination is. -/
theorem isUnit_corner_insert {g : GL (Fin N) A} (hc : c ∉ D)
    (h : IsUnit (corner (coordinateProjector D A) g.1))
    (h' : IsUnit (eliminateBlock (coordinateProjector D A) g.1 c c)) :
    IsUnit (corner (coordinateProjector (insert c D) A) g.1) := by
  have hp := coordinateProjector_mul_self (D := D) (A := A)
  have h₀ : coordinateProjector (∅ : Set (Fin N)) A = 0 := by simp [coordinateProjector]
  have h₁ : coordinateProjector D A * coordinateProjector {c} A = 0 := by
    rw [coordinateProjector_mul, Set.inter_singleton_eq_empty.2 hc, h₀]
  have h₂ : coordinateProjector {c} A * coordinateProjector D A = 0 := by
    rw [coordinateProjector_mul, Set.singleton_inter_eq_empty.2 hc, h₀]
  have h₃ : coordinateProjector (insert c D) A =
      coordinateProjector D A + coordinateProjector {c} A := by
    rw [coordinateProjector, coordinateProjector, coordinateProjector, diagonal_add,
      Set.insert_eq, Set.union_comm, Set.indicator_union_of_disjoint
        (Set.disjoint_singleton_right.2 hc)]
  refine (isUnit_corner_eliminateBlock_iff hp ?_ ?_ h).1 ?_
  · rw [coordinateProjector_mul, Set.inter_eq_self_of_subset_left (Set.subset_insert c D)]
  · rw [coordinateProjector_mul, Set.inter_eq_self_of_subset_right (Set.subset_insert c D)]
  obtain ⟨w, hw⟩ := isUnit_eliminateBlock hp h g.isUnit
  have hw' := commute_eliminateBlock_self hp (g := g.1)
  rw [h₃, corner_add hp h₁ h₂ hw']
  rw [← hw] at h' hw' ⊢
  exact (isUnit_corner hp hw').mul (isUnit_corner_singleton h')

/-- The elimination does not change a matrix if the rest of the row and of the column is zero. -/
theorem eliminate_eq_self {ι : Type*} [Fintype ι] [DecidableEq ι] {g : Matrix ι ι A} {q : ι}
    (hg : IsUnit (g q q)) (h : ∀ i ≠ q, g i q = 0 ∧ g q i = 0) : eliminate g q = g := by
  ext i j
  rw [eliminate_apply]
  obtain rfl | hi := eq_or_ne i q
  · obtain rfl | hj := eq_or_ne j i
    · rw [single_apply_same, Ring.mul_inverse_cancel _ hg, one_mul, sub_self, zero_add]
    · rw [single_apply_of_col_ne _ _ hj.symm, (h j hj).2, mul_zero, sub_zero, add_zero]
  · rw [single_apply_of_row_ne hi.symm, (h i hi).1, zero_mul, zero_mul, sub_zero, add_zero]

end Matrices

namespace Web

open QuotientStack

variable {N : ℕ} {V : Web N} {k : Type} [CommRing k] {A : Type} [CommRing A] [Algebra k A]

/-- The elimination does not change block diagonal matrices. -/
theorem IsCut.points_elimination {D : V.Vertex → Set (Fin N)} (h : V.IsCut D) [Fintype V.Vertex]
    (x : (h.cell k).Points A) {a : V.Vertex}
    (ha : (V.points A x.1 a).1 ∈ blockSubgroup (h.web.vertex a) A) :
    (h.web.points A ((h.elimination k).onPoints x) a).1 = (V.points A x.1 a).1 :=
  Units.ext (eliminateBlock_eq_self coordinateProjector_mul_self (V.points A x.1 a).1.isUnit
    (mem_blockSubgroup_refinedBlocks_iff.1 ha).2)

variable (p : V.Pivot)

/-- The blocks after the index is split off are contained in those before. -/
theorem Pivot.vertex_eq_of_web {a : V.Vertex} {i j : Fin N}
    (h : p.web.vertex a i = p.web.vertex a j) : V.vertex a i = V.vertex a j := by
  obtain rfl | ha := eq_or_ne a p.vertex
  · exact (p.blocks_vertex_eq_iff.1 h).elim (congrArg _) fun h ↦ h.2.2
  · exact p.blocks_of_ne ha ▸ h

/-- The elimination does not change matrices in which the index is split off. -/
theorem Pivot.points_elimination (x : (p.cell k).Points A) {a : V.Vertex}
    (ha : (V.points A x.1 a).1 ∈ blockSubgroup (p.web.vertex a) A) :
    (p.web.points A ((p.elimination k).onPoints x) a).1 = (V.points A x.1 a).1 := by
  obtain rfl | hne := eq_or_ne a p.vertex
  · refine Units.ext ((p.eliminated_vertex x).trans (eliminate_eq_self x.2 fun i hi ↦ ?_))
    exact ⟨ha i _ fun h ↦ (p.blocks_vertex_eq_iff.1 h).elim hi fun h ↦ h.2.1 rfl,
      ha _ i fun h ↦ (p.blocks_vertex_eq_iff.1 h).elim (hi ·.symm) fun h ↦ h.1 rfl⟩
  · exact p.eliminated_of_ne x hne

end Web

end WebsterWilliamson
