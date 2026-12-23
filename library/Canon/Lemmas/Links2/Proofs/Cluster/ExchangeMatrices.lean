/-
Exchange matrices with coefficients and the flip of a triangulation in the two parts of the library.
-/
import Canon.FockGoncharov.DonaldsonThomas.Proofs.ExchangeRun
import Canon.FockGoncharov.DonaldsonThomas.Proofs.Theta.Finite
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.QuadBasic
import Canon.RingTheory.ClusterAlgebra.Basic

/-!
# Exchange matrices with coefficients and flips

The proofs on Donaldson–Thomas transformations label the columns of an exchange matrix with
coefficients by the exchangeable rows.  Up to this renaming of the columns their mutation and
square part are the official `Matrix.mutate` and `Cluster.principalPart`.  Their matrices with
principal coefficients are the official `Cluster.principalCoefficientMatrix` without multipliers.
Their mutations of a quadrilateral are the official `Cluster.Flip.mutations` of its labelling by
points, and every labelling of two triangles with a common edge comes from that one.

## Main statements

* `Published2.Links.ClusterMatrix.mutateExtended_submatrix`
* `Published2.Links.ClusterMatrix.squarePart_eq_submatrix`
* `Published2.Links.ClusterMatrix.principalCoefficientMatrix_one`
* `Published2.Links.ClusterMatrix.existsUnique_map_quadMutations`
-/

noncomputable section

open Cluster Cluster.FlipSeed Matrix GarsideBaxter.DonaldsonThomas

namespace Published2.Links.ClusterMatrix

section Extended

variable {I : Type*} [Fintype I] (B : Matrix (I ⊕ I) (principalIndices I) ℤ)

/-- **The mutations agree**: with the columns named by the indices, the mutation of a matrix with
coefficients in the proofs is the official one. -/
theorem mutateExtended_submatrix [DecidableEq I] (k : I) :
    (mutateExtended B k).submatrix id inlEquiv = (B.submatrix id inlEquiv).mutate k := by
  ext i j
  rw [submatrix_apply, id_eq, mutate, of_apply]
  split_ifs with h
  · exact matrixMutation_of_eq _ B _ i _ (h.imp id fun e => congrArg inlEquiv e)
  · rw [not_or] at h
    refine (matrixMutation_of_ne _ B _ i _ h.1 fun e => h.2 (inlEquiv.injective e)).trans ?_
    change B i (inlEquiv j) + max (B i (inlEquiv k)) 0 * B (.inl k) (inlEquiv j) +
      B i (inlEquiv k) * max (-B (.inl k) (inlEquiv j)) 0 = B i (inlEquiv j) +
      max (B i (inlEquiv k)) 0 * max (B (.inl k) (inlEquiv j)) 0 -
      max (-B i (inlEquiv k)) 0 * max (-B (.inl k) (inlEquiv j)) 0
    linear_combination -max (B i (inlEquiv k)) 0 *
      max_zero_sub_max_neg_zero_eq_self (B (.inl k) (inlEquiv j)) -
      max (-B (.inl k) (inlEquiv j)) 0 * max_zero_sub_max_neg_zero_eq_self (B i (inlEquiv k))

/-- **The square parts agree**: with rows and columns named by the indices, the square part in the
proofs is the official principal part. -/
theorem squarePart_eq_submatrix :
    squarePart B = (principalPart B).submatrix inlEquiv inlEquiv :=
  rfl

end Extended

section Principal

variable {J : Type*} [Fintype J] [DecidableEq J] {ex : Finset J}

/-- **The matrices with principal coefficients agree**: without multipliers the official matrix of
`B` is that of the proofs for every square matrix `η` whose rows at the exchangeable indices are the
columns of `B`. -/
theorem principalCoefficientMatrix_one {B : Matrix J ex ℤ} {η : Matrix J J ℤ}
    (h : ∀ (i : J) (j : ex), η j i = B i j) :
    principalCoefficientMatrix B (fun _ => 1) = prinMatrix η ex := by
  rw [prinMatrix, show (of fun i (j : ex) => η j.1 i) = B from Matrix.ext h]

end Principal

section Flip

variable {m : ℕ}

/-- The points of the quadrilateral on one side are those of the first triangle. -/
theorem exists_firstLabel_eq {u : QuadPoint m} (h : u.1.2 ≤ 0) : ∃ p, firstLabel p = u := by
  obtain ⟨⟨a, b⟩, hu⟩ := u
  simp only [InQuad] at hu h
  refine ⟨.of (((m : ℤ) + a) / 2).toNat (((m : ℤ) - a + 2 * b) / 2).toNat (-b).toNat (by omega),
    Subtype.ext (Prod.ext ?_ ?_)⟩ <;> simp only [firstLabel, firstPoint] <;> omega

/-- The points of the quadrilateral on the other side are those of the second triangle. -/
theorem exists_secondLabel_eq {u : QuadPoint m} (h : 0 ≤ u.1.2) : ∃ p, secondLabel p = u := by
  obtain ⟨⟨a, b⟩, hu⟩ := u
  simp only [InQuad] at hu h
  refine ⟨.of (((m : ℤ) - a) / 2).toNat (((m : ℤ) + a - 2 * b) / 2).toNat b.toNat (by omega),
    Subtype.ext (Prod.ext ?_ ?_)⟩ <;> simp only [secondLabel, secondPoint] <;> omega

/-- Different vertices of the first triangle are different points. -/
theorem firstLabel_injective : Function.Injective (firstLabel (m := m)) := fun p q h => by
  have h := congrArg Subtype.val h
  have := p.sum_eq
  have := q.sum_eq
  simp only [firstLabel, firstPoint, Prod.mk.injEq] at h
  ext <;> omega

/-- Different vertices of the second triangle are different points. -/
theorem secondLabel_injective : Function.Injective (secondLabel (m := m)) := fun p q h => by
  have h := congrArg Subtype.val h
  have := p.sum_eq
  have := q.sum_eq
  simp only [secondLabel, secondPoint, Prod.mk.injEq] at h
  ext <;> omega

/-- A vertex of both triangles lies on the common edge. -/
theorem eq_of_firstLabel_eq_secondLabel {p r : TriangleVertex m}
    (h : firstLabel p = secondLabel r) : p.z = 0 ∧ r.x = p.y ∧ r.y = p.x := by
  have h := congrArg Subtype.val h
  have := p.sum_eq
  have := r.sum_eq
  simp only [firstLabel, firstPoint, secondLabel, secondPoint, Prod.mk.injEq] at h
  omega

/-- The mutations of a flip follow a renaming of the vertices. -/
theorem map_flipMutations {I I' : Type*} (f : I → I') (T₁ T₂ : TriangleVertex m → I) :
    (Flip.mutations T₁ T₂).map f = Flip.mutations (fun p => f (T₁ p)) fun p => f (T₂ p) := by
  simp only [Flip.mutations, List.map_flatMap, List.map_map, Function.comp_def, Flip.squareCentre,
    apply_dite f]

/-- **The mutations of a flip agree**: every labelling of two triangles with a common edge comes
from exactly one labelling of the points of the quadrilateral, which takes the mutations in the
proofs to the official ones. -/
theorem existsUnique_map_quadMutations {I : Type*} {T₁ T₂ : TriangleVertex m → I}
    (h : ∀ p r : TriangleVertex m, p.z = 0 → r.x = p.y → r.y = p.x → T₁ p = T₂ r) :
    ∃! f : QuadPoint m → I, (∀ p, f (firstLabel p) = T₁ p) ∧ (∀ p, f (secondLabel p) = T₂ p) ∧
      (quadMutations m).map f = Flip.mutations T₁ T₂ := by
  let f : QuadPoint m → I := fun u => if hu : u.1.2 ≤ 0 then T₁ (exists_firstLabel_eq hu).choose
    else T₂ (exists_secondLabel_eq (not_le.1 hu).le).choose
  have h₁ : ∀ p, f (firstLabel p) = T₁ p := fun p => by
    have hu : (firstLabel p).1.2 ≤ 0 := by simp [firstLabel, firstPoint]
    exact (dif_pos hu).trans
      (congrArg T₁ (firstLabel_injective (exists_firstLabel_eq hu).choose_spec))
  have h₂ : ∀ p, f (secondLabel p) = T₂ p := fun p => by
    by_cases hu : (secondLabel p).1.2 ≤ 0
    · have e := eq_of_firstLabel_eq_secondLabel (exists_firstLabel_eq hu).choose_spec
      exact (dif_pos hu).trans (h _ _ e.1 e.2.1 e.2.2)
    · exact (dif_neg hu).trans (congrArg T₂
        (secondLabel_injective (exists_secondLabel_eq (not_le.1 hu).le).choose_spec))
  refine ⟨f, ⟨h₁, h₂, ?_⟩, fun f' hf' => funext fun u => ?_⟩
  · rw [quadMutations, map_flipMutations, funext h₁, funext h₂]
  · rcases le_total u.1.2 0 with hu | hu
    · obtain ⟨p, rfl⟩ := exists_firstLabel_eq hu
      rw [h₁, hf'.1]
    · obtain ⟨p, rfl⟩ := exists_secondLabel_eq hu
      rw [h₂, hf'.2.1]

end Flip

end Published2.Links.ClusterMatrix

end
