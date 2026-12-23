import Canon.Published3.Cluster.BlockDecomposable
import Canon.Published3.Cluster.PuncturedAnnulus
import Canon.RingTheory.ClusterAlgebra.BlockDecomposable
import Mathlib.Data.Fintype.EquivFin

/-!
# The quivers of the once-punctured annulus and of the pair of pants

The proofs give each of the two diagrams by one quiver, with numbered vertices and a choice of the
directions which are left free.  It is a quiver of the official diagram.

## Main results

* `Published3.Links.AnnulusAndPants.isQuiverOfDiagram_puncturedAnnulusDiagram`
* `Published3.Links.AnnulusAndPants.isQuiverOfDiagram_pantsDiagram`
-/

open Published3.Cluster

namespace Published3.Links.AnnulusAndPants

/-- A quiver is a quiver of the diagram of its edges when its arrows all raise some number `c` of
the vertices by one modulo three. -/
theorem isQuiverOfDiagram_arrowMatrix {V W : Type*} {D A : W → W → ℕ} {Q : V → V → ℕ} (f : W ≃ V)
    (c : W → ℤ) (hQ : ∀ x y, Q (f x) (f y) = A x y) (hD : ∀ x y, A x y + A y x = D x y)
    (hc : ∀ x y, A x y ≠ 0 → (c y - c x) % 3 = 1) : IsQuiverOfDiagram D (arrowMatrix Q) := by
  have hA : ∀ i j, A (f.symm i) (f.symm j) = Q i j := fun i j => by
    rw [← hQ, f.apply_symm_apply, f.apply_symm_apply]
  have hc' : ∀ i j, Q i j ≠ 0 → (c (f.symm j) - c (f.symm i)) % 3 = 1 := fun i j => by
    rw [← hA]
    exact hc _ _
  refine ⟨f.symm, fun i j => ?_, fun i j k h => ?_⟩
  · have h2 := hc' i j
    have h3 := hc' j i
    rw [← hD, hA, hA]
    simp only [arrowMatrix, Matrix.of_apply, abs_eq_max_neg]
    omega
  · have h1 := hc' i j
    have h2 := hc' j i
    have h3 := hc' j k
    have h4 := hc' k j
    have h5 := hc' k i
    have h6 := hc' i k
    obtain ⟨⟨hij, hjk⟩, hki⟩ : (arrowMatrix Q i j ≠ 0 ∧ arrowMatrix Q j k ≠ 0) ∧
      arrowMatrix Q k i ≠ 0 := by simpa [not_or] using h
    rw [mul_pos_iff]
    simp only [arrowMatrix, Matrix.of_apply] at hij hjk hki ⊢
    omega

/-! ### The annulus -/

/-- The numbers of the vertices in the quiver of the annulus. -/
def annulusVertex (n₁ n₂ : ℕ) : Fin n₁ ⊕ Fin (n₂ + 2) ⊕ Unit → Fin (n₁ + n₂ + 3)
  | .inl i => ⟨n₁ - 1 - i, by omega⟩
  | .inr (.inl j) => ⟨n₁ + n₂ + 1 - j, by omega⟩
  | .inr (.inr _) => ⟨n₁ + n₂ + 2, by omega⟩

theorem annulusVertex_bijective (n₁ n₂ : ℕ) : Function.Bijective (annulusVertex n₁ n₂) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp; omega⟩
  rintro (x | x | x) (y | y | y) h <;>
    simp only [annulusVertex, Fin.mk.injEq] at h <;> simp <;> omega

/-- The arrows of the quiver of the annulus between the vertices of the diagram. -/
def annulusArrows (n₁ n₂ : ℕ) :
    Fin n₁ ⊕ Fin (n₂ + 2) ⊕ Unit → Fin n₁ ⊕ Fin (n₂ + 2) ⊕ Unit → ℕ
  | .inl i, .inl j => if i.val = j + 1 then 1 else 0
  | .inl i, .inr (.inl j) => if i.val + j = 0 then 2 else 0
  | .inr (.inl j), .inl i => if i.val + j = 1 then 1 else 0
  | .inr (.inl i), .inr (.inl j) => if j.val = i + 1 then 1 else 0
  | .inr (.inl i), .inr (.inr _) => if i.val = n₂ then 1 else 0
  | _, _ => 0

theorem puncturedAnnulusDiagram_vertex (n₁ n₂ : ℕ) [NeZero n₁] [NeZero n₂] (x y) :
    ClusterAlgebra.puncturedAnnulusDiagram n₁ n₂ (annulusVertex n₁ n₂ x) (annulusVertex n₁ n₂ y) =
      annulusArrows n₁ n₂ x y := by
  have h1 := NeZero.pos n₁
  have h2 := NeZero.pos n₂
  rcases x with x | x | x <;> rcases y with y | y | y <;>
    simp only [annulusVertex, ClusterAlgebra.puncturedAnnulusDiagram, annulusArrows,
      Matrix.of_apply, or_true, and_true] <;>
    split_ifs <;> first | rfl | omega

/-- **The once-punctured annulus.**  The quiver of the proofs is a quiver of the official
diagram. -/
theorem isQuiverOfDiagram_puncturedAnnulusDiagram (n₁ n₂ : ℕ) [NeZero n₁] [NeZero n₂] :
    IsQuiverOfDiagram (puncturedAnnulusDiagram n₁ n₂)
      (arrowMatrix (ClusterAlgebra.puncturedAnnulusDiagram n₁ n₂)) := by
  refine isQuiverOfDiagram_arrowMatrix (.ofBijective _ (annulusVertex_bijective n₁ n₂))
    (Sum.elim (fun i => -(i : ℤ)) (Sum.elim (fun j => (j : ℤ) + 1) fun _ => n₂ + 2))
    (puncturedAnnulusDiagram_vertex n₁ n₂) ?_ ?_
  · rintro (x | x | x) (y | y | y) <;>
      simp only [annulusArrows, puncturedAnnulusDiagram, pathEdges, endEdges] <;>
      split_ifs <;> omega
  · rintro (x | x | x) (y | y | y) <;>
      simp only [annulusArrows, Sum.elim_inl, Sum.elim_inr] <;>
      first | split_ifs <;> omega | omega

/-! ### The pair of pants -/

/-- The numbers of the vertices in the quiver of the pair of pants. -/
def pantsVertex (n₁ n₂ n₃ : ℕ) : Fin n₁ ⊕ Fin (n₂ + 3) ⊕ Fin n₃ → Fin (n₁ + n₂ + n₃ + 3)
  | .inl i => ⟨n₁ - 1 - i, by omega⟩
  | .inr (.inl j) => ⟨n₁ + n₂ + 2 - j, by omega⟩
  | .inr (.inr k) => ⟨n₁ + n₂ + 2 + n₃ - k, by omega⟩

theorem pantsVertex_bijective (n₁ n₂ n₃ : ℕ) : Function.Bijective (pantsVertex n₁ n₂ n₃) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp; omega⟩
  rintro (x | x | x) (y | y | y) h <;>
    simp only [pantsVertex, Fin.mk.injEq] at h <;> simp <;> omega

/-- The arrows of the quiver of the pair of pants between the vertices of the diagram. -/
def pantsArrows (n₁ n₂ n₃ : ℕ) :
    Fin n₁ ⊕ Fin (n₂ + 3) ⊕ Fin n₃ → Fin n₁ ⊕ Fin (n₂ + 3) ⊕ Fin n₃ → ℕ
  | .inl i, .inl j => if i.val = j + 1 then 1 else 0
  | .inl i, .inr (.inl j) => if i.val + j = 0 then 2 else 0
  | .inr (.inl j), .inl i => if i.val + j = 1 then 1 else 0
  | .inr (.inl i), .inr (.inl j) =>
    if j.val = i + 1 ∧ j.val < n₂ + 2 ∨ i.val = n₂ + 2 ∧ j.val = n₂ + 1 then 1 else 0
  | .inr (.inl j), .inr (.inr k) => if j.val = n₂ + 1 + k then 1 else 0
  | .inr (.inr k), .inr (.inl j) => if j.val = n₂ + 2 + k then 2 else 0
  | .inr (.inr i), .inr (.inr j) => if i.val = j + 1 then 1 else 0
  | _, _ => 0

theorem pantsDiagram_vertex (n₁ n₂ n₃ : ℕ) [NeZero n₁] [NeZero n₂] [NeZero n₃] (x y) :
    ClusterAlgebra.pantsDiagram n₁ n₂ n₃ (pantsVertex n₁ n₂ n₃ x) (pantsVertex n₁ n₂ n₃ y) =
      pantsArrows n₁ n₂ n₃ x y := by
  have h1 := NeZero.pos n₁
  have h3 := NeZero.pos n₃
  rcases x with x | x | x <;> rcases y with y | y | y <;>
    simp only [pantsVertex, ClusterAlgebra.pantsDiagram, pantsArrows, Matrix.of_apply]
  · rw [if_neg (by omega)]
    exact if_congr ⟨fun h => by omega, fun h => .inl (by omega)⟩ rfl rfl
  · by_cases h : x.val + y = 0
    · rw [if_pos (.inl (by omega)), if_pos h]
    · rw [if_neg (by omega), if_neg (by omega), if_neg h]
  · rw [if_neg (by omega), if_neg (by omega)]
  · rw [if_neg (by omega)]
    refine if_congr ⟨fun h => by omega, fun h => ?_⟩ rfl rfl
    by_cases hx : x.val = 0
    · exact .inr (.inl (by omega))
    · exact .inr (.inr (.inl (by omega)))
  · rw [if_neg (by omega)]
    refine if_congr ⟨fun h => by omega, fun h => ?_⟩ rfl rfl
    rcases h with h | h
    · exact .inr (.inr (.inr (.inl (by omega))))
    · exact .inr (.inr (.inr (.inr (.inl (by omega)))))
  · rw [if_neg (by omega)]
    refine if_congr ⟨fun h => by omega, fun h => ?_⟩ rfl rfl
    by_cases hy : y.val = 0
    · exact .inr (.inr (.inr (.inr (.inr (.inl (by omega))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (by omega)))))))
  · rw [if_neg (by omega), if_neg (by omega)]
  · by_cases h : y.val = n₂ + 2 + x
    · rw [if_pos (.inr (by omega)), if_pos h]
    · rw [if_neg (by omega), if_neg (by omega), if_neg h]
  · rw [if_neg (by omega)]
    exact if_congr ⟨fun h => by omega, fun h =>
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (by omega)))))))⟩ rfl rfl

/-- **The pair of pants.**  The quiver of the proofs is a quiver of the official diagram. -/
theorem isQuiverOfDiagram_pantsDiagram (n₁ n₂ n₃ : ℕ) [NeZero n₁] [NeZero n₂] [NeZero n₃] :
    IsQuiverOfDiagram (pantsDiagram n₁ n₂ n₃)
      (arrowMatrix (ClusterAlgebra.pantsDiagram n₁ n₂ n₃)) := by
  refine isQuiverOfDiagram_arrowMatrix (.ofBijective _ (pantsVertex_bijective n₁ n₂ n₃))
    (Sum.elim (fun i => -(i : ℤ)) (Sum.elim
      (fun j => if j.val = n₂ + 2 then (n₂ : ℤ) + 1 else j + 1) fun k => n₂ + 3 - (k : ℤ)))
    (pantsDiagram_vertex n₁ n₂ n₃) ?_ ?_
  · rintro (x | x | x) (y | y | y) <;>
      simp only [pantsArrows, pantsDiagram, pathEdges, endEdges, Fin.val_rev] <;>
      split_ifs <;> omega
  · rintro (x | x | x) (y | y | y) <;>
      simp only [pantsArrows, Sum.elim_inl, Sum.elim_inr] <;>
      first | split_ifs <;> omega | omega

end Published3.Links.AnnulusAndPants
