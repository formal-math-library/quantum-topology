import Canon.Cluster.DonaldsonThomas
import Canon.Cluster.XMutationRun
import Canon.Lemmas.Cluster.MutationFinite.Basic

/-!
# Seeds with frozen indices and their exchangeable blocks

For a matrix `η` on `J` that is skew-symmetric in the pairs that meet the set `ex` of exchangeable
indices, mutations in `ex` keep this property, and on the indices in `ex` they are the mutations
of the block of `η` on `ex`, for the matrices and for both kinds of Poisson coordinates.

## Main statements

* `GarsideBaxter.DonaldsonThomas.foldl_matrixMutation_skew_of_mem`: the pairs that meet `ex` stay
  skew-symmetric.
* `GarsideBaxter.DonaldsonThomas.submatrix_foldl_matrixMutation`,
  `GarsideBaxter.DonaldsonThomas.tropicalXRun_comp`,
  `GarsideBaxter.DonaldsonThomas.xMutationRun_comp`: the restrictions to the block, the image
  of an injective map.
-/

open Cluster

namespace GarsideBaxter.DonaldsonThomas

variable {J : Type*} [DecidableEq J] {ex : Finset J} {η : Matrix J J ℤ}

omit [DecidableEq J] in
/-- An exchangeable diagonal entry vanishes. -/
theorem apply_self_eq_zero_of_mem (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i) (k : ex) :
    η k.1 k.1 = 0 := by
  have := hη k.1 k.2 k.1
  omega

/-- A mutation in `ex` keeps the skew symmetry of the pairs that meet `ex`. -/
theorem matrixMutation_skew_of_mem (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i) (k : ex) :
    ∀ i ∈ ex, ∀ j, matrixMutation id η k.1 i j = -matrixMutation id η k.1 j i := by
  intro i hi j
  by_cases h : i = k.1 ∨ j = k.1
  · rw [matrixMutation_of_eq id η k.1 i j h, matrixMutation_of_eq id η k.1 j i h.symm, hη i hi j]
  · rw [not_or] at h
    rw [matrixMutation_of_ne id η k.1 i j h.1 h.2, matrixMutation_of_ne id η k.1 j i h.2 h.1]
    simp only [id]
    rw [hη i hi j, hη k.1 k.2 j, hη i hi k.1, neg_neg]
    ring

/-- A run in `ex` keeps the skew symmetry of the pairs that meet `ex`. -/
theorem foldl_matrixMutation_skew_of_mem (ks : List ex) :
    ∀ {η : Matrix J J ℤ}, (∀ i ∈ ex, ∀ j, η i j = -η j i) →
      ∀ i ∈ ex, ∀ j, (ks.map Subtype.val).foldl (matrixMutation id) η i j =
        -(ks.map Subtype.val).foldl (matrixMutation id) η j i := by
  induction ks with
  | nil => exact fun h => h
  | cons k ks ih => exact fun h => ih (matrixMutation_skew_of_mem h k)

section Block

variable {κ : Type*} [DecidableEq κ] {e : κ → J}

/-- The block of a mutated matrix. -/
theorem submatrix_matrixMutation_comp (he : Function.Injective e) (η : Matrix J J ℤ) (k : κ) :
    (matrixMutation id η (e k)).submatrix e e = matrixMutation id (η.submatrix e e) k :=
  Cluster.Quiv.submatrix_matrixMutation ⟨e, he⟩ η k

/-- **The block of the matrix after a run in the block is the run of the block.** -/
theorem submatrix_foldl_matrixMutation (he : Function.Injective e) (η : Matrix J J ℤ)
    (ks : List κ) :
    ((ks.map e).foldl (matrixMutation id) η).submatrix e e =
      ks.foldl (matrixMutation id) (η.submatrix e e) := by
  induction ks generalizing η with
  | nil => rfl
  | cons k ks ih =>
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, ih, submatrix_matrixMutation_comp he]

/-- **On the block a tropical run in the block is the tropical run of the block.** -/
theorem tropicalXRun_comp (he : Function.Injective e) (η : Matrix J J ℤ) (ks : List κ)
    (v : J → ℤ) (i : κ) :
    tropicalXRun η (ks.map e) v (e i) = tropicalXRun (η.submatrix e e) ks (v ∘ e) i := by
  induction ks generalizing η v with
  | nil => rfl
  | cons k ks ih =>
    rw [List.map_cons, tropicalXRun, tropicalXRun, ih, submatrix_matrixMutation_comp he]
    congr 1
    funext l
    by_cases h : l = k
    · simp [tropicalXMutation, h]
    · simp [tropicalXMutation, h, he.ne h]

/-- **On the block a run of Poisson mutations in the block is the run of the block.** -/
theorem xMutationRun_comp {K : Type*} [Field K] (he : Function.Injective e) (η : Matrix J J ℤ)
    (ks : List κ) (x : J → K) (i : κ) :
    xMutationRun η (ks.map e) x (e i) = xMutationRun (η.submatrix e e) ks (x ∘ e) i := by
  induction ks generalizing η x with
  | nil => rfl
  | cons k ks ih =>
    rw [List.map_cons, xMutationRun, xMutationRun, ih, submatrix_matrixMutation_comp he]
    congr 1
    funext l
    by_cases h : l = k
    · simp [xMutationValue, h]
    · simp [xMutationValue, h, he.ne h]

end Block

end GarsideBaxter.DonaldsonThomas
