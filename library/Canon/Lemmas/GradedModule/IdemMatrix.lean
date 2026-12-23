import Canon.Lemmas.GradedModule.IdemModule
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Matrix.Block

/-!
# Calculus of homogeneous idempotent matrices

For a `ℤ`-graded ring `A`, two homogeneous idempotent matrices `p`, `p'` (with shifts `d`, `d'`)
cut out isomorphic graded modules exactly when `p = u * v` and `p' = v * u` for homogeneous
matrices `u`, `v` (`IdemModule.Equivalent`).  This file shows that this relation is an
equivalence relation on homogeneous idempotents and that it is compatible with the operations
from which maps between graded Grothendieck groups are built: reindexing, block sums, entrywise
images under graded ring homomorphisms, Kronecker products along a graded bimultiplicative map,
and the transpose twisted by a graded anti-automorphism.
-/

open Matrix

namespace IdemModule

section Equivalent

variable {A : Type*} [Ring A] {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℤ → σ)
variable {ι ι' ι'' : Type*} [Fintype ι] [Fintype ι'] [Fintype ι'']

/-- Two matrices `p`, `p'` with shifts `d`, `d'` are equivalent when `p = u * v` and
`p' = v * u` for homogeneous matrices `u`, `v`.  For homogeneous idempotents this says that the
graded modules they cut out are isomorphic. -/
def Equivalent (d : ι → ℤ) (p : Matrix ι ι A) (d' : ι' → ℤ) (p' : Matrix ι' ι' A) : Prop :=
  ∃ (u : Matrix ι ι' A) (v : Matrix ι' ι A), IsHomog 𝒜 d d' u ∧ IsHomog 𝒜 d' d v ∧
    u * v = p ∧ v * u = p'

variable {𝒜}

omit [AddSubgroupClass σ A] in
theorem Equivalent.symm {d : ι → ℤ} {p : Matrix ι ι A} {d' : ι' → ℤ} {p' : Matrix ι' ι' A}
    (h : Equivalent 𝒜 d p d' p') : Equivalent 𝒜 d' p' d p := by
  obtain ⟨u, v, hu, hv, huv, hvu⟩ := h
  exact ⟨v, u, hv, hu, hvu, huv⟩

omit [AddSubgroupClass σ A] in
theorem Equivalent.refl {d : ι → ℤ} {p : Matrix ι ι A} (hp : p * p = p)
    (hhp : IsHomog 𝒜 d d p) : Equivalent 𝒜 d p d p :=
  ⟨p, p, hhp, hhp, hp, hp⟩

theorem Equivalent.trans [SetLike.GradedMonoid 𝒜] {d : ι → ℤ} {p : Matrix ι ι A} {d' : ι' → ℤ}
    {p' : Matrix ι' ι' A} {d'' : ι'' → ℤ} {p'' : Matrix ι'' ι'' A} (hp : p * p = p)
    (hp'' : p'' * p'' = p'') (h : Equivalent 𝒜 d p d' p') (h' : Equivalent 𝒜 d' p' d'' p'') :
    Equivalent 𝒜 d p d'' p'' := by
  obtain ⟨u, v, hu, hv, huv, hvu⟩ := h
  obtain ⟨u', v', hu', hv', huv', hvu'⟩ := h'
  refine ⟨u * u', v' * v, hu.mul 𝒜 hu', hv'.mul 𝒜 hv, ?_, ?_⟩
  · calc u * u' * (v' * v) = u * (u' * v') * v := by simp only [Matrix.mul_assoc]
      _ = u * v * (u * v) := by rw [huv', ← hvu]; simp only [Matrix.mul_assoc]
      _ = p := by rw [huv, hp]
  · calc v' * v * (u * u') = v' * (v * u) * u' := by simp only [Matrix.mul_assoc]
      _ = v' * u' * (v' * u') := by rw [hvu, ← huv']; simp only [Matrix.mul_assoc]
      _ = p'' := by rw [hvu', hp'']

/-- Equivalent homogeneous idempotents cut out isomorphic graded modules. -/
theorem Equivalent.exists_equiv [SetLike.GradedMonoid 𝒜] {d : ι → ℤ} {p : Matrix ι ι A}
    {d' : ι' → ℤ} {p' : Matrix ι' ι' A} (hp : p * p = p) (hp' : p' * p' = p')
    (h : Equivalent 𝒜 d p d' p') :
    ∃ e : carrier p ≃ₗ[A] carrier p', ∀ (m : ℤ) (w : carrier p),
      w ∈ piece 𝒜 d p m ↔ e w ∈ piece 𝒜 d' p' m := by
  obtain ⟨u, v, hu, hv, huv, hvu⟩ := h
  exact ⟨equivOfMatrices hp hp' u v huv hvu,
    equivOfMatrices_mem_piece_iff 𝒜 hp hp' huv hvu hu hv⟩

/-- Homogeneous idempotents that cut out isomorphic graded modules are equivalent. -/
theorem Equivalent.of_equiv [DecidableEq ι] [DecidableEq ι'] {d : ι → ℤ} {p : Matrix ι ι A}
    {d' : ι' → ℤ} {p' : Matrix ι' ι' A} (hp : p * p = p) (hhp : IsHomog 𝒜 d d p)
    (hp' : p' * p' = p') (hhp' : IsHomog 𝒜 d' d' p') (e : carrier p ≃ₗ[A] carrier p')
    (he : ∀ (m : ℤ) (w : carrier p), w ∈ piece 𝒜 d p m ↔ e w ∈ piece 𝒜 d' p' m) :
    Equivalent 𝒜 d p d' p' :=
  exists_matrices_of_equiv 𝒜 hp hhp hp' hhp' e he

end Equivalent

section Reindex

variable {A : Type*} [Ring A] {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : ℤ → σ}
variable {ι ι' κ κ' : Type*} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

omit [Ring A] [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [AddSubgroupClass σ A] in
/-- Homogeneity is preserved by reindexing rows and columns together with their shifts. -/
theorem IsHomog.submatrix {d : ι → ℤ} {d' : ι' → ℤ} {u : Matrix ι ι' A} (hu : IsHomog 𝒜 d d' u)
    (f : κ → ι) (g : κ' → ι') : IsHomog 𝒜 (d ∘ f) (d' ∘ g) (u.submatrix f g) :=
  fun i j => hu (f i) (g j)

omit [AddSubgroupClass σ A] in
/-- Reindexing a homogeneous idempotent along a bijection of the index type gives an
equivalent one. -/
theorem Equivalent.reindex {d : ι → ℤ} {p : Matrix ι ι A} (hp : p * p = p)
    (hhp : IsHomog 𝒜 d d p) (e : ι ≃ κ) :
    Equivalent 𝒜 d p (d ∘ e.symm) (Matrix.reindex e e p) := by
  refine ⟨p.submatrix id e.symm, p.submatrix e.symm id, hhp.submatrix id e.symm,
    hhp.submatrix e.symm id, ?_, ?_⟩
  · rw [Matrix.submatrix_mul_equiv, hp, Matrix.submatrix_id_id]
  · have h := Matrix.submatrix_mul p p e.symm (id : ι → ι) e.symm Function.bijective_id
    rw [← h, hp]
    rfl

end Reindex

section Blocks

variable {A : Type*} [Ring A] {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : ℤ → σ}
variable {ι ι' κ κ' : Type*} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

/-- Block sums of equivalent matrices are equivalent. -/
theorem Equivalent.fromBlocks {d : ι → ℤ} {p : Matrix ι ι A} {d' : ι' → ℤ}
    {p' : Matrix ι' ι' A} {e : κ → ℤ} {q : Matrix κ κ A} {e' : κ' → ℤ} {q' : Matrix κ' κ' A}
    (h : Equivalent 𝒜 d p d' p') (h' : Equivalent 𝒜 e q e' q') :
    Equivalent 𝒜 (Sum.elim d e) (Matrix.fromBlocks p 0 0 q) (Sum.elim d' e')
      (Matrix.fromBlocks p' 0 0 q') := by
  obtain ⟨u, v, hu, hv, huv, hvu⟩ := h
  obtain ⟨u', v', hu', hv', huv', hvu'⟩ := h'
  refine ⟨Matrix.fromBlocks u 0 0 u', Matrix.fromBlocks v 0 0 v', ?_, ?_, ?_, ?_⟩
  · rintro (i | i) (j | j)
    · exact hu i j
    · exact zero_mem _
    · exact zero_mem _
    · exact hu' i j
  · rintro (i | i) (j | j)
    · exact hv i j
    · exact zero_mem _
    · exact zero_mem _
    · exact hv' i j
  · rw [Matrix.fromBlocks_multiply]
    simp [huv, huv']
  · rw [Matrix.fromBlocks_multiply]
    simp [hvu, hvu']

end Blocks

section Kronecker

variable {B B' A : Type*} [Ring B] [Ring B'] [Ring A]
variable {σ σ' τ : Type*} [SetLike σ B] [SetLike σ' B'] [SetLike τ A] [AddSubgroupClass τ A]
variable {ℬ : ℤ → σ} {ℬ' : ℤ → σ'} {𝒜 : ℤ → τ}
variable {ι ι' κ κ' μ μ' : Type*}

/-- The Kronecker product of two matrices along a biadditive map `j`: the entry at
`((i, i'), (k, k'))` is `j (u i k) (u' i' k')`. -/
def kron (j : B →+ B' →+ A) (u : Matrix ι κ B) (u' : Matrix ι' κ' B') :
    Matrix (ι × ι') (κ × κ') A :=
  Matrix.kroneckerMap (fun a b => j a b) u u'

theorem kron_apply (j : B →+ B' →+ A) (u : Matrix ι κ B) (u' : Matrix ι' κ' B') (x : ι × ι')
    (y : κ × κ') : kron j u u' x y = j (u x.1 y.1) (u' x.2 y.2) := rfl

/-- The shifts of a Kronecker product: the sum of the shifts of the factors. -/
def prodShift (d : ι → ℤ) (d' : ι' → ℤ) : ι × ι' → ℤ := fun x => d x.1 + d' x.2

/-- The Kronecker product along a multiplicative map is multiplicative. -/
theorem kron_mul [Fintype κ] [Fintype κ'] (j : B →+ B' →+ A)
    (hj : ∀ a a' b b', j (a * a') (b * b') = j a b * j a' b') (u : Matrix ι κ B)
    (v : Matrix κ μ B) (u' : Matrix ι' κ' B') (v' : Matrix κ' μ' B') :
    kron j (u * v) (u' * v') = kron j u u' * kron j v v' := by
  ext ⟨i, i'⟩ ⟨k, k'⟩
  change j (∑ a, u i a * v a k) (∑ b, u' i' b * v' b k') =
    ∑ x : κ × κ', j (u i x.1) (u' i' x.2) * j (v x.1 k) (v' x.2 k')
  have h1 : j (∑ a, u i a * v a k) = ∑ a, j (u i a * v a k) := map_sum j _ _
  rw [Fintype.sum_prod_type, h1, AddMonoidHom.finsetSum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun b _ => hj _ _ _ _

omit [AddSubgroupClass τ A] in
/-- The Kronecker product of homogeneous matrices along a map that adds degrees is
homogeneous for the summed shifts. -/
theorem IsHomog.kron {j : B →+ B' →+ A}
    (hdeg : ∀ (m n : ℤ) (a : B) (b : B'), a ∈ ℬ m → b ∈ ℬ' n → j a b ∈ 𝒜 (m + n))
    {d : ι → ℤ} {e : κ → ℤ} {d' : ι' → ℤ} {e' : κ' → ℤ} {u : Matrix ι κ B}
    {u' : Matrix ι' κ' B'} (hu : IsHomog ℬ d e u) (hu' : IsHomog ℬ' d' e' u') :
    IsHomog 𝒜 (prodShift d d') (prodShift e e') (kron j u u') := by
  intro x y
  have h : prodShift d d' x - prodShift e e' y = (d x.1 - e y.1) + (d' x.2 - e' y.2) := by
    simp only [prodShift]; ring
  rw [h]
  exact hdeg _ _ _ _ (hu x.1 y.1) (hu' x.2 y.2)

omit [AddSubgroupClass τ A] in
/-- Kronecker products of equivalent matrices are equivalent. -/
theorem Equivalent.kron [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] {j : B →+ B' →+ A}
    (hj : ∀ a a' b b', j (a * a') (b * b') = j a b * j a' b')
    (hdeg : ∀ (m n : ℤ) (a : B) (b : B'), a ∈ ℬ m → b ∈ ℬ' n → j a b ∈ 𝒜 (m + n))
    {d : ι → ℤ} {p : Matrix ι ι B} {e : κ → ℤ} {q : Matrix κ κ B} {d' : ι' → ℤ}
    {p' : Matrix ι' ι' B'} {e' : κ' → ℤ} {q' : Matrix κ' κ' B'}
    (h : Equivalent ℬ d p e q) (h' : Equivalent ℬ' d' p' e' q') :
    Equivalent 𝒜 (prodShift d d') (IdemModule.kron j p p') (prodShift e e')
      (IdemModule.kron j q q') := by
  obtain ⟨u, v, hu, hv, huv, hvu⟩ := h
  obtain ⟨u', v', hu', hv', huv', hvu'⟩ := h'
  refine ⟨IdemModule.kron j u u', IdemModule.kron j v v', hu.kron hdeg hu', hv.kron hdeg hv',
    ?_, ?_⟩
  · rw [← kron_mul j hj, huv, huv']
  · rw [← kron_mul j hj, hvu, hvu']

/-- The Kronecker product of a block sum with a matrix is, after reindexing, the block sum of
the Kronecker products. -/
theorem kron_fromBlocks_left (j : B →+ B' →+ A) (p : Matrix ι ι B) (q : Matrix κ κ B)
    (p' : Matrix ι' ι' B') :
    Matrix.reindex (Equiv.sumProdDistrib ι κ ι') (Equiv.sumProdDistrib ι κ ι')
        (kron j (Matrix.fromBlocks p 0 0 q) p') =
      Matrix.fromBlocks (kron j p p') 0 0 (kron j q p') := by
  ext (⟨i, i'⟩ | ⟨i, i'⟩) (⟨k, k'⟩ | ⟨k, k'⟩) <;> simp [kron_apply, Equiv.sumProdDistrib]

/-- The Kronecker product of a matrix with a block sum is, after reindexing, the block sum of
the Kronecker products. -/
theorem kron_fromBlocks_right (j : B →+ B' →+ A) (p : Matrix ι ι B) (p' : Matrix ι' ι' B')
    (q' : Matrix κ' κ' B') :
    Matrix.reindex (Equiv.prodSumDistrib ι ι' κ') (Equiv.prodSumDistrib ι ι' κ')
        (kron j p (Matrix.fromBlocks p' 0 0 q')) =
      Matrix.fromBlocks (kron j p p') 0 0 (kron j p q') := by
  ext (⟨i, i'⟩ | ⟨i, i'⟩) (⟨k, k'⟩ | ⟨k, k'⟩) <;> simp [kron_apply, Equiv.prodSumDistrib]

omit [Ring B] [Ring B'] [Ring A] [SetLike σ B] [SetLike σ' B'] [SetLike τ A]
  [AddSubgroupClass τ A] in
theorem prodShift_sum_elim_left (d : ι → ℤ) (e : κ → ℤ) (d' : ι' → ℤ) :
    prodShift (Sum.elim d e) d' ∘ (Equiv.sumProdDistrib ι κ ι').symm =
      Sum.elim (prodShift d d') (prodShift e d') := by
  ext (⟨i, i'⟩ | ⟨i, i'⟩) <;> simp [prodShift, Equiv.sumProdDistrib]

omit [Ring B] [Ring B'] [Ring A] [SetLike σ B] [SetLike σ' B'] [SetLike τ A]
  [AddSubgroupClass τ A] in
theorem prodShift_sum_elim_right (d : ι → ℤ) (d' : ι' → ℤ) (e' : κ' → ℤ) :
    prodShift d (Sum.elim d' e') ∘ (Equiv.prodSumDistrib ι ι' κ').symm =
      Sum.elim (prodShift d d') (prodShift d e') := by
  ext (⟨i, i'⟩ | ⟨i, i'⟩) <;> simp [prodShift, Equiv.prodSumDistrib]

end Kronecker

section Map

variable {B A : Type*} [Ring B] [Ring A]
variable {σ τ : Type*} [SetLike σ B] [SetLike τ A]
variable {ℬ : ℤ → σ} {𝒜 : ℤ → τ}
variable {ι κ μ : Type*}

/-- The entrywise image of a product of matrices under an additive multiplicative map (which
need not preserve `1`) is the product of the images. -/
theorem map_mul_of_mul [Fintype κ] (φ : B →+ A) (hφ : ∀ a b, φ (a * b) = φ a * φ b)
    (u : Matrix ι κ B) (v : Matrix κ μ B) : (u * v).map φ = u.map φ * v.map φ := by
  ext i k
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, hφ]

omit [Ring B] [Ring A] in
/-- The entrywise image of a homogeneous matrix under a degree-preserving map is
homogeneous. -/
theorem IsHomog.map {φ : B → A} (hdeg : ∀ (m : ℤ) (a : B), a ∈ ℬ m → φ a ∈ 𝒜 m) {d : ι → ℤ}
    {e : κ → ℤ} {u : Matrix ι κ B} (hu : IsHomog ℬ d e u) : IsHomog 𝒜 d e (u.map φ) :=
  fun i j => hdeg _ _ (hu i j)

/-- Entrywise images of equivalent matrices under a degree-preserving additive multiplicative
map are equivalent. -/
theorem Equivalent.map [Fintype ι] [Fintype κ] (φ : B →+ A)
    (hφ : ∀ a b, φ (a * b) = φ a * φ b) (hdeg : ∀ (m : ℤ) (a : B), a ∈ ℬ m → φ a ∈ 𝒜 m)
    {d : ι → ℤ} {p : Matrix ι ι B} {e : κ → ℤ} {q : Matrix κ κ B} (h : Equivalent ℬ d p e q) :
    Equivalent 𝒜 d (p.map φ) e (q.map φ) := by
  obtain ⟨u, v, hu, hv, huv, hvu⟩ := h
  refine ⟨u.map φ, v.map φ, hu.map hdeg, hv.map hdeg, ?_, ?_⟩
  · rw [← map_mul_of_mul φ hφ, huv]
  · rw [← map_mul_of_mul φ hφ, hvu]

/-- The entrywise image of a block sum is the block sum of the images. -/
theorem map_fromBlocks (φ : B →+ A) (p : Matrix ι ι B) (q : Matrix κ κ B) :
    (Matrix.fromBlocks p 0 0 q).map φ = Matrix.fromBlocks (p.map φ) 0 0 (q.map φ) := by
  rw [Matrix.fromBlocks_map]
  simp

end Map

section Dual

variable {A : Type*} [Ring A] {τ : Type*} [SetLike τ A] {𝒜 : ℤ → τ}
variable {ι κ μ : Type*}

/-- The transpose of a matrix, with an additive map `ψ` applied to the entries.  For an
anti-multiplicative `ψ` this reverses products. -/
def dual (ψ : A →+ A) (u : Matrix ι κ A) : Matrix κ ι A := (u.map ψ)ᵀ

theorem dual_apply (ψ : A →+ A) (u : Matrix ι κ A) (k : κ) (i : ι) : dual ψ u k i = ψ (u i k) :=
  rfl

/-- The twisted transpose along an anti-multiplicative map reverses products. -/
theorem dual_mul [Fintype κ] (ψ : A →+ A) (hψ : ∀ a b, ψ (a * b) = ψ b * ψ a)
    (u : Matrix ι κ A) (v : Matrix κ μ A) : dual ψ (u * v) = dual ψ v * dual ψ u := by
  ext k i
  simp only [dual_apply, Matrix.mul_apply, map_sum, hψ]

/-- The twisted transpose of a homogeneous matrix is homogeneous for the negated shifts. -/
theorem IsHomog.dual {ψ : A →+ A} (hdeg : ∀ (m : ℤ) (a : A), a ∈ 𝒜 m → ψ a ∈ 𝒜 m)
    {d : ι → ℤ} {e : κ → ℤ} {u : Matrix ι κ A} (hu : IsHomog 𝒜 d e u) :
    IsHomog 𝒜 (-e) (-d) (IdemModule.dual ψ u) := by
  intro k i
  have h : (-e) k - (-d) i = d i - e k := by simp only [Pi.neg_apply]; ring
  rw [h]
  exact hdeg _ _ (hu i k)

/-- Twisted transposes of equivalent matrices are equivalent, with negated shifts. -/
theorem Equivalent.dual [Fintype ι] [Fintype κ] (ψ : A →+ A)
    (hψ : ∀ a b, ψ (a * b) = ψ b * ψ a) (hdeg : ∀ (m : ℤ) (a : A), a ∈ 𝒜 m → ψ a ∈ 𝒜 m)
    {d : ι → ℤ} {p : Matrix ι ι A} {e : κ → ℤ} {q : Matrix κ κ A} (h : Equivalent 𝒜 d p e q) :
    Equivalent 𝒜 (-d) (IdemModule.dual ψ p) (-e) (IdemModule.dual ψ q) := by
  obtain ⟨u, v, hu, hv, huv, hvu⟩ := h
  refine ⟨IdemModule.dual ψ v, IdemModule.dual ψ u, hv.dual hdeg, hu.dual hdeg, ?_, ?_⟩
  · rw [← dual_mul ψ hψ, huv]
  · rw [← dual_mul ψ hψ, hvu]

/-- The twisted transpose of a block sum is the block sum of the twisted transposes. -/
theorem dual_fromBlocks (ψ : A →+ A) (p : Matrix ι ι A) (q : Matrix κ κ A) :
    dual ψ (Matrix.fromBlocks p 0 0 q) = Matrix.fromBlocks (dual ψ p) 0 0 (dual ψ q) := by
  ext (i | i) (k | k) <;> simp [dual_apply]

end Dual

end IdemModule
