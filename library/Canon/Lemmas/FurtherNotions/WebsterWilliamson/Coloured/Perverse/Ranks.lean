import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Perverse.Points
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.Corners

/-!
# The dimension of the strata of given ranks

A square matrix whose rank is the size of an invertible block is given by the rows and columns of
this block. So the matrices of size `m` and rank `a` have the codimension `(m - a) ^ 2`.

## Main results

* `Matrix.apply_mem_of_rank_le`: the other entries of such a matrix.
* `WebsterWilliamson.blockSubgroup.trdeg_range_add_le`: the transcendence degree of a point with
  given ranks.
-/

open Cardinal IntermediateField Matrix FurtherNotions.WebsterWilliamson

/-- The inverse of a matrix with entries in a subfield. -/
theorem Matrix.inv_apply_mem {L n : Type*} [Field L] [Fintype n] [DecidableEq n] (K : Subfield L)
    {M : Matrix n n L} (hM : ∀ i j, M i j ∈ K) (i j : n) : M⁻¹ i j ∈ K := by
  let M' : Matrix n n K := .of fun i j ↦ ⟨M i j, hM i j⟩
  have h : M = K.subtype.mapMatrix M' := rfl
  rw [inv_def, Ring.inverse_eq_inv', h, ← RingHom.map_det, ← RingHom.map_adjugate, ← map_inv₀]
  exact (M'.det⁻¹ * M'.adjugate i j).2

/-- The product of matrices with entries in a subfield. -/
theorem Matrix.mul_apply_mem {L l m n : Type*} [Field L] [Fintype m] (K : Subfield L)
    {M : Matrix l m L} (hM : ∀ i j, M i j ∈ K) {M' : Matrix m n L} (hM' : ∀ i j, M' i j ∈ K) (i : l)
    (j : n) : (M * M') i j ∈ K := by
  rw [mul_apply]
  exact sum_mem fun p _ ↦ mul_mem (hM i p) (hM' p j)

/-- The product of a matrix and a vector with entries in a subfield. -/
theorem Matrix.mulVec_mem {L m n : Type*} [Field L] [Fintype n] (K : Subfield L) {M : Matrix m n L}
    (hM : ∀ i j, M i j ∈ K) {v : n → L} (hv : ∀ j, v j ∈ K) (i : m) : (M *ᵥ v) i ∈ K := by
  rw [mulVec, dotProduct]
  exact sum_mem fun j _ ↦ mul_mem (hM i j) (hv j)

/-- If the rank of a matrix is the size of an invertible block, then a subfield contains its
entries if it contains those in the rows and columns of the block. -/
theorem Matrix.apply_mem_of_rank_le {L m n : Type*} [Field L] [Finite m] [Fintype n]
    {M : Matrix m n L} {a : ℕ} {r : Fin a → m} {s : Fin a → n} (h : IsUnit (M.submatrix r s))
    (ha : M.rank ≤ a) {K : Subfield L} (hr : ∀ i j, M (r i) j ∈ K) (hs : ∀ i j, M i (s j) ∈ K)
    (i : m) (j : n) : M i j ∈ K := by
  have h₁ := borderedMinor_eq_zero h ha i j
  have h₂ : (M.submatrix r s).det ≠ 0 := ((isUnit_iff_isUnit_det _).1 h).ne_zero
  have h₃ : M i j = (fun l ↦ M i (s l)) ⬝ᵥ (M.submatrix r s)⁻¹ *ᵥ fun l ↦ M (r l) j := by
    rw [borderedMinor, sub_eq_zero] at h₁
    rw [inv_def, Ring.inverse_eq_inv', smul_mulVec, dotProduct_smul, ← h₁, smul_eq_mul,
      inv_mul_cancel_left₀ h₂]
  rw [h₃]
  exact sum_mem fun l _ ↦ mul_mem (hs _ _) (mulVec_mem K
    (inv_apply_mem K (M := M.submatrix r s) fun _ _ ↦ hs _ _) (fun l' ↦ hr l' j) l)

namespace WebsterWilliamson.blockSubgroup

variable {N : ℕ} {ι : Type} [Fintype ι] {b : ι → Fin N → Fin N} {k L : Type} [Field k] [Field L]
  [Algebra k L]

/-- A field contains the values of the functions at a point, if it contains the coordinates. -/
theorem apply_mem {K : IntermediateField k L} {f : CoordinateRing b k →ₐ[k] L}
    (h : ∀ i, f (coordinate k i) ∈ K) (a : CoordinateRing b k) : f a ∈ K := by
  have h₁ (p : MvPolynomial (Place b) k) : f (algebraMap _ (CoordinateRing b k) p) ∈ K := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, f.commutes]
      exact K.algebraMap_mem c
    | add p q hp hq =>
      rw [map_add, map_add]
      exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, map_mul]
      exact mul_mem hp (h i)
  obtain ⟨⟨p, s⟩, hp⟩ := IsLocalization.surj (Submonoid.powers (determinant b k)) a
  have hs := (IsLocalization.map_units (CoordinateRing b k) s).map f
  rw [eq_div_of_mul_eq hs.ne_zero ((map_mul f _ _).symm.trans (congrArg f hp))]
  exact div_mem (h₁ _) (h₁ _)

/-- The values of the functions at a point have at most the transcendence degree of a field that
contains the coordinates. -/
theorem trdeg_range_le_of_mem {K : IntermediateField k L} {f : CoordinateRing b k →ₐ[k] L}
    (h : ∀ i, f (coordinate k i) ∈ K) : Algebra.trdeg k f.range ≤ Algebra.trdeg k K :=
  trdeg_le_of_injective (Subalgebra.inclusion (T := K.toSubalgebra)
    fun _ ⟨a, ha⟩ ↦ ha ▸ apply_mem h a) (Subalgebra.inclusion_injective _)

/-- **The dimension of the strata.** If some square blocks of sizes `m t` have the ranks `a t` at a
point, then the transcendence degree of the point is at most the dimension of the space minus the
sum of the squares of the numbers `m t - a t`. -/
theorem trdeg_range_add_le {τ : Type} [Fintype τ] {m a : τ → ℕ}
    {c : (Σ t, Fin (m t) × Fin (m t)) → Place b} (hc : Function.Injective c)
    (f : CoordinateRing b k →ₐ[k] L)
    (ha : ∀ t, (Matrix.of fun i j ↦ f (coordinate k (c ⟨t, i, j⟩))).rank = a t) :
    Algebra.trdeg k f.range + (∑ t, (m t - a t) ^ 2 : ℕ) ≤ Nat.card (Place b) := by
  classical
  choose r s hrs using fun t ↦ exists_isUnit_submatrix (ha t)
  let Q := {x : Σ t, Fin (m t) × Fin (m t) // x.2.1 ∉ Set.range (r x.1) ∧
    x.2.2 ∉ Set.range (s x.1) ∧ 0 ≤ x.2.2.1}
  let P : Set (Place b) := (Set.range fun x : Q ↦ c x.1)ᶜ
  let K := adjoin k (Set.range fun p : P ↦ f (coordinate k p.1))
  have hP (p) (hp : p ∈ P) : f (coordinate k p) ∈ K := subset_adjoin k _ ⟨⟨p, hp⟩, rfl⟩
  have hK (p) : f (coordinate k p) ∈ K := by
    by_cases hp : p ∈ P
    · exact hP p hp
    obtain ⟨⟨⟨t, i, j⟩, -⟩, rfl⟩ := not_not.1 hp
    refine apply_mem_of_rank_le (hrs t) (ha t).le (K := K.toSubfield) (fun i j ↦ hP _ ?_)
      (fun i j ↦ hP _ ?_) i j
    · rintro ⟨⟨x, hx⟩, hx'⟩
      obtain rfl := hc hx'
      exact hx.1 ⟨i, rfl⟩
    · rintro ⟨⟨x, hx⟩, hx'⟩
      obtain rfl := hc hx'
      exact hx.2.1 ⟨j, rfl⟩
  have h₂ : Nat.card P + ∑ t, (m t - a t) ^ 2 ≤ Nat.card (Place b) := by
    have h₃ := le_natCard_places r s 0
    have h₄ : Nat.card Q = Nat.card (Set.range fun x : Q ↦ c x.1) :=
      Nat.card_congr (Equiv.ofInjective _ (hc.comp Subtype.val_injective))
    have h₅ := Nat.card_congr (Equiv.Set.sumCompl (Set.range fun x : Q ↦ c x.1))
    rw [Nat.card_sum, ← h₄] at h₅
    rw [← h₅, add_comm]
    exact Nat.add_le_add_right (h₃.trans' (Finset.sum_le_sum fun t _ ↦ by simp [sq])) _
  refine (add_le_add_left ((trdeg_range_le_of_mem hK).trans (trdeg_adjoin_range_le _)) _).trans ?_
  exact_mod_cast h₂

end WebsterWilliamson.blockSubgroup
