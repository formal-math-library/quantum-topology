import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.LocalRing.Basic

/-!
# Flags in affine charts

Let `J` index a basis `b` of the free module `R^κ`, and let `ρ : J → ℕ` sort the basis vectors
into blocks. The vectors `b j` with `r ≤ ρ j` span the `r`-th step of a flag. A bijection `σ`
from `J` to `κ` gives an affine chart on the flags of this type: the flags spanned by the columns
of a block unipotent matrix whose rows are placed by `σ`.

We show that a flag lies in the chart of `σ` if and only if the minors of `b` on the blocks from
`r` on are invertible for all `r`, that the block unipotent matrix is then unique, and that over a
local ring every flag lies in one of the charts.
-/

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {J κ R : Type*} [Fintype J] [DecidableEq J] [Finite κ] [CommRing R]

/-- A square matrix is block unipotent for the blocks `ρ` when its entry in place `(i, j)` is that
of the identity matrix unless `ρ i < ρ j`. -/
def IsBlockUnipotent (ρ : J → ℕ) (u : Matrix J J R) : Prop :=
  ∀ i j, ¬ ρ i < ρ j → u i j = (1 : Matrix J J R) i j

/-- The `r`-th step of the flag with adapted vectors `b`: the span of the vectors in the blocks
from `r` on. -/
def flagStep (ρ : J → ℕ) (b : J → κ → R) (r : ℕ) : Submodule R (κ → R) :=
  Submodule.span R (b '' {j | r ≤ ρ j})

/-- The `j`-th column of `u` as a vector of `R^κ`, its rows being placed by `σ`. -/
def chartVector (σ : J ≃ κ) (u : Matrix J J R) (j : J) : κ → R :=
  fun a => u (σ.symm a) j

omit [Fintype J] [DecidableEq J] [Finite κ] in
/-- The steps of a flag decrease. -/
theorem flagStep_antitone (ρ : J → ℕ) (b : J → κ → R) : Antitone (flagStep ρ b) :=
  fun _ _ h => Submodule.span_mono (Set.image_mono fun _ hj => h.trans hj)

omit [Fintype J] [DecidableEq J] [Finite κ] in
/-- Each adapted vector lies in the step of its own block. -/
theorem mem_flagStep (ρ : J → ℕ) (b : J → κ → R) {r : ℕ} {j : J} (h : r ≤ ρ j) :
    b j ∈ flagStep ρ b r :=
  Submodule.subset_span ⟨j, h, rfl⟩

omit [DecidableEq J] [Finite κ] in
/-- The members of a step are the combinations of the vectors in the blocks from there on. -/
theorem mem_flagStep_iff (ρ : J → ℕ) (b : J → κ → R) {r : ℕ} {w : κ → R} :
    w ∈ flagStep ρ b r ↔ ∃ x : {j // r ≤ ρ j} → R, ∑ j, x j • b j = w := by
  have h : b '' {j | r ≤ ρ j} = Set.range fun j : {j // r ≤ ρ j} => b j := by
    ext w
    simp
  rw [flagStep, h, Submodule.mem_span_range_iff_exists_fun]

omit [DecidableEq J] [Finite κ] in
/-- If one step of a flag lies in that of another, the adapted vectors of the first are
combinations of those of the second; the minors are multiplied by the matrix of coefficients. -/
theorem exists_matrix_of_flagStep_le {ρ : J → ℕ} {b c : J → κ → R} {r : ℕ}
    (h : flagStep ρ c r ≤ flagStep ρ b r) :
    ∃ Q : Matrix {j // r ≤ ρ j} {j // r ≤ ρ j} R, (∀ l : {j // r ≤ ρ j}, ∑ j, Q j l • b j = c l) ∧
      ∀ σ : J ≃ κ, (Matrix.of fun i j : {j // r ≤ ρ j} => c j (σ i)) =
        (Matrix.of fun i j : {j // r ≤ ρ j} => b j (σ i)) * Q := by
  choose Q hQ using fun l : {j // r ≤ ρ j} =>
    (mem_flagStep_iff ρ b).1 (h (mem_flagStep ρ c l.2))
  refine ⟨Matrix.of fun j l => Q l j, hQ, fun σ => ?_⟩
  ext i l
  simp [← hQ l, Matrix.mul_apply, mul_comm]

omit [Finite κ] in
/-- If one step of a flag lies in that of another and the minor of the first is invertible, then
the minor of the second is invertible and the steps agree. -/
theorem isUnit_minor_of_flagStep_le {ρ : J → ℕ} {b c : J → κ → R} {r : ℕ} {σ : J ≃ κ}
    (h : flagStep ρ c r ≤ flagStep ρ b r)
    (hc : IsUnit (Matrix.of fun i j : {j // r ≤ ρ j} => c j (σ i))) :
    IsUnit (Matrix.of fun i j : {j // r ≤ ρ j} => b j (σ i)) ∧
      flagStep ρ b r = flagStep ρ c r := by
  obtain ⟨Q, hQ, hσ⟩ := exists_matrix_of_flagStep_le h
  rw [hσ σ, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, IsUnit.mul_iff] at hc
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).2 hc.1, le_antisymm (Submodule.span_le.2 ?_) h⟩
  rintro _ ⟨m, hm, rfl⟩
  refine (mem_flagStep_iff ρ c).2 ⟨fun l => Q⁻¹ l ⟨m, hm⟩, ?_⟩
  have hinv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hc.2
  calc ∑ l, Q⁻¹ l ⟨m, hm⟩ • c l = ∑ l, ∑ j, (Q j l * Q⁻¹ l ⟨m, hm⟩) • b j := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← hQ l, Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, mul_comm]
    _ = ∑ j, (Q * Q⁻¹) j ⟨m, hm⟩ • b j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_apply, Finset.sum_smul]
    _ = b m := by simp [hinv, Matrix.one_apply]

omit [Finite κ] in
/-- The minor of the columns of a block unipotent matrix on the blocks from `r` on is
invertible. -/
theorem IsBlockUnipotent.isUnit_minor {ρ : J → ℕ} {u : Matrix J J R} (hu : IsBlockUnipotent ρ u)
    (σ : J ≃ κ) (r : ℕ) :
    IsUnit (Matrix.of fun i j : {j // r ≤ ρ j} => chartVector σ u j (σ i)) := by
  have h : Matrix.BlockTriangular
      (Matrix.of fun i j : {j // r ≤ ρ j} => chartVector σ u j (σ i)) fun j => ρ j := by
    intro i j hij
    have hij' : ρ j < ρ i := hij
    have hne : (i : J) ≠ j := fun h => hij'.ne (by rw [h])
    simp [chartVector, hu i j hij'.not_gt, hne]
  rw [Matrix.isUnit_iff_isUnit_det, h.det]
  convert isUnit_one
  refine Finset.prod_eq_one fun a _ => ?_
  convert Matrix.det_one (n := {i : {j // r ≤ ρ j} // ρ i = a}) (R := R) using 2
  ext i j
  have hij : ¬ ρ i < ρ j := by simp [i.2, j.2]
  simp [Matrix.toSquareBlock_def, chartVector, hu i j hij, Matrix.one_apply, Subtype.ext_iff]

omit [Finite κ] in
/-- **Uniqueness of the chart coordinates**: block unipotent matrices whose columns span the same
flag are equal. -/
theorem IsBlockUnipotent.eq {ρ : J → ℕ} {σ : J ≃ κ} {u v : Matrix J J R}
    (hu : IsBlockUnipotent ρ u) (hv : IsBlockUnipotent ρ v)
    (h : ∀ r, flagStep ρ (chartVector σ u) r = flagStep ρ (chartVector σ v) r) : u = v := by
  suffices H : ∀ j, chartVector σ u j = chartVector σ v j by
    ext i j
    simpa [chartVector] using congrFun (H j) (σ i)
  intro j
  have hmem : chartVector σ u j - chartVector σ v j ∈ flagStep ρ (chartVector σ u) (ρ j) :=
    sub_mem (mem_flagStep _ _ le_rfl) (h (ρ j) ▸ mem_flagStep _ _ le_rfl)
  obtain ⟨x, hx⟩ := (mem_flagStep_iff ..).1 hmem
  have hx0 : x = 0 := by
    refine Matrix.mulVec_injective_of_isUnit (hu.isUnit_minor σ (ρ j)) ?_
    ext i
    have hi := congrFun hx (σ i)
    have hij : ¬ ρ i < ρ j := not_lt.2 i.2
    simpa [Matrix.mulVec, dotProduct, chartVector, hu i j hij, hv i j hij, mul_comm] using hi
  rw [← sub_eq_zero, ← hx, hx0]
  simp

omit [Finite κ] in
/-- **Block decomposition**: a flag lies in the chart of `σ` if and only if the minors of its
adapted vectors on the blocks from `r` on are invertible for all `r`. -/
theorem exists_isBlockUnipotent_iff (ρ : J → ℕ) (σ : J ≃ κ) (b : Module.Basis J R (κ → R)) :
    (∃ u : Matrix J J R, IsBlockUnipotent ρ u ∧
      ∀ r, flagStep ρ b r = flagStep ρ (chartVector σ u) r) ↔
    ∀ r : ℕ, IsUnit (Matrix.of fun i j : {j // r ≤ ρ j} => b j (σ i)) := by
  refine ⟨fun ⟨u, hu, h⟩ r => (isUnit_minor_of_flagStep_le (h r).ge (hu.isUnit_minor σ r)).1,
    fun h => ?_⟩
  have key (j : J) : ∃ w ∈ flagStep ρ b (ρ j),
      ∀ i, ¬ ρ i < ρ j → w (σ i) = (1 : Matrix J J R) i j := by
    obtain ⟨x, hx⟩ := Matrix.mulVec_surjective_iff_isUnit.2 (h (ρ j)) (Pi.single ⟨j, le_rfl⟩ 1)
    refine ⟨_, (mem_flagStep_iff ρ b).2 ⟨x, rfl⟩, fun i hi => ?_⟩
    have := congrFun hx ⟨i, not_lt.1 hi⟩
    simpa [Matrix.mulVec, dotProduct, mul_comm, Pi.single_apply, Matrix.one_apply] using this
  choose w hw hwσ using key
  have hchart (j : J) : chartVector σ (Matrix.of fun i j => w j (σ i)) j = w j := by
    ext a
    simp [chartVector]
  have hu : IsBlockUnipotent ρ (Matrix.of fun i j => w j (σ i)) := fun i j hij => hwσ j i hij
  refine ⟨_, hu, fun r => (isUnit_minor_of_flagStep_le (Submodule.span_le.2 ?_)
    (hu.isUnit_minor σ r)).2⟩
  rintro _ ⟨j, hj, rfl⟩
  rw [hchart]
  exact flagStep_antitone ρ b hj (hw j)

/-- Over a local ring the columns of an invertible matrix can be replaced by unit vectors one by
one, in the order of `ρ`, so that the matrix stays invertible. -/
theorem exists_isUnit_replaceColumns [IsLocalRing R] (ρ : J → ℕ) (B : Matrix J J R)
    (hB : IsUnit B) (s : Finset J) :
    ∃ τ : J → J, ∀ r : ℕ, IsUnit (Matrix.of fun i j : J =>
      if j ∈ s ∧ ρ j < r then (Pi.single (τ j) 1 : J → R) i else B i j) := by
  induction s using Finset.induction_on_max_value ρ with
  | empty =>
    refine ⟨id, fun r => ?_⟩
    convert hB using 1
    ext i j
    simp
  | insert a s ha hmax ih =>
    obtain ⟨τ, hτ⟩ := ih
    set A : Matrix J J R := Matrix.of fun i j : J =>
      if j ∈ s ∧ ρ j < ρ a + 1 then (Pi.single (τ j) 1 : J → R) i else B i j with hA
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).1 (hτ (ρ a + 1))
    rw [Matrix.det_eq_sum_mul_adjugate_col A a] at hdet
    obtain ⟨i₀, -, hi₀⟩ := IsLocalRing.exists_of_isUnit_sum hdet
    have hcol : IsUnit (A.updateCol a (Pi.single i₀ 1)) := by
      rw [Matrix.isUnit_iff_isUnit_det]
      have := isUnit_of_mul_isUnit_right hi₀
      rwa [← Matrix.transpose_apply A.adjugate, Matrix.adjugate_transpose, Matrix.adjugate_apply,
        Matrix.updateRow_transpose, Matrix.det_transpose] at this
    refine ⟨Function.update τ a i₀, fun r => ?_⟩
    by_cases hr : ρ a < r
    · convert hcol using 1
      ext i j
      by_cases hj : j = a
      · subst hj
        simp [hr]
      · by_cases hjs : j ∈ s
        · have hja := hmax j hjs
          simp [hA, hj, hjs, hja.trans_lt hr, hja.not_gt]
        · simp [hA, hj, hjs]
    · convert hτ r using 1
      ext i j
      by_cases hj : j = a
      · subst hj
        simp [hr]
      · simp [hj]

/-- Over a local ring every flag lies in the chart of some bijection. -/
theorem exists_equiv_isUnit [IsLocalRing R] (ρ : J → ℕ) (b : Module.Basis J R (κ → R)) :
    ∃ σ : J ≃ κ, ∀ r : ℕ, IsUnit (Matrix.of fun i j : {j // r ≤ ρ j} => b j (σ i)) := by
  let e : J ≃ κ := b.indexEquiv (Pi.basisFun R κ)
  let B : Matrix J J R := ((Pi.basisFun R κ).reindex e.symm).toMatrix b
  have hB : IsUnit B :=
    have := ((Pi.basisFun R κ).reindex e.symm).invertibleToMatrix b
    isUnit_of_invertible B
  obtain ⟨τ, hτ⟩ := exists_isUnit_replaceColumns ρ B hB Finset.univ
  have hinj : Function.Injective τ := by
    intro i j hij
    by_contra hne
    obtain ⟨r, hr⟩ := (Set.finite_range ρ).bddAbove
    have h := (Matrix.isUnit_iff_isUnit_det _).1 (hτ (r + 1))
    rw [Matrix.det_zero_of_column_eq hne fun k => ?_] at h
    · exact not_isUnit_zero h
    · have hi : ρ i ≤ r := hr ⟨i, rfl⟩
      have hj : ρ j ≤ r := hr ⟨j, rfl⟩
      simp [hi, hj, hij]
  let τ' : J ≃ J := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hinj)
  have hτ' (i : J) : τ' i = τ i := rfl
  refine ⟨τ'.trans e, fun r => ?_⟩
  have h := (Matrix.isUnit_submatrix_equiv (e₁ := τ') (e₂ := Equiv.refl J)).2 (hτ r)
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.twoBlockTriangular_det' _ (fun j => r ≤ ρ j)] at h
  · rw [Matrix.isUnit_iff_isUnit_det]
    convert isUnit_of_mul_isUnit_left h using 2
    ext i j
    simp [Matrix.toSquareBlockProp_def, not_lt.2 j.2, B, Module.Basis.toMatrix_apply]
  · intro i hi j hj
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    simp [not_le.1 hj, hτ', hinj.eq_iff, hij, Pi.single_apply]

end ComparisonTheorems.GeometricCanonicalBasis
