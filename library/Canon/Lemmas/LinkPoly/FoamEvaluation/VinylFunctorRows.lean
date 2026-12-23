/-
State spaces at zero read through the colourings of a web.
-/
import Canon.LinkPoly.FoamEvaluation.Homology
import Canon.Lemmas.LinkPoly.FoamEvaluation.GradedFamiliesTransfer
import Canon.Lemmas.LinkPoly.FoamEvaluation.EulerSpecialAlgebra

/-!
# Rows, columns and the state space at zero

With dual families, a vector on the colourings of a web is the row of a combination of foams into
the web as soon as it pairs to symmetric polynomials with the columns of the foams out of it, and
it has a degree when these values have. So a matrix that pairs rows and columns to symmetric
polynomials acts on the state spaces at `x₁ = … = x_N = 0`, whether or not it comes from a foam in
space.

* `GlFoam.rowsOfDegree`, `GlFoam.columnsOfDegree`: the graded rows and columns.
* `GlFoam.HasDualFamilies.mem_rowsOfDegree`, `GlFoam.HasDualFamilies.mem_columnsOfDegree`: the
  tests by pairings.
* `GlFoam.IsMatrixOfDegree`: matrices that pair to symmetric polynomials of a degree.
* `GlFoam.specialClass`: the class at zero of a row, with `GlFoam.specialClass_eq_zero_iff`.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

open FoamBetween

variable {N : ℕ} {Γ Γ' Γ'' : PlaneWeb}

/-- The rational functions on the colourings of a web. -/
abbrev ColouringFunction (N : ℕ) (Γ : PlaneWeb) : Type :=
  {γ // γ ∈ Γ.colourings N} → FractionRing (MvPolynomial (Fin N) ℚ)

/-- A rational number as a symmetric polynomial and as a rational function. -/
theorem symPolyMap_algebraMap (q : ℚ) :
    symPolyMap N (algebraMap ℚ (SymPoly N ℚ) q) =
      algebraMap ℚ (FractionRing (MvPolynomial (Fin N) ℚ)) q :=
  (IsScalarTower.algebraMap_apply ℚ (MvPolynomial (Fin N) ℚ)
    (FractionRing (MvPolynomial (Fin N) ℚ)) q).symm

/-- The row of a multiple. -/
theorem colourRow_smul (p : SymPoly N ℚ) (u : FoamBetween PlaneWeb.empty Γ →₀ SymPoly N ℚ) :
    colourRow N (p • u) = symPolyMap N p • colourRow N u := by
  induction u using Finsupp.induction_linear with
  | zero => simp [colourRow_zero]
  | add u u' hu hu' => rw [smul_add, colourRow_add, colourRow_add, hu, hu', smul_add]
  | single F a =>
    funext γ
    simp [colourRow_single, mul_assoc]

/-- The column of a multiple. -/
theorem colourColumn_smul (p : SymPoly N ℚ) (v : FoamBetween Γ PlaneWeb.empty →₀ SymPoly N ℚ) :
    colourColumn N (p • v) = symPolyMap N p • colourColumn N v := by
  induction v using Finsupp.induction_linear with
  | zero => simp [colourColumn_zero]
  | add v v' hv hv' => rw [smul_add, colourColumn_add, colourColumn_add, hv, hv', smul_add]
  | single G a =>
    funext γ
    simp [colourColumn_single, mul_assoc]

/-- The rows of the combinations of foams into a web. -/
noncomputable def colourRowMap (N : ℕ) (Γ : PlaneWeb) :
    (FoamBetween PlaneWeb.empty Γ →₀ SymPoly N ℚ) →ₗ[ℚ] ColouringFunction N Γ where
  toFun u := colourRow N u
  map_add' := colourRow_add
  map_smul' q u := by
    rw [← algebraMap_smul (SymPoly N ℚ) q u, colourRow_smul, symPolyMap_algebraMap,
      algebraMap_smul, RingHom.id_apply]

/-- The columns of the combinations of foams out of a web. -/
noncomputable def colourColumnMap (N : ℕ) (Γ : PlaneWeb) :
    (FoamBetween Γ PlaneWeb.empty →₀ SymPoly N ℚ) →ₗ[ℚ] ColouringFunction N Γ where
  toFun v := colourColumn N v
  map_add' := colourColumn_add
  map_smul' q v := by
    rw [← algebraMap_smul (SymPoly N ℚ) q v, colourColumn_smul, symPolyMap_algebraMap,
      algebraMap_smul, RingHom.id_apply]

/-- The linear map of rows takes a combination to its row. -/
@[simp]
theorem colourRowMap_apply (u : FoamBetween PlaneWeb.empty Γ →₀ SymPoly N ℚ) :
    colourRowMap N Γ u = colourRow N u := rfl

/-- The linear map of columns takes a combination to its column. -/
@[simp]
theorem colourColumnMap_apply (v : FoamBetween Γ PlaneWeb.empty →₀ SymPoly N ℚ) :
    colourColumnMap N Γ v = colourColumn N v := rfl

/-- The rows of the combinations of one degree. -/
noncomputable def rowsOfDegree (N : ℕ) (Γ : PlaneWeb) (j : ℤ) :
    Submodule ℚ (ColouringFunction N Γ) :=
  (foamSpanPart N PlaneWeb.empty Γ j).map (colourRowMap N Γ)

/-- The columns of the combinations of one degree. -/
noncomputable def columnsOfDegree (N : ℕ) (Γ : PlaneWeb) (e : ℤ) :
    Submodule ℚ (ColouringFunction N Γ) :=
  (foamSpanPart N Γ PlaneWeb.empty e).map (colourColumnMap N Γ)

/-- A row and a column of two degrees pair to a symmetric polynomial of the sum. -/
theorem exists_dotProduct_eq {j e : ℤ} {r : ColouringFunction N Γ} (hr : r ∈ rowsOfDegree N Γ j)
    {c : ColouringFunction N Γ} (hc : c ∈ columnsOfDegree N Γ e) :
    ∃ s, IsSymDegree s (j + e) ∧ symPolyMap N s = r ⬝ᵥ c := by
  obtain ⟨u, hu, rfl⟩ := hr
  obtain ⟨v, hv, rfl⟩ := hc
  exact ⟨_, isSymDegree_foamPairing hu hv, foamPairing_colour u v⟩

/-- A homogeneous symmetric polynomial raises the degree of a combination. -/
theorem smul_mem_foamSpanPart {p : SymPoly N ℚ} {m : ℤ} (hp : IsSymDegree p m) {d : ℤ}
    {x : FoamBetween Γ Γ' →₀ SymPoly N ℚ} (hx : x ∈ foamSpanPart N Γ Γ' d) :
    p • x ∈ foamSpanPart N Γ Γ' (d + m) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [zero_smul]
    exact zero_mem _
  obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.2 fun h => hp0 (Subtype.ext h)
  have hm := hp s hs
  have hom : p.1.IsHomogeneous s.degree := fun t ht => by
    rw [show Finsupp.weight 1 t = t.degree from
      (DFunLike.congr_fun (Finsupp.degree_eq_weight_one (R := ℕ)) t).symm]
    have := hp t (MvPolynomial.mem_support_iff.2 ht)
    omega
  refine foamSpanPart_induction (P := fun x : FoamBetween Γ Γ' →₀ SymPoly N ℚ =>
    p • x ∈ foamSpanPart N Γ Γ' (d + m))
    (by rw [smul_zero]; exact zero_mem _)
    (fun x y hx hy => by rw [smul_add]; exact add_mem hx hy) (fun q n F hq hF hd => ?_) hx
  rw [Finsupp.smul_single, smul_eq_mul]
  exact Submodule.subset_span ⟨p * q, s.degree + n, F, hom.mul hq, hF,
    by push_cast; omega, rfl⟩

/-- The expansions of a row and of a column in dual families. -/
theorem HasDualFamilies.exists_expansion (h : HasDualFamilies N Γ) :
    ∃ (n : ℕ) (d : Fin n → ℤ) (u : Fin n → (FoamBetween PlaneWeb.empty Γ →₀ SymPoly N ℚ))
      (v : Fin n → (FoamBetween Γ PlaneWeb.empty →₀ SymPoly N ℚ))
      (Q : Matrix (Fin n) (Fin n) (SymPoly N ℚ)),
      (∀ a, u a ∈ foamSpanPart N PlaneWeb.empty Γ (d a)) ∧
      (∀ b, v b ∈ foamSpanPart N Γ PlaneWeb.empty (-d b)) ∧
      (∀ b i, IsSymDegree (Q b i) (d b - d i)) ∧
      (∀ r : ColouringFunction N Γ,
        r = ∑ i, (∑ b, r ⬝ᵥ colourColumn N (v b) * symPolyMap N (Q b i)) • colourRow N (u i)) ∧
      ∀ c : ColouringFunction N Γ,
        c = ∑ b, (∑ i, symPolyMap N (Q b i) * colourRow N (u i) ⬝ᵥ c) • colourColumn N (v b) := by
  classical
  obtain ⟨n, d, u, v, hu, hv, hdet, hmoy⟩ := h
  obtain ⟨Q, hPQ, hQ⟩ := exists_inverse_of_isSymDegree _ d
    (fun a b => by
      rw [sub_eq_add_neg, Matrix.of_apply]
      exact isSymDegree_foamPairing (hu a) (hv b)) hdet
  refine ⟨n, d, u, v, Q, hu, hv, hQ, fun r => ?_, fun c => ?_⟩
  · conv_lhs => rw [← Matrix.vecMul_one r, ← column_inv_row_eq_one hmoy hPQ,
      ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, Matrix.vecMul_eq_sum]
    rfl
  · conv_lhs => rw [← Matrix.one_mulVec c, ← column_inv_row_eq_one hmoy hPQ,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_eq_sum]
    simp only [op_smul_eq_smul]
    rfl

/-- **Rows by their pairings.** -/
theorem HasDualFamilies.mem_rowsOfDegree (h : HasDualFamilies N Γ) {j : ℤ}
    {r : ColouringFunction N Γ}
    (hr : ∀ e, ∀ v ∈ foamSpanPart N Γ PlaneWeb.empty e,
      ∃ s, IsSymDegree s (j + e) ∧ symPolyMap N s = r ⬝ᵥ colourColumn N v) :
    r ∈ rowsOfDegree N Γ j := by
  obtain ⟨n, d, u, v, Q, hu, hv, hQ, hexp, -⟩ := h.exists_expansion
  choose s hs hsr using fun b => hr _ (v b) (hv b)
  refine ⟨∑ i, (∑ b, s b * Q b i) • u i, Submodule.sum_mem _ fun i _ => ?_, ?_⟩
  · have hdeg : IsSymDegree (∑ b, s b * Q b i) (j - d i) := IsSymDegree.sum _ _ fun b _ => by
      have := (hs b).mul (hQ b i)
      rwa [show j + -d b + (d b - d i) = j - d i by ring] at this
    have := smul_mem_foamSpanPart hdeg (hu i)
    rwa [add_sub_cancel] at this
  · rw [map_sum]
    conv_rhs => rw [hexp r]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [colourRowMap_apply, colourRow_smul, map_sum]
    simp only [map_mul, hsr]

/-- **Columns by their pairings.** -/
theorem HasDualFamilies.mem_columnsOfDegree (h : HasDualFamilies N Γ) {e : ℤ}
    {c : ColouringFunction N Γ}
    (hc : ∀ j, ∀ u ∈ foamSpanPart N PlaneWeb.empty Γ j,
      ∃ s, IsSymDegree s (j + e) ∧ symPolyMap N s = colourRow N u ⬝ᵥ c) :
    c ∈ columnsOfDegree N Γ e := by
  obtain ⟨n, d, u, v, Q, hu, hv, hQ, -, hexp⟩ := h.exists_expansion
  choose s hs hsr using fun i => hc _ (u i) (hu i)
  refine ⟨∑ b, (∑ i, Q b i * s i) • v b, Submodule.sum_mem _ fun b _ => ?_, ?_⟩
  · have hdeg : IsSymDegree (∑ i, Q b i * s i) (e + d b) := IsSymDegree.sum _ _ fun i _ => by
      have := (hQ b i).mul (hs i)
      rwa [show d b - d i + (d i + e) = e + d b by ring] at this
    have := smul_mem_foamSpanPart hdeg (hv b)
    rwa [show -d b + (e + d b) = e by ring] at this
  · rw [map_sum]
    conv_rhs => rw [hexp c]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [colourColumnMap_apply, colourColumn_smul, map_sum]
    simp only [map_mul, hsr]

/-! ### Matrices -/

/-- The matrix pairs the rows and columns of degrees `j` and `e` to symmetric polynomials of
degree `j + s + e`. -/
def IsMatrixOfDegree (s : ℤ)
    (M : Matrix {γ // γ ∈ Γ.colourings N} {γ // γ ∈ Γ'.colourings N}
      (FractionRing (MvPolynomial (Fin N) ℚ))) : Prop :=
  ∀ j, ∀ u ∈ foamSpanPart N PlaneWeb.empty Γ j, ∀ e, ∀ v ∈ foamSpanPart N Γ' PlaneWeb.empty e,
    ∃ p, IsSymDegree p (j + s + e) ∧
      symPolyMap N p = Matrix.vecMul (colourRow N u) M ⬝ᵥ colourColumn N v

namespace IsMatrixOfDegree

variable {s t : ℤ} {M M' : Matrix {γ // γ ∈ Γ.colourings N} {γ // γ ∈ Γ'.colourings N}
  (FractionRing (MvPolynomial (Fin N) ℚ))}

/-- Such a matrix carries rows to rows. -/
theorem vecMul_mem (hM : IsMatrixOfDegree s M) (h : HasDualFamilies N Γ') {j : ℤ}
    {r : ColouringFunction N Γ} (hr : r ∈ rowsOfDegree N Γ j) :
    Matrix.vecMul r M ∈ rowsOfDegree N Γ' (j + s) := by
  obtain ⟨u, hu, rfl⟩ := hr
  exact h.mem_rowsOfDegree fun e v hv => hM j u hu e v hv

/-- Such a matrix carries columns to columns. -/
theorem mulVec_mem (hM : IsMatrixOfDegree s M) (h : HasDualFamilies N Γ) {e : ℤ}
    {c : ColouringFunction N Γ'} (hc : c ∈ columnsOfDegree N Γ' e) :
    Matrix.mulVec M c ∈ columnsOfDegree N Γ (s + e) := by
  obtain ⟨v, hv, rfl⟩ := hc
  refine h.mem_columnsOfDegree fun j u hu => ?_
  rw [Matrix.dotProduct_mulVec, ← add_assoc]
  exact hM j u hu e v hv

/-- The identity. -/
theorem one : IsMatrixOfDegree (Γ := Γ) (Γ' := Γ) 0
    (1 : Matrix {γ // γ ∈ Γ.colourings N} {γ // γ ∈ Γ.colourings N}
      (FractionRing (MvPolynomial (Fin N) ℚ))) := fun j u hu e v hv => by
  rw [Matrix.vecMul_one, add_zero]
  exact exists_dotProduct_eq ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩

/-- A product, the web in between having dual families. -/
theorem mul (hM : IsMatrixOfDegree s M)
    {M₂ : Matrix {γ // γ ∈ Γ'.colourings N} {γ // γ ∈ Γ''.colourings N}
      (FractionRing (MvPolynomial (Fin N) ℚ))}
    (hM₂ : IsMatrixOfDegree t M₂) (h : HasDualFamilies N Γ') :
    IsMatrixOfDegree (s + t) (M * M₂) := fun j u hu e v hv => by
  obtain ⟨w, hw, he⟩ := hM.vecMul_mem h ⟨u, hu, rfl⟩
  rw [← Matrix.vecMul_vecMul, ← colourRowMap_apply u, ← he, colourRowMap_apply, ← add_assoc]
  exact hM₂ _ w hw e v hv

end IsMatrixOfDegree

end GlFoam
