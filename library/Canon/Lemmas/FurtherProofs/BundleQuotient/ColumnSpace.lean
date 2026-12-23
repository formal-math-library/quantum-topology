import Canon.Lemmas.ClassicalLanglands.BunG.Universal.GramRange
import Canon.Lemmas.FurtherProofs.BundleQuotient.ChartSpan

/-!
# Matrices of functions on two charts over the function field

The columns of a square matrix span a space on which the rows are forms.  For the Gram matrix of
generating sections of a bundle, over the function field of a curve, it contains the sections.

## Main definitions

* `Matrix.columnSpace`, `Matrix.column`, `Matrix.rowForm`
* `ClassicalLanglands.Picard.TwoChartCurve.toField`: the functions on the overlap in the function
  field.

## Main results

* `HopfAlgebra.AffineTorsor.exists_toColumnSpace`: sections in the space of the columns.
-/

open AlgebraicSet Module

noncomputable section

universe u

namespace Matrix

variable {K : Type*} [Field K] {a : ℕ} (g : Matrix (Fin a) (Fin a) K)

/-- The space of the columns. -/
abbrev columnSpace : Submodule K (Fin a → K) := Submodule.span K (Set.range g.col)

/-- The columns in their space. -/
def column (j : Fin a) : g.columnSpace := ⟨g.col j, Submodule.subset_span ⟨j, rfl⟩⟩

/-- The rows as forms on the space of the columns. -/
def rowForm (i : Fin a) : Dual K g.columnSpace := (LinearMap.proj i).domRestrict g.columnSpace

theorem rowForm_column (i j : Fin a) : g.rowForm i (g.column j) = g i j := rfl

theorem span_column : Submodule.span K (Set.range g.column) = ⊤ := by
  refine Submodule.map_injective_of_injective g.columnSpace.subtype_injective ?_
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
  rfl

theorem span_rowForm : Submodule.span K (Set.range g.rowForm) = ⊤ := by
  refine Submodule.span_eq_top_of_ne_zero fun z hz => ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.1 fun h => hz (Subtype.ext h)
  exact ⟨_, ⟨i, rfl⟩, hi⟩

variable {g} in
/-- The rank of a matrix with vanishing minors. -/
theorem finrank_columnSpace_le {n : ℕ}
    (hn : ∀ f h : Fin (n + 1) → Fin a, (g.submatrix f h).det = 0) :
    finrank K g.columnSpace ≤ n := by
  by_contra! h
  obtain ⟨f, b, hb⟩ := CurveField.exists_basis_comp g.span_column
  have hW (l : Fin (n + 1)) : ∃ c : Fin a → K, ∑ i, c i • g.rowForm i = b.coord (Fin.castLE h l) :=
    Submodule.mem_span_range_iff_exists_fun K |>.1 (g.span_rowForm ▸ Submodule.mem_top)
  choose W hW using hW
  have hone : of W * g.submatrix id (f ∘ Fin.castLE h) = 1 := by
    ext l j
    have h' := LinearMap.congr_fun (hW l) (g.column (f (Fin.castLE h j)))
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, rowForm_column, smul_eq_mul] at h'
    rw [← hb, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply] at h'
    simpa [mul_apply, one_apply, eq_comm] using h'
  have hdet := congrArg det hone
  rw [det_mul_eq_sum_minors, det_one, Finset.sum_eq_zero fun f' _ => ?_] at hdet
  · exact zero_ne_one hdet
  · rw [submatrix_submatrix, Function.id_comp, Function.comp_id, hn, mul_zero]

end Matrix

namespace HopfAlgebra.AffineTorsor

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  {n a : ℕ} {c : Fin n → Fin n → H} {P : AffineTorsor k H B} {v : Fin a → P.rows c}
  {σ : Equiv.Perm (Fin n)} {G : Matrix (Fin a) (Fin a) B}
  (hc : FDComod.IsComatrix (k := k) c) (hv : Submodule.span B (Set.range v) = ⊤)
  (hG : ∀ i j, algebraMap B P (G i j) = ∑ l, (v i : Fin n → P) l * (v j : Fin n → P) (σ l))

include hc hv hG

/-- The relations of generating sections are those of their Gram matrix. -/
theorem sum_smul_eq_zero_iff {f : Fin a → B} :
    ∑ j, f j • v j = 0 ↔ ∀ i, ∑ j, f j * G i j = 0 := by
  have := P.isTorsor.faithfullyFlat
  have hcoe (l) : ((∑ j, f j • v j : P.rows c) : Fin n → P) l =
      ∑ j, algebraMap B P (f j) * (v j : Fin n → P) l := by
    simp [Algebra.smul_def]
  have h (i) : algebraMap B P (∑ j, f j * G i j) =
      ∑ l, (v i : Fin n → P) l * ((∑ j, f j • v j : P.rows c) : Fin n → P) (σ l) := by
    simp only [hcoe, map_sum, map_mul, hG, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  constructor
  · intro h0 i
    refine FaithfulSMul.algebraMap_injective B P ?_
    rw [h, h0, map_zero]
    exact Finset.sum_eq_zero fun _ _ ↦ mul_zero _
  · intro h0
    obtain ⟨W, hW⟩ := P.exists_inverse_rows v hc hv
    have h1 : Matrix.mulVec (Matrix.of fun i l ↦ (v i : Fin n → P) l)
        (((∑ j, f j • v j : P.rows c) : Fin n → P) ∘ σ) = 0 :=
      funext fun i ↦ (h i).symm.trans (by rw [h0, map_zero]; rfl)
    have h2 := congrArg W.mulVec h1
    rw [Matrix.mulVec_mulVec, hW, Matrix.one_mulVec, Matrix.mulVec_zero] at h2
    exact Subtype.ext (σ.surjective.injective_comp_right h2)

/-- Sections of a bundle with a Gram matrix in the space of its columns. -/
theorem exists_toColumnSpace {K : Type*} [Field K] [Algebra k K] (χ : B →ₐ[k] K)
    (hχ : Function.Injective χ) {g : Matrix (Fin a) (Fin a) K} (hg : g = G.map χ) :
    ∃ Φ : P.rows c →ₗ[k] g.columnSpace, Function.Injective Φ ∧
      (∀ b y, Φ (b • y) = χ b • Φ y) ∧
        ∀ f : Fin a → B, Φ (∑ j, f j • v j) = ∑ j, χ (f j) • g.column j := by
  let A : (Fin a → B) →ₗ[k] P.rows c := (Fintype.linearCombination B v).restrictScalars k
  let E : (Fin a → B) →ₗ[k] g.columnSpace :=
    ∑ j, LinearMap.smulRight (χ.toLinearMap ∘ₗ LinearMap.proj j) (g.column j)
  have hE (f) : E f = ∑ j, χ (f j) • g.column j := by simp [E]
  have hA : Function.Surjective A := LinearMap.range_eq_top (f := Fintype.linearCombination B v).1
    ((Fintype.range_linearCombination B v).trans hv)
  have hker (f) : A f = 0 ↔ E f = 0 := by
    refine (sum_smul_eq_zero_iff hc hv hG).trans ?_
    rw [hE, ← Subtype.coe_inj, funext_iff]
    refine forall_congr' fun i ↦ ?_
    rw [← map_eq_zero_iff χ hχ]
    simp [hg, Matrix.column]
  let Φ : P.rows c →ₗ[k] g.columnSpace := (LinearMap.ker A).liftQ E (fun f hf ↦ (hker f).1 hf) ∘ₗ
    (A.quotKerEquivOfSurjective hA).symm.toLinearMap
  have hΦ (f) : Φ (A f) = E f :=
    congrArg _ (LinearMap.quotKerEquivOfSurjective_symm_apply A hA f)
  refine ⟨Φ, (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_, fun b y ↦ ?_,
    fun f ↦ (hΦ f).trans (hE f)⟩
  · obtain ⟨f, rfl⟩ := hA y
    exact (hker f).2 ((hΦ f).symm.trans hy)
  · obtain ⟨f, rfl⟩ := hA y
    have h : b • A f = A (b • f) := (map_smul (Fintype.linearCombination B v) b f).symm
    rw [h, hΦ, hΦ, hE, hE, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_smul]

end HopfAlgebra.AffineTorsor

open CurveField TensorProduct

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k : Type u} [Field k] (C : TwoChartCurve k) (K : Type u) [Field K]
  [Algebra k K] [Algebra C.A K] [IsScalarTower k C.A K]

/-- The functions on the overlap in the function field. -/
def toField : k ⊗[k] C.A →ₐ[k] K :=
  (IsScalarTower.toAlgHom k C.A K).comp (Algebra.TensorProduct.lid k C.A).toAlgHom

theorem toField_res₀ (b : k ⊗[k] C.A₀) :
    C.toField K (C.res₀ k b) = algebraMap C.A K (C.i₀ (Algebra.TensorProduct.lid k C.A₀ b)) := by
  induction b using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r a => simp [toField, Algebra.smul_def]

theorem toField_res₁ (b : k ⊗[k] C.A₁) :
    C.toField K (C.res₁ k b) = algebraMap C.A K (C.i₁ (Algebra.TensorProduct.lid k C.A₁ b)) := by
  induction b using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r a => simp [toField, Algebra.smul_def]

theorem toField_coord_zpow (m : ℤ) :
    C.toField K ↑(C.coord k ^ m) = C.coordField K ^ m := by
  rw [C.coord_zpow k m, ← C.algebraMap_overlapUnit_zpow]
  simp [toField]

variable [IsFractionRing C.A K]

theorem toField_injective : Function.Injective (C.toField K) :=
  (IsFractionRing.injective C.A K).comp (Algebra.TensorProduct.lid k C.A).injective

theorem injective_toField_res₀ : Function.Injective fun b ↦ C.toField K (C.res₀ k b) := fun b b' h ↦
  (Algebra.TensorProduct.lid k C.A₀).injective (C.injective₀ (IsFractionRing.injective C.A K
    ((C.toField_res₀ K b).symm.trans (h.trans (C.toField_res₀ K b')))))

theorem injective_toField_res₁ : Function.Injective fun b ↦ C.toField K (C.res₁ k b) := fun b b' h ↦
  (Algebra.TensorProduct.lid k C.A₁).injective (C.injective₁ (IsFractionRing.injective C.A K
    ((C.toField_res₁ K b).symm.trans (h.trans (C.toField_res₁ K b')))))

variable [IsAlgClosed k] [IsCurveField k K]

theorem mem_range_toField_res₀ (z : K) :
    z ∈ Set.range (fun b ↦ C.toField K (C.res₀ k b)) ↔ IsRegularAway k (C.coordField K) z := by
  simp_rw [toField_res₀]
  rw [← C.mem_range_iff₀ K, Set.mem_range, Set.mem_range]
  exact (Algebra.TensorProduct.lid k C.A₀).surjective.exists
    (p := fun a ↦ algebraMap C.A K (C.i₀ a) = z) |>.symm

theorem mem_range_toField_res₁ (z : K) :
    z ∈ Set.range (fun b ↦ C.toField K (C.res₁ k b)) ↔ IsRegularAway k (C.coordField K)⁻¹ z := by
  simp_rw [toField_res₁]
  rw [← C.mem_range_iff₁ K, Set.mem_range, Set.mem_range]
  exact (Algebra.TensorProduct.lid k C.A₁).surjective.exists
    (p := fun a ↦ algebraMap C.A K (C.i₁ a) = z) |>.symm

end ClassicalLanglands.Picard.TwoChartCurve
