/-
Equations of the model windows on the charts of the lattice ambient.
-/
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.ChartTransition
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.Plucker
import Canon.Lemmas.LanglandsStatement.Satake.AmbientPoints
import Canon.Lemmas.LanglandsStatement.Satake.WindowModel

/-!
# Model windows on charts

On the chart of the columns `J` a family of windows is given by matrices with the identity in
these columns, and the model window of a loop with these windows is cut out by one matrix linear
in their entries, with the identity in a fixed list of columns, from which they are read off.

## Main definitions

* `MatrixRealisation.ChartRows`, `MatrixRealisation.modelPivot`,
  `MatrixRealisation.modelEquations`: the equations and their columns with the identity.
* `MatrixRealisation.pointMatrix`: the matrices of a point of a chart.

## Main results

* `MatrixRealisation.modelEquations_mulVec_eq_zero_iff`: the zeros of the equations.
* `MatrixRealisation.modelWindow_eq_iff`: they are the model window exactly for those windows.
* `MatrixRealisation.exists_pointMatrix_of_transverse`: transversality puts windows in the chart.
-/

noncomputable section

open Matrix
open AlgebraicGeometry (LoopGroup)

universe u

namespace Grassmannian

variable {k : Type*} [Field k]

/-- A row span of a matrix with the identity in given columns is cut out off these columns. -/
theorem mem_span_row_iff {ι : Type*} {m : ℕ} {J : Fin m → ι} {M : Matrix (Fin m) ι k}
    (hM : M.submatrix id J = 1) {w : ι → k} :
    w ∈ Submodule.span k (Set.range M.row) ↔
      ∀ i, i ∉ Set.range J → w i = ∑ a, w (J a) * M a i := by
  classical
  have hone : ∀ a b, M a (J b) = if a = b then 1 else 0 := fun a b => by
    simpa [Matrix.one_apply] using congrFun (congrFun hM a) b
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩ i -
    simp [Matrix.row, hone]
  · intro h
    refine ⟨fun a => w (J a), funext fun i => ?_⟩
    by_cases hi : i ∈ Set.range J
    · obtain ⟨b, rfl⟩ := hi
      simp [Matrix.row, hone]
    · simp [Matrix.row, h i hi]

theorem dotProduct_eq_zero_span_iff {ι : Type*} [Fintype ι] {m : Type*} {M : Matrix m ι k}
    {z : ι → k} :
    (∀ w ∈ Submodule.span k (Set.range M.row), ∑ p, w p * z p = 0) ↔
      ∀ a, ∑ p, M a p * z p = 0 := by
  refine ⟨fun h a => h _ (Submodule.subset_span ⟨a, rfl⟩), fun h w hw => ?_⟩
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨a, rfl⟩ := hw
    exact h a
  | zero => simp
  | add a b _ _ ha hb => simp [add_mul, Finset.sum_add_distrib, ha, hb]
  | smul c a _ ha => simp [mul_assoc, ← Finset.mul_sum, ha]

end Grassmannian

namespace LanglandsStatement.MatrixRealisation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {N : ℕ} {d : ρ.AmbientDim N} (J : ∀ j, Fin (d j) → ρ.Slots j N)

/-- The rows of the equations of a model window on a chart. -/
abbrev ChartRows : Type u :=
  (Σ j : Fin ρ.count, {p : ρ.Slots j N // p ∉ Set.range (J j)} ⊕ Fin (d j)) ⊕ Fin N

/-- The columns in which the equations have the identity. -/
def modelPivot : ρ.ChartRows J → ρ.ModelSlots N :=
  Sum.map (Sigma.map id fun j => Sum.map Subtype.val (J j)) (Fin.castLE (by omega))

variable {J} in
theorem modelPivot_injective (hJ : ∀ j, Function.Injective (J j)) :
    Function.Injective (ρ.modelPivot J) :=
  Sum.map_injective.2 ⟨Function.Injective.sigma_map Function.injective_id fun j =>
    Sum.map_injective.2 ⟨Subtype.val_injective, hJ j⟩, Fin.castLE_injective _⟩

variable {A : Type*} [CommRing A] (M : ∀ j, Matrix (Fin (d j)) (ρ.Slots j N) A)

/-- The equations off the columns `J` of the row span of a matrix with the identity there. -/
def spanEquations (j : Fin ρ.count) :
    Matrix {p : ρ.Slots j N // p ∉ Set.range (J j)} (ρ.Slots j N) A :=
  (1 : Matrix (ρ.Slots j N) (ρ.Slots j N) A).submatrix Subtype.val id -
    ((M j).submatrix id Subtype.val)ᵀ *
      (1 : Matrix (ρ.Slots j N) (ρ.Slots j N) A).submatrix (J j) id

/-- The equations of a model window: in every block those of a span and its orthogonal. -/
def modelEquations : Matrix (ρ.ChartRows J) (ρ.ModelSlots N) A :=
  Matrix.fromBlocks
    (Matrix.blockDiagonal' fun j => Matrix.fromBlocks (ρ.spanEquations J M j) 0 0 (M j)) 0 0
    (Matrix.of fun (s : Fin N) (t : Fin (2 * N)) => if (t : ℕ) = s then 1 else 0)

theorem map_modelEquations {A' : Type*} [CommRing A'] (f : A →+* A') :
    (ρ.modelEquations J M).map f = ρ.modelEquations J fun j => (M j).map f := by
  classical
  ext r c
  rcases r with ⟨j, i | a⟩ | s <;> rcases c with ⟨j', p | p⟩ | t <;>
    simp only [Matrix.map_apply, modelEquations, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, map_zero, Matrix.of_apply, apply_ite f, map_one]
  all_goals
    rcases eq_or_ne j j' with rfl | hj
    · simp [spanEquations, Matrix.mul_apply, Matrix.one_apply, apply_ite f]
    · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hj]

variable (y : ρ.ModelSlots N → A)

theorem modelEquations_mulVec_inl (j : Fin ρ.count)
    (i : {p : ρ.Slots j N // p ∉ Set.range (J j)}) :
    (ρ.modelEquations J M *ᵥ y) (.inl ⟨j, .inl i⟩) =
      y (.inl ⟨j, .inl i.1⟩) - ∑ a, y (.inl ⟨j, .inl (J j a)⟩) * M j a i.1 := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma]
  rw [Finset.sum_eq_single j (fun j' _ hj => ?_) (by simp)]
  · simp only [modelEquations, spanEquations, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.blockDiagonal'_apply_eq, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.submatrix_apply, id, sub_mul, Finset.sum_sub_distrib,
      Finset.sum_mul]
    congr 1
    · simp [Matrix.one_apply]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => by simp [Matrix.one_apply, mul_comm]
  · simp [modelEquations, Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hj)]

theorem modelEquations_mulVec_inr (j : Fin ρ.count) (a : Fin (d j)) :
    (ρ.modelEquations J M *ᵥ y) (.inl ⟨j, .inr a⟩) =
      ∑ p, M j a p * y (.inl ⟨j, .inr p⟩) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma]
  rw [Finset.sum_eq_single j (fun j' _ hj => ?_) (by simp)]
  · simp [modelEquations]
  · simp [modelEquations, Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hj)]

theorem modelEquations_mulVec_unit (s : Fin N) :
    (ρ.modelEquations J M *ᵥ y) (.inr s) = y (.inr (Fin.castLE (by omega) s)) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, modelEquations,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
    Finset.sum_const_zero, zero_add, Matrix.of_apply, ite_mul, one_mul]
  exact (Fintype.sum_eq_single (Fin.castLE (by omega) s)
    fun t ht => if_neg fun h => ht (Fin.ext (by simpa using h))).trans (if_pos rfl)

variable {J M} in
open scoped Classical in
/-- The equations have the identity in the columns of the pivots. -/
theorem modelEquations_submatrix
    (hM : ∀ j, (M j).submatrix id (J j) = 1) :
    (ρ.modelEquations J M).submatrix id (ρ.modelPivot J) = 1 := by
  classical
  ext r c
  rcases r with ⟨j, i | a⟩ | s <;> rcases c with ⟨j', p | b⟩ | t <;>
    simp only [Matrix.submatrix_apply, id, modelEquations, modelPivot, Sum.map_inl, Sum.map_inr,
      Sigma.map, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply, reduceCtorEq, if_false]
  iterate 4
    · rcases eq_or_ne j j' with rfl | hj
      · first
        | · have hp : ∀ a, J j a ≠ p.1 := fun a ha => p.2 ⟨a, ha⟩
            simp [spanEquations, Matrix.mul_apply, Matrix.one_apply, hp, Subtype.ext_iff]
        | · have hab := congrFun (congrFun (hM j) a) b
            simpa [Matrix.one_apply] using hab
        | simp
      · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hj, hj]
  simp [Fin.ext_iff, eq_comm]

end LanglandsStatement.MatrixRealisation

namespace LanglandsStatement.MatrixRealisation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {N : ℕ} {d : ρ.AmbientDim N} {J : ∀ j, Fin (d j) → ρ.Slots j N}

variable (J) in
/-- The matrices of a point of the chart. -/
def pointMatrix (x : Grassmannian.ProductVariables J → k) (j : Fin ρ.count) :
    Matrix (Fin (d j)) (ρ.Slots j N) k :=
  (Grassmannian.productNormal J k j).map (MvPolynomial.eval x)

theorem pointMatrix_submatrix (hJ : ∀ j, Function.Injective (J j))
    (x : Grassmannian.ProductVariables J → k) (j : Fin ρ.count) :
    (ρ.pointMatrix J x j).submatrix id (J j) = 1 := by
  rw [pointMatrix, Matrix.submatrix_map, Grassmannian.productNormal_submatrix hJ,
    Matrix.map_one _ (map_zero _) (map_one _)]

/-- The zeros of the equations. -/
theorem modelEquations_mulVec_eq_zero_iff (hJ : ∀ j, Function.Injective (J j))
    (x : Grassmannian.ProductVariables J → k) {y : ρ.ModelSlots N → k} :
    ρ.modelEquations J (ρ.pointMatrix J x) *ᵥ y = 0 ↔
      (∀ j, (fun p => y (.inl ⟨j, .inl p⟩)) ∈
          Submodule.span k (Set.range (ρ.pointMatrix J x j).row) ∧
        ∀ w ∈ Submodule.span k (Set.range (ρ.pointMatrix J x j).row),
          ∑ p, w p * y (.inl ⟨j, .inr p⟩) = 0) ∧
      ∀ s : Fin (2 * N), (s : ℕ) < N → y (.inr s) = 0 := by
  refine Iff.trans ?_ (and_congr (forall_congr' fun j => and_congr
    (Grassmannian.mem_span_row_iff (ρ.pointMatrix_submatrix hJ x j)).symm
      Grassmannian.dotProduct_eq_zero_span_iff.symm) Iff.rfl)
  simp only [funext_iff, Pi.zero_apply]
  constructor
  · intro h
    refine ⟨fun j => ⟨fun i hi => ?_, fun a => ?_⟩, fun s hs => ?_⟩
    · have h1 := h (.inl ⟨j, .inl ⟨i, hi⟩⟩)
      rwa [modelEquations_mulVec_inl, sub_eq_zero] at h1
    · exact (ρ.modelEquations_mulVec_inr J _ y j a).symm.trans (h (.inl ⟨j, .inr a⟩))
    · exact (ρ.modelEquations_mulVec_unit J _ y ⟨s, hs⟩).symm.trans (h (.inr ⟨s, hs⟩))
  · rintro ⟨h, ht⟩ (⟨j, ⟨i, hi⟩ | a⟩ | s)
    · rw [modelEquations_mulVec_inl, sub_eq_zero]
      exact (h j).1 i hi
    · rw [modelEquations_mulVec_inr]
      exact (h j).2 a
    · rw [modelEquations_mulVec_unit]
      exact ht _ s.2

section Single

variable (j : Fin ρ.count) (w z : ρ.Slots j N → k)

/-- A vector supported in one block. -/
def blockVector : ρ.ModelSlots N → k :=
  Sum.elim (fun q => Sum.elim (Pi.single (M := fun i => ρ.Slots i N → k) j w q.1)
    (Pi.single (M := fun i => ρ.Slots i N → k) j z q.1) q.2) 0

theorem blockVector_mem_modelWindow_iff {g : LoopGroup k H k} :
    ρ.blockVector j w z ∈ ρ.modelWindow N g ↔
      w ∈ ρ.window N g j ∧ ∀ v ∈ ρ.window N g j, ∑ p, v p * z p = 0 := by
  classical
  refine ⟨fun h => by simpa [blockVector] using h.1 j, fun h => ⟨fun i => ?_, fun s _ => rfl⟩⟩
  rcases eq_or_ne i j with rfl | hi
  · simpa [blockVector] using h
  · simp [blockVector, Pi.single_eq_of_ne hi]
    exact zero_mem (ρ.window N g i)

end Single

/-- The equations cut out the model window of a loop exactly when its windows are the row
spans. -/
theorem modelWindow_eq_iff (hJ : ∀ j, Function.Injective (J j))
    (x : Grassmannian.ProductVariables J → k) {g : LoopGroup k H k} :
    (∀ y, y ∈ ρ.modelWindow N g ↔ ρ.modelEquations J (ρ.pointMatrix J x) *ᵥ y = 0) ↔
      ∀ j, ρ.window N g j = Submodule.span k (Set.range (ρ.pointMatrix J x j).row) := by
  classical
  constructor
  · intro h j
    refine SetLike.ext fun w => ?_
    have hsingle : ∀ i, (fun p => ρ.blockVector j w 0 (.inl ⟨i, .inl p⟩)) =
        Pi.single (M := fun i => ρ.Slots i N → k) j w i := fun i => rfl
    refine ⟨fun hw => ?_, fun hw => ?_⟩
    · have h1 := (ρ.modelEquations_mulVec_eq_zero_iff hJ x).1
        ((h _).1 ((ρ.blockVector_mem_modelWindow_iff j w 0).2 ⟨hw, by simp⟩))
      have h2 := (h1.1 j).1
      rwa [hsingle, Pi.single_eq_same] at h2
    · refine ((ρ.blockVector_mem_modelWindow_iff j w 0).1 ((h _).2
        ((ρ.modelEquations_mulVec_eq_zero_iff hJ x).2 ⟨fun i => ⟨?_, ?_⟩, fun s _ => rfl⟩))).1
      · rw [hsingle]
        rcases eq_or_ne i j with rfl | hi
        · rwa [Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hi]
          exact zero_mem _
      · intro v _
        rcases eq_or_ne i j with rfl | hi
        · simp [blockVector]
        · simp [blockVector, Pi.single_eq_of_ne hi]
  · intro h y
    rw [ρ.modelEquations_mulVec_eq_zero_iff hJ x]
    simp [modelWindow, h]

/-- Windows whose model window meets the span of the pivots only in `0` lie in the chart. -/
theorem exists_pointMatrix_of_transverse (hJ : ∀ j, Function.Injective (J j))
    {g : LoopGroup k H k}
    (h : ∀ y ∈ ρ.modelWindow N g,
      (∀ c, c ∉ Set.range (ρ.modelPivot J) → y c = 0) → y = 0) :
    ∃ x : Grassmannian.ProductVariables J → k,
      ∀ j, ρ.window N g j = Submodule.span k (Set.range (ρ.pointMatrix J x j).row) := by
  classical
  have hsupp : ∀ (j : Fin ρ.count) (w z : ρ.Slots j N → k), (∀ a, w (J j a) = 0) →
      (∀ p, p ∉ Set.range (J j) → z p = 0) →
        ∀ c, c ∉ Set.range (ρ.modelPivot J) → ρ.blockVector j w z c = 0 := by
    intro j w z hw hz c hc
    rcases c with ⟨i, p | p⟩ | t
    · rcases eq_or_ne i j with rfl | hi
      · by_cases hp : p ∈ Set.range (J i)
        · obtain ⟨a, rfl⟩ := hp
          simpa [blockVector] using hw a
        · exact absurd ⟨.inl ⟨i, .inl ⟨p, hp⟩⟩, rfl⟩ hc
      · simp [blockVector, Pi.single_eq_of_ne hi]
    · rcases eq_or_ne i j with rfl | hi
      · by_cases hp : p ∈ Set.range (J i)
        · obtain ⟨a, rfl⟩ := hp
          exact absurd ⟨.inl ⟨i, .inr a⟩, rfl⟩ hc
        · simpa [blockVector] using hz p hp
      · simp [blockVector, Pi.single_eq_of_ne hi]
    · rfl
  -- restriction to the columns of the chart is bijective on each window
  let res : ∀ j, ρ.window N g j →ₗ[k] (Fin (d j) → k) := fun j =>
    (LinearMap.funLeft k k (J j)).comp (ρ.window N g j).subtype
  have hinj : ∀ j, Function.Injective (res j) := fun j => by
    refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun w hw => Subtype.ext ?_)
    have h1 := h _ ((ρ.blockVector_mem_modelWindow_iff j w.1 0).2 ⟨w.2, by simp⟩)
      (hsupp j w.1 0 (fun a => congrFun hw a) fun p _ => rfl)
    funext p
    simpa [blockVector] using congrFun h1 (.inl ⟨j, .inl p⟩)
  have hsurj : ∀ j, Function.Surjective (res j) := fun j => by
    refine LinearMap.range_eq_top.1 (by_contra fun hne => ?_)
    obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    refine hφ ((Pi.basisFun k (Fin (d j))).ext fun a => ?_)
    let z : ρ.Slots j N → k :=
      ∑ b, φ (Pi.single b 1) • Pi.single (J j b) (1 : k)
    have hz : ∀ b, z (J j b) = φ (Pi.single b 1) := fun b => by
      simp [z, Pi.single_apply, (hJ j).eq_iff]
    have horth : ∀ v ∈ ρ.window N g j, ∑ p, v p * z p = 0 := fun v hv => by
      have h1 := hle ⟨⟨v, hv⟩, rfl⟩
      rw [LinearMap.mem_ker, ← (Pi.basisFun k (Fin (d j))).sum_repr (res j ⟨v, hv⟩), map_sum]
        at h1
      simp only [z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm, ← h1]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [res, Pi.single_apply, Pi.basisFun_apply, LinearMap.funLeft_apply]
    have h2 := h _ ((ρ.blockVector_mem_modelWindow_iff j 0 z).2 ⟨zero_mem _, horth⟩)
      (hsupp j 0 z (fun _ => rfl) fun p hp => by
        simp only [z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_eq_zero fun b _ => by
          rw [Pi.single_eq_of_ne (fun e => hp ⟨b, e.symm⟩), mul_zero])
    have h3 := congrFun h2 (.inl ⟨j, .inr (J j a)⟩)
    simp only [blockVector, Sum.elim_inl, Sum.elim_inr, Pi.single_eq_same, Pi.zero_apply, hz] at h3
    simpa [Pi.basisFun_apply] using h3
  choose v hv using fun j a => hsurj j (Pi.single a 1)
  refine ⟨fun q => (v q.1 q.2.1).1 q.2.2.1, fun j => ?_⟩
  have hM : ρ.pointMatrix J (fun q => (v q.1 q.2.1).1 q.2.2.1) j =
      Matrix.of fun a => (v j a).1 :=
    Grassmannian.map_productNormal J hJ (MvPolynomial.eval _)
      (Matrix.ext fun a b => by
        have h1 := congrFun (hv j a) b
        simpa [res, LinearMap.funLeft_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using h1)
      fun p => MvPolynomial.eval_X (Sigma.mk (β := fun j => Grassmannian.ChartVariables (J j)) j p)
  rw [hM]
  refine le_antisymm (fun w hw => ?_) (Submodule.span_le.2 ?_)
  · have h1 : (⟨w, hw⟩ : ρ.window N g j) = ∑ a, w (J j a) • v j a := hinj j (by
      simp only [map_sum, map_smul, hv]
      ext b
      simp [res, LinearMap.funLeft_apply, Pi.single_apply])
    have h2 := congrArg Subtype.val h1
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at h2
    rw [h2]
    exact sum_mem fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  · rintro _ ⟨a, rfl⟩
    exact (v j a).2

/-- Every family of windows lies in a chart. -/
theorem exists_pointMatrix (g : LoopGroup k H k) (N : ℕ) :
    ∃ (d : ρ.AmbientDim N) (J : ∀ j, Fin (d j) → ρ.Slots j N)
      (_ : ∀ j, Function.Injective (J j)) (x : Grassmannian.ProductVariables J → k),
      ∀ j, ρ.window N g j = Submodule.span k (Set.range (ρ.pointMatrix J x j).row) := by
  classical
  have hframe : ∀ j, ∃ (d : Fin (Fintype.card (ρ.Slots j N) + 1))
      (M : Matrix (Fin d) (ρ.Slots j N) k) (J : Fin d → ρ.Slots j N),
      IsUnit (M.submatrix id J).det ∧ Submodule.span k (Set.range M.row) = ρ.window N g j :=
    fun j => ⟨⟨_, ρ.finrank_window_lt N g j⟩, Grassmannian.exists_frame _⟩
  choose d M J hJ hM using hframe
  have hinj : ∀ j, Function.Injective (J j) := fun j a b hab => by
    by_contra hne
    exact (hJ j).ne_zero (Matrix.det_zero_of_column_eq hne fun i => by
      simp only [Matrix.submatrix_apply, id]
      exact congrArg (M j i) hab)
  let M' := fun j => ((M j).submatrix id (J j))⁻¹ * M j
  refine ⟨d, J, hinj, fun q => M' q.1 q.2.1 q.2.2.1, fun j => ?_⟩
  have hM' : ρ.pointMatrix J (fun q => M' q.1 q.2.1 q.2.2.1) j = M' j :=
    Grassmannian.map_productNormal J hinj (MvPolynomial.eval _)
      (by
        rw [Matrix.submatrix_mul _ _ id id _ Function.bijective_id, Matrix.submatrix_id_id,
          Matrix.nonsing_inv_mul _ (hJ j)])
      fun p => MvPolynomial.eval_X (Sigma.mk (β := fun j => Grassmannian.ChartVariables (J j)) j p)
  rw [hM', ← hM j]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;> rintro _ ⟨a, rfl⟩
  · refine (Submodule.mem_span_range_iff_exists_fun k).2
      ⟨(M j).submatrix id (J j) a, funext fun p => ?_⟩
    have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv_cancel_left _ (M j) (hJ j)) a) p
    simp only [Matrix.mul_apply, Matrix.row, M', Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h1 ⊢
    exact h1
  · exact (Submodule.mem_span_range_iff_exists_fun k).2
      ⟨((M j).submatrix id (J j))⁻¹ a, funext fun p => by
        simp [Matrix.mul_apply, Matrix.row, M']⟩

end LanglandsStatement.MatrixRealisation

end
