/-
The complex linear part of the extended Hessian of a 3-dimensional bifold.
-/
import Canon.Lemmas.InstantonFloer.Webs.CylinderSlices
import Canon.Lemmas.InstantonFloer.Webs.SliceAlgebra

/-!
# The complex linear part of the extended Hessian

A field `ξ` of length one on a 3-dimensional bifold gives a complex structure `I` of the pairs of a
section and a 1-form.  For the extended Hessian `D_B` of a connection `B` the difference of `D_B I`
and `I D_B` is a real matrix, made of the first derivatives of the metric and of the field.  So the
operator `S D_B - I S D_B I` of a slice is the complex linear part `(D_B - I D_B I) / 2` up to a
complex linear matrix, which does not depend on `B`.

## Main definitions

* `InstantonWeb.Dolbeault.sliceMatrix`: the matrix.
* `InstantonWeb.Dolbeault.sliceTerm`: the matrix applied to a pair.

## Main results

* `InstantonWeb.Dolbeault.sliceOperator_eq`: **the operator of a slice.**
* `InstantonWeb.Dolbeault.sliceTerm_fieldI`: the matrix is complex linear.
* `InstantonWeb.Dolbeault.contDiffOn_sliceMatrix`: the matrix is smooth.
-/

open scoped Manifold ContDiff Matrix Topology
open Filter GaugeAnalysis GaugeAnalysis.ComplexField

noncomputable section

namespace InstantonWeb.Dolbeault

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  {A : BifoldAtlas 3 I M S}

/-- The components `(h, b)` of a pair at a point of a chart. -/
def entries (u : FramePair A) (i : A.Index) (x : Coord 3) : Fin 4 → End3 :=
  Fin.cons (u.1 i x) (u.2 i x)

variable (g : BifoldMetric A) (ξ : A.Index → Coord 3 → Coord 3) (i : A.Index) (x : Coord 3)

/-- The part of order zero of the extended Hessian, on pairs `(h, b)`. -/
def divergenceMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of (Fin.cons (Fin.cons 0 fun ν => (√(g.gram i x).det)⁻¹ *
    ∑ μ, pderiv μ (fun y => √(g.gram i y).det * (g.gram i y)⁻¹ μ ν) x) 0)

/-- The derivative of the complex structure of a field along the coordinate `μ`. -/
def structureDeriv (μ : Fin 3) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun σ τ => pderiv μ (fun y => fieldStructure (g.gram i y) (ξ i y) σ τ) x

/-- The difference of `D I` and `I D` for the extended Hessian `D` and the complex structure `I` of
a field. -/
def commutatorMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  (fieldStructure (g.gram i x) (ξ i x))ᵀ * divergenceMatrix g i x -
    divergenceMatrix g i x * (fieldStructure (g.gram i x) (ξ i x))ᵀ -
      ∑ μ, symbolMatrix (g.gram i x) μ * (structureDeriv g ξ i x μ)ᵀ

/-- The difference of the operator of a slice and the complex linear part of the extended
Hessian. -/
def sliceMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  (2 : ℝ)⁻¹ • ((fieldStructure (g.gram i x) (ξ i x))ᵀ *
    (normalMatrix (g.gram i x) (ξ i x) * commutatorMatrix g ξ i x))

/-- The matrix `InstantonWeb.Dolbeault.sliceMatrix` applied to a pair. -/
def sliceTerm (u : FramePair A) : FramePair A :=
  (fun i x => ∑ σ, sliceMatrix g ξ i x 0 σ • entries u i x σ,
    fun i x k => ∑ σ, sliceMatrix g ξ i x k.succ σ • entries u i x σ)

variable {g ξ i x}

/-- Two pairs agree at a point if all functionals read the same components. -/
private theorem eq_of_entries {u v : FramePair A} (h : ∀ c : End3 →ₗ[ℝ] ℝ,
    (fun ρ => c (entries u i x ρ)) = fun ρ => c (entries v i x ρ)) :
    u.1 i x = v.1 i x ∧ u.2 i x = v.2 i x :=
  ⟨end3_ext fun c => congrFun (h c) 0, funext fun k => end3_ext fun c => congrFun (h c) k.succ⟩

/-- The components of the complex structure of a field. -/
theorem entries_fieldI (u : FramePair A) (x : Coord 3) (ρ : Fin 4) :
    entries (fieldI g ξ u) i x ρ =
      ∑ σ, -fieldStructure (g.gram i x) (ξ i x) σ ρ • entries u i x σ := by
  have h : ∑ σ, fieldStructure (g.gram i x) (ξ i x) σ ρ • entries u i x σ =
      -entries (fieldI g ξ u) i x ρ :=
    congrFun (congrFun (rotate_cylinderForm (g := g) (ξ := ξ) (fun _ => u) i) (timeCons 0 x)) ρ
  rw [← neg_eq_iff_eq_neg.2 h, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun σ _ => (neg_smul (_ : ℝ) (entries u i x σ)).symm

private theorem map_fieldI (c : End3 →ₗ[ℝ] ℝ) (u : FramePair A) :
    (fun σ => c (entries (fieldI g ξ u) i x σ)) =
      -((fieldStructure (g.gram i x) (ξ i x))ᵀ *ᵥ fun σ => c (entries u i x σ)) := by
  ext ρ
  rw [entries_fieldI]
  simp [Matrix.mulVec, dotProduct]

private theorem map_halfNormal (c : End3 →ₗ[ℝ] ℝ) (u : FramePair A) :
    (fun ρ => c (entries (halfNormal g ξ u) i x ρ)) = (2 : ℝ)⁻¹ •
      ((fun ρ => c (entries u i x ρ)) +
        normalMatrix (g.gram i x) (ξ i x) *ᵥ fun ρ => c (entries u i x ρ)) := by
  ext ρ
  refine Fin.cases ?_ (fun k => ?_) ρ
  · change c (u.1 i x) = _
    simp [normalMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ (n := 3), entries]
    ring
  · rw [show entries (halfNormal g ξ u) i x k.succ = _ from halfNormal_snd u i x k]
    simp [normalMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ (n := 3), entries,
      mul_assoc, ← Finset.mul_sum]
    ring

private theorem map_sliceTerm (c : End3 →ₗ[ℝ] ℝ) (u : FramePair A) :
    (fun ρ => c (entries (sliceTerm g ξ u) i x ρ)) =
      sliceMatrix g ξ i x *ᵥ fun ρ => c (entries u i x ρ) := by
  have h (ρ) : entries (sliceTerm g ξ u) i x ρ =
      ∑ σ, sliceMatrix g ξ i x ρ σ • entries u i x σ := Fin.cases rfl (fun _ => rfl) ρ
  ext ρ
  rw [h]
  simp [Matrix.mulVec, dotProduct]

/-- The components of the extended Hessian, read by a functional on the coefficients. -/
private theorem map_hessian (hx : x ∈ A.domain i) {u : FramePair A}
    (hu : ∀ σ, DifferentiableAt ℝ (fun y => entries u i y σ) x) (B : FrameOneForm A)
    (c : End3 →ₗ[ℝ] ℝ) :
    (fun ρ => c (entries (hessian g B u) i x ρ)) =
      ∑ μ, symbolMatrix (g.gram i x) μ *ᵥ
        (fun σ => c (derivZero (B i) (fun y => entries u i y σ) x μ)) +
      divergenceMatrix g i x *ᵥ fun σ => c (entries u i x σ) := by
  have hn := (A.isOpen_domain i).mem_nhds hx
  have hw (μ ν) : DifferentiableAt ℝ (fun y => √(g.gram i y).det * (g.gram i y)⁻¹ μ ν) x :=
    (((contDiffOn_sqrt_det g i).mul (contDiffOn_inv_gram g i μ ν)).contDiffAt hn).differentiableAt
      (by simp)
  have hs : √(g.gram i x).det ≠ 0 := (Real.sqrt_pos.2 (g.posDef_gram i x hx).det_pos).ne'
  have hb (k : Fin 3) : DifferentiableAt ℝ (fun y => u.2 i y k) x := hu k.succ
  have h0 (y) : entries u i y 0 = u.1 i y := rfl
  have h0' (y) (k : Fin 3) : entries u i y k.succ = u.2 i y k := rfl
  ext ρ
  refine Fin.cases ?_ (fun k => ?_) ρ
  · have h1 (μ : Fin 3) : (fun y => √(g.gram i y).det • ∑ ν, (g.gram i y)⁻¹ μ ν • u.2 i y ν) =
        fun y => ∑ ν, (√(g.gram i y).det * (g.gram i y)⁻¹ μ ν) • u.2 i y ν := by
      funext y
      simp only [Finset.smul_sum, smul_smul]
    change c (-derivAdjoint (g.gram i) (B i) (u.2 i) x) = _
    rw [derivAdjoint_eq, neg_neg]
    simp only [h1, derivZero_sum_smul (hw _) hb]
    simp only [h0, h0', map_smul, map_sum, map_add, smul_eq_mul, Pi.add_apply, Finset.sum_apply,
      Matrix.mulVec, dotProduct, symbolMatrix, divergenceMatrix, Matrix.of_apply,
      Fin.sum_univ_succ (n := 3), Fin.cons_zero, Fin.cons_succ, zero_mul, zero_add, Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
    rw [add_comm]
    congr 1
    exact Finset.sum_comm
  · change c ((√(g.gram i x).det)⁻¹ • ∑ d, g.gram i x k d •
        derivOne (B i) (u.2 i) x (d + 1) (d + 2) - derivZero (B i) (u.1 i) x k) = _
    simp only [derivOne_eq, h0, h0', map_smul, map_add, map_sub, smul_eq_mul, Pi.add_apply,
      Matrix.mulVec, dotProduct, symbolMatrix, divergenceMatrix, Matrix.of_apply,
      Fin.sum_univ_succ (n := 3), Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, Fin.sum_univ_three, cross_apply]
    fin_cases k <;> simp <;> ring

private theorem differentiableAt_structure (hx : x ∈ A.domain i)
    (hξ : DifferentiableAt ℝ (ξ i) x) (σ ρ : Fin 4) :
    DifferentiableAt ℝ (fun y => fieldStructure (g.gram i y) (ξ i y) σ ρ) x := by
  have hn := (A.isOpen_domain i).mem_nhds hx
  have h1 (μ) : DifferentiableAt ℝ (fun y => ξ i y μ) x := by fun_prop
  have h2 (μ ν) : DifferentiableAt ℝ (fun y => g.gram i y μ ν) x :=
    ((g.contDiffOn_gram i μ ν).contDiffAt hn).differentiableAt (by simp)
  have hs : √(g.gram i x).det ≠ 0 := (Real.sqrt_pos.2 (g.posDef_gram i x hx).det_pos).ne'
  have h3 : DifferentiableAt ℝ (fun y => (√(g.gram i y).det)⁻¹) x :=
    (((contDiffOn_sqrt_det g i).contDiffAt hn).differentiableAt (by simp)).fun_inv hs
  have h4 (k) : DifferentiableAt ℝ (fun y => (g.gram i y *ᵥ ξ i y) k) x := by
    simp only [Matrix.mulVec, dotProduct]
    exact DifferentiableAt.fun_sum fun μ _ => (h2 k μ).fun_mul (h1 μ)
  refine Fin.cases ?_ (fun k => ?_) σ <;> refine Fin.cases ?_ (fun l => ?_) ρ
  · exact differentiableAt_const _
  · exact (h4 l).fun_neg
  · exact h1 k
  · refine h3.fun_mul ?_
    simp only [cross_apply]
    fin_cases k <;> exact ((h4 _).fun_mul (h2 _ _)).fun_sub ((h4 _).fun_mul (h2 _ _))

/-- The extended Hessian commutes with the complex structure of a field up to a real matrix. -/
private theorem map_hessian_fieldI (hx : x ∈ A.domain i) (hξ : DifferentiableAt ℝ (ξ i) x)
    {u : FramePair A} (hu : ∀ σ, DifferentiableAt ℝ (fun y => entries u i y σ) x)
    (B : FrameOneForm A) (c : End3 →ₗ[ℝ] ℝ) :
    (fun ρ => c (entries (hessian g B (fieldI g ξ u)) i x ρ)) =
      -((fieldStructure (g.gram i x) (ξ i x))ᵀ *ᵥ fun ρ => c (entries (hessian g B u) i x ρ)) +
        commutatorMatrix g ξ i x *ᵥ fun ρ => c (entries u i x ρ) := by
  have hJ := differentiableAt_structure (g := g) hx hξ
  have h1 (ρ) : (fun y => entries (fieldI g ξ u) i y ρ) = fun y =>
      ∑ σ, -fieldStructure (g.gram i y) (ξ i y) σ ρ • entries u i y σ :=
    funext fun y => entries_fieldI u y ρ
  have hu' (ρ) : DifferentiableAt ℝ (fun y => entries (fieldI g ξ u) i y ρ) x := by
    rw [h1]
    exact DifferentiableAt.fun_sum fun σ _ => (hJ σ ρ).fun_neg.fun_smul (hu σ)
  have h2 (μ) : (fun ρ => c (derivZero (B i) (fun y => entries (fieldI g ξ u) i y ρ) x μ)) =
      -((structureDeriv g ξ i x μ)ᵀ *ᵥ fun σ => c (entries u i x σ)) -
        (fieldStructure (g.gram i x) (ξ i x))ᵀ *ᵥ
          fun σ => c (derivZero (B i) (fun y => entries u i y σ) x μ) := by
    ext ρ
    rw [h1, derivZero_sum_smul (fun σ => (hJ σ ρ).fun_neg) hu]
    have h3 (σ) : pderiv μ (fun y => -fieldStructure (g.gram i y) (ξ i y) σ ρ) x =
        -structureDeriv g ξ i x μ σ ρ := by
      simp only [pderiv, fderiv_fun_neg]
      rfl
    simp [h3, Matrix.mulVec, dotProduct, Finset.sum_add_distrib, sub_eq_add_neg]
  rw [map_hessian hx hu', map_hessian hx hu, map_fieldI]
  have h4 (v : Fin 3 → Fin 4 → ℝ) (T : Matrix (Fin 4) (Fin 4) ℝ) : T *ᵥ ∑ μ, v μ = ∑ μ, T *ᵥ v μ :=
    map_sum (Matrix.mulVecLin T) v Finset.univ
  simp only [h2, commutatorMatrix, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_neg,
    Matrix.sub_mulVec, Matrix.mulVec_mulVec, symbolMatrix_mul (g.posDef_gram i x hx),
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, h4, Matrix.sum_mulVec]
  abel

private theorem dotProduct_eq (h : ∑ μ, ∑ ν, g.gram i x μ ν * ξ i x μ * ξ i x ν = 1) :
    ξ i x ⬝ᵥ g.gram i x *ᵥ ξ i x = 1 := by
  rw [← h]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The operator of a slice** is the complex linear part of the extended Hessian up to a real
matrix, which does not depend on the connection. -/
theorem sliceOperator_eq (hx : x ∈ A.domain i) (hξ : DifferentiableAt ℝ (ξ i) x)
    (hf : ∑ μ, ∑ ν, g.gram i x μ ν * ξ i x μ * ξ i x ν = 1) {u : FramePair A}
    (hu : DifferentiableAt ℝ (u.1 i) x) (hu' : ∀ μ, DifferentiableAt ℝ (fun y => u.2 i y μ) x)
    (B : FrameOneForm A) :
    (sliceOperator g ξ B u).1 i x = ((2 : ℝ)⁻¹ • (hessian g B u -
        fieldI g ξ (hessian g B (fieldI g ξ u))) + sliceTerm g ξ u).1 i x ∧
      (sliceOperator g ξ B u).2 i x = ((2 : ℝ)⁻¹ • (hessian g B u -
        fieldI g ξ (hessian g B (fieldI g ξ u))) + sliceTerm g ξ u).2 i x := by
  refine eq_of_entries fun c => ?_
  have hG := g.posDef_gram i x hx
  have hf' := dotProduct_eq hf
  have h0 (v v' : FramePair A) : (fun ρ => c (entries (v + v') i x ρ)) =
      (fun ρ => c (entries v i x ρ)) + fun ρ => c (entries v' i x ρ) :=
    funext (Fin.cases (map_add c _ _) fun _ => map_add c _ _)
  have h1 (v v' : FramePair A) : (fun ρ => c (entries (v - v') i x ρ)) =
      (fun ρ => c (entries v i x ρ)) - fun ρ => c (entries v' i x ρ) :=
    funext (Fin.cases (map_sub c _ _) fun _ => map_sub c _ _)
  have h2 (r : ℝ) (v : FramePair A) : (fun ρ => c (entries (r • v) i x ρ)) =
      r • fun ρ => c (entries v i x ρ) :=
    funext (Fin.cases (map_smul c _ _) fun _ => map_smul c _ _)
  rw [sliceOperator, h0, h1, h2, h1, map_fieldI, map_fieldI, map_halfNormal, map_halfNormal,
    map_hessian_fieldI hx hξ (Fin.cases hu hu'), map_sliceTerm]
  set d := fun ρ => c (entries (hessian g B u) i x ρ)
  have h3 := congrArg Matrix.transpose (fieldStructure_mul_self hG hf')
  rw [Matrix.transpose_mul, Matrix.transpose_neg, Matrix.transpose_one] at h3
  have h4 := normalMatrix_mul hG hf'
  rw [sliceMatrix]
  set J := (fieldStructure (g.gram i x) (ξ i x))ᵀ
  set N := normalMatrix (g.gram i x) (ξ i x)
  have h5 : J *ᵥ (J *ᵥ d) = -d := by
    rw [Matrix.mulVec_mulVec, h3, Matrix.neg_mulVec, Matrix.one_mulVec]
  have h6 : J *ᵥ (N *ᵥ (J *ᵥ d)) = N *ᵥ d := by
    rw [Matrix.mulVec_mulVec d, h4, Matrix.neg_mulVec, Matrix.mulVec_neg, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec _ J J, h3, Matrix.neg_mulVec, Matrix.one_mulVec, neg_neg]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_neg, h5, h6, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec]
  module

/-- The matrix in the operator of a slice is complex linear. -/
theorem sliceTerm_fieldI (hx : x ∈ A.domain i) (hξ : DifferentiableAt ℝ (ξ i) x)
    (hf : ∀ᶠ y in 𝓝 x, ∑ μ, ∑ ν, g.gram i y μ ν * ξ i y μ * ξ i y ν = 1) (u : FramePair A) :
    (sliceTerm g ξ (fieldI g ξ u)).1 i x = (fieldI g ξ (sliceTerm g ξ u)).1 i x ∧
      (sliceTerm g ξ (fieldI g ξ u)).2 i x = (fieldI g ξ (sliceTerm g ξ u)).2 i x := by
  refine eq_of_entries fun c => ?_
  have hG := g.posDef_gram i x hx
  have hf' := dotProduct_eq hf.self_of_nhds
  have hJ := differentiableAt_structure (g := g) hx hξ
  have hn : ∀ᶠ y in 𝓝 x, fieldStructure (g.gram i y) (ξ i y) * fieldStructure (g.gram i y) (ξ i y) =
      -1 := by
    filter_upwards [hf, (A.isOpen_domain i).mem_nhds hx] with y hy hy'
    exact fieldStructure_mul_self (g.posDef_gram i y hy') (dotProduct_eq hy)
  have h1 (μ) : structureDeriv g ξ i x μ * fieldStructure (g.gram i x) (ξ i x) +
      fieldStructure (g.gram i x) (ξ i x) * structureDeriv g ξ i x μ = 0 := by
    ext σ ρ
    have h2 : pderiv μ (fun y => ∑ τ, fieldStructure (g.gram i y) (ξ i y) σ τ •
        fieldStructure (g.gram i y) (ξ i y) τ ρ) x = 0 := by
      have h3 : (fun y => ∑ τ, fieldStructure (g.gram i y) (ξ i y) σ τ •
          fieldStructure (g.gram i y) (ξ i y) τ ρ) =ᶠ[𝓝 x] fun _ => (-1 : Matrix _ _ ℝ) σ ρ :=
        hn.mono fun y hy => congrFun₂ hy σ ρ
      rw [pderiv_congr h3]
      simp [pderiv]
    rwa [pderiv_sum fun τ => (hJ σ τ).fun_smul (hJ τ ρ), Finset.sum_congr rfl fun τ _ =>
      pderiv_smul (hJ σ τ) (hJ τ ρ), Finset.sum_add_distrib] at h2
  have h3 := congrArg Matrix.transpose (fieldStructure_mul_self hG hf')
  rw [Matrix.transpose_mul, Matrix.transpose_neg, Matrix.transpose_one] at h3
  have h4 := normalMatrix_mul hG hf'
  have h5 (μ) : (structureDeriv g ξ i x μ)ᵀ * (fieldStructure (g.gram i x) (ξ i x))ᵀ =
      -((fieldStructure (g.gram i x) (ξ i x))ᵀ * (structureDeriv g ξ i x μ)ᵀ) := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, ← Matrix.transpose_neg]
    exact congrArg _ (eq_neg_of_add_eq_zero_right (h1 μ))
  have h6 (μ) (D : Matrix (Fin 4) (Fin 4) ℝ) : (fieldStructure (g.gram i x) (ξ i x))ᵀ *
      (symbolMatrix (g.gram i x) μ * D) = symbolMatrix (g.gram i x) μ *
        ((fieldStructure (g.gram i x) (ξ i x))ᵀ * D) := by
    rw [← Matrix.mul_assoc, ← symbolMatrix_mul hG, Matrix.mul_assoc]
  have h7 (D : Matrix (Fin 4) (Fin 4) ℝ) : (fieldStructure (g.gram i x) (ξ i x))ᵀ *
      ((fieldStructure (g.gram i x) (ξ i x))ᵀ * D) = -D := by
    rw [← Matrix.mul_assoc, h3, neg_one_mul]
  have h8 : commutatorMatrix g ξ i x * (fieldStructure (g.gram i x) (ξ i x))ᵀ =
      -((fieldStructure (g.gram i x) (ξ i x))ᵀ * commutatorMatrix g ξ i x) := by
    simp only [commutatorMatrix, Matrix.sub_mul, Matrix.mul_sub, Finset.sum_mul, Finset.mul_sum,
      Matrix.mul_assoc, h3, h5, h6, h7, Matrix.mul_neg, Matrix.mul_one, Finset.sum_neg_distrib]
    abel
  have h9 : sliceMatrix g ξ i x * (fieldStructure (g.gram i x) (ξ i x))ᵀ =
      (fieldStructure (g.gram i x) (ξ i x))ᵀ * sliceMatrix g ξ i x := by
    simp only [sliceMatrix, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, h8, Matrix.mul_neg]
    rw [← Matrix.mul_assoc (normalMatrix _ _), h4, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.mul_assoc]
  rw [map_sliceTerm, map_fieldI, map_fieldI, map_sliceTerm, Matrix.mulVec_neg,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h9]

/-- The complex structure of a smooth field is smooth. -/
theorem contDiffOn_fieldStructure (hξ : ContDiffOn ℝ ∞ (ξ i) (A.domain i)) (σ ρ : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => fieldStructure (g.gram i x) (ξ i x) σ ρ) (A.domain i) := by
  have hξ' (μ : Fin 3) : ContDiffOn ℝ ∞ (fun x => ξ i x μ) (A.domain i) := by fun_prop
  have hflat (k : Fin 3) : ContDiffOn ℝ ∞ (fun x => (g.gram i x *ᵥ ξ i x) k) (A.domain i) := by
    simp only [Matrix.mulVec, dotProduct]
    exact ContDiffOn.sum fun μ _ => (g.contDiffOn_gram i k μ).mul (hξ' μ)
  refine Fin.cases ?_ (fun k => ?_) σ <;> refine Fin.cases ?_ (fun l => ?_) ρ
  · exact contDiffOn_const
  · exact (hflat l).neg
  · exact hξ' k
  · refine ((contDiffOn_sqrt_det g i).inv fun x hx =>
      (Real.sqrt_pos.2 (g.posDef_gram i x hx).det_pos).ne').mul ?_
    simp only [cross_apply]
    fin_cases k <;> exact ((hflat _).mul (g.contDiffOn_gram i _ _)).sub
      ((hflat _).mul (g.contDiffOn_gram i _ _))

/-- The matrix in the operator of a slice is smooth. -/
theorem contDiffOn_sliceMatrix (hξ : ContDiffOn ℝ ∞ (ξ i) (A.domain i)) (ρ σ : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => sliceMatrix g ξ i x ρ σ) (A.domain i) := by
  have hp {f : Coord 3 → ℝ} (μ : Fin 3) (hf : ContDiffOn ℝ ∞ f (A.domain i)) :
      ContDiffOn ℝ ∞ (pderiv μ f) (A.domain i) :=
    (hf.fderiv_of_isOpen (A.isOpen_domain i) (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hm {T T' : Coord 3 → Matrix (Fin 4) (Fin 4) ℝ}
      (h : ∀ ρ σ, ContDiffOn ℝ ∞ (fun x => T x ρ σ) (A.domain i))
      (h' : ∀ ρ σ, ContDiffOn ℝ ∞ (fun x => T' x ρ σ) (A.domain i)) (ρ σ : Fin 4) :
      ContDiffOn ℝ ∞ (fun x => (T x * T' x) ρ σ) (A.domain i) := by
    simp only [Matrix.mul_apply]
    exact ContDiffOn.sum fun τ _ => (h ρ τ).mul (h' τ σ)
  have hs : ContDiffOn ℝ ∞ (fun x => (√(g.gram i x).det)⁻¹) (A.domain i) :=
    (contDiffOn_sqrt_det g i).inv fun x hx =>
      (Real.sqrt_pos.2 (g.posDef_gram i x hx).det_pos).ne'
  have hJ := contDiffOn_fieldStructure (g := g) hξ
  have hJ' (σ ρ : Fin 4) :
      ContDiffOn ℝ ∞ (fun x => (fieldStructure (g.gram i x) (ξ i x))ᵀ σ ρ) (A.domain i) := hJ ρ σ
  have hC (σ ρ : Fin 4) : ContDiffOn ℝ ∞ (fun x => divergenceMatrix g i x σ ρ) (A.domain i) := by
    refine Fin.cases ?_ (fun k => ?_) σ <;> refine Fin.cases ?_ (fun l => ?_) ρ
    · exact contDiffOn_const
    · exact hs.mul (ContDiffOn.sum fun μ _ => hp μ ((contDiffOn_sqrt_det g i).mul
        (contDiffOn_inv_gram g i μ l)))
    · exact contDiffOn_const
    · exact contDiffOn_const
  have hA (μ : Fin 3) (σ ρ : Fin 4) :
      ContDiffOn ℝ ∞ (fun x => symbolMatrix (g.gram i x) μ σ ρ) (A.domain i) := by
    refine Fin.cases ?_ (fun k => ?_) σ <;> refine Fin.cases ?_ (fun l => ?_) ρ
    · exact contDiffOn_const
    · exact contDiffOn_inv_gram g i μ l
    · exact contDiffOn_const
    · refine hs.mul ?_
      simp only [cross_apply]
      fin_cases l <;> exact ((g.contDiffOn_gram i _ _).mul contDiffOn_const).sub
        ((g.contDiffOn_gram i _ _).mul contDiffOn_const)
  have hN (σ ρ : Fin 4) :
      ContDiffOn ℝ ∞ (fun x => normalMatrix (g.gram i x) (ξ i x) σ ρ) (A.domain i) := by
    refine Fin.cases ?_ (fun k => ?_) σ <;> refine Fin.cases ?_ (fun l => ?_) ρ
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact ((hJ 0 k.succ).mul (hJ l.succ 0)).congr fun x _ => (neg_mul _ _).symm
  have hT (σ ρ : Fin 4) : ContDiffOn ℝ ∞ (fun x => commutatorMatrix g ξ i x σ ρ) (A.domain i) := by
    refine ((hm hJ' hC σ ρ).sub (hm hC hJ' σ ρ)).sub ?_
    simp only [Matrix.sum_apply]
    exact ContDiffOn.sum fun μ _ => hm (hA μ) (fun σ ρ => hp μ (hJ ρ σ)) σ ρ
  exact contDiffOn_const.mul (hm hJ' (hm hN hT) ρ σ)

end InstantonWeb.Dolbeault
