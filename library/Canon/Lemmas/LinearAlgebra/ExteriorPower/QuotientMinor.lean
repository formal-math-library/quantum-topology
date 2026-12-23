import Canon.LinearAlgebra.ExteriorPower.DeterminantLine
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Determinant

/-!
# The top exterior power of a quotient by the span of rows

Let `V` be the span of the `d` independent rows of a matrix `M` with `d + e` columns. For `e` further
rows `w` the determinant of the square matrix `(M; w)` depends on the classes of `w` modulo `V`
alone, and is the coordinate of their wedge in the line `det(k^{d+e}/V)`. So a number that changes
with the frame `M` of `V` as its minors do is an element of this line.

## Main results

* `Module.existsUnique_determinantLine_quotient`: the element.
-/

noncomputable section

namespace Module

/-- An alternating map in as many variables as a basis has elements is its value at the basis times
the determinant. -/
theorem alternatingMap_eq_det_smul {R M N ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Fintype ι] [DecidableEq ι] (b : Basis ι R M)
    (f : M [⋀^ι]→ₗ[R] N) (v : ι → M) : f v = b.det v • f b := by
  have h : f = (LinearMap.toSpanSingleton R N (f b)).compAlternatingMap b.det := by
    refine Basis.ext_alternating b fun σ hσ => ?_
    let τ : Equiv.Perm ι := Equiv.ofBijective σ hσ.bijective_of_finite
    have h1 : f (b ∘ σ) = Equiv.Perm.sign τ • f b := f.map_perm b τ
    have h2 : b.det (b ∘ σ) = Equiv.Perm.sign τ • b.det b := b.det.map_perm b τ
    change f (b ∘ σ) = b.det (b ∘ σ) • f b
    rw [h1, h2, b.det_self, Units.smul_def, Units.smul_def, zsmul_one, Int.cast_smul_eq_zsmul]
  exact congrArg (fun g => g v) h

variable {k ι : Type*} [Field k] {d e : ℕ} {M : Matrix (Fin d) ι k}

/-- The determinant of rows completed by further rows is, up to a constant, that of the classes of
the further rows in a basis of the quotient. -/
theorem det_fromRows (ε : Fin d ⊕ Fin e ≃ ι)
    (b : Basis (Fin e) k ((ι → k) ⧸ Submodule.span k (Set.range M.row))) {w₀ : Matrix (Fin e) ι k}
    (h₀ : ∀ i, (Submodule.span k (Set.range M.row)).mkQ (w₀.row i) = b i)
    (w : Matrix (Fin e) ι k) :
    ((M.fromRows w).submatrix id ε).det =
      b.det (fun i => (Submodule.span k (Set.range M.row)).mkQ (w.row i)) *
        ((M.fromRows w₀).submatrix id ε).det := by
  let V := Submodule.span k (Set.range M.row)
  let B : Matrix (Fin e) (Fin e) k := Matrix.of fun i l => b.repr (V.mkQ (w.row i)) l
  have hA : ∀ i, ∃ a : Fin d → k, ∑ l, a l • M.row l = w.row i - ∑ l, B i l • w₀.row l := by
    intro i
    refine (Submodule.mem_span_range_iff_exists_fun k).1 ((Submodule.Quotient.mk_eq_zero V).1 ?_)
    change V.mkQ _ = 0
    rw [map_sub, map_sum, sub_eq_zero]
    simp only [map_smul, B, Matrix.of_apply, V, h₀]
    exact (b.sum_repr _).symm
  choose A hA using hA
  have hw : M.fromRows w = Matrix.fromBlocks 1 0 (Matrix.of A) B * M.fromRows w₀ := by
    rw [Matrix.fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero]
    congr 1
    ext i x
    have := congrFun (hA i) x
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.row] at this
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.of_apply]
    rw [this]
    ring
  rw [hw, Matrix.submatrix_mul _ _ id id ε Function.bijective_id, Matrix.submatrix_id_id,
    Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, b.det_apply,
    ← Matrix.det_transpose]
  rfl

/-- **A number that changes as the minors of a frame is an element of the determinant line of the
quotient.** -/
theorem existsUnique_determinantLine_quotient [Fintype ι] (hM : LinearIndependent k M.row)
    (ε : Fin d ⊕ Fin e ≃ ι) (c : k) :
    ∃! ω : determinantLine k ((ι → k) ⧸ Submodule.span k (Set.range M.row)),
      ∀ w : Matrix (Fin e) ι k, ((M.fromRows w).submatrix id ε).det •
          (ω : ExteriorAlgebra k ((ι → k) ⧸ Submodule.span k (Set.range M.row))) =
        c • ExteriorAlgebra.ιMulti k e fun i =>
          (Submodule.span k (Set.range M.row)).mkQ (w.row i) := by
  let V := Submodule.span k (Set.range M.row)
  have hQ : finrank k ((ι → k) ⧸ V) = e := by
    have h1 := V.finrank_quotient_add_finrank
    rw [finrank_span_eq_card hM, Fintype.card_fin, finrank_pi, ← Fintype.card_congr ε,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h1
    omega
  let b : Basis (Fin e) k ((ι → k) ⧸ V) := finBasisOfFinrankEq k _ hQ
  choose w₀ h₀ using fun i => V.mkQ_surjective (b i)
  have hδ : ((M.fromRows (Matrix.of w₀)).submatrix id ε).det ≠ 0 := by
    let v : Fin d → V := fun i => ⟨M.row i, Submodule.subset_span ⟨i, rfl⟩⟩
    have hv : LinearIndependent k v := hM.of_comp V.subtype
    have h1 : LinearIndependent k (Sum.elim (fun i => (v i : ι → k)) w₀) :=
      hv.sumElim_of_quotient w₀ <| by
        rw [show Submodule.Quotient.mk ∘ w₀ = b from funext h₀]
        exact b.linearIndependent
    have h2 : LinearIndependent k ((M.fromRows (Matrix.of w₀)).submatrix id ε).row := by
      rw [show ((M.fromRows (Matrix.of w₀)).submatrix id ε).row =
        (LinearEquiv.funCongrLeft k k ε).toLinearMap ∘ Sum.elim (fun i => (v i : ι → k)) w₀ from
          funext fun x => by cases x <;> rfl]
      exact h1.map' _ (LinearEquiv.ker _)
    exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 h2)).ne_zero
  have hb : ExteriorAlgebra.ιMulti k e b ∈ determinantLine k ((ι → k) ⧸ V) := by
    rw [determinantLine, hQ]
    exact ExteriorAlgebra.ιMulti_range k e ⟨b, rfl⟩
  refine ⟨⟨(c / ((M.fromRows (Matrix.of w₀)).submatrix id ε).det) • ExteriorAlgebra.ιMulti k e b,
    Submodule.smul_mem _ _ hb⟩, fun w => ?_, fun ω hω => ?_⟩
  · rw [det_fromRows ε b (w₀ := Matrix.of w₀) h₀,
      alternatingMap_eq_det_smul b (ExteriorAlgebra.ιMulti k e) fun i => V.mkQ (w.row i)]
    simp only [smul_smul]
    congr 1
    field_simp
    exact mul_comm _ _
  · refine Subtype.ext ?_
    have h1 := hω (Matrix.of w₀)
    have h2 : (fun i => V.mkQ ((Matrix.of w₀).row i)) = b := funext h₀
    rw [h2] at h1
    change (ω : ExteriorAlgebra k ((ι → k) ⧸ V)) = (c / _) • ExteriorAlgebra.ιMulti k e b
    rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hδ, one_smul]

end Module

end
