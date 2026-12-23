import Canon.Lemmas.LinearAlgebra.Orientation.Prod
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Bases with a given orientation

Small changes of a basis and their effect on its orientation.
-/

open Module

noncomputable section

namespace FurtherNotions

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}

/-- Renumbering does not change whether two bases have the same orientation. -/
theorem orientation_reindex_finCongr_eq {n' : ℕ} (h : n' = n) {b : Basis (Fin n') ℝ V}
    {c : Basis (Fin n) ℝ V} (hbc : (c.reindex (finCongr h.symm)).orientation = b.orientation) :
    (b.reindex (finCongr h)).orientation = c.orientation := by
  subst h
  simpa using hbc.symm

/-- The first vector of a basis may be replaced by any vector with a nonzero first coordinate `c`;
the determinant is `c`. -/
theorem exists_basis_replace (B : Basis (Fin (n + 1)) ℝ V) {w : V} (hw : B.repr w 0 ≠ 0) :
    ∃ B' : Basis (Fin (n + 1)) ℝ V, B.det B' = B.repr w 0 ∧ B' 0 = w ∧
      ∀ i : Fin n, B' i.succ = B i.succ := by
  let v : Fin (n + 1) → V := Fin.cons w fun i => B i.succ
  have hdet : B.det v = B.repr w 0 := by
    rw [Basis.det_apply, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero]
    · have h : (B.toMatrix v).submatrix Fin.succ (Fin.succAbove 0) = 1 := by
        ext i j
        simp [Basis.toMatrix_apply, v, Matrix.one_apply, Finsupp.single_apply, eq_comm]
      rw [h]
      simp [Basis.toMatrix_apply, v]
    · intro j _
      simp [Basis.toMatrix_apply, v, Fin.succ_ne_zero j]
  have hli := (B.is_basis_iff_det (v := v)).2 (hdet ▸ hw.isUnit)
  refine ⟨Basis.mk hli.1 hli.2.ge, ?_, ?_, fun i => ?_⟩
  · rw [Basis.coe_mk, hdet]
  · rw [Basis.mk_apply]
    rfl
  · rw [Basis.mk_apply]
    rfl

/-- A quarter turn in the plane of the first two vectors of a basis keeps the orientation, and
keeps the images orthonormal. -/
theorem exists_basis_quarterTurn (B : Basis (Fin (n + 2)) ℝ V) :
    ∃ B' : Basis (Fin (n + 2)) ℝ V, B'.orientation = B.orientation ∧ B' 0 = B 1 ∧ B' 1 = -B 0 ∧
      (∀ i : Fin n, B' i.succ.succ = B i.succ.succ) ∧
      ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (g : V →ₗ[ℝ] F),
        (Orthonormal ℝ fun i => g (B i)) → Orthonormal ℝ fun i => g (B' i) := by
  let w : Fin (n + 2) → ℝˣ := fun i => if i = 1 then -1 else 1
  have hw : ∏ i, w i = -1 := by
    rw [Finset.prod_eq_single 1]
    · exact if_pos rfl
    · exact fun i _ hi => if_neg hi
    · simp
  have hval : ∀ i, (B.reindex (Equiv.swap 0 1)).unitsSMul w i =
      (w i : ℝ) • B (Equiv.swap 0 1 i) := fun i => by
    rw [Basis.unitsSMul_apply, Basis.reindex_apply, Equiv.symm_swap, Units.smul_def]
  refine ⟨(B.reindex (Equiv.swap 0 1)).unitsSMul w, ?_, ?_, ?_, fun i => ?_, fun g hg => ?_⟩
  · rw [Basis.orientation_eq_iff_det_pos, Basis.det_unitsSMul, hw, AlternatingMap.smul_apply,
      Basis.det_reindex, AlternatingMap.map_perm, Basis.det_self]
    simp
  · simp [w, hval]
  · simp [w, hval]
  · have h : i.succ.succ ≠ (1 : Fin (n + 2)) := fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h)
    simp [w, hval, h, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i.succ) h]
  · have hn : ∀ i, ‖(w i : ℝ)‖ = 1 := fun i => by
      by_cases h : i = 1 <;> simp [w, h]
    refine ⟨fun i => ?_, fun i j hij => ?_⟩ <;> beta_reduce
    · rw [hval, map_smul, norm_smul, hn, one_mul, hg.1]
    · rw [hval, hval, map_smul, map_smul, real_inner_smul_left, real_inner_smul_right,
        hg.2 fun h => hij ((Equiv.swap 0 1).injective h), mul_zero, mul_zero]

/-- The first vector of a basis may be made orthonormal to the others, keeping the orientation, if
the images of the others under an injective linear map are orthonormal. -/
theorem exists_basis_orthonormal {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {g : V →ₗ[ℝ] F} (hg : Function.Injective g) (B : Basis (Fin (n + 1)) ℝ V)
    (hB : Orthonormal ℝ fun i : Fin n => g (B i.succ)) :
    ∃ (B' : Basis (Fin (n + 1)) ℝ V) (c : ℝ) (a : Fin n → ℝ), 0 < c ∧
      B'.orientation = B.orientation ∧ B' 0 = c • (B 0 - ∑ i, a i • B i.succ) ∧
      (∀ i : Fin n, B' i.succ = B i.succ) ∧ Orthonormal ℝ fun i => g (B' i) := by
  let a : Fin n → ℝ := fun i => inner ℝ (g (B i.succ)) (g (B 0))
  let p : V := B 0 - ∑ i, a i • B i.succ
  have hp0 : B.repr p 0 = 1 := by simp [p]
  have hp : 0 < ‖g p‖ := norm_pos_iff.2 fun h => by
    have h1 : p = 0 := hg (h.trans (map_zero g).symm)
    rw [h1] at hp0
    simp at hp0
  have horth : ∀ j : Fin n, inner ℝ (g (B j.succ)) (g p) = (0 : ℝ) := fun j => by
    simp only [p, map_sub, map_sum, map_smul, inner_sub_right]
    rw [hB.inner_right_fintype]
    exact sub_self _
  have hc : B.repr (‖g p‖⁻¹ • p) 0 = ‖g p‖⁻¹ := by simp [hp0]
  obtain ⟨B', hdet, h0, hs⟩ := exists_basis_replace B (w := ‖g p‖⁻¹ • p)
    (hc.trans_ne (inv_pos.2 hp).ne')
  refine ⟨B', ‖g p‖⁻¹, a, inv_pos.2 hp, ?_, h0, hs, ?_⟩
  · rw [eq_comm, Basis.orientation_eq_iff_det_pos, hdet, hc]
    exact inv_pos.2 hp
  · rw [orthonormal_iff_ite] at hB ⊢
    intro i j
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero =>
        rw [if_pos rfl, h0, map_smul, real_inner_self_eq_norm_sq, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hp.ne', one_pow]
      | succ j =>
        rw [if_neg (Fin.succ_ne_zero j).symm, h0, hs, map_smul, real_inner_smul_left,
          real_inner_comm, horth, mul_zero]
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        rw [if_neg (Fin.succ_ne_zero i), h0, hs, map_smul, real_inner_smul_right, horth, mul_zero]
      | succ j =>
        rw [hs, hs, hB]
        simp

/-- Every orientation of a space that is mapped injectively to a space with inner product is that of
a basis with an orthonormal image. -/
theorem exists_basis_orientation_eq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NeZero n] (hV : finrank ℝ V = n) {L : V →ₗ[ℝ] F} (hL : Function.Injective L) {n' : ℕ}
    (h : n' = n) (o : Orientation ℝ V (Fin n')) :
    ∃ e : Basis (Fin n) ℝ V, (e.reindex (finCongr h.symm)).orientation = o ∧
      Orthonormal ℝ fun i => L (e i) := by
  subst h
  have : FiniteDimensional ℝ V := .of_finrank_pos (hV ▸ Nat.pos_of_neZero n')
  let A : V ≃ₗ[ℝ] L.range := LinearEquiv.ofInjective L hL
  let f := ((stdOrthonormalBasis ℝ L.range).reindex
    (finCongr (A.finrank_eq.symm.trans hV))).adjustToOrientation (Orientation.map _ A o)
  refine ⟨f.toBasis.map A.symm, ?_, ?_⟩
  · rw [finCongr_refl, Basis.reindex_refl, Basis.orientation_map,
      OrthonormalBasis.orientation_adjustToOrientation]
    exact (Orientation.map _ A).symm_apply_apply o
  · refine (congrArg (Orthonormal ℝ) (funext fun i => ?_)).mp
      (f.orthonormal.comp_linearIsometry L.range.subtypeₗᵢ)
    simp [A]

/-- A positive vector of a line followed by a basis of `V`, as a basis of the product of the line
and `V`. -/
theorem exists_basis_cons_prod {L : Type*} [AddCommGroup L] [Module ℝ L] [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ V] (hL : finrank ℝ L = 1) (hV : finrank ℝ V = n)
    (h : finrank ℝ (L × V) = n + 1) (l : Basis (Fin 1) ℝ L) (b : Basis (Fin n) ℝ V) :
    ∃ B : Basis (Fin (n + 1)) ℝ (L × V), (B.reindex (finCongr h.symm)).orientation =
        Orientation.prod (l.reindex (finCongr hL.symm)).orientation
          (b.reindex (finCongr hV.symm)).orientation ∧
      B 0 = (l 0, 0) ∧ ∀ i : Fin n, B i.succ = (0, b i) := by
  let l' : Basis (Fin (finrank ℝ L)) ℝ L := l.reindex (finCongr hL.symm)
  let b' : Basis (Fin (finrank ℝ V)) ℝ V := b.reindex (finCongr hV.symm)
  let e := Orientation.finSumFinrankEquiv ℝ L V
  refine ⟨((l'.prod b').reindex e).reindex (finCongr h), ?_, ?_, fun i => ?_⟩
  · rw [Orientation.prod_basis_orientation]
    congr 1
    ext i <;> simp [e, l', b']
  · have h0 : (finCongr h).symm 0 = e (Sum.inl (Fin.cast hL.symm 0)) :=
      Fin.ext (by simp [e, Orientation.finSumFinrankEquiv])
    rw [Basis.reindex_apply, h0, Basis.reindex_apply, Equiv.symm_apply_apply]
    exact Prod.ext ((Basis.prod_apply_inl_fst _ _ _).trans (Basis.reindex_apply _ _ _))
      (Basis.prod_apply_inl_snd _ _ _)
  · have hi : (finCongr h).symm i.succ = e (Sum.inr (Fin.cast hV.symm i)) :=
      Fin.ext (by simp [e, Orientation.finSumFinrankEquiv, add_comm, hL])
    rw [Basis.reindex_apply, hi, Basis.reindex_apply, Equiv.symm_apply_apply]
    exact Prod.ext (Basis.prod_apply_inr_fst _ _ _)
      ((Basis.prod_apply_inr_snd _ _ _).trans (Basis.reindex_apply _ _ _))

end FurtherNotions
