/-
The skein algebra of the torus and the specialised elliptic Hall algebra are graded by `ℤ²`.
-/
import Canon.Lemmas.SkeinStructure.TorusCurves.SlopePowerSum
import Canon.Lemmas.StatementNotions.TorusGrading
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.GradedMonoid

/-!
# The gradings by `ℤ²`

The skein algebra of the thickened torus is graded by the homology classes of links, for all values
of its parameters, and the elliptic Hall algebra at `q = t = s⁻²` by the indices of its generators.
An isomorphism which sends every `P_x` to `w_x` is graded.

## Main results

* `FurtherTheorems.TorusGrading.isInternal_torus`: the skein algebra is the sum of its graded pieces.
* `FurtherTheorems.TorusGrading.map_gradedPiece_torus`: the isomorphism is graded.
* `FurtherTheorems.TorusGrading.isInternal_diagonal`: the elliptic Hall algebra is the sum of its
  graded pieces, by comparison with the skein algebra.
-/

noncomputable section

namespace FurtherTheorems.TorusGrading

open Homfly EllipticHall

variable {K : Type*} [Field K] {v s : Kˣ}

/-- The empty link has class zero, and classes add under stacking. -/
theorem gradedMonoid_torus : SetLike.GradedMonoid (TorusAlgebra.gradedPiece v s) where
  one_mem := TorusAlgebra.one_mem_gradedPiece
  mul_mem _ _ _ _ := TorusAlgebra.mul_mem_gradedPiece

/-- Every link on the torus has a homology class. -/
theorem iSup_gradedPiece_torus : ⨆ n, TorusAlgebra.gradedPiece v s n = ⊤ := by
  rw [← Submodule.ker_mkQ (⨆ n, TorusAlgebra.gradedPiece v s n), LinearMap.ker_eq_top]
  refine FramedSkein.hom_ext fun m b hb => ?_
  choose d hd using fun i => exists_hasDegree_band (p := fun x => x.1.1)
    (continuous_fst.comp continuous_fst) hb i
  choose d' hd' using fun i => exists_hasDegree_band (p := fun x => x.1.2)
    (continuous_snd.comp continuous_fst) hb i
  exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_iSup_of_mem (∑ i, (d i, d' i))
    (Submodule.subset_span ⟨m, b, hb, fun i => (d i, d' i), fun i => ⟨hd i, hd' i⟩, rfl, rfl⟩))

/-- The skein algebra of the torus is the direct sum of the spans of the links of one class. -/
theorem isInternal_torus : DirectSum.IsInternal (TorusAlgebra.gradedPiece v s) := by
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨iSupIndep_def.2 fun n => Submodule.disjoint_def.2 fun P hP hP' => ?_, iSup_gradedPiece_torus⟩
  obtain ⟨π, hπ⟩ := StatementNotions.TorusGrading.exists_projection (v := v) (s := s) n
  have hker : (⨆ (m) (_ : m ≠ n), TorusAlgebra.gradedPiece v s m) ≤ LinearMap.ker π :=
    iSup₂_le fun m hm Q hQ => by rw [LinearMap.mem_ker, hπ m Q hQ, if_neg hm]
  have h := hπ n P hP
  rw [if_pos rfl] at h
  exact h.symm.trans (hker hP')

/-- In the elliptic Hall algebra the unit has degree zero and degrees add under products. -/
theorem gradedMonoid_diagonal : SetLike.GradedMonoid (DiagonalAlgebra.gradedPiece s) where
  one_mem := Submodule.subset_span ⟨[], rfl, rfl⟩
  mul_mem m n a b ha hb := by
    have h : a * b ∈ DiagonalAlgebra.gradedPiece s m * DiagonalAlgebra.gradedPiece s n :=
      Submodule.mul_mem_mul ha hb
    rw [DiagonalAlgebra.gradedPiece, DiagonalAlgebra.gradedPiece, Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨l, rfl, rfl⟩, _, ⟨l', rfl, rfl⟩, rfl⟩
    exact ⟨l ++ l', by simp, by simp⟩

/-- An algebra isomorphism which sends every `P_x` to the normalised generator `w_x` carries the
combinations of links of class `n` onto the elements of degree `n`, when `s` has infinite order. -/
theorem map_gradedPiece_torus (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1)
    (Φ : TorusAlgebra v s ≃ₐ[K] DiagonalAlgebra s)
    (hΦ : ∀ (x : ℤ × ℤ) (hx : x ≠ 0) (P : TorusAlgebra v s),
      TorusAlgebra.IsSlopePowerSum v s x P → Φ P = DiagonalAlgebra.w s ⟨x, hx⟩) (n : ℤ × ℤ) :
    (TorusAlgebra.gradedPiece v s n).map Φ.toLinearMap = DiagonalAlgebra.gradedPiece s n := by
  rw [← StatementNotions.TorusGrading.map_gradedPiece_eq Φ.symm fun x hx => ?_, ← Submodule.map_comp]
  · convert Submodule.map_id _
    exact LinearMap.ext fun x => Φ.apply_symm_apply x
  obtain ⟨P, hP, -⟩ := SkeinStructure.existsUnique_isSlopePowerSum v s hx fun j hj _ =>
    SkeinStructure.pow_two_mul_ne_one hs j hj
  refine ⟨((s : K)⁻¹ ^ Int.gcd x.1 x.2 - (s : K) ^ Int.gcd x.1 x.2)⁻¹, P, hP, ?_⟩
  rw [AlgEquiv.symm_apply_eq, map_smul, hΦ x hx P hP, DiagonalAlgebra.w, inv_smul_smul₀]
  refine sub_ne_zero.2 fun h => SkeinStructure.pow_two_mul_ne_one hs _ (deg_pos hx) ?_
  rw [two_mul, pow_add]
  nth_rw 1 [show (s : K) ^ deg x = (s : K)⁻¹ ^ deg x from h.symm]
  rw [← mul_pow, inv_mul_cancel₀ s.ne_zero, one_pow]

/-- A graded isomorphism carries the decomposition of the skein algebra over to the elliptic Hall
algebra. -/
theorem isInternal_diagonal (Φ : TorusAlgebra v s ≃ₐ[K] DiagonalAlgebra s)
    (hΦ : ∀ n, (TorusAlgebra.gradedPiece v s n).map Φ.toLinearMap =
      DiagonalAlgebra.gradedPiece s n) :
    DirectSum.IsInternal (DiagonalAlgebra.gradedPiece s) := by
  have h := isInternal_torus (v := v) (s := s)
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨?_, StatementNotions.TorusGrading.iSup_gradedPiece⟩
  rw [← funext hΦ]
  exact (iSupIndep_map_orderIso_iff (Submodule.orderIsoMapComap Φ.toLinearEquiv)).2 h.1

end FurtherTheorems.TorusGrading

end
