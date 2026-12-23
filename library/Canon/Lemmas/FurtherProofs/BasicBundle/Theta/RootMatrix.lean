/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.TorusAction
import Canon.Lemmas.Comodule.Dual
import Canon.Lemmas.FurtherProofs.BasicBundle.RootConjugation
import Canon.Lemmas.FurtherProofs.BasicBundle.Theta.ExpMatrix

/-!
# Root elements in a representation

In a representation the root point `x_i(f)` acts by the exponential of `f` times the matrix of the
root vector. In a basis of weight vectors a root vector raises the pairing with its coroot.

## Main results

* `HopfAlgebra.CellDatum.coeff_x`: **root elements act by exponentials.**
* `HopfAlgebra.CellDatum.exists_basis_raises`: **a basis of weight vectors.**
-/

noncomputable section

open WithConv

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  (D : CellDatum ℂ H ι X Y)

/-- The matrix of a root element is an exponential sum. -/
theorem exists_matrix_x {n : ℕ} {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := ℂ) c)
    (i : ι) {E : Matrix (Fin n) (Fin n) ℂ}
    (hE : ∀ a b, E a b = PointDerivation.toForm ℂ H (D.rootVector i) (c a b)) :
    ∃ N, E ^ N = 0 ∧ ∀ {S : Type*} [CommRing S] [Algebra ℂ S] (s : S) (a b : Fin n),
      (D.x i s).toAlgHom (c a b) =
        ∑ m ∈ Finset.range N, s ^ m * algebraMap ℂ S ((m.factorial : ℂ)⁻¹ * (E ^ m) a b) := by
  have hpow : ∀ (m : ℕ) (a b : Fin n), (D.root i (c a b)).coeff m =
      (m.factorial : ℂ)⁻¹ * (E ^ m) a b := fun m a b => by
    rw [D.coeff_root]
    congr 1
    induction m generalizing a b with
    | zero =>
      rw [pow_zero, pow_zero, LinearMap.convOne_apply, hc.2, Matrix.one_apply]
      split_ifs <;> simp
    | succ m ih =>
      rw [pow_succ, pow_succ, LinearMap.convMul_apply, hc.1, map_sum, map_sum, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun l _ => congrArg₂ (· * ·) (ih a l) (hE l b).symm
  obtain ⟨N, hN⟩ : ∃ N, ∀ a b, (D.root i (c a b)).natDegree < N :=
    ⟨Finset.univ.sup (fun p : Fin n × Fin n => (D.root i (c p.1 p.2)).natDegree) + 1, fun a b =>
      Nat.lt_succ_of_le (Finset.le_sup (f := fun p : Fin n × Fin n =>
        (D.root i (c p.1 p.2)).natDegree) (Finset.mem_univ (a, b)))⟩
  refine ⟨N, Matrix.ext fun a b => ?_, fun s a b => ?_⟩
  · have h := hpow N a b
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hN a b), eq_comm, mul_eq_zero] at h
    exact h.resolve_left (inv_ne_zero (Nat.cast_ne_zero.2 N.factorial_ne_zero))
  · refine (Polynomial.aeval_eq_sum_range' (hN a b) s).trans (Finset.sum_congr rfl fun m _ => ?_)
    rw [hpow, Algebra.smul_def, mul_comm]

attribute [local instance 1100] HahnSeries.powerSeriesAlgebra in
/-- **Root elements act by exponentials.** -/
theorem coeff_x {n : ℕ} {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := ℂ) c) (i : ι)
    {R : Type} [CommRing R] [Algebra ℂ R] (f : LaurentSeries R) :
    Matrix.of (fun a b => (D.x i f).toAlgHom (c a b)) = BasicBundle.Theta.expMatrix
      (Matrix.of fun a b => PointDerivation.toForm ℂ H (D.rootVector i) (c a b)) f := by
  obtain ⟨N, h0, h⟩ := D.exists_matrix_x hc i
    (E := Matrix.of fun a b => PointDerivation.toForm ℂ H (D.rootVector i) (c a b)) fun _ _ => rfl
  ext1 a b
  rw [BasicBundle.Theta.expMatrix_eq_sum h0, Matrix.sum_apply]
  refine (h f a b).trans (Finset.sum_congr rfl fun m _ => ?_)
  rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, HahnSeries.algebraMap_apply',
    PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]

/-- **A basis of weight vectors**: every root vector raises some weights. -/
theorem exists_basis_raises (V : FDComod.{0, 0} ℂ H) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ V), ∀ i : ι, ∃ wt : Fin n → ℕ, ∀ a c,
      PointDerivation.toForm ℂ H (D.rootVector i) (FDComod.coeff V b a c) ≠ 0 → wt c < wt a := by
  classical
  have hint := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (FDComod.iSupIndep_weightSpace D.torus V) (FDComod.iSup_weightSpace D.torus V)
  let b₀ := hint.collectedBasis fun χ => Module.finBasis ℂ _
  have := Module.Finite.finite_basis b₀
  let e := Finite.equivFin (Σ χ, Fin (Module.finrank ℂ (FDComod.weightSpace D.torus V χ)))
  let b := b₀.reindex e
  refine ⟨_, b, fun i => ?_⟩
  let w a : ℤ := D.P.coroot' i (e.symm a).1
  have key a c (h : PointDerivation.toForm ℂ H (D.rootVector i) (FDComod.coeff V b a c) ≠ 0) :
      w a = w c + 2 := by
    let l : X →+ ℂ := (Int.castAddHom ℂ).comp (D.P.coroot' i).toAddMonoidHom
    have hT c : V.lieAction (torusLie D.torus l) (b c) = (w c : ℂ) • b c :=
      V.lieAction_torusLie_of_mem (by
        rw [Module.Basis.reindex_apply]
        exact hint.collectedBasis_mem _ (e.symm c)) l
    have hT' : b.coord a ∘ₗ V.lieAction (torusLie D.torus l) = (w a : ℂ) • b.coord a :=
      b.ext fun c => by
        rw [LinearMap.comp_apply, hT, map_smul, LinearMap.smul_apply, b.coord_apply, b.repr_self,
          Finsupp.single_apply]
        split_ifs with h
        · rw [h]
        · simp
    have h1 := congrArg (fun ξ => b.coord a (V.lieAction ξ (b c)))
      ((D.isRootHom i).lie_torusLie (ξ := D.rootVector i) (fun _ => rfl) l)
    have h2 : l (D.P.root i) = 2 := by simp [l]
    have h3 := LinearMap.congr_fun hT' (V.lieAction (D.rootVector i) (b c))
    have h4 : b.coord a (V.lieAction (D.rootVector i) (b c)) ≠ 0 := by
      rwa [FDComod.lieAction_apply, FDComod.apply_act]
    simp only [LieHom.map_lie, map_smul, h2, Ring.lie_def, LinearMap.sub_apply,
      Module.End.mul_apply, hT, map_sub, LinearMap.smul_apply, smul_eq_mul] at h1
    rw [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul] at h3
    have h5 : (w a : ℂ) = w c + 2 := mul_right_cancel₀ h4 (by linear_combination h1 - h3)
    exact_mod_cast h5
  refine ⟨fun a => (w a + ∑ c, |w c|).toNat, fun a c h => ?_⟩
  have h1 := key a c h
  have h2 : |w c| ≤ ∑ c, |w c| :=
    Finset.single_le_sum (f := fun c => |w c|) (fun _ _ => abs_nonneg _) (Finset.mem_univ c)
  have h3 := neg_abs_le (w c)
  dsimp only
  omega

end HopfAlgebra.CellDatum
