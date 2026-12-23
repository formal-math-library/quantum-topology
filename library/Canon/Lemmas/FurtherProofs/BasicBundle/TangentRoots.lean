/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.TorusWeights
import Canon.Lemmas.FurtherProofs.AffineModules.Casimir
import Canon.Lemmas.FurtherProofs.AffineModules.HighestRoot
import Canon.Lemmas.FurtherProofs.BasicBundle.ConjugateVectors

/-!
# Root vectors of a group and of its Lie algebra

The Lie algebra of a group with a big cell is spanned by the tangent vectors of its torus and by its
root vectors.  If the latter are common eigenvectors of the coroots of an affine datum of this Lie
algebra, the vector of the highest root is a multiple of one of them.

## Main results

* `LieAlgebra.AffineDatum.mem_span_E`: the root space of the highest root is a line.
* `HopfAlgebra.CellDatum.exists_eq_torusLie_add`: **torus and root vectors span.**
* `HopfAlgebra.CellDatum.exists_E_mem_span`: **the vector of the highest root.**
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The vectors on which the coroot of the highest root has the eigenvalue `2` are the multiples of
the vector of the highest root. -/
theorem LieAlgebra.AffineDatum.mem_span_E {ι g : Type*} [Fintype ι] [LieRing g] [LieAlgebra ℂ g]
    [LieAlgebra.IsSimple ℂ g] (D : AffineDatum ι g) {u : g}
    (hu : ⁅⁅D.E, D.F⁆, u⁆ = (2 : ℂ) • u) : u ∈ Submodule.span ℂ {D.E} := by
  have hE : ⁅⁅D.E, D.F⁆, D.E⁆ = (2 : ℂ) • D.E := by
    rw [theta_lie_E, ← Int.cast_smul_eq_zsmul ℂ, Int.cast_ofNat]
  have hF : ⁅⁅D.E, D.F⁆, D.F⁆ = -((2 : ℂ) • D.F) := by
    rw [theta_lie_F, ← Int.cast_smul_eq_zsmul ℂ, Int.cast_ofNat]
  have h0 : D.form D.E u = 0 := by
    have h := D.form_inv ⁅D.E, D.F⁆ D.E u
    rw [hE, hu, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    linear_combination h / 4
  -- the bracket with `E` vanishes
  have h1 : ⁅D.E, ⁅D.E, u⁆⁆ = 0 := by rw [D.E_lie_E_lie, h0, mul_zero, zero_smul]
  have h2 : ⁅⁅D.E, D.F⁆, ⁅D.E, u⁆⁆ = (4 : ℂ) • ⁅D.E, u⁆ := by
    rw [leibniz_lie, hE, hu, smul_lie, lie_smul]
    module
  have h3 : (6 : ℂ) • ⁅D.E, u⁆ = (-2 * D.form D.E ⁅D.F, u⁆) • D.E := by
    rw [← D.E_lie_E_lie, leibniz_lie D.E D.F u, hu, lie_add, lie_smul, leibniz_lie D.E D.F, h2, h1,
      lie_zero]
    module
  have h4 : ⁅D.E, u⁆ = 0 := by
    have h := congrArg (fun x => ⁅⁅D.E, D.F⁆, x⁆) h3
    simp only [lie_smul, h2, hE] at h
    have h5 : (12 : ℂ) • ⁅D.E, u⁆ = 0 := by
      rw [smul_comm _ (2 : ℂ) D.E, ← h3, ← sub_eq_zero] at h
      rw [← h]
      module
    exact (smul_eq_zero.1 h5).resolve_left (by norm_num)
  -- four times the vector
  have h5 : ⁅D.E, ⁅D.F, u⁆⁆ = (2 : ℂ) • u := by rw [leibniz_lie, hu, h4, lie_zero, add_zero]
  have h6 : (4 : ℂ) • u = (-2 * D.form D.E ⁅D.F, ⁅D.F, u⁆⁆) • D.E := by
    rw [← D.E_lie_E_lie, leibniz_lie D.E D.F ⁅D.F, u⁆, h5, leibniz_lie ⁅D.E, D.F⁆ D.F u, hF, hu,
      neg_lie, smul_lie, lie_smul, neg_add_cancel, zero_add, lie_smul, h5]
    module
  exact (Submodule.smul_mem_iff _ (by norm_num : (4 : ℂ) ≠ 0)).1
    (h6 ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

namespace HopfAlgebra

variable {H X : Type} [CommRing H] [HopfAlgebra ℂ H] {ι Y : Type*} [AddCommGroup X]
  [AddCommGroup Y]

/-- The tangent vectors of a torus as derivations. -/
theorem coe_torusTangent (φ : H →ₐc[ℂ] AddMonoidAlgebra ℂ X) (l : X →+ ℂ) :
    (torusTangent φ l : H →ₗ[ℂ] ℂ) = PointDerivation.toForm ℂ H (torusLie φ l) :=
  LinearMap.ext fun a => by
    have h := congrArg (fun p => (p.toAlgHom a).snd) (tangentPoint_torusTangent φ l)
    simp only [toAlgHom_tangentPoint, snd_tangentAlgHom] at h
    have h1 : ∀ p, (AddMonoidAlgebra.lift ℂ (DualNumber ℂ) X (dualCharacter l) p).snd =
        characterForm l p := fun p => by
      induction p using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add p q hp hq => simp only [map_add, TrivSqZeroExt.snd_add, hp, hq]
      | single x c => simp [characterForm_single]
    rw [h, toForm_torusLie, ← h1, torusPoint, Points.toAlgHom_ofAlgHom]
    rfl

namespace CellDatum

variable (D : CellDatum ℂ H ι X Y)

/-- **The tangent vectors of the torus and the root vectors span the Lie algebra.** -/
theorem exists_eq_torusLie_add [Fintype ι] (ξ : PointDerivation ℂ H) :
    ∃ (l : X →+ ℂ) (c : ι → ℂ), ξ = torusLie D.torus l + ∑ i, c i • D.rootVector i := by
  obtain ⟨⟨l, c⟩, h⟩ := (bigCellTangent_bijective D.isRootHom D.lneg_nodup D.lpos_nodup
    D.mem_lneg_iff D.cell).2 ⟨PointDerivation.toForm ℂ H ξ, PointDerivation.toForm_mul ξ⟩
  refine ⟨l, c, PointDerivation.ext fun a => ?_⟩
  have h1 := LinearMap.congr_fun (congrArg Subtype.val h) a
  rw [bigCellTangent_apply] at h1
  refine h1.symm.trans ?_
  simp [coe_torusTangent, coe_rootTangent]

/-- The root vectors are orthogonal to the torus. -/
theorem form_rootVector_torusLie {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
    (hκ : κ.lieInvariant (PointDerivation ℂ H)) (i : ι) (l : X →+ ℂ) :
    κ (D.rootVector i) (torusLie D.torus l) = 0 := by
  have h := hκ (torusLie D.torus ((Int.castAddHom ℂ).comp (D.P.coroot' i).toAddMonoidHom))
    (D.rootVector i) (torusLie D.torus l)
  rw [(D.isRootHom i).lie_torusLie fun _ => rfl, lie_torusLie_torusLie, map_zero, neg_zero,
    map_smul, LinearMap.smul_apply] at h
  refine (smul_eq_zero.1 h).resolve_left ?_
  simp

/-- **The vector of the highest root is a multiple of a root vector**, if the root vectors are
common eigenvectors of the coroots. -/
theorem exists_E_mem_span {I : Type*} [Fintype I]
    {A : LieAlgebra.AffineDatum I (PointDerivation ℂ H)}
    [LieAlgebra.IsSimple ℂ (PointDerivation ℂ H)]
    (hA : ∀ a, ∃ z : I → ℂ, ∀ i, ⁅A.gen.h i, D.rootVector a⁆ = z i • D.rootVector a) :
    ∃ a, A.E ∈ Submodule.span ℂ {D.rootVector a} := by
  have := D.finite_index
  have := Fintype.ofFinite ι
  have hθ : ∀ a, ∃ z : ℂ, ⁅⁅A.E, A.F⁆, D.rootVector a⁆ = z • D.rootVector a := fun a => by
    obtain ⟨z, hz⟩ := hA a
    exact ⟨∑ i, A.comark i * z i, by
      simp [A.E_lie_F, sum_lie, hz, Finset.sum_smul, mul_smul, Nat.cast_smul_eq_nsmul]⟩
  -- the coroot of the highest root commutes with the torus
  have hT : ∀ l, ⁅⁅A.E, A.F⁆, torusLie D.torus l⁆ = 0 := fun l =>
    A.form_nondegenerate.1 _ fun y => by
      obtain ⟨l', c, rfl⟩ := D.exists_eq_torusLie_add y
      have h1 : A.form ⁅⁅A.E, A.F⁆, torusLie D.torus l⁆ (torusLie D.torus l') = 0 := by
        rw [← lie_skew, map_neg, LinearMap.neg_apply, A.form_inv, lie_torusLie_torusLie, map_zero,
          neg_zero, neg_zero]
      have h2 : ∀ j, A.form ⁅⁅A.E, A.F⁆, torusLie D.torus l⁆ (D.rootVector j) = 0 := fun j => by
        obtain ⟨z, hz⟩ := hθ j
        rw [A.form_inv, hz, map_smul, ← A.form_symm.eq, D.form_rootVector_torusLie A.form_inv]
        simp
      simp only [map_add, map_sum, map_smul, h1, h2, smul_zero, Finset.sum_const_zero, add_zero]
  -- some root vector is not orthogonal to the vector of the lowest root
  obtain ⟨l, c, hE⟩ := D.exists_eq_torusLie_add A.E
  have hF : ∀ x, A.form ⁅⁅A.E, A.F⁆, A.F⁆ x = -2 * A.form A.F x := fun x => by
    rw [A.theta_lie_F]
    simp
  obtain ⟨j, hj⟩ : ∃ j, A.form A.F (D.rootVector j) ≠ 0 := by
    by_contra! h
    have h0 : A.form A.F (torusLie D.torus l) = 0 := by
      have h1 := A.form_inv ⁅A.E, A.F⁆ A.F (torusLie D.torus l)
      rw [hT, hF, map_zero, neg_zero] at h1
      simpa using h1
    have h1 := A.form_E_F
    rw [← A.form_symm.eq, hE] at h1
    simp [h0, h] at h1
  obtain ⟨z, hz⟩ := hθ j
  have h1 := A.form_inv ⁅A.E, A.F⁆ A.F (D.rootVector j)
  rw [hF, hz, map_smul, smul_eq_mul, ← neg_mul] at h1
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (A.mem_span_E (u := D.rootVector j) (by
    rw [hz, ← neg_injective (mul_right_cancel₀ hj h1)]))
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hj (by rw [← hr, zero_smul, map_zero])
  exact ⟨j, Submodule.mem_span_singleton.2 ⟨r⁻¹, by rw [← hr, inv_smul_smul₀ hr0]⟩⟩

end CellDatum

end HopfAlgebra
