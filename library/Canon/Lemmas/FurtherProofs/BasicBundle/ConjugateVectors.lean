/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.LoopAdjoint
import Canon.Lemmas.FurtherProofs.BasicBundle.Words
import Canon.Lemmas.FurtherProofs.LoopAtlas.Conjugates
import Canon.Lemmas.FurtherProofs.LoopAtlas.Generation

/-!
# Conjugates of root vectors

The Lie algebra of a simply connected group is spanned by conjugates of its root vectors by words in
the root elements over the complex numbers.

## Main result

* `HopfAlgebra.CellDatum.exists_span_conjugates`: **conjugates of root vectors span.**
-/

noncomputable section

open WithConv
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

namespace HopfAlgebra.CellDatum

section

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι X Y : Type*} [AddCommGroup X]
  [AddCommGroup Y] (D : CellDatum k H ι X Y) {R : Type*} [CommRing R] [Algebra k R]

/-- The product of two words. -/
theorem word_append (w w' : List (ι × R)) : D.word (w ++ w') = D.word w * D.word w' := by
  rw [word, List.map_append, List.prod_append]
  rfl

include D in
/-- The numbering of the roots of a big cell is finite. -/
theorem finite_index : Finite ι :=
  Set.finite_univ_iff.1 (((List.finite_toSet D.lneg).union (List.finite_toSet D.lpos)).subset
    fun i _ => by
      by_cases h : i ∈ D.lpos
      · exact Or.inr h
      · exact Or.inl ((D.mem_lneg_iff i).2 h))

/-- Every product of root elements is the product of a word. -/
private theorem exists_word {g : Points k H R} (hg : g ∈ D.elementary R) : ∃ w, D.word w = g := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨i, r, rfl⟩ := hg
    exact ⟨[(i, r)], by simp [word]⟩
  | one => exact ⟨[], rfl⟩
  | mul g g' _ _ hg hg' =>
    obtain ⟨w, rfl⟩ := hg
    obtain ⟨w', rfl⟩ := hg'
    exact ⟨w ++ w', D.word_append w w'⟩
  | inv g _ hg =>
    obtain ⟨w, rfl⟩ := hg
    exact ⟨(w.map fun p => (p.1, -p.2)).reverse, by
      simp [word, List.prod_inv_reverse, Function.comp_def, List.map_reverse, x_inv]⟩

end

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] {ι X Y : Type*} [AddCommGroup X]
  [AddCommGroup Y] (D : CellDatum ℂ H ι X Y)

/-- The root vector as a tangent vector. -/
theorem coe_rootTangent (i : ι) : ((D.isRootHom i).rootTangent ℂ : H →ₗ[ℂ] ℂ) =
    PointDerivation.toForm ℂ H (D.rootVector i) := LinearMap.ext fun a => by
  have h := congrArg (fun p => (p.toAlgHom a).snd)
    ((D.isRootHom i).tangentPoint_rootTangent (R := ℂ))
  simp only [toAlgHom_tangentPoint, snd_tangentAlgHom] at h
  have h1 := Polynomial.aeval_add_of_sq_eq_zero (D.root i a) 0 (DualNumber.eps : DualNumber ℂ)
    (by rw [pow_two, DualNumber.eps_mul_eps])
  rw [zero_add] at h1
  rw [h, rootPoint, Points.toAlgHom_ofAlgHom, AlgHom.comp_apply, h1]
  change _ = (D.root i a).coeff 1
  simp [Polynomial.aeval_def, Polynomial.eval₂_at_zero, TrivSqZeroExt.algebraMap_eq_inl,
    Polynomial.coeff_derivative]

/-- **Conjugates of the root vectors by words over the complex numbers span the Lie algebra.** -/
theorem exists_span_conjugates [Module.Finite ℤ X]
    (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤) :
    ∃ (m : ℕ) (c : Fin m → List (ι × ℂ)) (i : Fin m → ι) (b : Fin m → PointDerivation ℂ H),
      Submodule.span ℂ (Set.range b) = ⊤ ∧
      ∀ j, toConv (PointDerivation.toForm ℂ H (b j)) * (D.word (c j)).toConvForm =
        (D.word (c j)).toConvForm * toConv (PointDerivation.toForm ℂ H (D.rootVector (i j))) := by
  have := D.finite_index
  obtain ⟨m, c, i, h, h0, hz⟩ := D.exists_conjugates hD
  choose w hw using fun j => D.exists_word (g := c j) (by
    rw [D.elementary_eq_top hD]
    exact Subgroup.mem_top _)
  let b : Fin m → PointDerivation ℂ H := fun j => PointDerivation.mk
    (tangentAdjoint (c j) ((D.isRootHom (i j)).rootTangent ℂ) : H →ₗ[ℂ] ℂ)
    fun a b => (tangentAdjoint (c j) ((D.isRootHom (i j)).rootTangent ℂ)).2 a b
  refine ⟨m, w, i, b, eq_top_iff.2 fun ξ _ => ?_, fun j => ?_⟩
  · let z : Points ℂ H (DualNumber ℂ) := tangentPoint ⟨PointDerivation.toForm ℂ H ξ, fun a b =>
      PointDerivation.toForm_mul ξ a b⟩
    let J : Ideal (DualNumber ℂ) := RingHom.ker (fstAlgHom ℂ ℂ)
    have hJ : J ^ 2 = ⊥ := by
      rw [pow_two, eq_bot_iff, Ideal.mul_le]
      intro r hr t ht
      have hr : r.fst = 0 := hr
      have ht : t.fst = 0 := ht
      exact TrivSqZeroExt.ext (by simp [hr]) (by simp [hr, ht])
    have hv : ∀ a, z.toAlgHom a = TrivSqZeroExt.inl (Coalgebra.counit a) +
        TrivSqZeroExt.inr (PointDerivation.toForm ℂ H ξ a) := fun a => by
      rw [toAlgHom_tangentPoint]
      rfl
    have h1 := hz (DualNumber ℂ) J hJ z (pointsMap_mk_eq_one_iff.2 fun a => by
      change (z.toAlgHom a - algebraMap ℂ (DualNumber ℂ) (Coalgebra.counit a)).fst = 0
      rw [hv, TrivSqZeroExt.algebraMap_eq_inl]
      simp)
    have h2 : ∀ j, pointsMap ℂ H (Algebra.ofId ℂ (DualNumber ℂ)) (c j) *
        D.x (i j) (z.toAlgHom (h j)) * (pointsMap ℂ H (Algebra.ofId ℂ (DualNumber ℂ)) (c j))⁻¹ =
        tangentPoint (PointDerivation.toForm ℂ H ξ (h j) •
          tangentAdjoint (c j) ((D.isRootHom (i j)).rootTangent ℂ)) := fun j => by
      rw [← map_smul, tangentPoint_tangentAdjoint, IsRootHom.tangentPoint_smul_rootTangent, hv, h0,
        TrivSqZeroExt.inl_zero, zero_add]
      rfl
    simp only [h2, List.ofFn_eq_map, ← tangentPoint_list_sum] at h1
    have h3 := tangentPoint_injective h1
    rw [← Fin.sum_univ_def] at h3
    have h4 : ξ = ∑ j, PointDerivation.toForm ℂ H ξ (h j) • b j := PointDerivation.ext fun a => by
      have h5 := LinearMap.congr_fun (congrArg Subtype.val h3) a
      refine h5.trans ?_
      simp [b]
    rw [h4]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · have h1 := toConv_tangentAdjoint_mul (c j) ((D.isRootHom (i j)).rootTangent ℂ)
    rw [coe_rootTangent, ← hw j] at h1
    refine Eq.trans ?_ h1
    rw [hw j]
    rfl

end HopfAlgebra.CellDatum
