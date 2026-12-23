/-
Frames which are orthonormal for a path of scalar products.
-/
import Canon.Lemmas.Manifold.PositiveFramesOrthonormal
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FramingNumberHomotopy
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Frames for a path of scalar products

The scalar products between the standard one and its image under an automorphism of three-space form
a segment. The process of Gram and Schmidt gives a frame for each of them, which depends
continuously on the automorphism and on the point of the segment.

## Main results

* `FurtherProofs.KuperbergFramed.exists_gramSchmidt_path`: the frames.
-/

open Manifold3.KKT InnerProductSpace
open scoped Topology

namespace FurtherProofs.KuperbergFramed

variable {X : Type*} [TopologicalSpace X] {A : X → EndThree}

/-- The inverses of a continuous family of positive endomorphisms. -/
theorem continuous_ringInverse (hA : Continuous A) (hdet : ∀ x, 0 < (A x).det) :
    Continuous fun x => Ring.inverse (A x) := continuous_iff_continuousAt.2 fun x => by
  obtain ⟨u, hu⟩ := isUnit_of_det_pos (hdet x)
  exact (hu ▸ NormedRing.inverse_continuousAt u).comp hA.continuousAt

/-- **Frames for a path of scalar products**: the endomorphism `T (t, x)` takes the standard scalar
product to the part `t` of the way to its image under `A x`, and it is upper triangular. -/
theorem exists_gramSchmidt_path (b : OrthonormalBasis (Fin 3) ℝ VecThree) (hA : Continuous A)
    (hdet : ∀ x, 0 < (A x).det) : ∃ T : unitInterval × X → EndThree, Continuous T ∧
      (∀ z, 0 < (T z).det) ∧
      (∀ z u v, (1 - (z.1 : ℝ)) * inner ℝ (T z u) (T z v) +
        z.1 * inner ℝ (A z.2 (T z u)) (A z.2 (T z v)) = inner ℝ u v) ∧
      (∀ z, ∃ c : ℝ, 0 < c ∧ T z (b 0) = c • b 0) ∧
      (∀ z, ∃ c : ℝ, 0 < c ∧ ∀ v, inner ℝ (b 2) (T z v) = c * inner ℝ (b 2) v) ∧
      ∀ z, (z.1 = 0 ∨ ∀ u v, inner ℝ (A z.2 u) (A z.2 v) = inner ℝ u v) → T z = 1 := by
  have ht (t : unitInterval) : √(1 - (t : ℝ)) * √(1 - (t : ℝ)) = 1 - t ∧ √(t : ℝ) * √t = t :=
    ⟨Real.mul_self_sqrt (sub_nonneg.2 t.2.2), Real.mul_self_sqrt t.2.1⟩
  -- the space in which all the scalar products are induced
  let J : unitInterval × X → VecThree →ₗ[ℝ] WithLp 2 (VecThree × VecThree) := fun z =>
    (WithLp.linearEquiv 2 ℝ (VecThree × VecThree)).symm ∘ₗ
      (√(1 - (z.1 : ℝ)) • (1 : VecThree →ₗ[ℝ] VecThree)).prod
        (√(z.1 : ℝ) • (A z.2 : VecThree →ₗ[ℝ] VecThree))
  let L : unitInterval × X → WithLp 2 (VecThree × VecThree) →L[ℝ] VecThree := fun z =>
    √(1 - (z.1 : ℝ)) • WithLp.fstL 2 ℝ VecThree VecThree +
      √(z.1 : ℝ) • (Ring.inverse (A z.2)).comp (WithLp.sndL 2 ℝ VecThree VecThree)
  have hJ (z) (u v) : inner ℝ (J z u) (J z v) =
      (1 - (z.1 : ℝ)) * inner ℝ u v + z.1 * inner ℝ (A z.2 u) (A z.2 v) := by
    simp only [J, WithLp.prod_inner_apply]
    change inner ℝ (√(1 - (z.1 : ℝ)) • u) (√(1 - (z.1 : ℝ)) • v) +
      inner ℝ (√(z.1 : ℝ) • A z.2 u) (√(z.1 : ℝ) • A z.2 v) = _
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      ← mul_assoc, ← mul_assoc, (ht z.1).1, (ht z.1).2]
  have hLJ (z) (u) : L z (J z u) = u := by
    change √(1 - (z.1 : ℝ)) • √(1 - (z.1 : ℝ)) • u +
      √(z.1 : ℝ) • Ring.inverse (A z.2) (√(z.1 : ℝ) • A z.2 u) = u
    rw [map_smul, ringInverse_apply (isUnit_of_det_pos (hdet z.2)), smul_smul, smul_smul,
      (ht z.1).1, (ht z.1).2, ← add_smul, sub_add_cancel, one_smul]
  let w : unitInterval × X → Fin 3 → WithLp 2 (VecThree × VecThree) := fun z j => J z (b j)
  have hli (z) : LinearIndependent ℝ (w z) :=
    .of_comp (L z).toLinearMap
      (by simpa [Function.comp_def, w, hLJ] using b.toBasis.linearIndependent)
  let e : unitInterval × X → Fin 3 → WithLp 2 (VecThree × VecThree) := fun z =>
    gramSchmidtNormed ℝ (w z)
  have he (z) : Orthonormal ℝ (e z) := gramSchmidtNormed_orthonormal (hli z)
  have hr (z j) : J z (L z (e z j)) = e z j := by
    obtain ⟨u, hu⟩ : e z j ∈ LinearMap.range (J z) := by
      have h : e z j ∈ Submodule.span ℝ (Set.range (e z)) := Submodule.subset_span ⟨j, rfl⟩
      rw [span_gramSchmidtNormed_range, span_gramSchmidt] at h
      exact Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact ⟨b i, rfl⟩) h
    rw [← hu, hLJ]
  let T : unitInterval × X → EndThree := fun z => b.toBasis.constrL fun j => L z (e z j)
  have hT (z j) : T z (b j) = L z (e z j) := by
    rw [← b.coe_toBasis, Module.Basis.constrL_basis]
  have hTc : Continuous T := by
    have h₁ : Continuous fun z : unitInterval × X => Ring.inverse (A z.2) :=
      (continuous_ringInverse hA hdet).comp continuous_snd
    have h₂ : Continuous w := continuous_pi fun j =>
      (WithLp.prod_continuous_toLp 2 _ _).comp
        (f := fun z : unitInterval × X => (√(1 - (z.1 : ℝ)) • b j, √(z.1 : ℝ) • A z.2 (b j)))
        (by fun_prop)
    have h₃ (j) : Continuous fun z => e z j :=
      (continuousOn_gramSchmidtNormed_linearIndependent j).comp_continuous h₂ hli
    refine continuous_clm_apply.2 fun v => ?_
    simp only [T, L, Module.Basis.constrL_apply]
    fun_prop
  have hTi (z u v) : inner ℝ (J z (T z u)) (J z (T z v)) = inner ℝ u v :=
    (LinearMap.isometryOfOrthonormal (J z ∘ₗ (T z).toLinearMap) (v := b.toBasis)
      (by simp) (by
        convert! he z using 1
        ext1 j
        simp [hT, hr])).inner_map_map u v
  have hT1 (z) (h : z.1 = 0 ∨ ∀ u v, inner ℝ (A z.2 u) (A z.2 v) = inner ℝ u v) : T z = 1 := by
    have ho : Orthonormal ℝ (w z) := by
      refine orthonormal_iff_ite.2 fun i j => (hJ z _ _).trans ?_
      rw [← orthonormal_iff_ite.1 b.orthonormal i j]
      rcases h with h | h
      · simp [h]
      · rw [h]
        ring
    refine ContinuousLinearMap.coe_injective (b.toBasis.ext fun j => ?_)
    have h₁ : e z j = w z j := by
      simp only [e]
      rw [gramSchmidtNormed_eq_inv_norm_smul, gramSchmidt_of_orthogonal ℝ ho.2, ho.1, inv_one,
        one_smul]
    simp [hT, h₁, w, hLJ]
  refine ⟨T, hTc, fun z => ?_, fun z u v => (hJ z _ _).symm.trans (hTi z u v), fun z => ?_,
    fun z => ?_, hT1⟩
  · by_contra! h
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge
      (f := fun t : unitInterval => (T (t, z.2)).det) (c := 0)
      (continuous_det.comp (hTc.comp (Continuous.prodMk_left z.2))) ⟨z.1, h⟩
      ⟨0, by
        rw [hT1 _ (.inl rfl)]
        simp [ContinuousLinearMap.det]⟩
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.bot_lt_ker_of_det_eq_zero ht).ne'
    have h₁ := hTi (t, z.2) u u
    rw [show T (t, z.2) u = 0 from hu, map_zero, inner_zero_left] at h₁
    exact hu0 (inner_self_eq_zero.1 h₁.symm)
  · refine ⟨‖w z 0‖⁻¹, inv_pos.2 (norm_pos_iff.2 ((hli z).ne_zero 0)), ?_⟩
    have h₁ : gramSchmidt ℝ (w z) 0 = w z 0 := gramSchmidt_bot ..
    rw [hT]
    simp only [e]
    rw [gramSchmidtNormed_eq_inv_norm_smul, h₁, map_smul, hLJ]
  · have h₁ (j) : inner ℝ (b 2) (L z (w z j)) = if 2 = j then 1 else 0 := by
      rw [hLJ, orthonormal_iff_ite.1 b.orthonormal]
    have h₂ (j : Fin 3) (hj : j < 2) : inner ℝ (b 2) (L z (gramSchmidt ℝ (w z) j)) = 0 := by
      refine Submodule.span_le (p := LinearMap.ker ((innerSL ℝ (b 2)).comp (L z)).toLinearMap).2 ?_
        (gramSchmidt_mem_span ℝ (w z) le_rfl : gramSchmidt ℝ (w z) j ∈ _)
      rintro _ ⟨i, hi, rfl⟩
      exact (h₁ i).trans (if_neg (hi.trans_lt hj).ne')
    have h₃ : inner ℝ (b 2) (L z (gramSchmidt ℝ (w z) 2)) = 1 := by
      have h := h₁ 2
      rw [gramSchmidt_def'' ℝ (w z) 2, map_add, map_sum, inner_add_right, inner_sum,
        Finset.sum_eq_zero fun i hi => ?_, add_zero, if_pos rfl] at h
      · exact h
      · rw [map_smul, inner_smul_right, h₂ i (Finset.mem_Iio.1 hi), mul_zero]
    refine ⟨‖gramSchmidt ℝ (w z) 2‖⁻¹, inv_pos.2 (norm_pos_iff.2 (gramSchmidt_ne_zero 2 (hli z))),
      fun v => ?_⟩
    simp only [T, Module.Basis.constrL_apply, e, Fin.sum_univ_three, inner_add_right,
      gramSchmidtNormed_eq_inv_norm_smul, map_smul, real_inner_smul_right]
    rw [h₂ 0 (by decide), h₂ 1 (by decide), h₃]
    simp [OrthonormalBasis.repr_apply_apply, mul_comm]

end FurtherProofs.KuperbergFramed
