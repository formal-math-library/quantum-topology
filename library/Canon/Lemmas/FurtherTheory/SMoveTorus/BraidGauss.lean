/-
The braid relation of the two twists of a torus and the Gauss sum.
-/
import Canon.Lemmas.TensorCat.ModularRep

/-!
# The braid relation and the Gauss sum

Let `A` multiply independent vectors `v i`, one for each class of simple objects, by the twists and
let `f = A B A` have the entries `s_{ij} / r` at them.  If `B A B` is a multiple `a⁻¹ f` of the same
map, then `r` is `a` times the Gauss sum of the inverse twists.

* `FurtherTheory.SMoveTorus.mul_gaussSum_eq`.
-/

open CategoryTheory MonoidalCategory TensorCat

universe v u

namespace FurtherTheory.SMoveTorus

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C] [Fintype (SimpleClass C)]
  {θ : 𝟭 C ≅ 𝟭 C} {V : Type*} [AddCommGroup V] [Module ℂ V] {v : SimpleClass C → V}
  {A B f : V →ₗ[ℂ] V} {a r : ℂ}

/-- **The Gauss sum from the braid relation.** -/
theorem mul_gaussSum_eq (hθ : IsRibbon θ) (hv : LinearIndependent ℂ v) (hr : r ≠ 0)
    (hf : ∀ i, f (v i) = ∑ j, (sMatrix ℂ θ i j / r) • v j)
    (hA : ∀ i, A (v i) = twistScalar ℂ θ i.out • v i) (hinj : Function.Injective A)
    (h₁ : ∀ x, A (B (A x)) = f x) (h₂ : ∀ x, a • B (A (B x)) = f x) :
    a * gaussSum ℂ θ (-1) = r := by
  have hne := twistScalar_out_ne_zero ℂ θ
  have hAB : ∀ i, A (B (v i)) = (twistScalar ℂ θ i.out)⁻¹ • ∑ j, (sMatrix ℂ θ i j / r) • v j :=
    fun i => by
      rw [eq_inv_smul_iff₀ (hne i), ← hf, ← h₁, hA, map_smul, map_smul]
  have hB : ∀ i, B (v i) = ∑ j, ((twistScalar ℂ θ i.out)⁻¹ * (twistScalar ℂ θ j.out)⁻¹ *
      (sMatrix ℂ θ i j / r)) • v j := fun i => by
    refine hinj ?_
    rw [hAB, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hA, smul_smul, smul_smul]
    congr 1
    field_simp [hne j]
  set u := SimpleClass.unit ℂ C
  have hu : twistScalar ℂ θ u.out = 1 := hθ.1.twistScalar_unit_out ℂ
  have h := h₂ (v u)
  rw [hAB, hu, inv_one, one_smul, map_sum, hf] at h
  simp only [map_smul, hB, Finset.smul_sum, smul_smul] at h
  rw [Finset.sum_comm] at h
  simp only [← Finset.sum_smul] at h
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h
  simp only [← sub_smul] at h
  have h0 := sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hv _ h u)
  have hd : ∀ i, sMatrix ℂ θ i u = ribbonScalarDim ℂ θ i.out := sMatrix_unit_right ℂ θ
  simp only [sMatrix_symm ℂ θ u, hd, hu, inv_one, mul_one] at h0
  rw [ribbonScalarDim_unit_out ℂ θ hθ.1] at h0
  have hg : gaussSum ℂ θ (-1) =
      ∑ i : SimpleClass C, (twistScalar ℂ θ i.out)⁻¹ * ribbonScalarDim ℂ θ i.out ^ 2 := by
    rw [IsPremodular.gaussSum_eq_sum ℂ ⟨inferInstance, hθ⟩]
    simp
  have h1 : a * gaussSum ℂ θ (-1) / r ^ 2 = 1 / r := by
    rw [← h0, hg, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  field_simp at h1
  exact h1

end FurtherTheory.SMoveTorus
