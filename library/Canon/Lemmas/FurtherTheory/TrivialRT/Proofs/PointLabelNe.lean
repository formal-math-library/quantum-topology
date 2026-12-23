import Canon.Lemmas.FurtherTheory.TrivialRT.Proofs.PointStateNe
import Canon.Models.FurtherTheory.DefectTQFT.PointValues

/-!
# The two point labels of a spherical category are different

## Main results

* `DefectTQFT.IsSphericalPointLabel.ne`: no point label is that of both signs.
-/

open CategoryTheory MonoidalCategory TensorNetwork StateSum
open FurtherTheory.PointValues FurtherTheory.PointWeights

universe u u₁ v₁

noncomputable section

namespace DefectTQFT

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {N : ℕ} {S : Fin N → C}
  {hS : ∀ i, IsSimpleObject k (S i)} {ψ : Fin N → kˣ} {φ : kˣ}

/-- **The two point labels are different.**  The element of the negative one is zero for the
positive sign, and that of the positive one is not, as its value on the unit object shows. -/
theorem IsSphericalPointLabel.ne (hC : IsNonDegenerate C)
    (hne : ∀ i j, Nonempty (S i ≅ S j) → i = j) (h1 : ∃ i, Nonempty (𝟙_ C ≅ S i))
    {p n : PointLabel k} (hp : IsSphericalPointLabel S hS ψ φ 1 p)
    (hn : IsSphericalPointLabel S hS ψ φ (-1) n) : p ≠ n := by
  rintro rfl
  obtain ⟨i, ⟨e⟩⟩ := h1
  have h0 : p.element 1 = 0 := by simpa using hn.2.2.1
  let u : S i ⊗ S i ≅ S i := whiskerRightIso e.symm (S i) ≪≫ λ_ (S i)
  let u' : S i ⊗ S i ≅ S i :=
    (whiskerRightIso u (S i)).symm ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ u ≪≫ u
  have key (w₀ w₂ : Module.Dual k (TriangleColour k S → k)) :
      w₀ (homVec u.hom) * w₂ (homVec u'.hom) = 0 := by
    have h := pointValue_one_homVec hC hne hp u.hom u.hom (ι := Unit) (fun _ => i)
      (fun _ => u.hom) (fun _ => u'.hom) (by simp [u']) w₀ w₂
    have hz : pointValue (sphericalLine S ψ φ) p 1 (homVec u.hom) (homVec u.hom) w₀ w₂ = 0 := by
      simp [pointValue, h0]
    rw [hz] at h
    simpa [scalarDim_ne_zero_of_isSimpleObject k
      (IsAdditiveSpherical.algebraMap_bijective (k := k) (C := C)) hC (hS i)] using h.symm
  obtain ⟨w₀, h₀⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff k _).1
    (homVec_hom_ne_zero hC hS u))
  obtain ⟨w₂, h₂⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff k _).1
    (homVec_hom_ne_zero hC hS u'))
  exact mul_ne_zero h₀ h₂ (key w₀ w₂)

end DefectTQFT

end
