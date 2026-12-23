import Canon.Lemmas.FurtherTheory.DefectTQFT.DatumStates
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerTheory.Unique

/-!
# The state of the positive point of a spherical category is not zero

## Main results

* `DefectTQFT.exists_sphericalPointState_ne_zero`: the state on the sphere of the datum.
* `DefectTQFT.IsSphericalPointDefect.exists_state_ne_zero`: the state of the point label.
-/

open CategoryTheory MonoidalCategory TensorNetwork StateSum DefectTQFT Ribbonisation
open FurtherTheory.AssociatorBlocks FurtherTheory.PointWeights FurtherTheory.StateValues

universe u u₁ v₁

noncomputable section

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {N : ℕ} {S : Fin N → C}

namespace FurtherTheory.PointWeights

attribute [local instance] IsAdditiveSpherical.finite_hom

/-- The vector of an isomorphism is not zero. -/
theorem homVec_hom_ne_zero (hC : IsNonDegenerate C) (hS : ∀ i, IsSimpleObject k (S i))
    {a b c : Fin N} (u : S a ⊗ S c ≅ S b) : homVec (k := k) u.hom ≠ 0 := by
  intro h0
  refine scalarDim_ne_zero_of_isSimpleObject k
    (IsAdditiveSpherical.algebraMap_bijective (k := k) (C := C)) hC (hS b) ?_
  have h : sphericalTrace k (S b) ∘ₗ Linear.rightComp k (S b) u.hom = 0 :=
    (basis k S a b c).ext fun i => by
      have := congrFun h0 ⟨(a, b, c), i⟩
      rw [homVec_apply, dualCoord, Pi.single_eq_same] at this
      simpa using this
  rw [← sphericalTrace_id, ← u.inv_hom_id]
  exact LinearMap.congr_fun h u.inv

end FurtherTheory.PointWeights

namespace DefectTQFT

variable {hS : ∀ i, IsSimpleObject k (S i)} {ψ : Fin N → kˣ} {φ : kˣ}

/-- **The state of the positive point is not zero**, as its value on the unit object shows. -/
theorem exists_sphericalPointState_ne_zero (hC : IsNonDegenerate C)
    (hne : ∀ i j, Nonempty (S i ≅ S j) → i = j) (h1 : ∃ i, Nonempty (𝟙_ C ≅ S i))
    {K : StratifiedComplex (eulerRTData k).Label 1} (hK : K = signedSphere S ψ φ 1)
    (μ : EndFraming K) : ∃ a, sphericalPointState S hS ψ φ 1 μ a ≠ 0 := by
  by_contra! h0
  obtain ⟨i, ⟨e⟩⟩ := h1
  let u : S i ⊗ S i ≅ S i := whiskerRightIso e.symm (S i) ≪≫ λ_ (S i)
  let u' : S i ⊗ S i ≅ S i :=
    (whiskerRightIso u (S i)).symm ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ u ≪≫ u
  have key (w₀ w₂ : Module.Dual k (TriangleColour k S → k)) :
      w₀ (homVec u.hom) * w₂ (homVec u'.hom) = 0 := by
    have h := stateValue_one_homVec (hS := hS) hC hK μ u.hom w₀ w₂ hne u.hom (ι := Unit)
      (fun _ => i) (fun _ => u.hom) (fun _ => u'.hom) (by simp [u'])
    have hz : stateValue S ψ φ μ (sphericalPointState S hS ψ φ 1 μ) 1 (homVec u.hom)
        (homVec u.hom) w₀ w₂ = 0 := by
      simp [stateValue, h0]
    rw [hz] at h
    simpa [scalarDim_ne_zero_of_isSimpleObject k
      (IsAdditiveSpherical.algebraMap_bijective (k := k) (C := C)) hC (hS i)] using h.symm
  obtain ⟨w₀, h₀⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff k _).1
    (homVec_hom_ne_zero hC hS u))
  obtain ⟨w₂, h₂⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff k _).1
    (homVec_hom_ne_zero hC hS u'))
  exact mul_ne_zero h₀ h₂ (key w₀ w₂)

/-- **The state of the positive point label is not zero.** -/
theorem IsSphericalPointDefect.exists_state_ne_zero (hC : IsNonDegenerate C)
    (hne : ∀ i j, Nonempty (S i ≅ S j) → i = j) (h1 : ∃ i, Nonempty (𝟙_ C ≅ S i))
    {x : PointDefect k} (hx : IsSphericalPointDefect S hS ψ φ 1 x) :
    ∃ T hT μ a, x.state T hT μ a ≠ 0 := by
  obtain ⟨T, hT, hK, h⟩ := hx
  obtain ⟨μ⟩ := FurtherTheory.EulerRT.nonempty_endFraming T
  obtain ⟨a, ha⟩ := exists_sphericalPointState_ne_zero (hS := hS) hC hne h1 hK μ
  exact ⟨T, hT, μ, a, (h μ a).trans_ne ha⟩

end DefectTQFT
