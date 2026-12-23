/-
Operators on the factors of tensor products of two modules.
-/
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Operators on the factors of tensor products

* `TensorProduct.sortFactors`: the tensor product of four modules that are tensor products of two
  factors is that of the first factors, times that of the second factors.
* `TensorProduct.commute_of_split`: operators on the two factors commute.
* `TensorProduct.exists_map_id_of_mem_span`: the operators on the first factor are closed under
  linear combinations.
-/

namespace TensorProduct

open scoped TensorProduct

variable {R A A₁ A₂ B B₁ B₂ C C₁ C₂ D D₁ D₂ : Type*} [CommSemiring R] [AddCommMonoid A]
  [AddCommMonoid A₁] [AddCommMonoid A₂] [AddCommMonoid B] [AddCommMonoid B₁] [AddCommMonoid B₂]
  [AddCommMonoid C] [AddCommMonoid C₁] [AddCommMonoid C₂] [AddCommMonoid D] [AddCommMonoid D₁]
  [AddCommMonoid D₂] [Module R A] [Module R A₁] [Module R A₂] [Module R B] [Module R B₁]
  [Module R B₂] [Module R C] [Module R C₁] [Module R C₂] [Module R D] [Module R D₁] [Module R D₂]
  (eA : A ≃ₗ[R] A₁ ⊗[R] A₂) (eB : B ≃ₗ[R] B₁ ⊗[R] B₂) (eC : C ≃ₗ[R] C₁ ⊗[R] C₂)
  (eD : D ≃ₗ[R] D₁ ⊗[R] D₂)

/-- If four modules are tensor products of two factors, their tensor product is that of the first
factors, times that of the second factors. -/
noncomputable def sortFactors : (A ⊗[R] B) ⊗[R] (C ⊗[R] D) ≃ₗ[R]
    ((A₁ ⊗[R] B₁) ⊗[R] (C₁ ⊗[R] D₁)) ⊗[R] ((A₂ ⊗[R] B₂) ⊗[R] (C₂ ⊗[R] D₂)) :=
  congr (congr eA eB ≪≫ₗ tensorTensorTensorComm R _ _ _ _)
      (congr eC eD ≪≫ₗ tensorTensorTensorComm R _ _ _ _) ≪≫ₗ tensorTensorTensorComm R _ _ _ _

/-- The factors of a pure tensor are sorted. -/
theorem sortFactors_tmul {a : A} {b : B} {c : C} {d : D} {a₁ : A₁} {a₂ : A₂} {b₁ : B₁} {b₂ : B₂}
    {c₁ : C₁} {c₂ : C₂} {d₁ : D₁} {d₂ : D₂} (ha : eA a = a₁ ⊗ₜ a₂) (hb : eB b = b₁ ⊗ₜ b₂)
    (hc : eC c = c₁ ⊗ₜ c₂) (hd : eD d = d₁ ⊗ₜ d₂) :
    sortFactors eA eB eC eD (a ⊗ₜ b ⊗ₜ (c ⊗ₜ d)) =
      a₁ ⊗ₜ b₁ ⊗ₜ (c₁ ⊗ₜ d₁) ⊗ₜ (a₂ ⊗ₜ b₂ ⊗ₜ (c₂ ⊗ₜ d₂)) := by
  simp [sortFactors, ha, hb, hc, hd]

/-- Maps that split into maps of the factors are sorted in the same way. -/
theorem sortFactors_map {fA : A →ₗ[R] A} {fB : B →ₗ[R] B} {fC : C →ₗ[R] C} {fD : D →ₗ[R] D}
    {gA : A₁ →ₗ[R] A₁} {gB : B₁ →ₗ[R] B₁} {gC : C₁ →ₗ[R] C₁} {gD : D₁ →ₗ[R] D₁}
    {hA : A₂ →ₗ[R] A₂} {hB : B₂ →ₗ[R] B₂} {hC : C₂ →ₗ[R] C₂} {hD : D₂ →ₗ[R] D₂}
    (HA : ∀ x, eA (fA x) = map gA hA (eA x)) (HB : ∀ x, eB (fB x) = map gB hB (eB x))
    (HC : ∀ x, eC (fC x) = map gC hC (eC x)) (HD : ∀ x, eD (fD x) = map gD hD (eD x))
    (x : (A ⊗[R] B) ⊗[R] (C ⊗[R] D)) :
    sortFactors eA eB eC eD (map (map fA fB) (map fC fD) x) =
      map (map (map gA gB) (map gC gD)) (map (map hA hB) (map hC hD))
        (sortFactors eA eB eC eD x) := by
  refine LinearMap.congr_fun (f := (sortFactors eA eB eC eD).toLinearMap ∘ₗ
      map (map fA fB) (map fC fD)) (g := map _ _ ∘ₗ (sortFactors eA eB eC eD).toLinearMap)
    (ext_fourfold' fun a b c d => ?_) x
  have h₁ := LinearMap.congr_fun (tensorTensorTensorComm_comp_map R gA hA gB hB) (eA a ⊗ₜ eB b)
  have h₂ := LinearMap.congr_fun (tensorTensorTensorComm_comp_map R gC hC gD hD) (eC c ⊗ₜ eD d)
  have h₃ := LinearMap.congr_fun (tensorTensorTensorComm_comp_map R (map gA gB) (map hA hB)
    (map gC gD) (map hC hD)) (tensorTensorTensorComm R _ _ _ _ (eA a ⊗ₜ eB b) ⊗ₜ
      tensorTensorTensorComm R _ _ _ _ (eC c ⊗ₜ eD d))
  simp only [sortFactors, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
    map_tmul, congr_tmul, HA, HB, HC, HD] at h₁ h₂ h₃ ⊢
  rw [h₁, h₂, h₃]

variable {R X N F : Type*} [CommSemiring R] [AddCommMonoid X] [AddCommMonoid N] [AddCommMonoid F]
  [Module R X] [Module R N] [Module R F] {e : X ≃ₗ[R] N ⊗[R] F}

/-- Operators on the two factors of a tensor product commute. -/
theorem commute_of_split {T U : Module.End R X} {S : Module.End R N} {Q : Module.End R F}
    (hT : ∀ x, e (T x) = map S LinearMap.id (e x)) (hU : ∀ x, e (U x) = map LinearMap.id Q (e x)) :
    Commute T U := by
  refine LinearMap.ext fun x => e.injective ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, hT, hU, hU, hT, ← LinearMap.comp_apply,
    ← LinearMap.comp_apply, ← map_comp, ← map_comp]
  simp

/-- Combinations of operators on the first factor of a tensor product are such operators. -/
theorem exists_map_id_of_mem_span {Y : Set (Module.End R X)}
    (hY : ∀ T ∈ Y, ∃ S : Module.End R N, ∀ x, e (T x) = map S LinearMap.id (e x))
    {T : Module.End R X} (hT : T ∈ Submodule.span R Y) :
    ∃ S : Module.End R N, ∀ x, e (T x) = map S LinearMap.id (e x) := by
  induction hT using Submodule.span_induction with
  | mem T hT => exact hY T hT
  | zero => exact ⟨0, fun x => by simp⟩
  | add A B _ _ hA hB =>
    obtain ⟨S, hS⟩ := hA
    obtain ⟨S', hS'⟩ := hB
    exact ⟨S + S', fun x => by simp [hS, hS', map_add_left]⟩
  | smul r A _ hA =>
    obtain ⟨S, hS⟩ := hA
    exact ⟨r • S, fun x => by simp [hS, map_smul_left]⟩

end TensorProduct
