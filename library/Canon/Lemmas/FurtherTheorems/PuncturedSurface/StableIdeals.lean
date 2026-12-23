/-
The stable ideals of the moduli algebra and the translations by the small quantum group.
-/
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.OrderedTranslation
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.SmallGenerators

/-!
# Stable ideals and the translations by the small quantum group

For a factorisable braiding, if a two-sided ideal of the moduli algebra is stable under the small
quantum group `u_q` and contains `∑ b ξ(X_W)`, with entries `ξ(X_W)` of one loop and products `b` of
entries of the earlier loops, then it contains all the elements `∑ b ξ(X_W u)`, for `u` in `u_q`.

* `FurtherTheorems.PuncturedSurface.apply_eq_zero_of_mem_translates`.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization ShortProofs

noncomputable section

namespace FurtherTheorems.PuncturedSurface

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}
  {E : Submodule ℂ (moduliAlgebra D g)} {l : SurfaceLoop g}

/-- The translations act on the combinations of the maps `u ↦ b ξ(X_W u)`. -/
theorem comp_mulRight_mem_translates {T : G.smallSubalgebra q →ₗ[ℂ] moduliAlgebra D g}
    (hT : T ∈ translates D g E l) (u : G.smallSubalgebra q) :
    T ∘ₗ LinearMap.mulRight ℂ u ∈ translates D g E l := by
  induction hT using Submodule.span_induction with
  | zero => exact Submodule.zero_mem _
  | add S T _ _ hS hT => exact Submodule.add_mem _ hS hT
  | smul c T _ hT => exact Submodule.smul_mem _ c hT
  | mem T h =>
    obtain ⟨b, hb, W, ξ, rfl⟩ := h
    refine Submodule.subset_span ⟨b, hb, W, ξ ∘ₗ LinearMap.mulRight ℂ (W.obj.ρ u),
      LinearMap.ext fun u' => ?_⟩
    rw [LinearMap.comp_apply, LinearMap.mulRight_apply, translate_apply, translate_apply,
      Subalgebra.coe_mul, map_mul]
    congr 2

/-- The maps `u ↦ b ξ(X_W u)` depend on the action on the objects. -/
theorem apply_eq_of_mem_translates {T : G.smallSubalgebra q →ₗ[ℂ] moduliAlgebra D g}
    (hT : T ∈ translates D g E l) {u u' : G.smallSubalgebra q}
    (h : ∀ Z : FreeLusztigRep G ℂ q, Z.obj.ρ u = Z.obj.ρ u') : T u = T u' := by
  induction hT using Submodule.span_induction with
  | zero => rfl
  | add S T _ _ hS hT => rw [LinearMap.add_apply, LinearMap.add_apply, hS, hT]
  | smul c T _ hT => rw [LinearMap.smul_apply, LinearMap.smul_apply, hT]
  | mem T h' =>
    obtain ⟨b, -, W, ξ, rfl⟩ := h'
    rw [translate_apply, translate_apply, h W]

/-- **Stable ideals contain the translations by the small quantum group** of their combinations of
entries of a loop that has translating matrices. -/
theorem apply_eq_zero_of_mem_translates {hq : G.IsFrobeniusOrder q}
    {hD : D.qRoot ^ orderOf q = 1}
    (hf : ∀ x : Λ, (∀ y, D.bicharacter x y ^ 2 = 1) → ∃ z, x = orderOf q • z)
    (hw : ∀ V : FreeLusztigRep G ℂ q, ∃ w, IsUnit w ∧ IsTranslating V D hq hD E l w)
    {B : Type*} [Ring B] [Algebra ℂ B] {π : moduliAlgebra D g →ₐ[ℂ] B}
    (hπ : ∀ u ∈ G.smallSubalgebra q, ∀ a, π a = 0 → π ((moduliAlgebra.action D g).act u a) = 0)
    {T : G.smallSubalgebra q →ₗ[ℂ] moduliAlgebra D g} (hT : T ∈ translates D g E l)
    (h0 : π (T 1) = 0) (u : G.smallSubalgebra q) : π (T u) = 0 := by
  let S : Subalgebra ℂ (G.smallSubalgebra q) :=
    { carrier := {u | ∀ T ∈ translates D g E l, π (T 1) = 0 → π (T u) = 0}
      mul_mem' := fun {u u'} hu hu' T hT h => by
        refine hu (T ∘ₗ LinearMap.mulRight ℂ u') (comp_mulRight_mem_translates hT u') ?_
        rw [LinearMap.comp_apply, LinearMap.mulRight_apply, one_mul]
        exact hu' T hT h
      add_mem' := fun hu hu' T hT h => by rw [map_add, map_add, hu T hT h, hu' T hT h, add_zero]
      algebraMap_mem' := fun c T _ h => by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, h, smul_zero] }
  have hS : S = ⊤ := by
    refine eq_top_of_legCoefficient_mem (hq := hq) (hD := hD) hf
      (fun u u' h hu T hT h' => ?_) fun V η T hT h' => ?_
    · rw [← apply_eq_of_mem_translates hT h]
      exact hu T hT h'
    · obtain ⟨w, hu, hw⟩ := hw V
      have h := congrArg (TensorProduct.lid ℂ B ∘ η.rTensor B)
        (hw.lTensor_doubleLeg_eq_zero hu hT hπ h')
      simp only [Function.comp_apply, map_zero] at h
      rw [← h]
      generalize doubleLeg V D hq hD = Ω
      induction Ω using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => simp only [map_add, hs, ht]
      | tmul e u =>
        rw [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
        change π (T (η e • u)) = _
        rw [map_smul, map_smul]
        rfl
  exact (hS ▸ Algebra.mem_top : u ∈ S) T hT h0

end FurtherTheorems.PuncturedSurface

end
