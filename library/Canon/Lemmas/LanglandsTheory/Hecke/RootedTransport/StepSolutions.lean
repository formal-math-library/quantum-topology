import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.StepRoots
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.UniversalRoots

/-!
# Roots of two steps from those of the first and of the union

When the runs of a chain are two steps and their union, roots of the first step and of the union
give one of the second step, the quotient, and with it a solution of the table of squares over the
algebra of the chain itself.

## Main results

* `LanglandsTheory.Hecke.exists_step_square`
* `LanglandsTheory.Hecke.exists_step_solution`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
open scoped TensorProduct

namespace LanglandsTheory.Hecke

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hinv : ∀ (A : ChainPoint.{u, w} X (hopfGroup k H)) (D : RootSet A.operation),
    Module.Invertible A.algebra (A.RunDet D))
  (hmul : ∀ (A : ChainPoint.{u, w} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet A.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃),
    ∃ m : A.RunDet D₁ ⊗[A.algebra] A.RunDet D₂ →ₗ[A.algebra] A.RunDet D₃,
      Function.Bijective m ∧ ∀ x₁ x₂ x₃, A.IsRunComposite h x₁ x₂ x₃ ↔ x₃ = m (x₁ ⊗ₜ x₂))
  {c : ChainPoint.{u, w} X (hopfGroup k H)} {D₁ D₂ D₃ : RootSet c.operation}

include hinv in
/-- **The root of the second step** is the quotient of that of the union by that of the first. -/
theorem exists_step_square (h : RootSet.IsSplit D₁ D₂ D₃) (M₁ M₃ : ModuleCat.{u} c.algebra)
    [Module.Invertible c.algebra M₁] [Module.Invertible c.algebra M₃] (s₁ : c.SquareMap D₁ M₁)
    (hs₁ : Function.Bijective s₁) (s₃ : c.SquareMap D₃ M₃) (hs₃ : Function.Bijective s₃) :
    ∃ (M₂ : ModuleCat.{u} c.algebra) (s₂ : c.SquareMap D₂ M₂)
      (μ : M₁ ⊗[c.algebra] M₂ →ₗ[c.algebra] M₃),
      Module.Invertible c.algebra M₂ ∧ Function.Bijective s₂ ∧
        ∀ x₁ y₁ x₂ y₂, s₃ (μ (x₁ ⊗ₜ x₂) ⊗ₜ μ (y₁ ⊗ₜ y₂)) =
          (hmul c h).choose (s₁ (x₁ ⊗ₜ y₁) ⊗ₜ s₂ (x₂ ⊗ₜ y₂)) := by
  have := hinv c D₁
  obtain ⟨M₂, this, ⟨μ⟩⟩ : ∃ M₂ : ModuleCat.{u} c.algebra, Module.Invertible c.algebra M₂ ∧
      Nonempty (M₁ ⊗[c.algebra] M₂ ≃ₗ[c.algebra] M₃) :=
    ⟨ModuleCat.of c.algebra (Module.Dual c.algebra M₁ ⊗[c.algebra] M₃),
      inferInstanceAs (Module.Invertible _ (_ ⊗[_] _)), ⟨Module.Invertible.leftCancelEquiv M₃
        (TensorProduct.comm _ _ _ ≪≫ₗ Module.Invertible.linearEquiv c.algebra M₁)⟩⟩
  let q : (M₁ ⊗[c.algebra] M₁) ⊗[c.algebra] (M₂ ⊗[c.algebra] M₂) ≃ₗ[c.algebra] c.RunDet D₃ :=
    TensorProduct.tensorTensorTensorComm c.algebra M₁ M₁ M₂ M₂ ≪≫ₗ TensorProduct.congr μ μ ≪≫ₗ
      LinearEquiv.ofBijective s₃ hs₃
  let m := LinearEquiv.ofBijective _ (hmul c h).choose_spec.1
  let ψ := (q ≪≫ₗ m.symm).toLinearMap
  obtain ⟨s₂, hs₂, -⟩ := existsUnique_right_factor (σ := RingHom.id c.algebra)
    (M₁ := M₁ ⊗[c.algebra] M₁) (M₂ := M₂ ⊗[c.algebra] M₂) (N₁ := c.RunDet D₁)
    (N₂ := c.RunDet D₂) (r₁ := s₁)
    (top_unique fun z _ => Submodule.subset_span (hs₁.surjective z)) ψ
  refine ⟨M₂, s₂, μ.toLinearMap, this, ?_, fun x₁ y₁ x₂ y₂ => ?_⟩
  · refine (Module.Invertible.lTensor_bijective_iff (R := c.algebra)
      (M := c.RunDet D₁)).1 ?_
    have key : (LinearMap.lTensor (c.RunDet D₁) s₂).comp
        (LinearMap.rTensor (M₂ ⊗[c.algebra] M₂) s₁) = ψ :=
      TensorProduct.ext' fun a b => (hs₂ a b).symm
    have hb : Function.Bijective ((LinearMap.lTensor (c.RunDet D₁) s₂).comp
        (LinearMap.rTensor (M₂ ⊗[c.algebra] M₂) s₁)) := key ▸ (q ≪≫ₗ m.symm).bijective
    have hr : Function.Bijective (LinearMap.rTensor (M₂ ⊗[c.algebra] M₂) s₁) :=
      ((LinearEquiv.ofBijective s₁ hs₁).rTensor _).bijective
    exact (Function.Bijective.of_comp_iff _ hr).1 hb
  · exact (m.apply_symm_apply _).symm.trans
      (congrArg (hmul c h).choose (hs₂ (x₁ ⊗ₜ y₁) (x₂ ⊗ₜ y₂)))

variable {v : RootedChainPoint.{u, w} k H X} {P : Type} [Finite P]
  {a : P → RootSet v.chain.operation} {b : P → RootSet c.operation}
  {σ₀ : v.chain.algebra ⟶ c.algebra}
  {θ₀ : ∀ p, v.chain.RunDet (a p) →ₛₗ[σ₀.hom.toRingHom] c.RunDet (b p)}

include hinv in
/-- **A root of the first step gives roots of all runs and a solution over the same algebra**,
with the prescribed root of the union. -/
theorem exists_step_solution (hD : RootSet.IsSplit D₁ D₂ D₃)
    (hall : ∀ D, D = D₁ ∨ D = D₂ ∨ D = D₃)
    (honly : ∀ {a b d : RootSet c.operation}, RootSet.IsSplit a b d →
      a = D₁ ∧ b = D₂ ∧ d = D₃)
    (p₀ : P) (hone : ∀ p, p = p₀) (hb : b p₀ = D₃)
    (hθ : Submodule.span c.algebra (Set.range (θ₀ p₀)) = ⊤)
    (M₁ : ModuleCat.{u} c.algebra) [Module.Invertible c.algebra M₁] (s₁ : c.SquareMap D₁ M₁)
    (hs₁ : Function.Bijective s₁) :
    ∃ (Q : RunRoots c) (e : M₁ →ₗ[c.algebra] Q.root D₁),
      (∀ x y, Q.square D₁ (e x ⊗ₜ e y) = s₁ (x ⊗ₜ y)) ∧
      Nonempty ((rootTable Q θ₀ hmul).Solution (𝟙 c.algebra)) := by
  subst hb
  have := v.invertible (a p₀)
  have := invertible_baseRoot (σ₀ := σ₀) (v := v) (a := a) p₀
  have := hinv c (b p₀)
  obtain ⟨s₃, hs₃⟩ : ∃ s₃, s₃ = (exists_baseSquare θ₀ p₀).choose := ⟨_, rfl⟩
  have hs₃b : Function.Bijective s₃ := bijective_of_tensor_extension
    (v.square_bijective (a p₀)).surjective hθ
    fun x y => hs₃ ▸ (exists_baseSquare θ₀ p₀).choose_spec x y
  obtain ⟨M₂, s₂, μ, hM₂, hs₂, hμ⟩ :=
    exists_step_square hinv hmul hD M₁ (baseRoot v a σ₀ p₀) s₁ hs₁ s₃ hs₃b
  obtain ⟨d, hd₁, hd₂, hd₃⟩ := exists_family_of_three hD hall
    (F := fun D => Σ' M : ModuleCat.{u} c.algebra,
      {s : c.SquareMap D M // Module.Invertible c.algebra M ∧ Function.Bijective s})
    ⟨M₁, s₁, inferInstance, hs₁⟩ ⟨M₂, s₂, hM₂, hs₂⟩ ⟨baseRoot v a σ₀ p₀, s₃, inferInstance, hs₃b⟩
  let Q : RunRoots c :=
    { root := fun D => (d D).1
      invertible := fun D => (d D).2.2.1
      square := fun D => (d D).2.1
      square_bijective := fun D => (d D).2.2.2 }
  have key : ∀ {D} {M : ModuleCat.{u} c.algebra}
      {s : {s : c.SquareMap D M // Module.Invertible c.algebra M ∧ Function.Bijective s}},
      d D = ⟨M, s⟩ → ∃ e : M ≃ₗ[c.algebra] Q.root D,
        ∀ x y, Q.square D (e x ⊗ₜ e y) = s.1 (x ⊗ₜ y) := by
    intro D M s h
    change ∃ e : M ≃ₗ[c.algebra] (d D).1, ∀ x y, (d D).2.1.1 (e x ⊗ₜ e y) = _
    rw [h]
    exact ⟨LinearEquiv.refl _ _, fun _ _ => rfl⟩
  obtain ⟨e₁, he₁⟩ := key hd₁
  obtain ⟨e₂, he₂⟩ := key hd₂
  obtain ⟨e₃, he₃⟩ := key hd₃
  choose mul hmulsq using fun {A B D : RootSet c.operation} (h : RootSet.IsSplit A B D) =>
    show ∃ m : Q.root A ⊗[c.algebra] Q.root B →ₗ[c.algebra] Q.root D,
      ∀ x₁ y₁ x₂ y₂, Q.square D (m (x₁ ⊗ₜ x₂) ⊗ₜ m (y₁ ⊗ₜ y₂)) =
        (hmul c h).choose (Q.square A (x₁ ⊗ₜ y₁) ⊗ₜ Q.square B (x₂ ⊗ₜ y₂)) from by
      obtain ⟨rfl, rfl, rfl⟩ := honly h
      refine ⟨e₃.toLinearMap ∘ₗ μ ∘ₗ (TensorProduct.congr e₁ e₂).symm.toLinearMap,
        fun x₁ y₁ x₂ y₂ => ?_⟩
      obtain ⟨x₁, rfl⟩ := e₁.surjective x₁
      obtain ⟨y₁, rfl⟩ := e₁.surjective y₁
      obtain ⟨x₂, rfl⟩ := e₂.surjective x₂
      obtain ⟨y₂, rfl⟩ := e₂.surjective y₂
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.congr_symm_tmul,
        LinearEquiv.symm_apply_apply, he₁, he₂, he₃, hμ]
  choose extra hextra using fun p : P =>
    show ∃ l : baseRoot v a σ₀ p →ₗ[c.algebra] Q.root (b p),
      ∀ x y, Q.square (b p) (l x ⊗ₜ l y) = (exists_baseSquare θ₀ p).choose (x ⊗ₜ y) from by
      obtain rfl := hone p
      exact ⟨e₃.toLinearMap, fun x y => (he₃ x y).trans (LinearMap.congr_fun hs₃ _)⟩
  let base : ∀ D, Q.root D →ₛₗ[(𝟙 c.algebra : c.algebra ⟶ c.algebra).hom.toRingHom] Q.root D := fun D =>
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hbase : ∀ D D' z, TensorProduct.map (base D) (base D') z = z := fun D D' z => by
    induction z using TensorProduct.induction_on with
    | zero => exact map_zero _
    | add x y hx hy => exact (map_add _ x y).trans (congrArg₂ (· + ·) hx hy)
    | tmul x y => rfl
  refine ⟨Q, e₁.toLinearMap, he₁, ⟨
    { line := Q.root
      invertible := Q.invertible
      base := base
      span_base := fun D => top_unique fun z _ => Submodule.subset_span ⟨z, rfl⟩
      mul := fun h => mul h
      mul_square := fun {A B D} h x y => ?_
      extra := fun p =>
        { toFun := extra p, map_add' := map_add _, map_smul' := (extra p).map_smul }
      extra_square := fun p x y => ?_
      mul_assoc := fun h₁₂ h h₂₃ h' => ?_
      mul_comm := fun h h' => ?_
      extra_mul := fun h => ?_ }⟩⟩
  · rw [hbase, hbase, hbase]
    apply (Q.square_bijective D).injective
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.zero_tmul]
    | add x x' hx hx' => simp only [map_add, TensorProduct.add_tmul, hx, hx']
    | tmul x₁ x₂ =>
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero, TensorProduct.tmul_zero]
      | add y y' hy hy' => simp only [map_add, TensorProduct.tmul_add, hy, hy']
      | tmul y₁ y₂ =>
        rw [hmulsq h x₁ y₁ x₂ y₂]
        exact (square_mulSquare (Q := Q) (θ₀ := θ₀) hmul h x₁ y₁ x₂ y₂).symm
  · rw [hbase]
    apply (Q.square_bijective (b p)).injective
    exact (hextra p x y).trans
      ((LinearEquiv.ofBijective (Q.square (b p)) (Q.square_bijective (b p))).apply_symm_apply _).symm
  · exact absurd ((honly h).1.symm.trans (honly h₁₂).2.2) (ne_of_isSplit hD).2.1
  · exact absurd ((honly h').1.symm.trans (honly h).2.1) (ne_of_isSplit hD).1
  · exact absurd ((honly h.2).1.symm.trans ((congrArg b ((hone _).trans (hone _).symm)).trans
      (honly h.2).2.2)) (ne_of_isSplit hD).2.1

end LanglandsTheory.Hecke
