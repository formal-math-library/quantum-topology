import Canon.Lemmas.LanglandsSpectral.HK.RootLines.RootedPointFactor

/-!
# Chains with roots on discs have images along maps to parts and maps of algebras

The lines of the image are the base changes of those of the runs over its own.  When the relative
determinants of runs are invertible and have images along morphisms of chains compatible with
composing two runs, their squares and products extend, so the image is a chain with roots.

## Main results

* `LanglandsSpectral.exists_rootedChainPoint_push`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open scoped TensorProduct

namespace LanglandsSpectral

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- **The image of a chain with roots** along a map to a part and a map of algebras. -/
theorem exists_rootedChainPoint_push
    (hinv : ∀ (P : ChainPoint.{u, w} X (hopfGroup k H)) (D : RootSet P.operation),
      Module.Invertible P.algebra (P.RunDet D))
    (hpush : ∀ {P Q : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
      {D : RootSet P.operation} {E : RootSet Q.operation}
      (h : RootSet.IsComap f.operation D E),
      ∃ p : P.RunDet D →ₛₗ[f.map.hom.toRingHom] Q.RunDet E,
        Submodule.span Q.algebra (Set.range p) = ⊤ ∧
          ∀ a b, ChainPoint.IsRunPushed f h a b ↔ b = p a)
    (hmul : ∀ (P : ChainPoint.{u, w} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet P.operation}
      (h : RootSet.IsSplit D₁ D₂ D₃),
      ∃ c : P.RunDet D₁ ⊗[P.algebra] P.RunDet D₂ →ₗ[P.algebra] P.RunDet D₃,
        ∀ a₁ a₂ a₃, P.IsRunComposite h a₁ a₂ a₃ ↔ a₃ = c (a₁ ⊗ₜ a₂))
    (hcomp : ∀ {P Q : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
      {D₁ D₂ D₃ : RootSet P.operation} {E₁ E₂ E₃ : RootSet Q.operation}
      (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
      (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
      (h' : RootSet.IsSplit E₁ E₂ E₃) {a₁ a₂ a₃ b₁ b₂ b₃},
      ChainPoint.IsRunPushed f h₁ a₁ b₁ → ChainPoint.IsRunPushed f h₂ a₂ b₂ →
        ChainPoint.IsRunPushed f h₃ a₃ b₃ → P.IsRunComposite h a₁ a₂ a₃ →
          Q.IsRunComposite h' b₁ b₂ b₃)
    (A : RootedChainPoint.{u, w} k H X) {ρ : FactorisationOperation.{w}}
    (o : A.chain.operation ⟶ ρ) {R : CommAlgCat.{u} k} (φ : A.chain.algebra ⟶ R) :
    ∃ (B : RootedChainPoint.{u, w} k H X) (m : A ⟶ B) (hρ : B.chain.operation = ρ)
      (hR : B.chain.algebra = R),
      (RootedChainPoint.Hom.chain m).operation ≫ eqToHom hρ = o ∧
        (RootedChainPoint.Hom.chain m).map ≫ eqToHom hR = φ := by
  let Q := ChainPoint.push A.chain o φ
  let f : ChainPoint.Hom A.chain Q := ChainPoint.toPush A.chain o φ
  have : ∀ D, Module.Invertible A.chain.algebra (A.root D) := A.invertible
  have hf : ∀ c : RootSet Q.operation,
      RootSet.IsComap f.operation (RootSet.comap f.operation c) c := fun c =>
    RootSet.isComap_comap _ c
  choose N i hN hi using fun c : RootSet Q.operation =>
    exists_baseChange_line f.map.hom.toRingHom (A.root (RootSet.comap f.operation c))
  choose p hp hp' using fun c : RootSet Q.operation => hpush f (hf c)
  choose sq hsq using fun c => exists_tensor_extension (hi c) (hi c) (A.square _) (p c)
  choose μ hμ using fun {c₁ c₂ c₃ : RootSet Q.operation} (h : RootSet.IsSplit c₁ c₂ c₃) =>
    exists_tensor_extension (hi c₁) (hi c₂) (A.mul (h.comap (hf c₁) (hf c₂) (hf c₃))) (i c₃)
  let B : RootedChainPoint.{u, w} k H X :=
    { chain := Q
      root := N
      invertible := hN
      square := sq
      square_bijective := fun c => by
        have := hinv Q c
        exact bijective_of_tensor_extension (A.square_bijective _).surjective (hp c) (hsq c)
      mul := fun h => μ h
      mul_bijective := fun {c₁ c₂ c₃} h =>
        bijective_of_tensor_extension (A.mul_bijective _).surjective (hi c₃) (hμ h)
      square_mul := fun {c₁ c₂ c₃} h => by
        obtain ⟨cQ, hcQ⟩ := hmul Q h
        intro x₁ y₁ x₂ y₂
        refine (hcQ _ _ _).2 ?_
        have key : (sq c₃).comp (TensorProduct.map (μ h) (μ h)) =
            cQ.comp ((TensorProduct.map (sq c₁) (sq c₂)).comp
              (TensorProduct.tensorTensorTensorComm Q.algebra (N c₁) (N c₂) (N c₁)
                (N c₂)).toLinearMap) := by
          refine tensor_ext_of_span (span_range_tensorMap (hi c₁) (hi c₂))
            (span_range_tensorMap (hi c₁) (hi c₂)) fun u v => ?_
          induction u using TensorProduct.induction_on with
          | zero => simp only [map_zero, TensorProduct.zero_tmul]
          | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
          | tmul a₁ a₂ =>
            induction v using TensorProduct.induction_on with
            | zero => simp only [map_zero, TensorProduct.tmul_zero]
            | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, ha, hb]
            | tmul b₁ b₂ =>
              change sq c₃ (μ h (i c₁ a₁ ⊗ₜ i c₂ a₂) ⊗ₜ μ h (i c₁ b₁ ⊗ₜ i c₂ b₂)) =
                cQ (sq c₁ (i c₁ a₁ ⊗ₜ i c₁ b₁) ⊗ₜ sq c₂ (i c₂ a₂ ⊗ₜ i c₂ b₂))
              rw [hμ h, hμ h, hsq, hsq, hsq]
              exact (hcQ _ _ _).1 (hcomp f (hf c₁) (hf c₂) (hf c₃) _ h ((hp' c₁ _ _).2 rfl)
                ((hp' c₂ _ _).2 rfl) ((hp' c₃ _ _).2 rfl)
                (A.square_mul (h.comap (hf c₁) (hf c₂) (hf c₃)) a₁ b₁ a₂ b₂))
        exact LinearMap.congr_fun key ((x₁ ⊗ₜ x₂) ⊗ₜ (y₁ ⊗ₜ y₂))
      mul_mul := fun {D₁ D₂ D₃ D₁₂ D₂₃ D} h₁₂ h h₂₃ h' => by
        intro x y z
        have key : (μ h).comp (TensorProduct.map (μ h₁₂) LinearMap.id) =
            (μ h').comp ((TensorProduct.map LinearMap.id (μ h₂₃)).comp
              (TensorProduct.assoc Q.algebra (N D₁) (N D₂) (N D₃)).toLinearMap) := by
          refine tensor_ext_of_span (span_range_tensorMap (hi D₁) (hi D₂)) (hi D₃) fun u c => ?_
          induction u using TensorProduct.induction_on with
          | zero => simp only [map_zero, TensorProduct.zero_tmul]
          | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
          | tmul a b =>
            change μ h (μ h₁₂ (i D₁ a ⊗ₜ i D₂ b) ⊗ₜ i D₃ c) =
              μ h' (i D₁ a ⊗ₜ μ h₂₃ (i D₂ b ⊗ₜ i D₃ c))
            rw [hμ h₁₂, hμ h, hμ h₂₃, hμ h']
            exact congrArg (i D) (A.mul_mul _ _ _ _ a b c)
        exact LinearMap.congr_fun key ((x ⊗ₜ y) ⊗ₜ z)
      mul_swap := fun {c₁ c₂ c₃} h h' => by
        intro x y
        have key : (μ h').comp (TensorProduct.comm Q.algebra (N c₁) (N c₂)).toLinearMap = μ h := by
          refine tensor_ext_of_span (hi c₁) (hi c₂) fun a b => ?_
          change μ h' (i c₂ b ⊗ₜ i c₁ a) = _
          rw [hμ h', hμ h]
          exact congrArg (i c₃) (A.mul_swap _ _ a b)
        exact LinearMap.congr_fun key (x ⊗ₜ y) }
  let m : A ⟶ B :=
    { chain := f
      root := fun {E c} h => (i c).comp (A.rootCast h.eq_comap)
      span_root := fun {E c} h => by
        obtain rfl := h.eq_comap
        exact hi c
      root_square := fun {E c} h => by
        obtain rfl := h.eq_comap
        intro x y
        exact (hp' c _ _).2 (hsq c x y)
      root_mul := fun {D₁ D₂ D₃ c₁ c₂ c₃} e₁ e₂ e₃ h h' x y => by
        obtain rfl := e₁.eq_comap
        obtain rfl := e₂.eq_comap
        obtain rfl := e₃.eq_comap
        exact (hμ h' x y).symm }
  exact ⟨B, m, rfl, rfl, Category.comp_id _, Category.comp_id _⟩

end LanglandsSpectral
