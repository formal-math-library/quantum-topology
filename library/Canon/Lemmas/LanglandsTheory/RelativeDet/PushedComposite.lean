import Canon.Lemmas.LanglandsTheory.RelativeDet.PushedLine

/-!
# Pullbacks of composites of relative determinants

Let three lattices change their parameters so that each of the three pairs does, and let the three
pairs have stages of one rank with the same sublattices.  Then the pullback of a composite is the
composite of the pullbacks, whenever the latter exists.

## Main results

* `LanglandsTheory.eq_of_isComposite_of_isPushedBy`
* `LanglandsTheory.isComposite_of_isPushedBy`
-/

noncomputable section

universe u

open scoped ExteriorAlgebra TensorProduct
open exteriorPower LanglandsStatement LanglandsStatement.RankedDet LanglandsSpectral

namespace LanglandsTheory

variable {R R' B B' : Type u} [CommRing R] [CommRing R'] [Algebra R R'] [CommRing B] [Algebra R B]
  [CommRing B'] [Algebra R' B'] {P₀ P₁ P₂ P₀' P₁' P₂' : Type u}
  [AddCommGroup P₀] [Module B P₀] [Module R P₀] [IsScalarTower R B P₀]
  [AddCommGroup P₁] [Module B P₁] [Module R P₁] [IsScalarTower R B P₁]
  [AddCommGroup P₂] [Module B P₂] [Module R P₂] [IsScalarTower R B P₂]
  [AddCommGroup P₀'] [Module B' P₀'] [Module R' P₀'] [IsScalarTower R' B' P₀']
  [AddCommGroup P₁'] [Module B' P₁'] [Module R' P₁'] [IsScalarTower R' B' P₁']
  [AddCommGroup P₂'] [Module B' P₂'] [Module R' P₂'] [IsScalarTower R' B' P₂']
  {φ : B →+* B'} {f₀ : P₀ →ₛₗ[algebraMap R R'] P₀'} {f₁ : P₁ →ₛₗ[algebraMap R R'] P₁'}
  {f₂ : P₂ →ₛₗ[algebraMap R R'] P₂'} {J : Ideal B} {J' : Ideal B'}
  {Γ₀₁ : Submodule B (P₀ × P₁)} {Γ₁₂ : Submodule B (P₁ × P₂)} {Γ₀₂ : Submodule B (P₀ × P₂)}
  {Γ₀₁' : Submodule B' (P₀' × P₁')} {Γ₁₂' : Submodule B' (P₁' × P₂')}
  {Γ₀₂' : Submodule B' (P₀' × P₂')}

/-- At the image of a stage, only the class in the quotient matters of a second member that is an
image. -/
theorem IsParamChange.relates_image_congr (h : IsParamChange φ f₀ f₂ J J' Γ₀₂ Γ₀₂')
    (s : Stage R J Γ₀₂) {ζ : Family R' J' Γ₀₂'} {x : ⋀[R']^(s.1.2) P₀'} {z z' : ⋀[R]^(s.1.2) P₂}
    (hz : exteriorPower.map s.1.2 ((s.1.1.map (LinearMap.snd B P₀ P₂)).mkQ.restrictScalars R) z' =
      exteriorPower.map s.1.2 ((s.1.1.map (LinearMap.snd B P₀ P₂)).mkQ.restrictScalars R) z)
    (hr : Relates ζ ⟨(imageStage f₀ f₂ s.1.1, s.1.2), h.isStage_imageStage s⟩ x
      (semilinearMap (algebraMap R R') _ f₂ z')) :
    Relates ζ ⟨(imageStage f₀ f₂ s.1.1, s.1.2), h.isStage_imageStage s⟩ x
      (semilinearMap (algebraMap R R') _ f₂ z) := by
  have hs := s.2
  obtain ⟨-, -, -, e, -, he⟩ := hs
  have hθ' := h.exists_quotient_change e
  obtain ⟨θ, hθ, hθe⟩ := hθ'
  have hg' := exists_quotientMap h.map_algebraMap θ hθ hθe f₂ h.isBaseChangeMap₁ he
    (map_snd_imageStage (A' := B') (f₀ := f₀) s.1.1)
  obtain ⟨g, -, hg, -⟩ := hg'
  refine hr.trans ?_
  rw [map_semilinearMap_comm _ _ f₂ g hg, map_semilinearMap_comm _ _ f₂ g hg, hz]

/-- **A composite of pullbacks is the pullback of the composite.** -/
theorem eq_of_isComposite_of_isPushedBy
    (H₀₁ : IsParamChange φ f₀ f₁ J J' Γ₀₁ Γ₀₁') (H₁₂ : IsParamChange φ f₁ f₂ J J' Γ₁₂ Γ₁₂')
    (H₀₂ : IsParamChange φ f₀ f₂ J J' Γ₀₂ Γ₀₂')
    {s₀₁ : Stage R J Γ₀₁} {s₁₂ : Stage R J Γ₁₂} {s₀₂ : Stage R J Γ₀₂}
    (r₁ : s₁₂.1.2 = s₀₁.1.2) (r₂ : s₀₂.1.2 = s₀₁.1.2)
    (e₀ : s₀₁.1.1.map (LinearMap.fst B P₀ P₁) = s₀₂.1.1.map (LinearMap.fst B P₀ P₂))
    (e₁ : s₀₁.1.1.map (LinearMap.snd B P₀ P₁) = s₁₂.1.1.map (LinearMap.fst B P₁ P₂))
    (e₂ : s₁₂.1.1.map (LinearMap.snd B P₁ P₂) = s₀₂.1.1.map (LinearMap.snd B P₀ P₂))
    {η₀₁ : rankedDetLine R J Γ₀₁} {η₁₂ : rankedDetLine R J Γ₁₂} {η₀₂ : rankedDetLine R J Γ₀₂}
    {η₀₁' : rankedDetLine R' J' Γ₀₁'} {η₁₂' : rankedDetLine R' J' Γ₁₂'}
    {η₀₂' : rankedDetLine R' J' Γ₀₂'}
    (p₀₁ : IsPushedBy f₀ f₁ η₀₁.1 η₀₁'.1) (p₁₂ : IsPushedBy f₁ f₂ η₁₂.1 η₁₂'.1)
    (p₀₂ : IsPushedBy f₀ f₂ η₀₂.1 η₀₂'.1) (hc : IsComposite η₀₁.1 η₁₂.1 η₀₂.1)
    {ζ : rankedDetLine R' J' Γ₀₂'}
    (hc' : IsComposite η₀₁'.1 η₁₂'.1 ζ.1) : ζ = η₀₂' := by
  obtain ⟨⟨K₀₁, n⟩, h₀₁⟩ := s₀₁
  obtain ⟨⟨K₁₂, n₁⟩, h₁₂⟩ := s₁₂
  obtain ⟨⟨K₀₂, n₂⟩, h₀₂⟩ := s₀₂
  obtain rfl : n₁ = n := r₁
  obtain rfl : n₂ = n₁ := r₂
  have hp := H₀₂.exists_pushMapAt ⟨(K₀₂, n₂), h₀₂⟩
  obtain ⟨p, -, hp⟩ := hp
  refine ((hp η₀₂ ζ).1 ?_).trans ((hp η₀₂ η₀₂').1 ((H₀₂.isPushedBy_iff_pushedAt _).1 p₀₂)).symm
  intro x z hxz
  have hy := exteriorPower.map_surjective
    (f := (K₀₁.map (LinearMap.snd B P₀ P₁)).mkQ.restrictScalars R) (n := n₂)
    (Submodule.Quotient.mk_surjective _)
    (η₀₁.1 ⟨(K₀₁, n₂), h₀₁⟩ (exteriorPower.map n₂
      ((K₀₁.map (LinearMap.fst B P₀ P₁)).mkQ.restrictScalars R) x))
  obtain ⟨y, hy⟩ := hy
  have hz := exteriorPower.map_surjective
    (f := (K₁₂.map (LinearMap.snd B P₁ P₂)).mkQ.restrictScalars R) (n := n₂)
    (Submodule.Quotient.mk_surjective _)
    (η₁₂.1 ⟨(K₁₂, n₂), h₁₂⟩ (exteriorPower.map n₂
      ((K₁₂.map (LinearMap.fst B P₁ P₂)).mkQ.restrictScalars R) y))
  obtain ⟨z', hz'⟩ := hz
  have hxz' := hc n₂ K₀₁ K₁₂ K₀₂ h₀₁ h₁₂ h₀₂ e₀ e₁ e₂ x y z' hy.symm hz'.symm
  have hxy := (H₀₁.isPushedBy_iff_pushedAt ⟨(K₀₁, n₂), h₀₁⟩).1 p₀₁ x y hy.symm
  have hyz := (H₁₂.isPushedBy_iff_pushedAt ⟨(K₁₂, n₂), h₁₂⟩).1 p₁₂ y z' hz'.symm
  have himg := hc' n₂ _ _ _ _ _ (H₀₂.isStage_imageStage ⟨(K₀₂, n₂), h₀₂⟩)
    (by rw [map_fst_imageStage, map_fst_imageStage, e₀])
    (by rw [map_snd_imageStage, map_fst_imageStage, e₁])
    (by rw [map_snd_imageStage, map_snd_imageStage, e₂]) _ _ _ hxy hyz
  exact H₀₂.relates_image_congr ⟨(K₀₂, n₂), h₀₂⟩ (hxz'.symm.trans hxz) himg

/-- **The pullbacks compose to the pullback of the composite**, when they compose at all. -/
theorem isComposite_of_isPushedBy
    (H₀₁ : IsParamChange φ f₀ f₁ J J' Γ₀₁ Γ₀₁') (H₁₂ : IsParamChange φ f₁ f₂ J J' Γ₁₂ Γ₁₂')
    (H₀₂ : IsParamChange φ f₀ f₂ J J' Γ₀₂ Γ₀₂')
    {s₀₁ : Stage R J Γ₀₁} {s₁₂ : Stage R J Γ₁₂} {s₀₂ : Stage R J Γ₀₂}
    (r₁ : s₁₂.1.2 = s₀₁.1.2) (r₂ : s₀₂.1.2 = s₀₁.1.2)
    (e₀ : s₀₁.1.1.map (LinearMap.fst B P₀ P₁) = s₀₂.1.1.map (LinearMap.fst B P₀ P₂))
    (e₁ : s₀₁.1.1.map (LinearMap.snd B P₀ P₁) = s₁₂.1.1.map (LinearMap.fst B P₁ P₂))
    (e₂ : s₁₂.1.1.map (LinearMap.snd B P₁ P₂) = s₀₂.1.1.map (LinearMap.snd B P₀ P₂))
    {η₀₁ : rankedDetLine R J Γ₀₁} {η₁₂ : rankedDetLine R J Γ₁₂} {η₀₂ : rankedDetLine R J Γ₀₂}
    {η₀₁' : rankedDetLine R' J' Γ₀₁'} {η₁₂' : rankedDetLine R' J' Γ₁₂'}
    {η₀₂' : rankedDetLine R' J' Γ₀₂'}
    (p₀₁ : IsPushedBy f₀ f₁ η₀₁.1 η₀₁'.1) (p₁₂ : IsPushedBy f₁ f₂ η₁₂.1 η₁₂'.1)
    (p₀₂ : IsPushedBy f₀ f₂ η₀₂.1 η₀₂'.1) (hc : IsComposite η₀₁.1 η₁₂.1 η₀₂.1)
    (hex : ∃ ζ : rankedDetLine R' J' Γ₀₂', IsComposite η₀₁'.1 η₁₂'.1 ζ.1) :
    IsComposite η₀₁'.1 η₁₂'.1 η₀₂'.1 := by
  obtain ⟨ζ, hζ⟩ := hex
  obtain rfl := eq_of_isComposite_of_isPushedBy H₀₁ H₁₂ H₀₂ r₁ r₂ e₀ e₁ e₂ p₀₁ p₁₂ p₀₂ hc hζ
  exact hζ

end LanglandsTheory
