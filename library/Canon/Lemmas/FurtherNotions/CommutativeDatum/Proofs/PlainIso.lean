/-
The theories of ribbon equivalent categories on surfaces without marked points, in any universe.
-/
import Canon.DefectTQFT.Orbifold.ReshetikhinTuraev
import Canon.DefectTQFT.Proofs.RT.AnyUniverse.Theory
import Canon.DefectTQFT.Proofs.RT.Recolour.PlainIso

/-!
# Theories of ribbon equivalent categories in any universe

Two ribbon equivalent modular categories have one small model, and their Reshetikhin–Turaev
theories are isomorphic on surfaces without marked points as each is isomorphic to that of the
model.

## Main results

* `FurtherNotions.CommutativeDatum.exists_isMonoidalIso_of_isRibbonEquivalent`: the isomorphism.
* `FurtherNotions.CommutativeDatum.isMonoidallyIsomorphic_of_isRibbonEquivalent`: an orbifold that is
  the theory of one of the categories is the theory of the other.
-/

open CategoryTheory MonoidalCategory DGGPR

noncomputable section

universe v u u' w

namespace FurtherNotions.CommutativeDatum

open DefectTQFT

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}

/-- The products of the spaces of surfaces without marked points. -/
def plainμ (Z : RTTheory k θ r) (S S' : BordismB.ExtendedSurface) :
    Z.obj (DecoratedSurface.ofExtended S) ⊗ Z.obj (DecoratedSurface.ofExtended S') ≅
      Z.obj (DecoratedSurface.ofExtended (S.sum S')) :=
  Z.μ _ _ ≪≫ eqToIso (congrArg Z.obj (RT.Recolour.ofExtended_sum S S'))

section Equivalence

variable [IsAlgClosed k] {K : Type (v + 1)} [Category.{v} K] [Preadditive K] [Linear k K]
  [MonoidalCategory K] [MonoidalPreadditive K] [MonoidalLinear k K] [BraidedCategory K]
  [RigidCategory K] {C' : Type u'} [Category.{v} C'] [Preadditive C'] [Linear k C']
  [MonoidalCategory C'] [BraidedCategory C'] [RigidCategory C'] {θK : 𝟭 K ≅ 𝟭 K}
  {θ' : 𝟭 C' ≅ 𝟭 C'}

/-- The isomorphism along an equivalence out of a small category. -/
theorem exists_isMonoidalIso_of_preservesTwist {F : K ⥤ C'} [F.Braided] [F.Additive] [F.Linear k]
    [F.IsEquivalence] (hθ : TensorCat.IsModular k θK) (hr : r ^ 2 = TensorCat.premodularDim k θK)
    (h : TensorCat.PreservesTwist F θK θ') (Z : RTTheory k θK r) (Z' : RTTheory k θ' r) :
    ∃ e : ∀ S : BordismB.ExtendedSurface,
        Z.obj (DecoratedSurface.ofExtended S) ≅ Z'.obj (DecoratedSurface.ofExtended S),
      OrbifoldRTTheory.IsMonoidalIso (fun W => Z.map (plainBordism W)) (plainμ Z) Z.unit Z'.map Z'.μ
        Z'.unit e := by
  obtain ⟨Φ, hmap, hμ, hu⟩ := RT.exists_plainIso_of_preservesTwist hθ hr h Z Z'
  refine ⟨Φ, fun {S S'} W => ?_, fun S S' => ⟨RT.Recolour.ofExtended_sum S S', ?_⟩, hu⟩
  · exact hmap S S' W.toBordismB W.weight _ _ (CobordismGraph.figure_withoutRibbons _ _ _)
      (CobordismGraph.figure_withoutRibbons _ _ _)
  · have h := hμ S S' (RT.Recolour.ofExtended_sum S S') (RT.Recolour.ofExtended_sum S S')
    simpa [plainμ] using h

end Equivalence

/-- Monoidal isomorphisms out of one theory give one between their targets. -/
theorem isMonoidalIso_symm_trans {C₁ : Type u'} [Category.{v} C₁] [MonoidalCategory C₁]
    [BraidedCategory C₁] [RightRigidCategory C₁] [Preadditive C₁] [Linear k C₁]
    {θ₁ : 𝟭 C₁ ≅ 𝟭 C₁} {r₁ : k} {C₂ : Type w} [Category.{v} C₂] [MonoidalCategory C₂]
    [BraidedCategory C₂] [RightRigidCategory C₂] [Preadditive C₂] [Linear k C₂]
    {θ₂ : 𝟭 C₂ ≅ 𝟭 C₂} {r₂ : k} {Z : RTTheory k θ r} {Z₁ : RTTheory k θ₁ r₁} {Z₂ : RTTheory k θ₂ r₂}
    {e₁ : ∀ S : BordismB.ExtendedSurface,
      Z.obj (DecoratedSurface.ofExtended S) ≅ Z₁.obj (DecoratedSurface.ofExtended S)}
    {e₂ : ∀ S : BordismB.ExtendedSurface,
      Z.obj (DecoratedSurface.ofExtended S) ≅ Z₂.obj (DecoratedSurface.ofExtended S)}
    (h₁ : OrbifoldRTTheory.IsMonoidalIso (fun W => Z.map (plainBordism W)) (plainμ Z) Z.unit Z₁.map
      Z₁.μ Z₁.unit e₁)
    (h₂ : OrbifoldRTTheory.IsMonoidalIso (fun W => Z.map (plainBordism W)) (plainμ Z) Z.unit Z₂.map
      Z₂.μ Z₂.unit e₂) :
    OrbifoldRTTheory.IsMonoidalIso (fun W => Z₁.map (plainBordism W)) (plainμ Z₁) Z₁.unit Z₂.map
      Z₂.μ Z₂.unit fun S => (e₁ S).symm ≪≫ e₂ S := by
  refine ⟨fun {S S'} W => ?_, fun S S' => ?_, ?_⟩
  · have a := h₁.1 W
    have b := h₂.1 W
    rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, Category.assoc, ← b,
      ← cancel_epi (e₁ S).hom, Iso.hom_inv_id_assoc, ← reassoc_of% a, Iso.hom_inv_id_assoc]
  · obtain ⟨i₁, a⟩ := h₁.2.1 S S'
    obtain ⟨i₂, b⟩ := h₂.2.1 S S'
    have a' : (plainμ Z S S').hom ≫ (e₁ (S.sum S')).hom =
        ((e₁ S).hom ⊗ₘ (e₁ S').hom) ≫ (plainμ Z₁ S S').hom := a
    refine ⟨i₂, ?_⟩
    rw [← cancel_epi ((e₁ S).hom ⊗ₘ (e₁ S').hom), ← reassoc_of% a']
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc, b,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc]
  · have a := h₁.2.2
    have b := h₂.2.2
    rw [Iso.trans_hom, Iso.symm_hom, ← a, Category.assoc, Iso.hom_inv_id_assoc, b]

section Ribbon

variable [IsAlgClosed k] {C' : Type u'} [Category.{v} C'] [MonoidalCategory C']
  [BraidedCategory C'] [RightRigidCategory C'] [Preadditive C'] [Linear k C'] {θ' : 𝟭 C' ≅ 𝟭 C'}
  (hθ : TensorCat.IsModular k θ) (hr : r ^ 2 = TensorCat.premodularDim k θ)
  (h : TensorCat.IsRibbonEquivalent k θ θ')

include hθ hr h

/-- **The theories of ribbon equivalent modular categories agree on surfaces without marked
points**, in whatever universe the categories live. -/
theorem exists_isMonoidalIso_of_isRibbonEquivalent (Z : RTTheory k θ r) (Z' : RTTheory k θ' r) :
    ∃ e : ∀ S : BordismB.ExtendedSurface,
        Z.obj (DecoratedSurface.ofExtended S) ≅ Z'.obj (DecoratedSurface.ofExtended S),
      OrbifoldRTTheory.IsMonoidalIso (fun W => Z.map (plainBordism W)) (plainμ Z) Z.unit Z'.map Z'.μ
        Z'.unit e := by
  obtain ⟨K, _, _, _, _, _, _, _, _, θK, F, _, _, _, _, hF, hK, -⟩ :=
    TensorCat.exists_spare_modular_model hθ
  obtain ⟨-, -, G, _, hGt, _, hG⟩ := h
  have := hGt.1
  have := hGt.2.1
  have : TensorCat.IsFusion k C := hθ.1.1
  have : TensorCat.IsFusion k C' :=
    (show TensorCat.IsTensorEquivalent k C C' from ⟨G, inferInstance, hGt, inferInstance⟩).isFusion
  obtain ⟨c⟩ := (inferInstance : TensorCat.IsFusion k C).toIsMultifusion.toIsMultitensor.rigid
  obtain ⟨c'⟩ := (inferInstance : TensorCat.IsFusion k C').toIsMultifusion.toIsMultitensor.rigid
  let _ : RigidCategory C :=
    { toRightRigidCategory := inferInstance, toLeftRigidCategory := c.toLeftRigidCategory }
  let _ : RigidCategory C' :=
    { toRightRigidCategory := inferInstance, toLeftRigidCategory := c'.toLeftRigidCategory }
  have hrK := hr.trans (TensorCat.premodularDim_map k F hF)
  obtain ⟨ZK, -⟩ := RT.exists_rtTheory_of_isModular hK hrK
  obtain ⟨e₁, h₁⟩ := exists_isMonoidalIso_of_preservesTwist hK hrK hF ZK Z
  obtain ⟨e₂, h₂⟩ := exists_isMonoidalIso_of_preservesTwist hK hrK (hF.comp hG) ZK Z'
  exact ⟨_, isMonoidalIso_symm_trans h₁ h₂⟩

/-- An orbifold that is the theory of one of two ribbon equivalent categories is that of the
other. -/
theorem isMonoidallyIsomorphic_of_isRibbonEquivalent {E : Type w} [Category.{v} E]
    [MonoidalCategory E] [BraidedCategory E] [RightRigidCategory E] [Preadditive E] [Linear k E]
    {θE : 𝟭 E ≅ 𝟭 E} {s : k} {D : SpecialOrbifoldDatum k θE} {Y : RTTheory k θE s}
    {O : OrbifoldRTTheory D Y} {Z : RTTheory k θ r} (hO : O.IsMonoidallyIsomorphic Z)
    (Z' : RTTheory k θ' r) : O.IsMonoidallyIsomorphic Z' := by
  obtain ⟨e, h₁, h₂, h₃⟩ := hO
  obtain ⟨e', h₁', h₂', h₃'⟩ := exists_isMonoidalIso_of_isRibbonEquivalent hθ hr h Z Z'
  refine ⟨fun S => e S ≪≫ e' S, fun {S S'} W => ?_, fun S S' => ?_, ?_⟩
  · rw [Iso.trans_hom, Iso.trans_hom, reassoc_of% h₁ W, Category.assoc]
    exact congrArg ((e S).hom ≫ ·) (h₁' W)
  · obtain ⟨i, a⟩ := h₂ S S'
    obtain ⟨i', b⟩ := h₂' S S'
    have a' : (O.μ S S').hom ≫ (e (S.sum S')).hom =
        ((e S).hom ⊗ₘ (e S').hom) ≫ (plainμ Z S S').hom := a
    refine ⟨i', ?_⟩
    simp only [Iso.trans_hom]
    rw [reassoc_of% a', b, MonoidalCategory.tensorHom_comp_tensorHom_assoc]
  · rw [Iso.trans_hom, reassoc_of% h₃, h₃']

end Ribbon

end FurtherNotions.CommutativeDatum
