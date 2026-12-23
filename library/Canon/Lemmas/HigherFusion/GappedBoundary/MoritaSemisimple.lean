/-
A finite tensor category Morita equivalent to a fusion category is a fusion category.
-/
import Canon.HigherFusion.GappedBoundary.Fus
import Canon.Lemmas.DrinfeldCenter.CharZeroSeparable
import Canon.Lemmas.TensorCat.Dual.AssociatorExistence
import Canon.Lemmas.TensorCat.Dual.UnitProjective
import Canon.Lemmas.TensorCat.Dual.ZigzagSemisimple
import Canon.Lemmas.TensorCat.KongZheng.ProductPresentation
import Canon.Lemmas.TensorCat.TCSep.SeparableSubThreeCat
import Canon.TensorCat.TC.Adjunction

/-!
# Morita invariance of semisimplicity

Let `J` from `C` to `D` and `J'` from `D` to `C` compose in both orders to the identity bimodule
categories, with `C` semisimple; nothing is asked of `D` beyond being a finite tensor category.
As `D` is rigid, acting by its objects preserves projective objects. The unit of `C` is a retract
of some `p ⊠ j'` and of some `j ⊠ p'` with `p` and `p'` projective, so by associativity every
object of `J` and every object of `J'` is projective. So `J` and `J'` are semisimple, and so is
`D` when `C` is separable.

## Main results

* `HigherFusion.isSemisimple_of_composite_regular_left`,
  `HigherFusion.isSemisimple_of_composite_regular_right`: the two bimodule categories.
* `HigherFusion.isFusionCat_of_morita`: over `ℂ`, the other end of an invertible bimodule
  category out of a fusion category is a fusion category.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.FinBimodCat

open scoped MonoidalLeftAction MonoidalRightAction

noncomputable section

namespace HigherFusion

universe w

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, w, w + 1} k}
  {J : FinBimodCat k C D} {J' : FinBimodCat k D C}

/-- A 1-morphism with inverse up to isomorphism is an equivalence of the underlying
categories. -/
theorem isEquivalence_toFunctor_of_iso {M N : FinBimodCat k C D} (a : M ⟶ N) (a' : N ⟶ M)
    (η : a ≫ a' ≅ 𝟙 M) (ε : a' ≫ a ≅ 𝟙 N) : a.toFunctor.IsEquivalence :=
  isEquivalence_of_equivalence (Bicategory.Equivalence.mkOfAdjointifyCounit η.symm ε)

/-- A bimodule category with an inverse, out of a semisimple tensor category, is semisimple. -/
theorem isSemisimple_of_composite_regular_left [IsSemisimple C.carrier]
    (c : Composite J J' (regular C)) (c' : Composite J' J (regular D)) :
    IsSemisimple J.carrier := by
  obtain ⟨hD⟩ := D.rigid
  obtain ⟨p, j', π, hp, hπ⟩ := c.exists_epi_projective_left (𝟙_ C.carrier)
  have : IsSemisimple (regular C).carrier := ‹IsSemisimple C.carrier›
  obtain ⟨⟨s₀, hs₀⟩⟩ :=
    (IsSemisimple.isSplitEpi_of_epi_of_isLocallyFinite k π).exists_splitEpi
  obtain ⟨a, a', ha, ⟨η⟩, ⟨ε⟩⟩ :=
    Composite.exists_isAssociator c (Composite.leftUnit J) c' (Composite.rightUnit J)
  obtain ⟨-, -, -, -, e, -, -, -, -, -⟩ := ha
  have := isEquivalence_toFunctor_of_iso a a' η ε
  refine IsFiniteAbelian.isSemisimple_of_forall_projective k J.carrier fun m => ?_
  let x : C.carrier := (c.functor.functor.obj p).obj j'
  let d : D.carrier := (c'.functor.functor.obj j').obj m
  have hd : Projective (p ⊙ᵣ d) := projective_rightActionObj p d
  have hax : Projective (a.toFunctor.obj (x ⊙ₗ m)) := Projective.of_iso (e p j' m).symm hd
  have hx : Projective (x ⊙ₗ m) := a.toFunctor.projective_of_map_projective hax
  let i : 𝟙_ C.carrier ⟶ x := s₀
  let r : x ⟶ 𝟙_ C.carrier := π
  have hir : i ≫ r = 𝟙 _ := hs₀
  exact Retract.projective
    { i := (λₗ m).inv ≫ i ⊵ₗ m
      r := r ⊵ₗ m ≫ (λₗ m).hom
      retract := by
        rw [Category.assoc, ← MonoidalLeftAction.comp_actionHomLeft_assoc, hir,
          MonoidalLeftAction.id_actionHomLeft, Category.id_comp, Iso.inv_hom_id] }

/-- A bimodule category with an inverse, into a semisimple tensor category, is semisimple. -/
theorem isSemisimple_of_composite_regular_right [IsSemisimple C.carrier]
    (c : Composite J J' (regular C)) (c' : Composite J' J (regular D)) :
    IsSemisimple J'.carrier := by
  obtain ⟨hD⟩ := D.rigid
  obtain ⟨j, p, π, hp, hπ⟩ := c.exists_epi_projective (𝟙_ C.carrier)
  have : IsSemisimple (regular C).carrier := ‹IsSemisimple C.carrier›
  obtain ⟨⟨s₀, hs₀⟩⟩ :=
    (IsSemisimple.isSplitEpi_of_epi_of_isLocallyFinite k π).exists_splitEpi
  obtain ⟨a, a', ha, ⟨η⟩, ⟨ε⟩⟩ :=
    Composite.exists_isAssociator c' (Composite.leftUnit J') c (Composite.rightUnit J')
  obtain ⟨-, -, -, -, e, -, -, -, -, -⟩ := ha
  have := isEquivalence_toFunctor_of_iso a a' η ε
  refine IsFiniteAbelian.isSemisimple_of_forall_projective k J'.carrier fun m => ?_
  let x : C.carrier := (c.functor.functor.obj j).obj p
  let d : D.carrier := (c'.functor.functor.obj m).obj j
  have hd : Projective (d ⊙ₗ p) := Ostrik.projective_actionObj (B := D.carrier) (q := p) d
  have had : Projective (a.toFunctor.obj (d ⊙ₗ p)) :=
    (a.toFunctor.asEquivalence.map_projective_iff _).2 hd
  have hx : Projective (m ⊙ᵣ x) := Projective.of_iso (e m j p) had
  let i : 𝟙_ C.carrier ⟶ x := s₀
  let r : x ⟶ 𝟙_ C.carrier := π
  have hir : i ≫ r = 𝟙 _ := hs₀
  exact Retract.projective
    { i := (ρᵣ m).inv ≫ m ⊴ᵣ i
      r := m ⊴ᵣ r ≫ (ρᵣ m).hom
      retract := by
        rw [Category.assoc, ← MonoidalRightAction.actionHomRight_comp_assoc, hir,
          MonoidalRightAction.actionHomRight_id, Category.id_comp, Iso.inv_hom_id] }

/-- **Morita invariance.** Over `ℂ`, a finite tensor category with an invertible bimodule
category from a fusion category is a fusion category. -/
theorem isFusionCat_of_morita {Φ Ψ : FinTensorCat.{0, 0, 1} ℂ} (hΦ : IsFusionCat Φ)
    {J : FinBimodCat ℂ Φ Ψ} {J' : FinBimodCat ℂ Ψ Φ}
    (c : Composite J J' (regular Φ)) (c' : Composite J' J (regular Ψ)) : IsFusionCat Ψ := by
  obtain ⟨hmf, hne⟩ := hΦ
  have := hmf.toIsSemisimple
  have := isSemisimple_of_composite_regular_left c c'
  have := isSemisimple_of_composite_regular_right c c'
  have : IsSemisimple Ψ.carrier :=
    c'.isSemisimple_of_isSeparable_middle (IsMultifusion.isSeparable_of_charZero ℂ Φ.carrier)
  refine ⟨Ψ.isMultifusion_of_isSemisimple, fun h0 => hne ?_⟩
  obtain ⟨j, j', π, hπ⟩ := c.isRelativeDeligneProduct.exists_epi Ψ.rigid
    J.rightAction_bilinear J'.leftAction_bilinear (𝟙_ Φ.carrier)
  have := (J'.leftAction_bilinear.2 j').1
  have hj' : IsZero j' := (((MonoidalLeftAction.curriedAction Ψ.carrier J'.carrier).flip.obj
    j').map_isZero h0).of_iso (λₗ j').symm
  have := (c.functor.isRightExactBilinear.1 j).1
  exact @IsZero.of_epi _ _ _ _ _ π hπ ((c.functor.functor.obj j).map_isZero hj')

end HigherFusion

end
