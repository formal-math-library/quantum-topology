/-
Invertible bimodule categories between semisimple tensor categories are semisimple.
-/
import Canon.Lemmas.TensorCat.Dual.AssociatorExistence
import Canon.Lemmas.TensorCat.Dual.RelativeComparison
import Canon.Lemmas.TensorCat.SemisimpleSplitEpi
import Canon.Lemmas.TensorCat.VecGModule.Transitive
import Canon.TensorCat.TC.Adjunction

/-!
# Invertible bimodule categories are semisimple

Let `J` from `C` to `D` and `J'` from `D` to `C` compose in both orders to the identity bimodule
categories of semisimple tensor categories. The unit of `D` is then a direct summand of some
`j' ⊠ j`, so by associativity the identity functor of `J` is a retract of a functor that factors
through the functor `m ↦ m ⊠ j'` into `C`. So every epimorphism of `J` splits. The objects of
semisimple and separable tensor categories are thus carried to each other by Morita equivalences
of semisimple bimodule categories.

## Main results

* `FusionFieldTheory.Dualizable.isSemisimple_of_composite_regular`: the statement.
-/

namespace FusionFieldTheory.Dualizable

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat

open scoped MonoidalLeftAction MonoidalRightAction

universe w

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, w, w + 1} k}
  {J : FinBimodCat k C D} {J' : FinBimodCat k D C}

/-- A finite linear category all of whose objects are projective is semisimple. -/
theorem isSemisimple_of_projective (k : Type w) [Field k] {A : Type (w + 1)} [Category.{w} A]
    [Preadditive A] [Linear k A] [IsFiniteAbelian k A] (h : ∀ X : A, Projective X) :
    IsSemisimple A := by
  obtain ⟨ab, hab⟩ := IsLocallyFinite.abelian (k := k) (C := A)
  subst hab
  exact VecGModule.isSemisimple_of_forall_projective h (IsLocallyFinite.hasFiniteLength (k := k))

/-- **Invertible bimodule categories are semisimple.** A bimodule category between semisimple
tensor categories with an inverse is semisimple. -/
theorem isSemisimple_of_composite_regular [IsSemisimple C.carrier] [IsSemisimple D.carrier]
    (c : Composite J J' (regular C)) (c' : Composite J' J (regular D)) :
    IsSemisimple J.carrier := by
  obtain ⟨j', j, π₀, hπ₀⟩ := c'.isRelativeDeligneProduct.exists_epi C.rigid
    J'.rightAction_bilinear J.leftAction_bilinear (𝟙_ D.carrier)
  have : IsSemisimple (regular D).carrier := ‹IsSemisimple D.carrier›
  have := IsSemisimple.isSplitEpi_of_epi_of_isLocallyFinite k π₀
  have hsec : ∃ i, i ≫ π₀ = 𝟙 _ := ⟨section_ π₀, IsSplitEpi.id π₀⟩
  obtain ⟨a, -, ha, -, -⟩ :=
    Composite.exists_isAssociator c (Composite.leftUnit J) c' (Composite.rightUnit J)
  obtain ⟨-, -, -, -, e, he, -⟩ := ha
  -- the natural isomorphism and retraction
  let G : J.carrier ⥤ J.carrier := c.functor.functor.flip.obj j' ⋙
    (Composite.leftUnit J).functor.functor.flip.obj j ⋙ a.toFunctor
  refine isSemisimple_of_projective k fun m => ?_
  have := IsFiniteAbelian.enoughProjectives (k := k) (C := J.carrier)
  let p : Projective.over m ⟶ m := Projective.π m
  have := (c.functor.isRightExactBilinear.2 j').2.2
  have : Epi ((c.functor.functor.flip.obj j').map p) := inferInstance
  have hp : Epi ((c.functor.functor.map p).app j') := this
  have : IsSemisimple (regular C).carrier := ‹IsSemisimple C.carrier›
  have := IsSemisimple.isSplitEpi_of_epi_of_isLocallyFinite k ((c.functor.functor.map p).app j')
  have : IsSplitEpi (G.map p) := by
    show IsSplitEpi (((Composite.leftUnit J).functor.functor.flip.obj j ⋙ a.toFunctor).map
      ((c.functor.functor.map p).app j'))
    infer_instance
  let d : D.carrier := (c'.functor.functor.obj j').obj j
  have nat : G.map p ≫ (e m j' j).hom = (e (Projective.over m) j' j).hom ≫ p ⊵ᵣ d := by
    have := he p (𝟙 j') (𝟙 j)
    simp only [CategoryTheory.Functor.map_id, Category.comp_id, NatTrans.id_app] at this
    exact this
  -- the section
  let r : d ⟶ 𝟙_ D.carrier := π₀
  obtain ⟨i, hi⟩ : ∃ i : 𝟙_ D.carrier ⟶ d, i ≫ r = 𝟙 _ := hsec
  let s : m ⊙ᵣ d ⟶ Projective.over m ⊙ᵣ d :=
    (e m j' j).inv ≫ section_ (G.map p) ≫ (e _ j' j).hom
  have hs : s ≫ p ⊵ᵣ d = 𝟙 _ := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (e m j' j).inv_hom_id)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) nat.symm).trans ?_)
    exact IsSplitEpi.id_assoc (G.map p) (e m j' j).hom
  exact Retract.projective
    { i := (MonoidalRightAction.actionUnitIso m).inv ≫ (m ⊴ᵣ i) ≫ s ≫
        (Projective.over m ⊴ᵣ r) ≫ (MonoidalRightAction.actionUnitIso _).hom
      r := p
      retract := by
        rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
          MonoidalRightAction.actionUnitIso_hom_naturality,
          ← Category.assoc (Projective.over m ⊴ᵣ r),
          MonoidalRightAction.action_exchange, Category.assoc, reassoc_of% hs,
          ← MonoidalRightAction.actionHomRight_comp_assoc, hi,
          MonoidalRightAction.actionHomRight_id, Category.id_comp, Iso.inv_hom_id] }

end FusionFieldTheory.Dualizable
