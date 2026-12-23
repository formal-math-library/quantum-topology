import Canon.Lemmas.Bimod.UnderlyingMonoidal
import Canon.Lemmas.Bimod.UnitEnd

/-!
# An algebra as an algebra of the bimodules over a subalgebra

Let `f : A ⟶ B` be a morphism of algebras of a monoidal category `D` with coequalizers that
the tensor product preserves. Then `B` is an algebra of the monoidal category of
`A`-`A`-bimodules: the bimodule is `B` with the two actions of `A` through `f`, the unit is
`f`, and the product is induced by the product of `B` on the tensor product over `A`.

* `Bimod.monOfMonHom f`: this algebra of bimodules.
* `Bimod.underlyingMon_monOfMonHom`: its underlying algebra is `B`.
* `TensorCat.BimodCatB.isTensorEquivalent_monOfMonHom`: its bimodules are the bimodules over
  `B`, when the bimodules over `A` form a fusion category.
* `TensorCat.finrank_unit_hom_monOfMonHom`: it is connected when `B` is.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

attribute [local instance] Bimod.homZero Bimod.homAdd Bimod.homNeg Bimod.homSub Bimod.homNSMul
  Bimod.homZSMul Bimod.bimodAddCommGroup Bimod.bimodPreadditive Bimod.homSMul Bimod.bimodLinear

namespace Bimod

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [HasCoequalizers D]
  [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)] {A B : Mon D}

omit [HasCoequalizers D] [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The product of `B` identifies the two actions of `A`, through `f`, in the middle. -/
theorem restrict_actRight_whiskerRight_mul (f : A ⟶ B) :
    (restrict f f (regular B)).actRight ▷ (restrict f f (regular B)).X ≫ μ[B.X] =
      (α_ (restrict f f (regular B)).X A.X (restrict f f (regular B)).X).hom ≫
        (restrict f f (regular B)).X ◁ (restrict f f (regular B)).actLeft ≫ μ[B.X] := by
  show (B.X ◁ f.hom ≫ μ[B.X]) ▷ B.X ≫ μ[B.X] =
    (α_ B.X A.X B.X).hom ≫ B.X ◁ (f.hom ▷ B.X ≫ μ[B.X]) ≫ μ[B.X]
  rw [comp_whiskerRight, Category.assoc, MonObj.mul_assoc, associator_naturality_middle_assoc,
    whiskerLeft_comp, Category.assoc]

/-- The bimodule over `A` under an algebra `B` with a morphism of algebras `f : A ⟶ B`: the
object of `B` with the two actions of `A` through `f`. -/
abbrev restrictRegular (f : A ⟶ B) : BimodCatB A := (restrict f f (regular B) : Bimod A A)

/-- The unit of `B` as an algebra of bimodules over `A`: the morphism `f`. -/
def monOfMonHomOne (f : A ⟶ B) : 𝟙_ (BimodCatB A) ⟶ restrictRegular f where
  hom := f.hom
  left_act_hom := by
    show μ[A.X] ≫ f.hom = A.X ◁ f.hom ≫ f.hom ▷ B.X ≫ μ[B.X]
    rw [IsMonHom.mul_hom, tensorHom_def', Category.assoc]
  right_act_hom := by
    show μ[A.X] ≫ f.hom = f.hom ▷ A.X ≫ B.X ◁ f.hom ≫ μ[B.X]
    rw [IsMonHom.mul_hom, MonoidalCategory.tensorHom_def, Category.assoc]

/-- The product of `B` on the tensor product over `A`. -/
noncomputable def monOfMonHomMulHom (f : A ⟶ B) :
    (restrictRegular f ⊗ restrictRegular f : BimodCatB A).X ⟶ B.X :=
  BimodCatB.desc (restrictRegular f) (restrictRegular f) μ[B.X]
    (restrict_actRight_whiskerRight_mul f)

/-- The product of `B` on the tensor product over `A`, after the projection from the tensor
product, is the product of `B`. -/
theorem π_monOfMonHomMulHom (f : A ⟶ B) :
    BimodCatB.π (restrictRegular f) (restrictRegular f) ≫ monOfMonHomMulHom f = μ[B.X] :=
  BimodCatB.π_desc _ _ _ _

/-- The product of `B` as an algebra of bimodules over `A`: induced by the product of `B` on
the tensor product over `A`. -/
noncomputable def monOfMonHomMul (f : A ⟶ B) :
    restrictRegular f ⊗ restrictRegular f ⟶ restrictRegular f where
  hom := monOfMonHomMulHom f
  left_act_hom := by
    have h1 := (BimodCatB.whiskerLeft_π_actLeft_assoc (restrictRegular f) (restrictRegular f)
      (monOfMonHomMulHom f)).trans
        (congrArg (fun t => (α_ A.X B.X B.X).inv ≫ (f.hom ▷ B.X ≫ μ[B.X]) ▷ B.X ≫ t)
          (π_monOfMonHomMulHom f))
    have h2 : A.X ◁ BimodCatB.π (restrictRegular f) (restrictRegular f) ≫
        A.X ◁ monOfMonHomMulHom f ≫ f.hom ▷ B.X ≫ μ[B.X] =
          A.X ◁ μ[B.X] ≫ f.hom ▷ B.X ≫ μ[B.X] := by
      rw [← whiskerLeft_comp_assoc, π_monOfMonHomMulHom]
      rfl
    refine (cancel_epi (A.X ◁ BimodCatB.π (restrictRegular f) (restrictRegular f))).1
      (h1.trans (Eq.trans ?_ h2.symm))
    rw [comp_whiskerRight, Category.assoc, MonObj.mul_assoc,
      ← associator_inv_naturality_left_assoc, Iso.inv_hom_id_assoc, whisker_exchange_assoc]
  right_act_hom := by
    have h1 := (BimodCatB.π_whiskerRight_actRight_assoc (restrictRegular f) (restrictRegular f)
      (monOfMonHomMulHom f)).trans
        (congrArg (fun t => (α_ B.X B.X A.X).hom ≫ B.X ◁ (B.X ◁ f.hom ≫ μ[B.X]) ≫ t)
          (π_monOfMonHomMulHom f))
    have h2 : BimodCatB.π (restrictRegular f) (restrictRegular f) ▷ A.X ≫
        monOfMonHomMulHom f ▷ A.X ≫ B.X ◁ f.hom ≫ μ[B.X] =
          μ[B.X] ▷ A.X ≫ B.X ◁ f.hom ≫ μ[B.X] := by
      rw [← comp_whiskerRight_assoc, π_monOfMonHomMulHom]
      rfl
    refine (cancel_epi (BimodCatB.π (restrictRegular f) (restrictRegular f) ▷ A.X)).1
      (h1.trans (Eq.trans ?_ h2.symm))
    rw [whiskerLeft_comp, Category.assoc, ← associator_naturality_right_assoc,
      ← whisker_exchange_assoc, MonObj.mul_assoc]

/-- The algebra `B`, seen as an algebra of the category of bimodules over `A` along a morphism
of algebras `f : A ⟶ B`: the bimodule is `B` with the two actions of `A` through `f`, the unit
is `f` and the product is induced by the product of `B`. -/
noncomputable def monOfMonHom (f : A ⟶ B) : Mon (BimodCatB A) where
  X := restrictRegular f
  mon :=
    { one := monOfMonHomOne f
      mul := monOfMonHomMul f
      one_mul := by
        refine Bimod.hom_ext _ _ ?_
        have h := (BimodCatB.π_whiskerRight_assoc (monOfMonHomOne f) (restrictRegular f)
          (monOfMonHomMul f).hom).trans
            (congrArg (f.hom ▷ B.X ≫ ·) (π_monOfMonHomMulHom f))
        exact (cancel_epi (BimodCatB.πUnitLeft (restrictRegular f))).1
          (h.trans (BimodCatB.πUnitLeft_leftUnitor (restrictRegular f)).symm)
      mul_one := by
        refine Bimod.hom_ext _ _ ?_
        have h := (BimodCatB.π_whiskerLeft_assoc (restrictRegular f) (monOfMonHomOne f)
          (monOfMonHomMul f).hom).trans
            (congrArg (B.X ◁ f.hom ≫ ·) (π_monOfMonHomMulHom f))
        exact (cancel_epi (BimodCatB.πUnitRight (restrictRegular f))).1
          (h.trans (BimodCatB.πUnitRight_rightUnitor (restrictRegular f)).symm)
      mul_assoc := by
        refine Bimod.hom_ext _ _ ?_
        have hπ := π_monOfMonHomMulHom f
        have e1 : BimodCatB.π (restrictRegular f) (restrictRegular f) ▷ B.X ≫
            monOfMonHomMulHom f ▷ B.X ≫ μ[B.X] = μ[B.X] ▷ B.X ≫ μ[B.X] := by
          rw [← comp_whiskerRight_assoc, π_monOfMonHomMulHom]
          rfl
        have e2 : B.X ◁ BimodCatB.π (restrictRegular f) (restrictRegular f) ≫
            B.X ◁ monOfMonHomMulHom f ≫ μ[B.X] = B.X ◁ μ[B.X] ≫ μ[B.X] := by
          rw [← whiskerLeft_comp_assoc, π_monOfMonHomMulHom]
          rfl
        have hl : BimodCatB.π (restrictRegular f) (restrictRegular f) ▷ B.X ≫
            BimodCatB.π (restrictRegular f ⊗ restrictRegular f) (restrictRegular f) ≫
              (monOfMonHomMul f ▷ restrictRegular f).hom ≫ (monOfMonHomMul f).hom =
            μ[B.X] ▷ B.X ≫ μ[B.X] :=
          (congrArg (BimodCatB.π (restrictRegular f) (restrictRegular f) ▷ B.X ≫ ·)
            ((BimodCatB.π_whiskerRight_assoc (monOfMonHomMul f) (restrictRegular f)
              (monOfMonHomMul f).hom).trans
                (congrArg (monOfMonHomMulHom f ▷ B.X ≫ ·) hπ))).trans e1
        have hr : BimodCatB.π (restrictRegular f) (restrictRegular f) ▷ B.X ≫
            BimodCatB.π (restrictRegular f ⊗ restrictRegular f) (restrictRegular f) ≫
              (α_ (restrictRegular f) (restrictRegular f) (restrictRegular f)).hom.hom ≫
                (restrictRegular f ◁ monOfMonHomMul f).hom ≫ (monOfMonHomMul f).hom =
            (α_ B.X B.X B.X).hom ≫ B.X ◁ μ[B.X] ≫ μ[B.X] :=
          ((BimodCatB.π_π_associator_assoc (restrictRegular f) (restrictRegular f)
            (restrictRegular f) ((restrictRegular f ◁ monOfMonHomMul f).hom ≫
              (monOfMonHomMul f).hom)).trans
            (congrArg (fun t => (α_ B.X B.X B.X).hom ≫
              B.X ◁ BimodCatB.π (restrictRegular f) (restrictRegular f) ≫ t)
                ((BimodCatB.π_whiskerLeft_assoc (restrictRegular f) (monOfMonHomMul f)
                  (monOfMonHomMul f).hom).trans
                    (congrArg (B.X ◁ monOfMonHomMulHom f ≫ ·) hπ)))).trans
            (congrArg ((α_ B.X B.X B.X).hom ≫ ·) e2)
        have h1 : Epi (BimodCatB.π (restrictRegular f) (restrictRegular f) ▷ B.X) :=
          BimodCatB.epi_π_whiskerRight _ _ _
        have h2 : Epi (BimodCatB.π (restrictRegular f ⊗ restrictRegular f) (restrictRegular f)) :=
          BimodCatB.epi_π _ _
        exact (cancel_epi (BimodCatB.π (restrictRegular f ⊗ restrictRegular f)
          (restrictRegular f))).1 ((cancel_epi (BimodCatB.π (restrictRegular f)
            (restrictRegular f) ▷ B.X)).1 (hl.trans ((MonObj.mul_assoc B.X).trans hr.symm))) }

/-- The underlying algebra of `B`, seen as an algebra of the bimodules over `A`, is `B`. -/
theorem underlyingMon_monOfMonHom (f : A ⟶ B) : underlyingMon (monOfMonHom f) = B := by
  have h : (underlyingMon (monOfMonHom f)).mon = B.mon :=
    MonObj.ext _ _ (π_monOfMonHomMulHom f)
  exact congrArg (@Mon.mk _ _ _ B.X) h

end Bimod

namespace TensorCat

variable (k : Type w) [Field k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] [HasCoequalizers D]
  [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)] {A B : Mon D}

/-- The bimodules over `B`, seen as an algebra of the bimodules over `A` along a morphism of
algebras `A ⟶ B`, are the bimodules over `B`, when the bimodules over `A` form a fusion
category. -/
theorem BimodCatB.isTensorEquivalent_monOfMonHom (f : A ⟶ B) (hfus : IsFusion k (BimodCatB A))
    [MonoidalPreadditive (BimodCatB A)] [MonoidalLinear k (BimodCatB A)]
    [HasCoequalizers (BimodCatB A)]
    [∀ X : BimodCatB A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : BimodCatB A, PreservesColimitsOfSize.{0, 0} (tensorRight X)] :
    IsTensorEquivalent k (BimodCatB (Bimod.monOfMonHom f)) (BimodCatB B) := by
  have h := BimodCatB.isTensorEquivalent_underlyingMon k A hfus (Bimod.monOfMonHom f)
  rwa [Bimod.underlyingMon_monOfMonHom] at h

/-- If the morphisms from the unit object to `B` are the multiples of the unit of `B`, then
the morphisms of bimodules from the unit bimodule `A` to `B` are the multiples of `f`. -/
theorem finrank_unit_hom_monOfMonHom (f : A ⟶ B)
    (hconn : Module.finrank k (𝟙_ D ⟶ B.X) = 1) :
    Module.finrank k (𝟙_ (BimodCatB A) ⟶ (Bimod.monOfMonHom f).X) = 1 := by
  -- the unit of `B` is not zero: otherwise every morphism from the unit object to `B` is zero
  have hη : η[B.X] ≠ 0 := by
    intro h0
    have h1 : 𝟙 B.X = 0 := by
      rw [← (ρ_ B.X).inv_hom_id, ← MonObj.mul_one, h0, MonoidalPreadditive.whiskerLeft_zero,
        zero_comp, comp_zero]
    have : Subsingleton (𝟙_ D ⟶ B.X) :=
      ⟨fun v w => by rw [← Category.comp_id v, ← Category.comp_id w, h1, comp_zero, comp_zero]⟩
    rw [Module.finrank_zero_of_subsingleton] at hconn
    exact zero_ne_one hconn
  have hspan := (finrank_eq_one_iff_of_nonzero' η[B.X] hη).1 hconn
  have hone : η[A.X] ≫ f.hom = η[B.X] := IsMonHom.one_hom f.hom
  -- the unit of the algebra of bimodules is not zero and spans the morphisms of bimodules
  have hne : η[(Bimod.monOfMonHom f).X] ≠ 0 := by
    intro h0
    have h1 : f.hom = 0 := congrArg Bimod.Hom.hom h0
    rw [h1, comp_zero] at hone
    exact hη hone.symm
  refine (finrank_eq_one_iff_of_nonzero' η[(Bimod.monOfMonHom f).X] hne).2 fun φ => ?_
  obtain ⟨c, hc⟩ := hspan (η[A.X] ≫ φ.hom)
  refine ⟨c, _root_.Bimod.hom_ext _ _ ?_⟩
  refine Bimod.eq_of_one_comp_eq (Bimod.monOfMonHom f).X.actLeft
    (c • η[(Bimod.monOfMonHom f).X]).left_act_hom φ.left_act_hom ?_
  exact (show η[A.X] ≫ (c • f.hom) = c • η[B.X] by rw [Linear.comp_smul, hone]).trans hc

end TensorCat
