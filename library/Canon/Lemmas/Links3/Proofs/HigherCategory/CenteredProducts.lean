import Canon.BraidedDualizability.Base.Proofs.CenteredEquivalence
import Canon.BraidedDualizability.RigidBrTens.Proofs.HInduced
import Canon.BraidedDualizability.RigidBrTens.Proofs.ProductFunctor
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Equivalence

/-!
# Products of centred bimodules and functors induced on composites

The proofs on the Morita theory of braided tensor categories have their own versions of its cells.
`Canon.Bridge.PrTensorCells.br`, `BraidedDualizability.centered` and
`BraidedDualizability.centeredHom` carry the official cells to them, without changing the
categories and the functors. Along these translations the presentations of products, the functors
induced on composites along an object, and the equivalences agree with the official ones.

## Main results

* `brProduct_bijective`: presentations of a product of braided tensor categories.
* `centeredProduct_bijective`: presentations of a product of centred bimodules.
* `isHorizontallyInduced_iff`: functors induced on composites along an object.
* `areEquivalent_iff`: equivalent centred bimodules.
-/

universe u

namespace Published3.Links.CenteredProducts

open BraidedDualizability Canon.Bridge.PrTensorCells CategoryTheory MonoidalCategory
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear Functor.OplaxRightLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod

attribute [local instance] endofunctorMonoidalCategory PrTensor.sectLMonoidal
  PrTensor.sectRMonoidal brBraided bimoduleCategory carrier_monoidalPreadditive
  carrier_monoidalLinear leftFunctorMonoidal rightFunctorMonoidal algLeftMonoidal algRightMonoidal
  PrTensor.CentralAlg.leftAction PrTensor.CentralAlg.rightAction
  PrTensor.CenteredBimod.leftAction PrTensor.CenteredBimod.rightAction
  PrTensor.CentralAlg.Composite.monoidal

variable {k : Type u} [Field k]

/-- **Products of braided tensor categories.**  A presentation of `P` as the product of `A` and `B`
is the same in both versions; the functor `(a, b) ↦ a ⊠ b` is kept. -/
theorem brProduct_bijective {A B P : PrTensor.BrTensCat k} :
    Function.Bijective (brProduct : PrTensor.BrTensCat.Product A B P → _) :=
  ⟨Function.LeftInverse.injective (g := brProductBack) fun _ => rfl,
    Function.RightInverse.surjective (g := brProductBack) fun _ => rfl⟩

section Equivalence

variable {A B : PrTensor.BrTensCat k} {C D : PrTensor.CentralAlg A B}
  (M N : PrTensor.CenteredBimod C D)

/-- **Equivalent centred bimodules.**  A functor of centred bimodules that is an equivalence of
categories exists if and only if the bimodules are equivalent in the bicategory of centred
bimodules. -/
theorem areEquivalent_iff : Canon.CenteredBimodule.AreEquivalent (centered M) (centered N) ↔
    Nonempty (Bicategory.Equivalence M N) := by
  constructor
  · rintro ⟨F, hF⟩
    have : (centeredHomBack F).toHom.toBimoduleFunctor.toFunctor.IsEquivalence := hF
    obtain ⟨e, -⟩ := exists_centeredEquivalence_hom_eq (centeredHomBack F)
    exact ⟨e⟩
  · rintro ⟨e⟩
    exact ⟨centeredHom e.hom, (CategoryTheory.Equivalence.mk
      e.hom.toHom.toBimoduleFunctor.toFunctor e.inv.toHom.toBimoduleFunctor.toFunctor
      { hom := e.unit.hom.1
        inv := e.unit.inv.1
        hom_inv_id := congrArg Subtype.val e.unit.hom_inv_id
        inv_hom_id := congrArg Subtype.val e.unit.inv_hom_id }
      { hom := e.counit.hom.1
        inv := e.counit.inv.1
        hom_inv_id := congrArg Subtype.val e.counit.hom_inv_id
        inv_hom_id := congrArg Subtype.val e.counit.inv_hom_id }).isEquivalence_functor⟩

end Equivalence

section Product

/-- A presentation of a product of centred bimodules is given by its functor on pairs and the two
comparisons of the actions. -/
theorem centeredBimoduleProduct_ext {A A' B B' PA PB : Canon.BraidedTensorCat.{u, u, u + 1} k}
    {πA : Canon.BraidedTensorCatProduct A A' PA} {πB : Canon.BraidedTensorCatProduct B B' PB}
    {C C₁ : Canon.CentralAlgebra A B} {D D₁ : Canon.CentralAlgebra A' B'}
    {E E₁ : Canon.CentralAlgebra PA PB} {π : Canon.CentralAlgebraProduct πA πB C D E}
    {π₁ : Canon.CentralAlgebraProduct πA πB C₁ D₁ E₁} {M : Canon.CenteredBimodule C C₁}
    {N : Canon.CenteredBimodule D D₁} {Z : Canon.CenteredBimodule E E₁}
    {b b' : Canon.CenteredBimoduleProduct π π₁ M N Z} (h : b.box = b'.box)
    (hl : HEq b.leftIso b'.leftIso) (hr : HEq b.rightIso b'.rightIso) : b = b' := by
  cases b
  cases b'
  cases h
  cases hl
  cases hr
  rfl

/-- Equal centred bimodules have the same centred structure. -/
theorem centering_heq {A B : PrTensor.BrTensCat k} {C D : PrTensor.CentralAlg A B}
    {U V : PrTensor.CenteredBimod C D} (h : U = V) : HEq U.centering V.centering := by
  cases h
  rfl

variable {X X' XX Y Y' YY : PrTensor.BrTensCat k} {C D : PrTensor.CentralAlg X Y}
  {C' D' : PrTensor.CentralAlg X' Y'} {CC DD : PrTensor.CentralAlg XX YY}
  {PX : PrTensor.BrTensCat.Product X X' XX} {PY : PrTensor.BrTensCat.Product Y Y' YY}
  {PC : PrTensor.CentralAlg.Product C C' PX PY CC}
  {PD : PrTensor.CentralAlg.Product D D' PX PY DD} {M : PrTensor.CenteredBimod C D}
  {M' : PrTensor.CenteredBimod C' D'} {Q : PrTensor.CenteredBimod CC DD}

/-- **Products of centred bimodules.**  A presentation of `Q` as the product of `M` and `M'` is the
same in both versions; the functor `(m, m') ↦ m ⊠ m'` and the comparisons of the actions are
kept. -/
theorem centeredProduct_bijective : Function.Bijective
    (centeredProduct : PrTensor.CenteredBimod.Product M M' PC PD Q → _) := by
  constructor
  · rintro ⟨⟨F, _, l, r, _, _, _, _, _, _, _⟩, _⟩ ⟨⟨F', _, l', r', _, _, _, _, _, _, _⟩, _⟩ h
    obtain rfl : F = F' := Functor.uncurry_obj_injective (congrArg (fun b => b.box) h)
    injection h with _ hl hr
    obtain rfl : l = l' := funext fun a => funext fun a' => funext fun m => funext fun n =>
      congrArg Iso.symm (congrFun (congrFun (congrFun hl (a, a')) m) n)
    obtain rfl : r = r' := funext fun m => funext fun n => funext fun b => funext fun b' =>
      congrArg Iso.symm (congrFun (congrFun (congrFun hr m) n) (b, b'))
    rfl
  · intro b
    let E' := centeredProductBack PC PD M M' b
    have hQ : (centeredBack (centered Q)).centering = Q.centering :=
      eq_of_heq (centering_heq (centeredBack_centered Q))
    refine ⟨⟨E'.toExternalProduct, fun p p' m m' => ?_⟩, ?_⟩
    · rw [← hQ]
      exact E'.centering_eq p p' m m'
    · exact centeredBimoduleProduct_ext (Functor.uncurry_obj_curry_obj b.box) (heq_of_eq rfl)
        (heq_of_eq rfl)

end Product

section Horizontal

/-- A square of inverse lineators, read through the lineators. -/
theorem lineator_forth {K : Type*} [Category* K] {s a b d x y y' z : K} {μ : a ⟶ b}
    {δ : b ⟶ a} {hl : b ⟶ d} {hl' : d ⟶ b} {e' : d ⟶ s} {xe : a ⟶ x} {l : z ≅ x} {p : z ⟶ y}
    {q : y ⟶ s} {p' : s ⟶ y'} {q' : y' ⟶ z} (w : hl' ≫ δ ≫ xe = e' ≫ p' ≫ q' ≫ l.hom)
    (hμ : μ ≫ δ = 𝟙 a) (hh : hl ≫ hl' = 𝟙 b) (hD : (p' ≫ q') ≫ p ≫ q = 𝟙 s) :
    μ ≫ hl ≫ e' = xe ≫ l.inv ≫ p ≫ q := by
  have e : e' = hl' ≫ δ ≫ xe ≫ l.inv ≫ p ≫ q := by
    rw [reassoc_of% w]
    simp only [Category.assoc] at hD
    rw [Iso.hom_inv_id_assoc, hD, Category.comp_id]
  rw [e, reassoc_of% hh, reassoc_of% hμ]

variable {A₁ A₂ A₃ : PrTensor.BrTensCat k}
  {C₁ D₁ : PrTensor.CentralAlg A₁ A₂} {C₂ D₂ : PrTensor.CentralAlg A₂ A₃}
  {CC DD : PrTensor.CentralAlg A₁ A₃} {M M' : PrTensor.CenteredBimod C₁ D₁}
  {N N' : PrTensor.CenteredBimod C₂ D₂} {cC : PrTensor.CentralAlg.Composite C₁ C₂ CC}
  {cD : PrTensor.CentralAlg.Composite D₁ D₂ DD} {Q Q' : PrTensor.CenteredBimod CC DD}

/-- **Functors induced on composites along an object.**  For presentations `c` and `c'` of such
composites, `H` is induced by `F` and `G` in the one version if and only if it is in the other. -/
theorem isHorizontallyInduced_iff (c : PrTensor.CenteredBimod.HComposite M N cC cD Q)
    (c' : PrTensor.CenteredBimod.HComposite M' N' cC cD Q') (F : M ⟶ M') (G : N ⟶ N')
    (H : Q ⟶ Q') :
    Canon.IsHorizontallyInduced (hcompositeForward c) (hcompositeForward c') (centeredHom F)
        (centeredHom G) (centeredHom H) ↔
      PrTensor.CenteredBimod.IsHInducedFunctor c c' F G H := by
  constructor
  · rintro ⟨φ⟩
    refine ⟨φ.iso, fun {m m' n n'} f g => φ.naturality f g,
      fun m a n => φ.balance m a n, fun c₁ c₂ m n => ?_, fun m n d₁ d₂ => ?_⟩
    · refine lineator_back (φ.leftAction (c₁, c₂) m n)
        (Functor.LeftLinear.δₗ_comp_μₗ H.toHom.toBimoduleFunctor.toFunctor _ _)
        ((H.toHom.toBimoduleFunctor.toFunctor.map_comp _ _).symm.trans
          ((congrArg _ (Iso.hom_inv_id _)).trans
            (H.toHom.toBimoduleFunctor.toFunctor.map_id _))) ?_
      exact map_pair_cancel c'.functor.functor (Functor.LeftLinear.μₗ_comp_δₗ _ _ _)
        (Functor.LeftLinear.μₗ_comp_δₗ _ _ _)
    · refine lineator_back (φ.rightAction m n (d₁, d₂))
        (Functor.RightLinear.δᵣ_comp_μᵣ H.toHom.toBimoduleFunctor.toFunctor _ _)
        ((H.toHom.toBimoduleFunctor.toFunctor.map_comp _ _).symm.trans
          ((congrArg _ (Iso.hom_inv_id _)).trans
            (H.toHom.toBimoduleFunctor.toFunctor.map_id _))) ?_
      exact map_pair_cancel c'.functor.functor (Functor.RightLinear.μᵣ_comp_δᵣ _ _ _)
        (Functor.RightLinear.μᵣ_comp_δᵣ _ _ _)
  · rintro ⟨e, h₁, h₂, h₃, h₄⟩
    exact ⟨{
      iso := e
      naturality := fun f _ _ g => h₁ f g
      balance := fun m a n => h₂ m a n
      leftAction := fun p m n => by
        refine lineator_forth (h₃ p.1 p.2 m n)
          (Functor.LeftLinear.μₗ_comp_δₗ H.toHom.toBimoduleFunctor.toFunctor _ _)
          ((H.toHom.toBimoduleFunctor.toFunctor.map_comp _ _).symm.trans
            ((congrArg _ (Iso.inv_hom_id _)).trans
              (H.toHom.toBimoduleFunctor.toFunctor.map_id _))) ?_
        exact map_pair_cancel c'.functor.functor (Functor.LeftLinear.δₗ_comp_μₗ _ _ _)
          (Functor.LeftLinear.δₗ_comp_μₗ _ _ _)
      rightAction := fun m n q => by
        refine lineator_forth (h₄ m n q.1 q.2)
          (Functor.RightLinear.μᵣ_comp_δᵣ H.toHom.toBimoduleFunctor.toFunctor _ _)
          ((H.toHom.toBimoduleFunctor.toFunctor.map_comp _ _).symm.trans
            ((congrArg _ (Iso.inv_hom_id _)).trans
              (H.toHom.toBimoduleFunctor.toFunctor.map_id _))) ?_
        exact map_pair_cancel c'.functor.functor (Functor.RightLinear.δᵣ_comp_μᵣ _ _ _)
          (Functor.RightLinear.δᵣ_comp_μᵣ _ _ _) }⟩

end Horizontal

end Published3.Links.CenteredProducts
