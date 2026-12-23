import Canon.BraidedDualizability.CentralAdjunction.Proofs.RegularIso
import Canon.BraidedDualizability.Invertible.Proofs
import Canon.Lemmas.Links3.Proofs.HigherCategory.CenteredProducts
import Canon.PrTensor.InducedFunctor
import Canon.Published3.PrTensor.CenteredAction
import Canon.Published3.PrTensor.InducedTransformation

/-!
# Composites of centred bimodules, identities and invertible objects

The proofs on the Morita theory of braided tensor categories have their own versions of its cells.
`Canon.Bridge.PrTensorCells.br`, `BraidedDualizability.centered`, `BraidedDualizability.centeredHom`
and `BraidedDualizability.bimodComposite` carry the official cells to them, without changing the
categories and the functors. Along these translations the identities, the two compositions of
centred bimodules, the functors and transformations induced on composites, and the invertible
objects agree with the official ones.

## Main results

* `centeredRightAction_eq`: the action of a braided tensor category on a centred bimodule.
* `horizontalComposition_bijective`: presentations of composites along an object.
* `isVerticallyInduced_iff`: functors induced on composites along a central algebra.
* `isInducedTransformation_iff`: transformations induced on such composites.
* `algBack_id_eq_regular`: identities of braided tensor categories.
* `isInvertible_iff`: invertible braided tensor categories.
-/

universe u

namespace Published3.Links.CenteredComposites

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

/-- **Invertible braided tensor categories.**  A braided tensor category is invertible in the one
version of the Morita theory if and only if it is in the other. -/
theorem isInvertible_iff (X : PrTensor.BrTensCat k) :
    (br X).IsInvertible ↔
      IsInvertibleObject (⊤ : PrTensor.SubBrTens k) ⟨X, trivial⟩ :=
  (isInvertibleObject_top_iff X).symm

/-- **Identities.**  The identity of a braided tensor category `A` in the one version is, translated
back, `A` as a central algebra over itself. -/
theorem algBack_id_eq_regular (A : PrTensor.BrTensCat k) :
    algBack (Canon.CentralAlgebra.id (br A)) = PrTensor.CentralAlg.regular A :=
  rfl

/-- **The action on a centred bimodule.**  A braided tensor category acts on the right of a centred
bimodule in the same way in both versions. -/
theorem centeredRightAction_eq {A B : PrTensor.BrTensCat k} {C D : PrTensor.CentralAlg A B}
    (M : PrTensor.CenteredBimod C D) : centeredRightAction M = (centered M).outerRightAction :=
  outerRightAction_eq M

section Horizontal

variable {A₁ A₂ A₃ : PrTensor.BrTensCat k}
  {C₁ D₁ : PrTensor.CentralAlg A₁ A₂} {C₂ D₂ : PrTensor.CentralAlg A₂ A₃}
  {CC DD : PrTensor.CentralAlg A₁ A₃} {M : PrTensor.CenteredBimod C₁ D₁}
  {N : PrTensor.CenteredBimod C₂ D₂} {cC : PrTensor.CentralAlg.Composite C₁ C₂ CC}
  {cD : PrTensor.CentralAlg.Composite D₁ D₂ DD} {Q : PrTensor.CenteredBimod CC DD}

/-- **Composites along an object.**  A presentation of `Q` as the composite of `M` and `N` along
the middle braided tensor category is the same in both versions. -/
theorem horizontalComposition_bijective : Function.Bijective
    (hcompositeForward : PrTensor.CenteredBimod.HComposite M N cC cD Q → _) := by
  constructor
  · rintro ⟨⟨F, _, b, _, _, _⟩, _, l, r, _, _, _, _, _, _, _, _, _, _, _, _⟩
      ⟨⟨F', _, b', _, _, _⟩, _, l', r', _, _, _, _, _, _, _, _, _, _, _, _⟩ h
    injection h with h
    injection h with h hr
    injection h with h hl
    injection h with hF hb
    obtain rfl : F = F' := hF
    obtain rfl : b = b' := eq_of_heq hb
    have hl := eq_of_heq hl
    have hr := eq_of_heq hr
    obtain rfl : l = l' := funext fun x => funext fun y => funext fun m => funext fun n =>
      congrArg Iso.symm (congrFun (congrFun (congrFun hl (x, y)) m) n)
    obtain rfl : r = r' := funext fun m => funext fun n => funext fun x => funext fun y =>
      congrArg Iso.symm (congrFun (congrFun (congrFun hr m) n) (x, y))
    rfl
  · intro h
    let E' := hcompositeBack h
    have hQ : (centeredBack (centered Q)).centering = Q.centering :=
      eq_of_heq (CenteredProducts.centering_heq (centeredBack_centered Q))
    exact ⟨{
      functor := E'.functor
      isRelativeDeligneKellyProduct := E'.isRelativeDeligneKellyProduct
      leftIso := E'.leftIso
      rightIso := E'.rightIso
      leftIso_naturality := E'.leftIso_naturality
      rightIso_naturality := E'.rightIso_naturality
      leftIso_associativity := E'.leftIso_associativity
      leftIso_unitality := E'.leftIso_unitality
      rightIso_associativity := E'.rightIso_associativity
      rightIso_unitality := E'.rightIso_unitality
      middle := E'.middle
      leftIso_balancing := E'.leftIso_balancing
      balancing_leftIso := E'.balancing_leftIso
      rightIso_balancing := E'.rightIso_balancing
      balancing_rightIso := E'.balancing_rightIso
      centering_eq := fun p m n => by
        rw [← hQ]
        exact E'.centering_eq p m n }, rfl⟩

end Horizontal

section Vertical

variable {A B : PrTensor.BrTensCat k} {C D E : PrTensor.CentralAlg A B}
  {M M' : PrTensor.CenteredBimod C D} {N N' : PrTensor.CenteredBimod D E}
  {Q Q' : PrTensor.CenteredBimod C E}
  {c : PrTensor.BimodCatB.Composite M.toBimodCatB N.toBimodCatB Q.toBimodCatB}
  {c' : PrTensor.BimodCatB.Composite M'.toBimodCatB N'.toBimodCatB Q'.toBimodCatB}

/-- A square of lineators and the square of their inverses commute together. -/
theorem lineator_iff {K : Type*} [Category* K] {s a b d x z : K} (μ : a ≅ b) (h : b ≅ d)
    (l : x ≅ z) (p : z ≅ s) {e' : d ⟶ s} {e : a ⟶ x} :
    μ.hom ≫ h.hom ≫ e' = e ≫ l.hom ≫ p.hom ↔ h.inv ≫ μ.inv ≫ e = e' ≫ p.inv ≫ l.inv := by
  rw [Iso.inv_comp_eq, Iso.inv_comp_eq]
  refine ⟨fun w => ?_, fun w => ?_⟩
  · simp [reassoc_of% w]
  · simp [w]

/-- Isomorphisms `H (m ⊠ n) ≅ F m ⊠ G n` form a comparison of `H` with `F` and `G` in the one
version if and only if they exhibit `H` as induced by `F` and `G` in the other. -/
theorem exists_iso_eq_iff {F : M ⟶ M'} {G : N ⟶ N'} {H : Q ⟶ Q'}
    {e : CompositeComparison c c' F.toHom G.toHom H.toHom} :
    (∃ φ : Canon.VerticalComparison (bimodComposite c) (bimodComposite c') (centeredHom F)
      (centeredHom G) (centeredHom H), φ.iso = e) ↔
    TensorCat.IsInducedFunctorIso c.functor c'.functor F.toHom.toBimoduleFunctor
      G.toHom.toBimoduleFunctor H.toHom.toBimoduleFunctor e := by
  have hl (a : C.carrier) (m : M.carrier) (n : N.carrier) := lineator_iff
    (Functor.LeftLinear.μₗIso H.toHom.toBimoduleFunctor.toFunctor a
      ((c.functor.functor.obj m).obj n))
    (H.toHom.toBimoduleFunctor.toFunctor.mapIso
      (Functor.LeftLinear.μₗIso (c.functor.functor.flip.obj n) a m))
    (Functor.LeftLinear.μₗIso (c'.functor.functor.flip.obj
      (G.toHom.toBimoduleFunctor.toFunctor.obj n)) a (F.toHom.toBimoduleFunctor.toFunctor.obj m))
    ((c'.functor.functor.mapIso
      (Functor.LeftLinear.μₗIso F.toHom.toBimoduleFunctor.toFunctor a m)).app
        (G.toHom.toBimoduleFunctor.toFunctor.obj n))
    (e' := (e (a ⊙ₗ m) n).hom) (e := a ⊴ₗ (e m n).hom)
  have hr (m : M.carrier) (n : N.carrier) (x : E.carrier) := lineator_iff
    (Functor.RightLinear.μᵣIso H.toHom.toBimoduleFunctor.toFunctor
      ((c.functor.functor.obj m).obj n) x)
    (H.toHom.toBimoduleFunctor.toFunctor.mapIso
      (Functor.RightLinear.μᵣIso (c.functor.functor.obj m) n x))
    (Functor.RightLinear.μᵣIso (c'.functor.functor.obj
      (F.toHom.toBimoduleFunctor.toFunctor.obj m)) (G.toHom.toBimoduleFunctor.toFunctor.obj n) x)
    ((c'.functor.functor.obj (F.toHom.toBimoduleFunctor.toFunctor.obj m)).mapIso
      (Functor.RightLinear.μᵣIso G.toHom.toBimoduleFunctor.toFunctor n x))
    (e' := (e m (n ⊙ᵣ x)).hom) (e := (e m n).hom ⊵ᵣ x)
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨fun f g => φ.naturality f g, fun m a n => φ.balance m a n,
      fun a m n => (hl a m n).1 (φ.leftAction a m n),
      fun m n x => (hr m n x).1 (φ.rightAction m n x)⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨{
      iso := e
      naturality := fun f _ _ g => h₁ f g
      balance := fun m a n => h₂ m a n
      leftAction := fun a m n => (hl a m n).2 (h₃ a m n)
      rightAction := fun m n x => (hr m n x).2 (h₄ m n x) }, rfl⟩

/-- **Functors induced on composites along a central algebra.**  For presentations `c` and `c'` of
such composites, `H` is induced by `F` and `G` in the one version if and only if it is in the
other. -/
theorem isVerticallyInduced_iff (F : M ⟶ M') (G : N ⟶ N') (H : Q ⟶ Q') :
    Canon.IsVerticallyInduced (bimodComposite c) (bimodComposite c') (centeredHom F) (centeredHom G)
        (centeredHom H) ↔
      PrTensor.BimodCatB.IsInducedFunctor c c' F.toHom G.toHom H.toHom :=
  ⟨fun ⟨φ⟩ => ⟨φ.iso, exists_iso_eq_iff.1 ⟨φ, rfl⟩⟩, fun ⟨_, he⟩ =>
    let ⟨φ, _⟩ := exists_iso_eq_iff.2 he
    ⟨φ⟩⟩

/-- **Transformations induced on such composites.**  Isomorphisms `e` and `e'` exhibit `γ` as the
transformation induced by `α` and `β` if and only if they form comparisons that intertwine the
three. -/
theorem isInducedTransformation_iff {F F' : M ⟶ M'} {G G' : N ⟶ N'} {H H' : Q ⟶ Q'}
    (e : CompositeComparison c c' F.toHom G.toHom H.toHom)
    (e' : CompositeComparison c c' F'.toHom G'.toHom H'.toHom) (α : F.toHom ⟶ F'.toHom)
    (β : G.toHom ⟶ G'.toHom) (γ : H.toHom ⟶ H'.toHom) :
    IsInducedTransformation c c' e e' α β γ ↔
      ∃ (φ : Canon.VerticalComparison (bimodComposite c) (bimodComposite c') (centeredHom F)
          (centeredHom G) (centeredHom H))
        (φ' : Canon.VerticalComparison (bimodComposite c) (bimodComposite c') (centeredHom F')
          (centeredHom G') (centeredHom H')),
        φ.iso = e ∧ φ'.iso = e' ∧
          φ.Intertwines φ' (transEquiv α) (transEquiv β) (transEquiv γ) := by
  constructor
  · rintro ⟨h, h', hγ⟩
    obtain ⟨φ, rfl⟩ := exists_iso_eq_iff.2 h
    obtain ⟨φ', rfl⟩ := exists_iso_eq_iff.2 h'
    exact ⟨φ, φ', rfl, rfl, hγ⟩
  · rintro ⟨φ, φ', rfl, rfl, hγ⟩
    exact ⟨exists_iso_eq_iff.1 ⟨φ, rfl⟩, exists_iso_eq_iff.1 ⟨φ', rfl⟩, hγ⟩

end Vertical

end Published3.Links.CenteredComposites
