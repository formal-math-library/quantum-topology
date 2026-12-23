import Canon.BraidedDualizability.Base.Proofs.Bimodule
import Canon.BraidedDualizability.Base.Proofs.Centered
import Canon.Published3.Category.CenteredBalanced

/-!
# Balanced functors that carry centred structures

The proof's `BimoduleBalancedFunctor.CarriesCentering` is the condition that a balanced functor of
bimodule categories carries the centred structures of two factors to that of its target, for one
acting category. A centred bimodule has one centred structure for each of the two braided tensor
categories, and the official notion uses both at once, for pairs of acting objects. For official
centred bimodules it says that both centred structures are carried.

## Main results

* `isCenteredBalanced_iff`: the official condition for the pairs with a unit object suffices.
* `isCenteredBalanced_iff_carriesCentering`: the comparison.
-/

universe u

open CategoryTheory MonoidalCategory PrTensor PrTensorLemmas BraidedDualizability
open Canon.Bridge.PrTensorCells
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalLeftAction

namespace Published3.Links.CenteredBalanced

attribute [local instance] sectLMonoidal sectRMonoidal brBraided bimoduleCategory
  carrier_monoidalPreadditive carrier_monoidalLinear leftFunctorMonoidal rightFunctorMonoidal
  algLeftMonoidal algRightMonoidal

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D E : CentralAlg A B}
  (M : CenteredBimod C D) (N : CenteredBimod D E) (Q : CenteredBimod C E)

section Pairs

variable (F : TensorCat.BalancedFunctor k D.carrier M.carrier N.carrier Q.carrier)
  (S : F.BimoduleStructure C.carrier E.carrier)

/-- The condition on a centered balanced functor at one acting pair. -/
def IsCenteredAt (p : A.carrier × B.bop.carrier) : Prop :=
  letI := S.1.1
  letI := S.1.2
  ∀ (m : M.carrier) (n : N.carrier), (Q.centering p ((F.functor.obj m).obj n)).hom =
    pureCentering F (M.centering p m).hom (N.centering p n).hom

variable {M N Q F S}

/-- The condition passes to tensor products of acting pairs. -/
theorem IsCenteredAt.tensor {p q : A.carrier × B.bop.carrier} (hp : IsCenteredAt M N Q F S p)
    (hq : IsCenteredAt M N Q F S q) : IsCenteredAt M N Q F S (p ⊗ q) := by
  intro m n
  let := S.1.1
  let := S.1.2
  rw [Q.centering_tensor, hp m n, hq m n]
  exact (pureCentering_tensor S.2 m n (δ C.functor p q).f (μ D.functor p q).f (δ D.functor p q).f
    (congrArg Center.Hom.f (Functor.Monoidal.μ_δ D.functor p q)) (μ E.functor p q).f _ _ _
    (M.centering_tensor p q m) _ _ _ (N.centering_tensor p q n)).symm

/-- The condition passes to isomorphic acting pairs. -/
theorem IsCenteredAt.of_iso {p q : A.carrier × B.bop.carrier} (hp : IsCenteredAt M N Q F S p)
    (e : p ≅ q) : IsCenteredAt M N Q F S q := by
  intro m n
  let := S.1.1
  let := S.1.2
  have : IsIso (C.functor.map e.hom).f :=
    inferInstanceAs (IsIso ((Center.forget C.carrier).map (C.functor.map e.hom)))
  rw [← cancel_epi ((C.functor.map e.hom).f ⊵ₗ (F.functor.obj m).obj n),
    Q.actionHomLeft_comp_centering e.hom, hp m n]
  exact (pureCentering_naturality_obj _ (D.functor.map e.hom).f _ _ _
    (M.actionHomLeft_comp_centering e.hom m) _ _ (N.actionHomLeft_comp_centering e.hom n)).symm

/-- A balanced functor is centered as soon as it is so for the acting pairs with a unit object. -/
theorem isCenteredBalanced_iff : IsCenteredBalanced M N Q F S ↔
    (∀ a, IsCenteredAt M N Q F S (a, 𝟙_ _)) ∧ ∀ b, IsCenteredAt M N Q F S (𝟙_ _, b) :=
  ⟨fun h => ⟨fun _ => h _, fun _ => h _⟩, fun h p =>
    ((h.1 p.1).tensor (h.2 p.2)).of_iso (Iso.prod (ρ_ p.1) (λ_ p.2))⟩

end Pairs

/-- An isomorphism at the end of a composite of four morphisms moves to the other side. -/
theorem eq_comp_inv_iff {K : Type*} [Category* K] {X X₁ X₂ X₃ X₄ Y : K} (f : X ⟶ Y) (g₁ : X ⟶ X₁)
    (g₂ : X₁ ⟶ X₂) (g₃ : X₂ ⟶ X₃) (g₄ : X₃ ⟶ X₄) (e : Y ≅ X₄) :
    f = g₁ ≫ g₂ ≫ g₃ ≫ g₄ ≫ e.inv ↔ f ≫ e.hom = g₁ ≫ g₂ ≫ g₃ ≫ g₄ := by
  rw [← Iso.eq_comp_inv]
  simp only [Category.assoc]

variable (T : Canon.BimoduleBalancedFunctor k (tens C.toTensCat).carrier (tens D.toTensCat).carrier
  (tens E.toTensCat).carrier (bimod M.toBimodCatB).carrier (bimod N.toBimodCatB).carrier
  (bimod Q.toBimodCatB).carrier)

/-- **Centered balanced functors.** A balanced functor of the proofs between official centred
bimodules is centered if and only if it carries their centred structures for both braided tensor
categories. -/
theorem isCenteredBalanced_iff_carriesCentering :
    IsCenteredBalanced M N Q (TensorCat.BalancedFunctor.ofOther T.toBalancedFunctor)
        ⟨(balancedLeftLinear T, balancedRightLinear T), isBimoduleBalanced_ofOther T⟩ ↔
      T.CarriesCentering (centered M).centeredLeft (centered N).centeredLeft
          (centered Q).centeredLeft ∧
        T.CarriesCentering (centered M).centeredRight (centered N).centeredRight
          (centered Q).centeredRight :=
  isCenteredBalanced_iff.trans (and_congr
    (forall_congr' fun a => forall_congr' fun m => forall_congr' fun n =>
      eq_comp_inv_iff _ _ _ _ _ (T.rightIso m n (E.functor.obj (a, 𝟙_ B.bop.carrier)).1))
    (forall_congr' fun b => forall_congr' fun m => forall_congr' fun n =>
      eq_comp_inv_iff _ _ _ _ _ (T.rightIso m n (E.functor.obj (𝟙_ A.carrier, b)).1)))

end Published3.Links.CenteredBalanced
