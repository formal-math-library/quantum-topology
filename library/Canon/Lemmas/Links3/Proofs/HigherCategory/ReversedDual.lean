import Canon.BraidedDualizability.BrTensDuality.Proofs.DualExistence
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Duality.Basic

/-!
# The braiding reverse as a dual

In the Morita 4-category of braided tensor categories the dual of an object `A` is `A` with the
reverse braiding, and the evaluation and the coevaluation are `A` itself as a central algebra.  The
proofs have their own version of dualities, in which the same cells are used.

## Main results

* `exists_brTensDuality_ofRev`: for all products of `A` and its reverse, the duality in the proofs
  has the same cells as an official one.
-/

universe u v v' u'

namespace Published3.Links.ReversedDual

open BraidedDualizability Canon.Bridge.PrTensorCells CategoryTheory MonoidalCategory PrTensor
open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- A monoidal isomorphism of a functor to the centre with a restriction of another one makes the
first the restriction of the central structure of the second. -/
theorem isCentralFlip_of_iso {X : Type u} [Category.{v} X] [MonoidalCategory X] {P : Type u}
    [Category.{v} P] [MonoidalCategory P] {E : Type u'} [Category.{v'} E] [MonoidalCategory E]
    {box : X ⥤ P} {_ : box.Monoidal} {F : X ⥤ Canon.DrinfeldCenter E} {_ : F.Monoidal}
    {G : P ⥤ Canon.DrinfeldCenter E} {_ : G.Monoidal} (θ : box ⋙ G ≅ F)
    (hθ : NatTrans.IsMonoidal θ.hom) : Canon.IsCentralFlip box F G := by
  refine ⟨𝟭 E, inferInstance, inferInstance,
    Functor.isoWhiskerLeft F (Functor.rightUnitor (Canon.DrinfeldCenter.forget E)) ≪≫
      Functor.isoWhiskerRight θ.symm (Canon.DrinfeldCenter.forget E) ≪≫ Functor.associator _ _ _,
    ?_, fun x m => ?_⟩
  · dsimp
    infer_instance
  · have h := (θ.inv.app x).comm m
    change 𝟙 _ ≫ _ ≫ 𝟙 _ ≫ m ◁ (𝟙 _ ≫ (θ.inv.app x).f ≫ 𝟙 _) =
      (𝟙 _ ≫ (θ.inv.app x).f ≫ 𝟙 _) ▷ m ≫ _
    simp only [Category.id_comp, Category.comp_id]
    exact h.symm

variable {k : Type u} [Field k]

/-- The cells of a duality on `A`: the dual, its two products with `A`, the evaluation and the
coevaluation. -/
abbrev Cells (A : Canon.BraidedTensorCat.{u, u, u + 1} k) : Type _ :=
  Σ D P Q : Canon.BraidedTensorCat.{u, u, u + 1} k,
    Canon.BraidedTensorCatProduct A D P × Canon.BraidedTensorCatProduct D A Q ×
      Canon.CentralAlgebra P (Canon.BraidedTensorCat.vect k) ×
        Canon.CentralAlgebra (Canon.BraidedTensorCat.vect k) Q

/-- The cells of a duality in the proofs. -/
def cells {A : Canon.BraidedTensorCat.{u, u, u + 1} k} (D : Canon.BraidedDuality A) : Cells A :=
  ⟨D.dual, D.evSource, D.coevTarget, D.evSourceProduct, D.coevTargetProduct, D.ev, D.coev⟩

/-- The cells of an official duality, translated to those of the proofs. -/
noncomputable def officialCells {S : SubBrTens k} {X Y : S.Obj} (d : BrTensDuality S X Y) :
    Cells (br X.1) :=
  ⟨br Y.1, br d.prod.1, br d.prod'.1, brProduct d.prodPresentation, brProduct d.prodPresentation',
    alg d.ev.1, alg d.coev.1⟩

/-- **The braiding reverse as a dual.**  Let `P` and `Q` be products of a braided tensor category
`A` with its reverse, in the two orders.  The duality of the proofs on the translations of `A`, `P`
and `Q` has the same cells as an official duality of `A` with its reverse. -/
theorem exists_brTensDuality_ofRev {A P Q : BrTensCat k} (π : BrTensCat.Product A A.bop P)
    (ρ : BrTensCat.Product A.bop A Q) :
    ∃ (h : _) (h' : _) (d : BrTensDuality (⊤ : SubBrTens k) ⟨A, trivial⟩ ⟨A.bop, trivial⟩),
      cells (Canon.BraidedDuality.ofRev (brProduct π) (brProduct ρ) (alg (evaluation π)) h
        (alg (coevaluation ρ)) h') = officialCells d := by
  refine ⟨isCentralFlip_of_iso (evaluationIso π) (isMonoidal_evaluationIso π),
    isCentralFlip_of_iso (coevaluationIso ρ) (isMonoidal_coevaluationIso ρ), ?_⟩
  obtain ⟨V, ⟨T⟩⟩ := exists_brProduct A Q
  obtain ⟨T', hT⟩ := exists_brIsAssociatedProduct π ρ T
  obtain ⟨U, U', I, J, hU, hU', hI, hJ, hc⟩ := exists_bopZigzag π ρ T T' hT
  obtain ⟨W, ⟨R⟩⟩ := exists_brProduct A.bop P
  obtain ⟨R', hR⟩ := exists_brIsAssociatedProduct ρ π R
  obtain ⟨O, O', M, N, hO, hO', hM, hN, hd⟩ := exists_bopZigzag' π ρ R R' hR
  exact ⟨{
    prod := ⟨P, trivial⟩
    prodPresentation := π
    prod' := ⟨Q, trivial⟩
    prodPresentation' := ρ
    ev := ⟨evaluation π, trivial⟩
    coev := ⟨coevaluation ρ, trivial⟩
    zigzag := ⟨⟨V, trivial⟩, T, T', U, U', ⟨I, trivial⟩, ⟨J, trivial⟩, ⟨_, trivial⟩, hT, hU, hU',
      hI, hJ, hc, IsEquivalentOne.refl _⟩
    zigzag' := ⟨⟨W, trivial⟩, R, R', O, O', ⟨M, trivial⟩, ⟨N, trivial⟩, ⟨_, trivial⟩, hR, hO, hO',
      hM, hN, hd, IsEquivalentOne.refl _⟩ }, rfl⟩

end Published3.Links.ReversedDual
