/-
Serre twists are Serre automorphisms of the target with the 2-morphisms reversed.
-/
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.AdjointReversed
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.Adjunctions
import Canon.CobordismProgram.SerreAutomorphism
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.HigherCat.HoMonoidalBraided
import Canon.Lemmas.Links2.Proofs.SerreTwist.Twist

/-!
# Serre twists and Serre automorphisms

A Serre twist belongs to a left adjoint of the evaluation, the Serre automorphism to a right one.
Reading the 2-morphisms of the target backwards exchanges the two sides and leaves the 1-morphisms
alone, so the Serre twists are the Serre automorphisms of the target read backwards.

## Main results

* `Published2.Links.SerreTwist.isSerreTwist_iff_isSerreAutomorphism`
* `Published2.Links.SerreTwist.exists_reads_revHo`: every endomorphism is covered.
-/

universe v v' u u'

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation)
open Functor.LaxMonoidal Functor.OplaxMonoidal
open CobordismGeneral.Values (revTarget isSymmetricMonoidalComplete_revTarget)
open CobordismProgram CobordismProgram.Noncompact CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace Published2.Links.SerreTwist

/-- A property of the coevaluation with an endomorphism and of the turned evaluation, tested after
a braided equivalence. -/
theorem exists_exactPairing_map_iff {D : Type u} [Category.{v} D] [MonoidalCategory D]
    [BraidedCategory D] {D' : Type u'} [Category.{v'} D'] [MonoidalCategory D'] [BraidedCategory D']
    (Φ : D' ⥤ D) [Φ.Braided] [Φ.IsEquivalence]
    (R : ∀ {a b : D}, (a ⟶ b) → (b ⟶ a) → Prop)
    (hR : ∀ {a b a' b' : D} (i : a' ≅ a) (j : b ≅ b') (f : a ⟶ b) (g : b ⟶ a), R f g →
      R (i.hom ≫ f ≫ j.hom) (j.inv ≫ g ≫ i.inv)) {x : D'} (s : x ⟶ x) :
    (∃ (y : D) (p : ExactPairing (Φ.obj x) y), R (p.coevaluation' ≫ Φ.map s ▷ y)
        ((β_ (Φ.obj x) y).hom ≫ p.evaluation')) ↔
      ∃ (y : D') (p : ExactPairing x y),
        R (Φ.map (p.coevaluation' ≫ s ▷ y)) (Φ.map ((β_ x y).hom ≫ p.evaluation')) := by
  constructor
  · rintro ⟨y, p, hp⟩
    let i : Φ.obj (Φ.objPreimage y) ≅ y := Φ.objObjPreimageIso y
    let q : ExactPairing (Φ.obj x) (Φ.obj (Φ.objPreimage y)) := exactPairingCongrRight i
    have := hR (Functor.Monoidal.εIso Φ).symm
      (whiskerLeftIso (Φ.obj x) i.symm ≪≫ Functor.Monoidal.μIso Φ x _) _ _ hp
    refine ⟨Φ.objPreimage y, .ofFullyFaithful Φ _ _, ?_⟩
    convert this using 1
    · show Φ.map (Φ.preimage (η Φ ≫ (p.coevaluation' ≫ Φ.obj x ◁ i.inv) ≫ μ Φ _ _) ≫ _) = _
      simp [← whisker_exchange_assoc]
    · show Φ.map (_ ≫ Φ.preimage (δ Φ _ _ ≫ (i.hom ▷ Φ.obj x ≫ p.evaluation') ≫ ε Φ)) = _
      simp [Functor.map_braiding]
  · rintro ⟨y, p, hp⟩
    refine ⟨Φ.obj y, Functor.Monoidal.mapExactPairing Φ x y, ?_⟩
    have := hR (Functor.Monoidal.εIso Φ) (Functor.Monoidal.μIso Φ x y).symm _ _ hp
    convert this using 1
    · show (ε Φ ≫ Φ.map p.coevaluation' ≫ δ Φ x y) ≫ _ = _
      simp
    · show _ ≫ μ Φ y x ≫ Φ.map p.evaluation' ≫ η Φ = _
      simp [Functor.map_braiding]

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- The functor of homotopy categories from the target read backwards. -/
abbrev revHo (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :
    hoCat (((revTarget (1 : Fin 2)).obj C ⋙ truncation 1 1).obj (1 : ℕ)) ⥤
      hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)) :=
  hoCat.map ((truncRevIso C).hom.app (1 : ℕ))

/-- Reading the 2-morphisms backwards leaves the homotopy category alone. -/
theorem isEquivalence_revHo (hC : IsSymmetricMonoidalComplete C) : (revHo C).IsEquivalence :=
  HoCatSanity.hoCat.map_isEquivalence_of_isDwyerKanEquivalence
    (hasCompleteCells (isSymmetricMonoidalComplete_revTarget 1 hC) (1 : ℕ)).segalTrunc
    (hasCompleteCells hC (1 : ℕ)).segalTrunc _
    (isDwyerKanEquivalence_of_forall_isWeakEquivalence ((truncRevIso C).hom.app (1 : ℕ))
      (fun _ ↦ (hC.2 (1 : ℕ)).2.1 _) (fun _ ↦ (hC.2 (1 : ℕ)).2.1 _)
      fun _ ↦ isWeakEquivalence_of_isIso _)

variable (hC : IsSymmetricMonoidalComplete C)

/-- **Serre twists are the Serre automorphisms of the target with the 2-morphisms reversed.** -/
theorem isSerreTwist_iff_isSerreAutomorphism
    (x : (((revTarget (1 : Fin 2)).obj C).obj (1 : ℕ)).Obj)
    (s : (hoCat.mk (toTruncObj _ x) :
        hoCat (((revTarget (1 : Fin 2)).obj C ⋙ truncation 1 1).obj (1 : ℕ))) ⟶
      hoCat.mk (toTruncObj _ x)) {a : LabelBicat hC oneLabel} {S : a ⟶ a}
    (hS : Reads₁ S ((revHo C).map s)) :
    IsSerreTwist a S ↔ IsSerreAutomorphism (isSymmetricMonoidalComplete_revTarget 1 hC) x s := by
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).1
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).2
  have hR := isSymmetricMonoidalComplete_revTarget 1 hC
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hR.1)).1
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hR.1)).2
  obtain ⟨h⟩ := hoSymmMonoidal_nonempty_comparisons (isSymmetricMonoidal_truncationOne hC.1)
  have h' := hoSymmMonoidal_nonempty_comparisons (isSymmetricMonoidal_truncationOne hR.1)
  obtain ⟨b⟩ := InducedComparisons.nonempty_braided_map h' (isSymmetricMonoidal_truncationOne hR.1)
    ⟨h⟩ (truncRevIso C).hom
  have := isEquivalence_revHo hC
  rw [isSerreTwist_iff h hS]
  refine (exists_exactPairing_map_iff (revHo C)
    (fun f g ↦ AdjHom (hasCompleteCells hC (1 : ℕ)) f g)
    (fun i j f g hfg ↦ AdjHom.of_iso (hC := hC) hfg i j rfl rfl) s).trans ?_
  refine exists_congr fun y ↦ exists_congr fun p ↦ ?_
  exact (adjHom_revTarget_iff hC (1 : ℕ) _ _).trans (isRightAdjointHom_iff _ _ _).symm

/-- Every object of the truncation is one of the target. -/
theorem toTruncObj_ofTruncObj (X : NUpleSimplicialSpace.{0} 2) (z : ((truncation 1 1).obj X).Obj) :
    toTruncObj X (ofTruncObj X z) = z := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp _ _).symm (op ⦋0⦌)) z).trans ?_
  refine Eq.trans (congrArg (fun t : (appendZeroFunctor 1 1).obj (zeroIndex 1) ⟶
    (appendZeroFunctor 1 1).obj (zeroIndex 1) ↦ (X.map t.op).app (op ⦋0⦌) z)
      (hom_truncIndex_ext _ (𝟙 _))) ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_id _) (op ⦋0⦌)) z

/-- Every endomorphism is that of a morphism of the target read backwards. -/
theorem exists_reads_revHo {a : LabelBicat hC oneLabel} (S : a ⟶ a) :
    ∃ (x : (((revTarget (1 : Fin 2)).obj C).obj (1 : ℕ)).Obj)
      (s : (hoCat.mk (toTruncObj _ x) :
          hoCat (((revTarget (1 : Fin 2)).obj C ⋙ truncation 1 1).obj (1 : ℕ))) ⟶
        hoCat.mk (toTruncObj _ x)), Reads₁ S ((revHo C).map s) := by
  have := isEquivalence_revHo hC
  let A : ((truncation 1 1).obj (C.obj (1 : ℕ))).Obj := readPoint a.mark
  have ha : a.mark = cellPoint A := (cellPoint_readPoint a.mark).symm
  let x := ofTruncObj (((revTarget (1 : Fin 2)).obj C).obj (1 : ℕ)) A
  have e : ((revHo C).obj (hoCat.mk (toTruncObj _ x))).as = A := toTruncObj_ofTruncObj _ _
  obtain ⟨f, hf⟩ := exists_morphism₁ S (A := (revHo C).obj (hoCat.mk (toTruncObj _ x)))
    (B := (revHo C).obj (hoCat.mk (toTruncObj _ x))) (ha.trans (congrArg _ e.symm))
    (ha.trans (congrArg _ e.symm))
  obtain ⟨s, rfl⟩ := (revHo C).map_surjective f
  exact ⟨x, s, hf⟩

end Published2.Links.SerreTwist
