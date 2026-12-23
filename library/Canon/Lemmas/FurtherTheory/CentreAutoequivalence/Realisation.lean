/-
Bimodule categories that realise endofunctors of the centre, and their composites.
-/
import Canon.Lemmas.FurtherTheory.CentreAutoequivalence.Composite
import Canon.Lemmas.FurtherTheory.CentreAutoequivalence.Product
import Canon.Lemmas.TensorCat.KongZheng.Composites.Nonzero
import Canon.Lemmas.TensorCat.KongZheng.Composites.Semisimple
import Canon.Lemmas.TensorCat.KongZheng.InvertibleCentre
import Canon.Lemmas.TensorCat.TCSep.RegularActCenterIso

/-!
# Realising endofunctors of the centre by bimodule categories

Let `C` be a fusion category over an algebraically closed field of characteristic zero. A
semisimple bimodule category `M` whose endofunctors are the central left actions realises a
monoidal endofunctor `α` of the centre when `α z ⊙ₗ - ≅ - ⊙ᵣ z`, monoidally in `z`.

* `FurtherTheory.CentreAutoequivalence.Realises`: the relation.
* `FurtherTheory.CentreAutoequivalence.realises_regular`: `C` realises the identity.
* `FurtherTheory.CentreAutoequivalence.Realises.comp`: composites of bimodule categories realise
  composites of functors.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

noncomputable section

universe w v u

namespace FurtherTheory.CentreAutoequivalence

open DrinfeldCenter (forget halfBraiding)

/-- The half-braidings of two central objects after each other. -/
theorem whiskerLeft_halfBraiding_comp {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (a b : DrinfeldCenter C) (m : C) :
    (forget C).obj b ◁ (halfBraiding a m).hom ≫ (halfBraiding b (m ⊗ (forget C).obj a)).hom ≫
        (α_ m ((forget C).obj a) ((forget C).obj b)).hom =
      (α_ ((forget C).obj b) ((forget C).obj a) m).inv ≫
        (halfBraiding b ((forget C).obj a)).hom ▷ m ≫ (halfBraiding (a ⊗ b) m).hom := by
  rw [DrinfeldCenter.halfBraiding_naturality_assoc, DrinfeldCenter.halfBraiding_tensorObj,
    DrinfeldCenter.halfBraiding_tensor]
  simp only [Category.assoc]
  rfl

section Turning

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k}

variable (C) in
/-- On the regular bimodule category the half-braidings compare the two actions of the centre. -/
theorem exists_turning_regular :
    ∃ θ : Turning (FinBimodCat.regular C) (𝟭 (DrinfeldCenter C.carrier)),
      NatTrans.IsMonoidal θ.hom := by
  let θ : Turning (FinBimodCat.regular C) (𝟭 (DrinfeldCenter C.carrier)) :=
    NatIso.ofComponents (fun z => FinBimodCat.regularActCenterIso C z)
      fun {z z'} f => FinBimodCat.regularActCenterIso_hom_naturality C f
  refine ⟨θ, ⟨?_, fun a b => ?_⟩⟩
  · refine BimoduleFunctor.hom_ext (NatTrans.ext (funext fun (m : C.carrier) => ?_))
    have h : ((𝟙 _ ≫ (λ_ m : 𝟙_ C.carrier ⊗ m ≅ m).inv) ≫ (𝟙 (𝟙_ C.carrier)) ▷ m) ≫
        (λ_ m).hom ≫ (ρ_ m).inv = 𝟙 m ≫ (ρ_ m).inv := by
      simp
    exact h
  · refine BimoduleFunctor.hom_ext (NatTrans.ext (funext fun (m : C.carrier) => ?_))
    let x := (forget C.carrier).obj a
    let y := (forget C.carrier).obj b
    have h : ((𝟙 (y ⊗ x ⊗ m) ≫ (α_ y x m).inv ≫ (halfBraiding b x).hom ▷ m) ≫ (𝟙 (x ⊗ y)) ▷ m) =
        (α_ y x m).inv ≫ (halfBraiding b x).hom ▷ m := by
      rw [Category.id_comp, id_whiskerRight, Category.comp_id]
    have h' : (y ◁ (halfBraiding a m).hom ≫ (halfBraiding b (m ⊗ x)).hom) ≫
          𝟙 _ ≫ (α_ m x y).hom =
        y ◁ (halfBraiding a m).hom ≫ (halfBraiding b (m ⊗ x)).hom ≫ (α_ m x y).hom := by
      rw [Category.id_comp, Category.assoc]
    exact (congrArg (· ≫ (halfBraiding (a ⊗ b) m).hom) h).trans ((Category.assoc _ _ _).trans
      ((whiskerLeft_halfBraiding_comp a b m).symm.trans h'.symm))

/-- A monoidal isomorphism of functors between centres changes the comparison. -/
theorem exists_turning_of_iso {M : FinBimodCat k C C}
    {α β : DrinfeldCenter C.carrier ⥤ DrinfeldCenter C.carrier} [α.Monoidal] [β.Monoidal]
    (i : β ≅ α) [NatTrans.IsMonoidal i.hom] (φ : Turning M α) [NatTrans.IsMonoidal φ.hom] :
    ∃ θ : Turning M β, NatTrans.IsMonoidal θ.hom :=
  ⟨Functor.isoWhiskerRight i _ ≪≫ φ,
    inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerRight i.hom _ ≫ φ.hom))⟩

end Turning

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}

/-- The semisimple bimodule category `M` realises `α`: its endofunctors are the central left
actions, and acting by `α z` from the left is acting by `z` from the right. -/
structure Realises (M : FinBimodCat k C C)
    (α : DrinfeldCenter C.carrier ⥤ DrinfeldCenter C.carrier) [α.Monoidal] : Prop where
  /-- `M` is semisimple. -/
  isSemisimple : IsSemisimple M.carrier
  /-- `M` is not zero. -/
  exists_not_isZero : ∃ m : M.carrier, ¬ IsZero m
  /-- The centre is the category of bimodule endofunctors. -/
  isEquivalence : (M.leftCentreFunctor ⋙ forget M.oppositeEndCat).IsEquivalence
  /-- The left action of `α z` is the right action of `z`. -/
  exists_turning : ∃ φ : Turning M α, NatTrans.IsMonoidal φ.hom

variable [IsAlgClosed k] [CharZero k] [IsFusion k C.carrier]
  {M N P : FinBimodCat k C C} {α β : DrinfeldCenter C.carrier ⥤ DrinfeldCenter C.carrier}
  [α.Monoidal] [β.Monoidal]

variable (C) in
/-- The regular bimodule category realises the identity. -/
theorem realises_regular : Realises (FinBimodCat.regular C) (𝟭 _) where
  isSemisimple := inferInstanceAs (IsSemisimple C.carrier)
  exists_not_isZero :=
    (FinBimodCat.isInvertible_regular C).exists_not_isZero_of_isFusion
  isEquivalence := (FinBimodCat.isInvertible_regular C).isEquivalence_leftCentreFunctor
  exists_turning := exists_turning_regular C

/-- A composite realises the composite. -/
theorem Realises.comp (hM : Realises M α) (hN : Realises N β) (c : FinBimodCat.Composite M N P) :
    Realises P (β ⋙ α) := by
  have := hM.isSemisimple
  have := hN.isSemisimple
  have hP : IsSemisimple P.carrier :=
    IsRelativeDeligneProduct.isSemisimple_of_isMultifusion.{w, w, w + 1} M.rightAction_bilinear
      N.leftAction_bilinear c.isRelativeDeligneProduct
  have hne := IsRelativeDeligneProduct.exists_not_isZero.{w, w, w + 1}
    (IsFusion.isIndecomposable k C.carrier)
    M.rightAction_bilinear N.leftAction_bilinear c.isRelativeDeligneProduct
    hM.exists_not_isZero hN.exists_not_isZero
  obtain ⟨φ, hφ⟩ := hM.exists_turning
  obtain ⟨ψ, hψ⟩ := hN.exists_turning
  refine ⟨hP, hne, ?_, exists_monoidal_comp φ ψ c⟩
  have : IsFusion k (DrinfeldCenter C.carrier) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have h₁ := hM.isEquivalence
  have h₂ := hN.isEquivalence
  have : (P.leftCentreFunctor ⋙ DrinfeldCenter.forget P.oppositeEndCat).Full :=
    ⟨fun η => exists_actCenterMap_composite c
      (fun η => (M.leftCentreFunctor ⋙ forget M.oppositeEndCat).map_surjective η)
      (fun η => by
        obtain ⟨f, hf⟩ := (N.leftCentreFunctor ⋙ forget N.oppositeEndCat).map_surjective η
        exact ⟨f, hf, fun g hg =>
          (N.leftCentreFunctor ⋙ forget N.oppositeEndCat).map_injective (hg.trans hf.symm)⟩) η⟩
  exact P.isEquivalence_of_full hne _ rfl

omit [IsAlgClosed k] [CharZero k] [IsFusion k C.carrier] in
/-- Realising depends on the functor up to monoidal isomorphism. -/
theorem Realises.of_iso (hM : Realises M α) (i : β ≅ α) [NatTrans.IsMonoidal i.hom] :
    Realises M β := by
  obtain ⟨φ, hφ⟩ := hM.exists_turning
  exact { hM with exists_turning := exists_turning_of_iso i φ }

end FurtherTheory.CentreAutoequivalence
