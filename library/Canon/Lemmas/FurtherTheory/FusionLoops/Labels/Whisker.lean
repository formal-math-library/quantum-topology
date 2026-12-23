import Canon.Lemmas.FurtherTheory.FusionLoops.Families.Composition
import Canon.Lemmas.FusionFieldTheory.Boundary.RegularTranslations
import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Whiskering by a composition witness

* `isEquivalence_witnessHomPair`: Arrows between two witnesses are pairs of arrows between their
  short sides.
* `exists_evalEquivalence`: the value at the unit is an equivalence from the endofunctors of the
  regular boundary.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace FusionFieldTheory.Colour

open _root_.HigherCat HigherCat NUpleSimplicialSpace

variable {X : NUpleSimplicialSpace.{u} 3} (hX : IsCompleteNFoldSegal X) (f g h : X.Obj)

include hX

/-- In a complete 3-fold Segal space the two short sides of composition witnesses are levelwise
an equivalence to pairs of composable arrows. -/
theorem isWeakEquivalence_compEdges_app (m : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((X.compEdges f g h).app m) := by
  have hS := hX.1.1.isSegalSpace_curry_comp_evaluation m.unop
  have := hS.1 0
  have := hS.1 1
  have := hS.1 2
  let e := (X.map (toZero ((consFunctor 2).obj (⦋0⦌, m.unop))).op).app (op ⦋0⦌)
  have key : IsWeakEquivalence
      (lift (compSpace.first (X.curry ⋙ (evaluation _ _).obj m) (e f) (e g) (e h))
        (compSpace.second (X.curry ⋙ (evaluation _ _).obj m) (e f) (e g) (e h))) :=
    isWeakEquivalence_lift_hoPullback_map_δ (X.curry ⋙ (evaluation _ _).obj m)
      hS.isHomotopyPullback_δ.isWeakEquivalence_lift _ _ _ _
  exact key

/-- The two short sides are levelwise an equivalence from the arrows between two witnesses to
pairs of arrows between their short sides. -/
theorem isWeakEquivalence_homEdges_app (w w' : (X.compSpace f g h).Obj)
    (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence
      ((lift (homSpaceMap (X.compFirst f g h) w w')
        (homSpaceMap (X.compSecond f g h) w w')).app K) := by
  have kX : ∀ M, SSet.KanComplex (X.obj M) := fun M => hX.2.1 M.unop
  have k₁ := fun M => kanComplex_homSpace_obj kX f g M
  have k₂ := fun M => kanComplex_homSpace_obj kX g h M
  have kp : ∀ M, SSet.KanComplex ((X.homSpace f g ⊗ X.homSpace g h).obj M) := fun M =>
    have := k₁ M
    have := k₂ M
    kanComplex_tensor _ _
  have hE : IsWeakEquivalence ((homSpaceMap (X.compEdges f g h) w w').app K) :=
    isWeakEquivalence_homSpaceMapOfEq_app (X.compEdges f g h) rfl rfl
      (kanComplex_compSpace_obj kX f g h) kp (isWeakEquivalence_compEdges_app hX f g h) K
  have := isIso_lift_homSpaceMap_app (fst (X.homSpace f g) (X.homSpace g h)) (snd _ _)
    (isIso_lift_fst_snd_app _ _) (objMap (X.compEdges f g h) w) (objMap (X.compEdges f g h) w') K
  have e : homSpaceMap (X.compEdges f g h) w w' ≫
      lift (homSpaceMap (fst (X.homSpace f g) (X.homSpace g h)) _ _) (homSpaceMap (snd _ _) _ _) =
      lift (homSpaceMap (X.compFirst f g h) w w') (homSpaceMap (X.compSecond f g h) w w') := by
    rw [comp_lift]
    exact congrArg₂ lift (homSpaceMap_comp _ _ _ _).symm (homSpaceMap_comp _ _ _ _).symm
  rw [← e, NatTrans.comp_app]
  have k' : IsWeakEquivalence ((lift (homSpaceMap (fst (X.homSpace f g) (X.homSpace g h))
      (objMap (X.compEdges f g h) w) (objMap (X.compEdges f g h) w'))
      (homSpaceMap (snd _ _) _ _)).app K) := @isWeakEquivalence_of_isIso _ _ _ this
  exact hE.comp k'

/-- The pairs of arrows under an arrow between two composition witnesses. -/
noncomputable abbrev witnessHomPair (w w' : (X.compSpace f g h).Obj) :
    hoCat ((X.compSpace f g h).homSpace w w') ⥤
      hoCat ((X.homSpace f g).homSpace (objMap (X.compFirst f g h) w)
          (objMap (X.compFirst f g h) w')) ×
        hoCat ((X.homSpace g h).homSpace (objMap (X.compSecond f g h) w)
          (objMap (X.compSecond f g h) w')) :=
  (hoCat.map (homSpaceMap (X.compFirst f g h) w w')).prod'
    (hoCat.map (homSpaceMap (X.compSecond f g h) w w'))

/-- Arrows between two witnesses are pairs of arrows between their short sides. -/
theorem isEquivalence_witnessHomPair (w w' : (X.compSpace f g h).Obj) :
    (witnessHomPair (X := X) f g h w w').IsEquivalence := by
  have kX : ∀ M, SSet.KanComplex (X.obj M) := fun M => hX.2.1 M.unop
  have h₀ := (hX.1.compSpace f g h).homSpace w w'
  have h₁ := (hX.1.homSpace f g).homSpace (objMap (X.compFirst f g h) w)
    (objMap (X.compFirst f g h) w')
  have h₂ := (hX.1.homSpace g h).homSpace (objMap (X.compSecond f g h) w)
    (objMap (X.compSecond f g h) w')
  have := Core.isEquivalence_hoCatPair h₁ h₂
  let Φ := lift (homSpaceMap (X.compFirst f g h) w w') (homSpaceMap (X.compSecond f g h) w w')
  have : (hoCat.map Φ).IsEquivalence :=
    HoCatSanity.hoCat.map_isEquivalence_of_isNFoldSegal h₀ (isNFoldSegal_tensor h₁ h₂) Φ
      (isDwyerKanEquivalence_of_forall_isWeakEquivalence _
        (fun K => kanComplex_homSpace_obj (kanComplex_compSpace_obj kX f g h) w w' K)
        (fun K =>
          have := kanComplex_homSpace_obj (fun M => kanComplex_homSpace_obj kX f g M)
            (objMap (X.compFirst f g h) w) (objMap (X.compFirst f g h) w') K
          have := kanComplex_homSpace_obj (fun M => kanComplex_homSpace_obj kX g h M)
            (objMap (X.compSecond f g h) w) (objMap (X.compSecond f g h) w') K
          kanComplex_tensor _ _)
        (isWeakEquivalence_homEdges_app hX f g h w w'))
  have e : hoCat.map Φ ⋙ Core.hoCatPair _ _ = witnessHomPair (X := X) f g h w w' := by
    have e₁ : hoCat.map Φ ⋙ hoCat.map (fst _ _) =
        hoCat.map (homSpaceMap (X.compFirst f g h) w w') := by
      rw [← hoCat.map_comp, lift_fst]
    have e₂ : hoCat.map Φ ⋙ hoCat.map (snd _ _) =
        hoCat.map (homSpaceMap (X.compSecond f g h) w w') := by
      rw [← hoCat.map_comp, lift_snd]
    exact congrArg₂ Functor.prod' e₁ e₂
  rw [← e]
  infer_instance

end FusionFieldTheory.Colour

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.FusionFieldTheory

universe w

open CategoryTheory Limits MonoidalCategory _root_.HigherCat HigherCat
  HigherCat.NUpleSimplicialSpace TensorCat TensorCat.FinBimodCat

open _root_.TensorCat.FinTensorCat (vect)

namespace FusionFieldTheory.Colour

variable {k : Type w} [Field k] [PerfectField k] {E : FinTensorCat.{w, w, w + 1} k}

omit [PerfectField k] in
/-- The value at the unit is an equivalence from the endofunctors of the regular boundary. -/
theorem exists_evalEquivalence (E : FinTensorCat.{w, w, w + 1} k) :
    ∃ F : (vectRegular E ⟶ vectRegular E) ⥤ E.carrier, F.IsEquivalence ∧
      (F.obj (𝟙 _) = 𝟙_ E.carrier) ∧
      ∀ {f g : vectRegular E ⟶ vectRegular E} (η : f ⟶ g), F.map η = 0 → η = 0 := by
  let F : (vectRegular E ⟶ vectRegular E) ⥤ E.carrier :=
    { obj := fun f => f.toFunctor.obj (𝟙_ E.carrier)
      map := fun η => η.1.app (𝟙_ E.carrier) }
  have hu := fun {f g : vectRegular E ⟶ vectRegular E} φ =>
    Boundary.existsUnique_hom_of_obj_unit (f := f) (g := g) φ
  have hf : F.Full := ⟨fun φ => ⟨(hu φ).exists.choose, (hu φ).exists.choose_spec⟩⟩
  have hF : F.Faithful := ⟨fun {f g η θ} h => (hu (F.map θ)).unique h rfl⟩
  have : F.EssSurj := ⟨fun b => by
    obtain ⟨f, ⟨i⟩⟩ := Boundary.exists_obj_unit (E := E) (N := vectRegular E) b
    exact ⟨f, ⟨i⟩⟩⟩
  exact ⟨F, { }, rfl, fun {f g} η h => hF.map_injective (h.trans rfl)⟩

end FusionFieldTheory.Colour

end FurtherTheory.FusionLoops
