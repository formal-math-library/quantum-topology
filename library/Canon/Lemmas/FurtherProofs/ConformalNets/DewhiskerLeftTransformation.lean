/-
The left dewhisker as an invertible 2-morphism.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.SwitchCells
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.VerticalTransformations
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.WhiskerAssociatorLeft
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalCells.DewhiskerLeft

/-!
# The left dewhisker as a 2-morphism

A defect whiskered with a vertical composite of two sectors gives the vertical composite of the two
whiskers. For multiplicative presentations of fused vacuum sectors this isomorphism respects tensor
products, hence it is an invertible 2-morphism of symmetric monoidal categories.

## Main results

* `FieldTheoryResults.ConformalNets.Choices.dewhiskerLeftIso_tensor`: the dewhisker at tensor products.
* `FieldTheoryResults.ConformalNets.Choices.dewhiskerLeftIso_comparison`: the dewhisker respects
  comparisons with tensor products.
* `FieldTheoryResults.ConformalNets.Choices.dewhiskerLeftIso_isTwoIso`: the invertible 2-morphism.
-/

open CategoryTheory MonoidalCategory ConformalNet VonNeumannAlgebra
open FieldTheoryResults.ConcreteTwoCategory (smc lift fst snd)

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open SectorObj (upperFunctor lowerFunctor)
open Operations (tensor_vertComposable tensor_leftWhiskerable)

namespace Choices

variable (C : Choices) (M : C.op.MiddleSplitting)

set_option maxHeartbeats 800000 in
-- the objects of tensor products of composites make the unifications slow
/-- **The left dewhisker at tensor products** is the tensor product of the dewhiskers, through
the comparisons of whiskers and of vertical composites. -/
theorem dewhiskerLeftIso_tensor (hm : C.op.IsMultiplicativeFamily M C.presentationFamily)
    {h k h' k' : SectorObj} {Y Y' : DefectObj}
    (e : lowerFunctor.obj h = upperFunctor.obj k)
    (e' : lowerFunctor.obj h' = upperFunctor.obj k')
    (eY : Y.tgt = h.src) (eY' : Y'.tgt = h'.src) (eY₂ : Y.tgt = k.src) (eY₂' : Y'.tgt = k'.src)
    (eV : Y.tgt = (C.op.vertObj e).src) (eV' : Y'.tgt = (C.op.vertObj e').src)
    (eW : lowerFunctor.obj (C.op.whiskerLeftObj Y h eY) =
      upperFunctor.obj (C.op.whiskerLeftObj Y k eY₂))
    (eW' : lowerFunctor.obj (C.op.whiskerLeftObj Y' h' eY') =
      upperFunctor.obj (C.op.whiskerLeftObj Y' k' eY₂'))
    (eVT : (DefectObj.tensor Y Y').tgt = (C.op.vertObj (tensor_vertComposable e e')).src)
    (eWT : lowerFunctor.obj (C.op.whiskerLeftObj (DefectObj.tensor Y Y') (SectorObj.tensor h h')
        (tensor_leftWhiskerable eY eY')) =
      upperFunctor.obj (C.op.whiskerLeftObj (DefectObj.tensor Y Y') (SectorObj.tensor k k')
        (tensor_leftWhiskerable eY₂ eY₂')))
    (w₁ : DefectHom.tgt (𝟙 (DefectObj.tensor Y Y')) ≫ eqToHom (tensor_leftWhiskerable eV eV') =
      eqToHom eVT ≫ SectorHom.src (C.op.splitVert e e'))
    (w₂ : lowerFunctor.map (C.op.splitWhiskerLeft M eY eY') ≫
        eqToHom (tensor_vertComposable eW eW') =
      eqToHom eWT ≫ upperFunctor.map (C.op.splitWhiskerLeft M eY₂ eY₂')) :
    C.op.whiskerLeftMap eVT (tensor_leftWhiskerable eV eV') (𝟙 _) (C.op.splitVert e e') w₁ ≫
        C.op.splitWhiskerLeft M eV eV' ≫
          SectorObj.tensorMap (C.dewhiskerLeftIso Y h k e eY eY₂ eV eW).hom
            (C.dewhiskerLeftIso Y' h' k' e' eY' eY₂' eV' eW').hom =
      (C.dewhiskerLeftIso (DefectObj.tensor Y Y') (SectorObj.tensor h h') (SectorObj.tensor k k')
          (tensor_vertComposable e e') (tensor_leftWhiskerable eY eY')
          (tensor_leftWhiskerable eY₂ eY₂') eVT eWT).hom ≫
        C.op.vertMap eWT (tensor_vertComposable eW eW') (C.op.splitWhiskerLeft M eY eY')
          (C.op.splitWhiskerLeft M eY₂ eY₂') w₂ ≫ C.op.splitVert eW eW' := by
  obtain ⟨B, N, E, E₂, K⟩ := h
  obtain ⟨B₀, N₀, E₀, E₃, L⟩ := k
  obtain ⟨A, B₁, D⟩ := Y
  obtain ⟨B', N', E', E₂', K'⟩ := h'
  obtain ⟨B₀', N₀', E₀', E₃', L'⟩ := k'
  obtain ⟨A', B₁', D'⟩ := Y'
  cases e
  cases e'
  cases eY
  cases eY'
  let U : SectorObj := ⟨_, _, _, _, C.op.vertical (tensorSector K K') (tensorSector L L')⟩
  let V : SectorObj := SectorObj.tensor ⟨_, N, E, E₃, C.op.vertical K L⟩
    ⟨_, N', E', E₃', C.op.vertical K' L'⟩
  let XX : DefectObj := DefectObj.tensor ⟨A, _, D⟩ ⟨A', _, D'⟩
  let Θ : U ⟶ V := C.op.splitVert (H := ⟨_, N, E, E₂, K⟩) (K := ⟨_, N, E₂, E₃, L⟩)
    (H' := ⟨_, N', E', E₂', K'⟩) (K' := ⟨_, N', E₂', E₃', L'⟩) rfl rfl
  obtain ⟨uΘ, lΘ, hΘ⟩ := C.op.splitVert_spec K L K' L'
  obtain ⟨u₂, l₂, v₂⟩ := C.op.vertMap_spec
    (H := C.op.whiskerLeft (tensorDefect D D') (tensorSector K K'))
    (K := C.op.whiskerLeft (tensorDefect D D') (tensorSector L L'))
    (H' := tensorSector (C.op.whiskerLeft D K) (C.op.whiskerLeft D' K'))
    (K' := tensorSector (C.op.whiskerLeft D L) (C.op.whiskerLeft D' L'))
    (Operations.splitLeft M D D' K K') (Operations.splitLeft M D D' L L') w₂
  obtain ⟨su, sl, sv⟩ := C.op.splitVert_spec (C.op.whiskerLeft D K) (C.op.whiskerLeft D L)
    (C.op.whiskerLeft D' K') (C.op.whiskerLeft D' L')
  let k₂ := C.op.vertMap
    (H := ⟨_, _, _, _, C.op.whiskerLeft (tensorDefect D D') (tensorSector K K')⟩)
    (K := ⟨_, _, _, _, C.op.whiskerLeft (tensorDefect D D') (tensorSector L L')⟩)
    (H' := ⟨_, _, _, _, tensorSector (C.op.whiskerLeft D K) (C.op.whiskerLeft D' K')⟩)
    (K' := ⟨_, _, _, _, tensorSector (C.op.whiskerLeft D L) (C.op.whiskerLeft D' L')⟩)
    rfl rfl (Operations.splitLeft M D D' K K') (Operations.splitLeft M D D' L L') w₂
  let Θ₂ := C.op.splitVert (H := ⟨A, N, _, _, C.op.whiskerLeft D K⟩)
    (K := ⟨A, N, _, _, C.op.whiskerLeft D L⟩) (H' := ⟨A', N', _, _, C.op.whiskerLeft D' K'⟩)
    (K' := ⟨A', N', _, _, C.op.whiskerLeft D' L'⟩) rfl rfl
  refine Operations.dewhiskerLeft_tensor K L K' L' (hm D D' E₂ E₂') Θ uΘ hΘ
    (C.op.whiskerLeftMap (Y := XX) (Y' := XX) (H := U) (H' := V) rfl rfl (𝟙 XX) Θ w₁) ?_ ?_ ?_
    k₂ u₂ l₂ v₂ Θ₂ su sl sv
  · exact (C.op.upper_whiskerLeftMap (Y := XX) (Y' := XX) (H := U) (H' := V) rfl rfl (𝟙 XX) Θ
      w₁).trans ((C.op.compMap_congr (X := XX) (X' := XX) (Y := upperFunctor.obj U)
        (Y' := upperFunctor.obj V) (e := rfl) (e' := rfl) rfl uΘ w₁ rfl).trans
      (C.op.compMap_id (X := XX) (Y := upperFunctor.obj U) rfl rfl))
  · exact (C.op.lower_whiskerLeftMap (Y := XX) (Y' := XX) (H := U) (H' := V) rfl rfl (𝟙 XX) Θ
      w₁).trans ((C.op.compMap_congr (X := XX) (X' := XX) (Y := lowerFunctor.obj U)
        (Y' := lowerFunctor.obj V) (e := rfl) (e' := rfl) rfl lΘ w₁ rfl).trans
      (C.op.compMap_id (X := XX) (Y := lowerFunctor.obj U) rfl rfl))
  · have hv : C.op.vacuumFunctor.map (𝟙 XX) = 𝟙 (C.op.vacuumFunctor.obj XX) :=
      C.op.vacuumFunctor.map_id XX
    have hf : castSectorHom (H := U) (H' := V) rfl rfl (DefectHom.tgt (𝟙 XX)) Θ w₁ = Θ :=
      castSectorHom_eq_self (H := U) (H' := V) _ Θ w₁
    have hk := C.op.isLeftWhiskerValue_whiskerLeftMap (Y := XX) (Y' := XX) (H := U) (H' := V)
      rfl rfl (𝟙 XX) Θ w₁
    exact (congrArg₂ (fun u v => IsHorizontalValue (C.op.leftFusion XX.defect U.sector)
        (C.op.leftFusion XX.defect V.sector) u v
        (C.op.whiskerLeftMap (Y := XX) (Y' := XX) (H := U) (H' := V) rfl rfl (𝟙 XX) Θ w₁).toCLM)
      hv hf).mp hk

/-- **The left dewhisker respects comparisons**: on tensor products it is the tensor product of
the dewhiskers, for comparisons given on whiskers and composites. -/
theorem dewhiskerLeftIso_comparison (hm : C.op.IsMultiplicativeFamily M C.presentationFamily)
    {h k h' k' P Q : SectorObj} {Y Y' R : DefectObj}
    (e : lowerFunctor.obj h = upperFunctor.obj k)
    (e' : lowerFunctor.obj h' = upperFunctor.obj k')
    (eY : Y.tgt = h.src) (eY' : Y'.tgt = h'.src) (eY₂ : Y.tgt = k.src) (eY₂' : Y'.tgt = k'.src)
    (eV : Y.tgt = (C.op.vertObj e).src) (eV' : Y'.tgt = (C.op.vertObj e').src)
    (eW : lowerFunctor.obj (C.op.whiskerLeftObj Y h eY) =
      upperFunctor.obj (C.op.whiskerLeftObj Y k eY₂))
    (eW' : lowerFunctor.obj (C.op.whiskerLeftObj Y' h' eY') =
      upperFunctor.obj (C.op.whiskerLeftObj Y' k' eY₂'))
    (p : lowerFunctor.obj P = upperFunctor.obj Q) (pY : R.tgt = P.src) (pY₂ : R.tgt = Q.src)
    (pV : R.tgt = (C.op.vertObj p).src)
    (pW : lowerFunctor.obj (C.op.whiskerLeftObj R P pY) =
      upperFunctor.obj (C.op.whiskerLeftObj R Q pY₂))
    (m : DefectObj.tensor Y Y' ⟶ R) (f : SectorObj.tensor h h' ⟶ P)
    (g : SectorObj.tensor k k' ⟶ Q)
    (w : lowerFunctor.map f ≫ eqToHom p =
      eqToHom (tensor_vertComposable e e') ≫ upperFunctor.map g)
    (wY : m.tgt ≫ eqToHom pY = eqToHom (tensor_leftWhiskerable eY eY') ≫ f.src)
    (wY₂ : m.tgt ≫ eqToHom pY₂ = eqToHom (tensor_leftWhiskerable eY₂ eY₂') ≫ g.src)
    (a : SectorObj.tensor (C.op.vertObj e) (C.op.vertObj e') ⟶ C.op.vertObj p)
    (ha : C.op.splitVert e e' ≫ a = C.op.vertMap (tensor_vertComposable e e') p f g w)
    (wa : m.tgt ≫ eqToHom pV = eqToHom (tensor_leftWhiskerable eV eV') ≫ a.src)
    (c₁ : SectorObj.tensor (C.op.whiskerLeftObj Y h eY) (C.op.whiskerLeftObj Y' h' eY') ⟶
      C.op.whiskerLeftObj R P pY)
    (hc₁ : C.op.splitWhiskerLeft M eY eY' ≫ c₁ =
      C.op.whiskerLeftMap (tensor_leftWhiskerable eY eY') pY m f wY)
    (c₂ : SectorObj.tensor (C.op.whiskerLeftObj Y k eY₂) (C.op.whiskerLeftObj Y' k' eY₂') ⟶
      C.op.whiskerLeftObj R Q pY₂)
    (hc₂ : C.op.splitWhiskerLeft M eY₂ eY₂' ≫ c₂ =
      C.op.whiskerLeftMap (tensor_leftWhiskerable eY₂ eY₂') pY₂ m g wY₂)
    (wc : lowerFunctor.map c₁ ≫ eqToHom pW =
      eqToHom (tensor_vertComposable eW eW') ≫ upperFunctor.map c₂)
    (d : SectorObj.tensor (C.op.vertObj eW) (C.op.vertObj eW') ⟶ C.op.vertObj pW)
    (hd : C.op.splitVert eW eW' ≫ d =
      C.op.vertMap (tensor_vertComposable eW eW') pW c₁ c₂ wc) :
    C.op.whiskerLeftMap (tensor_leftWhiskerable eV eV') pV m a wa ≫
        (C.dewhiskerLeftIso R P Q p pY pY₂ pV pW).hom =
      C.op.splitWhiskerLeft M eV eV' ≫
        SectorObj.tensorMap (C.dewhiskerLeftIso Y h k e eY eY₂ eV eW).hom
          (C.dewhiskerLeftIso Y' h' k' e' eY' eY₂' eV' eW').hom ≫ d := by
  let E := tensor_vertComposable e e'
  have eVT : (DefectObj.tensor Y Y').tgt = (C.op.vertObj E).src :=
    (tensor_leftWhiskerable eY eY').trans (congrArg DefectObj.src (C.op.upper_vertObj E)).symm
  have v₁ : DefectHom.tgt (𝟙 (DefectObj.tensor Y Y')) ≫
        eqToHom (tensor_leftWhiskerable eV eV') =
      eqToHom eVT ≫ SectorHom.src (C.op.splitVert e e') := by
    obtain ⟨h₀, he⟩ := C.op.upper_splitVert e e'
    have hS : SectorHom.src (C.op.splitVert e e') = eqToHom (congrArg DefectObj.src h₀) :=
      (congrArg DefectHom.src he).trans (eqToHom_map DefectObj.srcFunctor h₀)
    exact (Category.id_comp (eqToHom (tensor_leftWhiskerable eV eV'))).trans
      ((congrArg (eqToHom eVT ≫ ·) hS).trans (eqToHom_trans _ _)).symm
  have eWT : lowerFunctor.obj (C.op.whiskerLeftObj (DefectObj.tensor Y Y') (SectorObj.tensor h h')
        (tensor_leftWhiskerable eY eY')) =
      upperFunctor.obj (C.op.whiskerLeftObj (DefectObj.tensor Y Y') (SectorObj.tensor k k')
        (tensor_leftWhiskerable eY₂ eY₂')) :=
    have hX : ∀ {X X' Z : DefectObj} (_ : X = X') (a₁ : Z.tgt = X.src) (a₂ : Z.tgt = X'.src),
        C.op.compObj Z X a₁ = C.op.compObj Z X' a₂ := fun h _ _ => by subst h; rfl
    hX E (tensor_leftWhiskerable eY eY') (tensor_leftWhiskerable eY₂ eY₂')
  have v₂ : lowerFunctor.map (C.op.splitWhiskerLeft M eY eY') ≫
        eqToHom (tensor_vertComposable eW eW') =
      eqToHom eWT ≫ upperFunctor.map (C.op.splitWhiskerLeft M eY₂ eY₂') := by
    obtain ⟨A, B, D, D₂, H⟩ := h
    obtain ⟨A₀, B₀, E₀, D₃, I⟩ := k
    obtain ⟨A', B', D', D₂', H'⟩ := h'
    obtain ⟨A₀', B₀', E₀', D₃', I'⟩ := k'
    cases e
    cases e'
    rw [Operations.lower_splitWhiskerLeft, Operations.upper_splitWhiskerLeft]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  have := C.op.isIso_splitVert e e'
  have := C.op.isIso_whiskerLeftMap eVT (tensor_leftWhiskerable eV eV')
    (𝟙 (DefectObj.tensor Y Y')) (C.op.splitVert e e') v₁
  have w₃ : m.tgt ≫ eqToHom pV = eqToHom eVT ≫ SectorHom.src (C.op.vertMap E p f g w) := by
    rw [← ha]
    exact wa.trans ((congrArg (fun t => t ≫ a.src)
      (Category.id_comp (eqToHom (tensor_leftWhiskerable eV eV'))).symm).trans
      ((congrArg (· ≫ a.src) v₁).trans (Category.assoc _ _ _)))
  have w₄ : lowerFunctor.map (C.op.whiskerLeftMap (tensor_leftWhiskerable eY eY') pY m f wY) ≫
        eqToHom pW = eqToHom eWT ≫
      upperFunctor.map (C.op.whiskerLeftMap (tensor_leftWhiskerable eY₂ eY₂') pY₂ m g wY₂) := by
    rw [← hc₁, ← hc₂, Functor.map_comp, Category.assoc, wc, ← Category.assoc, v₂, Category.assoc,
      ← Functor.map_comp]
  rw [← cancel_epi (C.op.whiskerLeftMap eVT (tensor_leftWhiskerable eV eV')
      (𝟙 (DefectObj.tensor Y Y')) (C.op.splitVert e e') v₁), ← Category.assoc,
    ← C.op.whiskerLeftMap_comp eVT (tensor_leftWhiskerable eV eV') pV
      (𝟙 (DefectObj.tensor Y Y')) (C.op.splitVert e e') m a v₁ wa (by
        rw [ha, Category.id_comp]
        exact w₃)]
  have ht := C.dewhiskerLeftIso_tensor M hm e e' eY eY' eY₂ eY₂' eV eV' eW eW' eVT eWT v₁ v₂
  have hN := C.dewhiskerLeftIso_natural E p (tensor_leftWhiskerable eY eY') pY
    (tensor_leftWhiskerable eY₂ eY₂') pY₂ eVT pV eWT pW m f g w wY wY₂ w₃ w₄
  calc
    _ = C.op.whiskerLeftMap eVT pV m (C.op.vertMap E p f g w) w₃ ≫
          (C.dewhiskerLeftIso R P Q p pY pY₂ pV pW).hom :=
      congrArg (· ≫ _) (C.op.whiskerLeftMap_congr (Category.id_comp m) ha _ _)
    _ = (C.dewhiskerLeftIso (DefectObj.tensor Y Y') (SectorObj.tensor h h')
            (SectorObj.tensor k k') E (tensor_leftWhiskerable eY eY')
            (tensor_leftWhiskerable eY₂ eY₂') eVT eWT).hom ≫
          C.op.vertMap eWT pW (C.op.whiskerLeftMap (tensor_leftWhiskerable eY eY') pY m f wY)
            (C.op.whiskerLeftMap (tensor_leftWhiskerable eY₂ eY₂') pY₂ m g wY₂) w₄ := hN
    _ = (C.dewhiskerLeftIso (DefectObj.tensor Y Y') (SectorObj.tensor h h')
            (SectorObj.tensor k k') E (tensor_leftWhiskerable eY eY')
            (tensor_leftWhiskerable eY₂ eY₂') eVT eWT).hom ≫
          C.op.vertMap eWT (tensor_vertComposable eW eW') (C.op.splitWhiskerLeft M eY eY')
              (C.op.splitWhiskerLeft M eY₂ eY₂') v₂ ≫
            C.op.vertMap (tensor_vertComposable eW eW') pW c₁ c₂ wc := by
      refine congrArg (_ ≫ ·) ?_
      rw [← C.op.vertMap_comp eWT _ pW _ _ c₁ c₂ v₂ wc (by rw [hc₁, hc₂]; exact w₄)]
      exact Operations.vertMap_congr hc₁.symm hc₂.symm _ _
    _ = _ := by
      rw [← hd]
      simp only [← Category.assoc] at ht ⊢
      rw [ht]

section TwoIso

open StrictPullback (tensorIso)
open Functor.LaxMonoidal (μ)

attribute [local instance] FiniteNet.monoidalCategory FiniteNet.symmetricCategory
  DefectObj.monoidalCategory DefectObj.symmetricCategory SectorObj.monoidalCategory
  SectorObj.symmetricCategory DefectObj.srcBraided DefectObj.tgtBraided SectorObj.upperBraided
  SectorObj.lowerBraided Operations.compBraided ConcreteTwoCategory.liftBraided
  Operations.isIsofibration_upperSource

/-- Defects with two vertically composable sectors on their black side. -/
abbrev LeftDewhiskerPairs : Type 1 :=
  StrictPullback (StrictPullback.π₂ DefectObj.tgtFunctor (upperFunctor ⋙ DefectObj.srcFunctor) ⋙
    lowerFunctor) upperFunctor

/-- Defects with two vertically composable sectors on their black side, as an object. -/
abbrev leftDewhiskerPairs : smc.{1, 0}.Obj :=
  ConcreteTwoCategory.pullback (snd netCells.t₀ (netCells.s₁ ≫ netCells.s₀) ≫ netCells.t₁)
    netCells.s₁

/-- The defect and the upper sector. -/
abbrev leftDewhiskerUpper : leftDewhiskerPairs ⟶ netCells.L :=
  fst (snd netCells.t₀ (netCells.s₁ ≫ netCells.s₀) ≫ netCells.t₁) netCells.s₁

/-- The lower sector. -/
abbrev leftDewhiskerLower : leftDewhiskerPairs ⟶ netCells.C₂ :=
  snd (snd netCells.t₀ (netCells.s₁ ≫ netCells.s₀) ≫ netCells.t₁) netCells.s₁

/-- The defect. -/
abbrev leftDewhiskerDefect : leftDewhiskerPairs ⟶ netCells.C₁ :=
  leftDewhiskerUpper ≫ fst netCells.t₀ (netCells.s₁ ≫ netCells.s₀)

set_option maxHeartbeats 1600000 in
-- the composites of lifts into pairs with one image make the unifications slow
/-- **The left dewhisker is an invertible 2-morphism** from the whisker of a vertical composite
to the vertical composite of the two whiskers. -/
theorem dewhiskerLeftIso_isTwoIso (b : C.op.VerticalBraiding)
    (hm : C.op.IsMultiplicativeFamily M C.presentationFamily)
    (wV : (leftDewhiskerUpper ≫ snd netCells.t₀ (netCells.s₁ ≫ netCells.s₀)) ≫ netCells.t₁ =
      leftDewhiskerLower ≫ netCells.s₁)
    (wL : leftDewhiskerDefect ≫ netCells.t₀ =
      ((lift (leftDewhiskerUpper ≫ snd netCells.t₀ (netCells.s₁ ≫ netCells.s₀)) leftDewhiskerLower
          wV : leftDewhiskerPairs ⟶ netCells.V) ≫ C.op.vertHom b) ≫ netCells.s₁ ≫ netCells.s₀)
    (wB : leftDewhiskerDefect ≫ netCells.t₀ =
      leftDewhiskerLower ≫ netCells.s₁ ≫ netCells.s₀)
    (wK : (leftDewhiskerUpper ≫ C.op.whiskerLeftHom M) ≫ netCells.t₁ =
      ((lift leftDewhiskerDefect leftDewhiskerLower wB : leftDewhiskerPairs ⟶ netCells.L) ≫
        C.op.whiskerLeftHom M) ≫ netCells.s₁)
    (eY₂ : ∀ x : LeftDewhiskerPairs, x.fst.fst.tgt = x.snd.src)
    (eV : ∀ x : LeftDewhiskerPairs, x.fst.fst.tgt = (C.op.vertObj x.eq).src)
    (eW : ∀ x : LeftDewhiskerPairs,
      lowerFunctor.obj (C.op.whiskerLeftObj x.fst.fst x.fst.snd x.fst.eq) =
        upperFunctor.obj (C.op.whiskerLeftObj x.fst.fst x.snd (eY₂ x))) :
    ConcreteTwoCategory.IsTwoIso
      ((lift leftDewhiskerDefect
          ((lift (leftDewhiskerUpper ≫ snd netCells.t₀ (netCells.s₁ ≫ netCells.s₀))
            leftDewhiskerLower wV : leftDewhiskerPairs ⟶ netCells.V) ≫ C.op.vertHom b) wL :
          leftDewhiskerPairs ⟶ netCells.L) ≫ C.op.whiskerLeftHom M)
      ((lift (leftDewhiskerUpper ≫ C.op.whiskerLeftHom M)
          ((lift leftDewhiskerDefect leftDewhiskerLower wB : leftDewhiskerPairs ⟶ netCells.L) ≫
            C.op.whiskerLeftHom M) wK : leftDewhiskerPairs ⟶ netCells.V) ≫ C.op.vertHom b)
      fun x => C.dewhiskerLeftIso x.fst.fst x.fst.snd x.snd x.eq x.fst.eq (eY₂ x) (eV x)
        (eW x) := by
  let hN : leftDewhiskerPairs ⟶ netCells.V :=
    lift (leftDewhiskerUpper ≫ snd netCells.t₀ (netCells.s₁ ≫ netCells.s₀)) leftDewhiskerLower wV
  let hL : leftDewhiskerPairs ⟶ netCells.L :=
    lift leftDewhiskerDefect (hN ≫ C.op.vertHom b) wL
  let hB : leftDewhiskerPairs ⟶ netCells.L := lift leftDewhiskerDefect leftDewhiskerLower wB
  let hK : leftDewhiskerPairs ⟶ netCells.V :=
    lift (leftDewhiskerUpper ≫ C.op.whiskerLeftHom M) (hB ≫ C.op.whiskerLeftHom M) wK
  let N : LeftDewhiskerPairs ⥤ SectorPairs := hN.toFunctor
  let L : LeftDewhiskerPairs ⥤ LeftWhiskerPairs := hL.toFunctor
  let B : LeftDewhiskerPairs ⥤ LeftWhiskerPairs := hB.toFunctor
  let K : LeftDewhiskerPairs ⥤ SectorPairs := hK.toFunctor
  let : N.Braided := hN.str
  let : L.Braided := hL.str
  let : B.Braided := hB.str
  let : K.Braided := hK.str
  let : C.op.whiskerLeftFunctor.Braided := C.op.whiskerLeftBraided M
  let : C.op.vertFunctor.Braided := b.braided
  refine ConcreteTwoCategory.isTwoIso_smc _ _ _ (fun {x y} m =>
    C.dewhiskerLeftIso_natural (Y := x.fst.fst) (h := x.fst.snd) (k := x.snd)
      (Y' := y.fst.fst) (h' := y.fst.snd) (k' := y.snd) x.eq y.eq x.fst.eq y.fst.eq (eY₂ x)
      (eY₂ y) (eV x) (eV y) (eW x) (eW y) m.fst.fst m.fst.snd m.snd m.w m.fst.w (B.map m).w
      (L.map m).w (K.map m).w) ?_
  let p₁ := StrictPullback.π₁ (StrictPullback.π₂ DefectObj.tgtFunctor
    (upperFunctor ⋙ DefectObj.srcFunctor) ⋙ lowerFunctor) upperFunctor
  let p₂ := StrictPullback.π₂ (StrictPullback.π₂ DefectObj.tgtFunctor
    (upperFunctor ⋙ DefectObj.srcFunctor) ⋙ lowerFunctor) upperFunctor
  let q := p₁ ⋙ StrictPullback.π₁ DefectObj.tgtFunctor (upperFunctor ⋙ DefectObj.srcFunctor)
  have sN : (⟨(p₁ ⋙ StrictPullback.π₂ DefectObj.tgtFunctor
      (upperFunctor ⋙ DefectObj.srcFunctor)) ⋙ lowerFunctor, inferInstance⟩ :
      Σ J : LeftDewhiskerPairs ⥤ DefectObj, J.Braided) = ⟨p₂ ⋙ upperFunctor, inferInstance⟩ :=
    congrArg (fun k : leftDewhiskerPairs ⟶ netCells.C₁ => (⟨k.toFunctor, k.str⟩ :
      Σ J : LeftDewhiskerPairs ⥤ DefectObj, J.Braided)) wV
  have sL : (⟨q ⋙ DefectObj.tgtFunctor, inferInstance⟩ :
      Σ J : LeftDewhiskerPairs ⥤ FiniteNet, J.Braided) =
      ⟨(N ⋙ C.op.vertFunctor) ⋙ upperFunctor ⋙ DefectObj.srcFunctor, inferInstance⟩ :=
    congrArg (fun k : leftDewhiskerPairs ⟶ netCells.C₀ => (⟨k.toFunctor, k.str⟩ :
      Σ J : LeftDewhiskerPairs ⥤ FiniteNet, J.Braided)) wL
  have sB : (⟨q ⋙ DefectObj.tgtFunctor, inferInstance⟩ :
      Σ J : LeftDewhiskerPairs ⥤ FiniteNet, J.Braided) =
      ⟨p₂ ⋙ upperFunctor ⋙ DefectObj.srcFunctor, inferInstance⟩ :=
    congrArg (fun k : leftDewhiskerPairs ⟶ netCells.C₀ => (⟨k.toFunctor, k.str⟩ :
      Σ J : LeftDewhiskerPairs ⥤ FiniteNet, J.Braided)) wB
  have sK : (⟨(p₁ ⋙ C.op.whiskerLeftFunctor) ⋙ lowerFunctor, inferInstance⟩ :
      Σ J : LeftDewhiskerPairs ⥤ DefectObj, J.Braided) =
      ⟨(B ⋙ C.op.whiskerLeftFunctor) ⋙ upperFunctor, inferInstance⟩ :=
    congrArg (fun k : leftDewhiskerPairs ⟶ netCells.C₁ => (⟨k.toFunctor, k.str⟩ :
      Σ J : LeftDewhiskerPairs ⥤ DefectObj, J.Braided)) wK
  refine StrictPullback.Splitting.isMonoidal_comp (C.op.whiskerLeftSplitting M) L
    (K := K ⋙ C.op.vertFunctor) (NatIso.ofComponents _ _) fun x y => ?_
  let n := (tensorIso x.fst y.fst).inv ≫ μ p₁ x y
  let cN := (tensorIso (N.obj x) (N.obj y)).inv ≫ μ N x y
  let cL := (tensorIso (L.obj x) (L.obj y)).inv ≫ μ L x y
  let cB := (tensorIso (B.obj x) (B.obj y)).inv ≫ μ B x y
  let cK := (tensorIso (K.obj x) (K.obj y)).inv ≫ μ K x y
  have hq : μ q x y = n.fst := congrArg (· ≫ (μ p₁ x y).fst) (StrictPullback.μ_fst _ _)
  have hNf : cN.fst = n.snd := by
    have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sN
    refine (StrictPullback.lift_μ_fst (congrArg Sigma.fst sN) x y).trans ?_
    exact congrArg (· ≫ (μ p₁ x y).snd) (StrictPullback.μ_snd _ _)
  have hNs : cN.snd = μ p₂ x y :=
    have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sN
    StrictPullback.lift_μ_snd (congrArg Sigma.fst sN) x y
  have hLf : cL.fst = n.fst :=
    have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sL
    (StrictPullback.lift_μ_fst (congrArg Sigma.fst sL) x y).trans hq
  have hLs : cL.snd = μ (N ⋙ C.op.vertFunctor) x y :=
    have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sL
    StrictPullback.lift_μ_snd (congrArg Sigma.fst sL) x y
  have hBf : cB.fst = n.fst :=
    have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sB
    (StrictPullback.lift_μ_fst (congrArg Sigma.fst sB) x y).trans hq
  have hBs : cB.snd = μ p₂ x y :=
    have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sB
    StrictPullback.lift_μ_snd (congrArg Sigma.fst sB) x y
  have hKf : cK.fst = μ (p₁ ⋙ C.op.whiskerLeftFunctor) x y :=
    have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sK
    StrictPullback.lift_μ_fst (congrArg Sigma.fst sK) x y
  have hKs : cK.snd = μ (B ⋙ C.op.whiskerLeftFunctor) x y :=
    have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sK
    StrictPullback.lift_μ_snd (congrArg Sigma.fst sK) x y
  have ha : C.op.splitVert (N.obj x).eq (N.obj y).eq ≫ μ (N ⋙ C.op.vertFunctor) x y =
      C.op.vertFunctor.map cN := Operations.splitVert_comp_μ b N x y
  have hcA : C.op.splitWhiskerLeft M x.fst.eq y.fst.eq ≫
      μ (p₁ ⋙ C.op.whiskerLeftFunctor) x y = C.op.whiskerLeftFunctor.map n :=
    (C.op.whiskerLeftSplitting M).split_comp_μ p₁ x y
  have hcB : C.op.splitWhiskerLeft M (B.obj x).eq (B.obj y).eq ≫
      μ (B ⋙ C.op.whiskerLeftFunctor) x y = C.op.whiskerLeftFunctor.map cB :=
    (C.op.whiskerLeftSplitting M).split_comp_μ B x y
  have hd : C.op.splitVert (K.obj x).eq (K.obj y).eq ≫ μ (K ⋙ C.op.vertFunctor) x y =
      C.op.vertFunctor.map cK := Operations.splitVert_comp_μ b K x y
  have wn := cN.w
  rw [hNf, hNs] at wn
  have wl := cL.w
  rw [hLf, hLs] at wl
  have wd := cB.w
  rw [hBf, hBs] at wd
  have wk := cK.w
  rw [hKf, hKs] at wk
  show C.op.whiskerLeftFunctor.map cL ≫ _ = _
  refine Eq.trans (congrArg (· ≫ _) (C.op.whiskerLeftMap_congr hLf hLs _ wl)) ?_
  have key := C.dewhiskerLeftIso_comparison M hm x.eq y.eq x.fst.eq y.fst.eq (eY₂ x) (eY₂ y) (eV x)
    (eV y) (eW x) (eW y) (x ⊗ y).eq (x ⊗ y).fst.eq (eY₂ (x ⊗ y)) (eV (x ⊗ y)) (eW (x ⊗ y))
    n.fst n.snd (μ p₂ x y) wn n.w wd (μ (N ⋙ C.op.vertFunctor) x y)
    (ha.trans (Operations.vertMap_congr hNf hNs _ _)) wl
    (μ (p₁ ⋙ C.op.whiskerLeftFunctor) x y) hcA
    (μ (B ⋙ C.op.whiskerLeftFunctor) x y)
    (hcB.trans (C.op.whiskerLeftMap_congr hBf hBs _ _)) wk
    (μ (K ⋙ C.op.vertFunctor) x y) (hd.trans (Operations.vertMap_congr hKf hKs _ _))
  dsimp only [N, L, B, K, hN, hL, hB, hK, NatIso.ofComponents_hom_app, lift, fst, snd,
    StrictPullback.lift, StrictPullback.π₁, StrictPullback.π₂, StrictPullback.tensorPair,
    Operations.vertFunctor, Operations.whiskerLeftFunctor, Operations.vertHom,
    CategoryStruct.comp, Functor.comp, leftDewhiskerUpper, leftDewhiskerLower,
    leftDewhiskerDefect, netCells, Dicategory.Cells.vUpper, Dicategory.Cells.vLower, p₁, p₂, q,
    n] at key ⊢
  exact key

end TwoIso

end Choices

end FieldTheoryResults.ConformalNets

end
